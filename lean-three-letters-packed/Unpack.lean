module

public meta import Lean.Elab.Command

/-! `unpack n "..."` elaborates Lean source text stored in compressed form.

The string is base 85 (four bytes in five characters) of an LZMA stream with `n` bytes of output.
The decoded text is parsed and elaborated command by command, as if it stood in the file.
Nothing here is trusted. The kernel checks the resulting declarations, and `pack.py --check`
compares the decoded text with the original source. -/

public meta section
namespace Unpack

/-- Characters `!` to `v`, without the quote and the backslash, which become `w` and `x`. -/
def base85 (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size / 5 * 4)
  let mut acc : UInt32 := 0
  let mut k := 0
  for c in b do
    let c := if c == 119 then 34 else if c == 120 then 92 else c
    acc := acc * 85 + (c.toUInt32 - 33)
    k := k + 1
    if k == 5 then
      out := (((out.push (acc >>> 24).toUInt8).push (acc >>> 16).toUInt8).push
        (acc >>> 8).toUInt8).push acc.toUInt8
      acc := 0
      k := 0
  return out

structure State where
  inp : ByteArray
  pos : Nat
  range : UInt32
  code : UInt32
  probs : Array UInt32

/-- One bit with the adaptive probability in slot `i`. -/
@[inline] def bit (s : State) (i : Nat) : UInt32 × State :=
  let ⟨inp, pos, range, code, probs⟩ := s
  let p := probs[i]!
  let bound := (range >>> 11) * p
  let (b, range, code, p) :=
    if code < bound then ((0 : UInt32), bound, code, p + ((2048 - p) >>> 5))
    else (1, range - bound, code - bound, p - (p >>> 5))
  let probs := probs.set! i p
  if range < 0x1000000 then
    (b, ⟨inp, pos + 1, range <<< 8, (code <<< 8) ||| (inp.get! pos).toUInt32, probs⟩)
  else (b, ⟨inp, pos, range, code, probs⟩)

/-- `n` bits from the top through the tree at `base`. -/
def tree (s : State) (base n : Nat) : Nat × State := Id.run do
  let mut s := s
  let mut m := 1
  for _ in [0:n] do
    let (b, t) := bit s (base + m)
    s := t
    m := 2 * m + b.toNat
  return (m - 2 ^ n, s)

/-- `n` bits from the bottom through the tree at `base`. -/
def reverse (s : State) (base n : Nat) : Nat × State := Id.run do
  let mut s := s
  let mut m := 1
  let mut v := 0
  for i in [0:n] do
    let (b, t) := bit s (base + m)
    s := t
    m := 2 * m + b.toNat
    v := v + b.toNat <<< i
  return (v, s)

def direct (s : State) (n : Nat) : Nat × State := Id.run do
  let ⟨inp, pos, range, code, probs⟩ := s
  let mut pos := pos
  let mut range := range
  let mut code := code
  let mut v := 0
  for _ in [0:n] do
    range := range >>> 1
    if code < range then v := 2 * v
    else
      code := code - range
      v := 2 * v + 1
    if range < 0x1000000 then
      range := range <<< 8
      code := (code <<< 8) ||| (inp.get! pos).toUInt32
      pos := pos + 1
  return (v, ⟨inp, pos, range, code, probs⟩)

/- Slots of the probabilities. Each length coder takes 514 slots. -/
def isMatch := 0
def isRep := 192
def isRep0 := 204
def isRep1 := 216
def isRep2 := 228
def isRep0Long := 240
def slots := 432
def special := 688
def aligned := 816
def lens := 832
def reps := 1346
def literals := 1860

def length (s : State) (base ps : Nat) : Nat × State :=
  let (b, s) := bit s base
  if b == 0 then tree s (base + 2 + 8 * ps) 3 else
  let (b, s) := bit s (base + 1)
  if b == 0 then
    let (v, s) := tree s (base + 130 + 8 * ps) 3
    (v + 8, s)
  else
    let (v, s) := tree s (base + 258) 8
    (v + 16, s)

def distance (s : State) (len : Nat) : Nat × State :=
  let (slot, s) := tree s (slots + 64 * min len 3) 6
  if slot < 4 then (slot, s) else
  let n := slot / 2 - 1
  let v := (2 + slot % 2) <<< n
  if slot < 14 then
    let (r, s) := reverse s (special + v - slot) n
    (v + r, s)
  else
    let (h, s) := direct s (n - 4)
    let (r, s) := reverse s aligned 4
    (v + 16 * h + r, s)

/-- A raw LZMA stream. The first byte holds the properties. -/
def lzma (data : ByteArray) (size : Nat) : ByteArray := Id.run do
  let props := (data.get! 0).toNat
  let lc := props % 9
  let lpMask := 2 ^ (props / 9 % 5) - 1
  let pbMask := 2 ^ (props / 45) - 1
  let mut code : UInt32 := 0
  for i in [2:6] do code := (code <<< 8) ||| (data.get! i).toUInt32
  let count := literals + 768 * 2 ^ (lc + props / 9 % 5)
  let mut s : State := ⟨data, 6, 0xffffffff, code, .replicate count 1024⟩
  let mut out := ByteArray.emptyWithCapacity size
  let mut state := 0
  let mut r0 := 0
  let mut r1 := 0
  let mut r2 := 0
  let mut r3 := 0
  while out.size < size do
    let ps := out.size &&& pbMask
    let (b, t) := bit s (isMatch + 16 * state + ps)
    s := t
    if b == 0 then
      let prev := if out.size == 0 then 0 else (out.get! (out.size - 1)).toNat
      let base := literals + 768 * (((out.size &&& lpMask) <<< lc) + prev >>> (8 - lc))
      let mut m := 1
      if state ≥ 7 then
        let mut old := (out.get! (out.size - r0 - 1)).toNat
        while m < 256 do
          let o := old >>> 7 &&& 1
          old := old <<< 1
          let (b, t) := bit s (base + (1 + o) <<< 8 + m)
          s := t
          m := 2 * m + b.toNat
          if b.toNat != o then break
      while m < 256 do
        let (b, t) := bit s (base + m)
        s := t
        m := 2 * m + b.toNat
      out := out.push m.toUInt8
      state := if state < 4 then 0 else if state < 10 then state - 3 else state - 6
    else
      let mut len := 0
      let (b, t) := bit s (isRep + state)
      s := t
      if b == 0 then
        r3 := r2
        r2 := r1
        r1 := r0
        let (l, t) := length s lens ps
        let (d, t) := distance t l
        s := t
        len := l + 2
        r0 := d
        state := if state < 7 then 7 else 10
      else
        let (b, t) := bit s (isRep0 + state)
        s := t
        if b == 0 then
          let (b, t) := bit s (isRep0Long + 16 * state + ps)
          s := t
          if b == 0 then len := 1
        else
          let (b, t) := bit s (isRep1 + state)
          s := t
          if b == 0 then
            (r0, r1) := (r1, r0)
          else
            let (b, t) := bit s (isRep2 + state)
            s := t
            if b == 0 then
              (r0, r1, r2) := (r2, r0, r1)
            else
              (r0, r1, r2, r3) := (r3, r0, r1, r2)
        if len == 1 then state := if state < 7 then 9 else 11
        else
          let (l, t) := length s reps ps
          s := t
          len := l + 2
          state := if state < 7 then 8 else 11
      if r0 ≥ out.size then panic! "unpack: damaged data"
      let from_ := out.size - r0 - 1
      for i in [0:len] do out := out.push (out.get! (from_ + i))
  return out

def text (size : Nat) (s : String) : Option String :=
  String.fromUTF8? (lzma (base85 s) size)

open Lean Elab Command

partial def run (ctx : Parser.InputContext) (st : Parser.ModuleParserState) : CommandElabM Unit := do
  let scope ← getScope
  let pm := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
              openDecls := scope.openDecls }
  let (stx, st, msgs) := Parser.parseCommand ctx pm st {}
  if msgs.hasErrors then
    for m in msgs.toList do logError m.data
    throwError "unpack: the decoded text does not parse"
  unless Parser.isTerminalCommand stx do
    elabCommand stx
    -- The linters after `unpack` would read these positions as places in the packed file.
    modify fun s => { s with infoState := { enabled := false } }
    run ctx st

/- The first word is an identifier, not a token. A token would reserve the word `unpack` in every
module that imports this one, and the packed sources have declarations of that name. -/
elab w:ident n:num s:str : command => do
  unless w.getId == `unpack do throwUnsupportedSyntax
  let some t := text n.getNat s.getString | throwError "unpack: the decoded bytes are not text"
  let ctx := Parser.mkInputContext t "unpacked"
  withReader (fun c => { c with fileMap := ctx.fileMap }) <| withEnableInfoTree false <| run ctx {}

end Unpack
