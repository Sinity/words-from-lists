module

public import Mathlib.Data.List.Dedup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The table and its checker

A row of the table describes the last eight letters of a word up to renaming (`w`), the squares that
one deletion could still complete (`pending`), a weight, and the row reached by each next letter
(`targets`). `check` accepts a table if every row is closed under all next letters and the weights
satisfy a linear inequality over all triples of next letters. `sound` states what acceptance gives.
-/

namespace Steady.Window
variable {α : Type*} [DecidableEq α]
def names (w : List α) := w.reverse.dedup.reverse
def code (w : List α) (a : α) := (names w).idxOf a
def canon (w : List α) := w.map (code w)

abbrev Slot := ℕ ⊕ Fin 3
def Legal (s : List ℕ) : Slot → Prop
  | .inl n => n ∈ s ∧ n ∉ s.take 2
  | .inr _ => True

def label (s : List ℕ) : Slot → ℕ
  | .inl n => n
  | .inr _ => (names s).length

abbrev View := List ℕ × (Fin 9 → Bool)
def move (s : List ℕ) (u : Slot) : View :=
  (canon (label s u :: s.take 8), fun k => decide (s[k.val]? = some (label s u)))

end Steady.Window
open Steady.Window
abbrev Tail := List Nat -- zero wildcard, successor for a class
structure Row where
  w : List Nat
  pending : List Tail
  weight : Nat
  targets : List Nat -- zero death, otherwise one-based
  deriving Inhabited

def starts (w : List Nat) (h : Nat) : List Tail :=
  let a := ((w.take h).reverse.map Nat.succ)
  let b := ((w.take (h+1)).reverse.map Nat.succ)
  (if h ≤ w.length then
    a :: (List.range (h-1)).map (fun i => a.take (i+1) ++ 0 :: a.drop (i+1))
   else []) ++
  (if h < w.length then
    (List.range h).map (fun i => b.take (i+1) ++ b.drop (i+2)) else [])

def slots (w : List Nat) : List Slot :=
  ((names w).filter (fun n => !(w.take 2).contains n)).map Sum.inl ++
    [.inr 0,.inr 1,.inr 2]

def next (k : Nat) (r : Row) (u : Slot) : List Nat × List Tail × Bool :=
  let x := label r.w u
  let v := (move r.w u).1.take (k+1)
  let raw := (x :: r.w.take k)
  let ts := r.pending ++ (List.range (k-1)).flatMap (fun i => starts r.w (i+2))
  let rem := ts.filterMap fun t => match t with
    | [] => none
    | a :: as => if a == 0 || a == x+1 then some as else none
  (v,rem.map (List.map fun a => if a == 0 then 0 else code raw (a-1) + 1),
   rem.all fun t => t.all fun a => a == 0 || raw.contains (a-1))

def dest (r : Row) (u : Slot) := r.targets[label r.w u]?

def closed (k : Nat) (t : Array Row) (r : Row) (u : Slot) : Bool :=
  let (v,p,kept) := next k r u
  match dest r u with
  | none => false
  | some 0 => p.contains []
  | some (j+1) => match t[j]? with
    | none => false
    | some s => kept && !(p.contains []) && v == s.w &&
      p.all s.pending.contains && s.pending.all p.contains

def score (t : Array Row) (r : Row) (u : Slot) : Nat :=
  match dest r u with
  | some (j+1) => (t[j]?.map Row.weight).getD 0
  | _ => 0

def triples (b : Nat) (l : List (Slot × Nat)) :=
  l.all fun a => l.all fun c => l.all fun d =>
    a.1 == c.1 || a.1 == d.1 || c.1 == d.1 || decide (b ≤ a.2+c.2+d.2)

def valid (k : Nat) (t : Array Row) (r : Row) :=
  decide (r.w.length ≤ k+1) && canon r.w == r.w && !(r.pending.contains []) &&
    r.weight ≤ 256 && (slots r.w).all (closed k t r) &&
    (r.weight == 0 || triples (2*r.weight+74) ((slots r.w).map fun u => (u,score t r u)))

def check (k : Nat) (t : Array Row) : Bool :=
  match t[0]? with
  | none => false
  | some r => decide (2 ≤ k ∧ k ≤ 8) && r.w.isEmpty && r.pending.isEmpty && r.weight == 256 && t.toList.all (valid k t)

set_option maxHeartbeats 4000000

theorem covered {w : List Nat} {u : Slot} (h : Legal w u) : u ∈ slots w := by
  cases u with
  | inl n =>
    simp [Legal] at h
    simp [slots, names, h.1, h.2]
  | inr i =>
    match i with
    | 0 | 1 | 2 => simp [slots]

theorem sound {k : Nat} {t : Array Row} (h : check k t = true)
    {r : Row} (hr : r ∈ t.toList) :
    (∀ u, Legal r.w u → closed k t r u = true) ∧
    (0 < r.weight → ∀ u : Fin 3 → Slot, Function.Injective u →
      (∀ i, Legal r.w (u i)) → 2*r.weight+74 ≤ ∑ i, score t r (u i)) := by
  unfold check at h
  split at h
  · contradiction
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have v := h.2 r hr
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at v
  refine ⟨fun u hu => v.1.2 u (covered hu), ?_⟩
  intro pos u inj legal
  have tri := v.2.resolve_left (by omega)
  let f := fun a => (a,score t r a)
  have mem (i : Fin 3) : f (u i) ∈ (slots r.w).map f :=
    List.mem_map_of_mem (covered (legal i))
  simp only [triples, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at tri
  have z := tri _ (mem 0) _ (mem 1) _ (mem 2)
  simpa [f, inj.eq_iff, Fin.sum_univ_three] using z
