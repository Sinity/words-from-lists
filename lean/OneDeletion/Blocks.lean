module

public import OneDeletion.Checker

@[expose] public section

/-!
# Checking the table in blocks

The kernel checks the table block by block. `assemble` derives `check` from the header, the
coverage and the acceptance of each block.
-/

namespace Budget
open Steady.Window
abbrev DB := List (Nat × Row)
def localClosed (k : Nat) (t : DB) (r : Row) (u : Slot) : Bool :=
  let (v,p,kept) := next k r u
  match dest r u with
  | none => false
  | some 0 => p.contains []
  | some (j+1) => match (t.lookup (j+1)) with
    | none => false
    | some s => kept && !(p.contains []) && v == s.w &&
      p.all s.pending.contains && s.pending.all p.contains

def localScore (t : DB) (r : Row) (u : Slot) : Nat :=
  match dest r u with
  | some (j+1) => ((t.lookup (j+1)).map Row.weight).getD 0
  | _ => 0


def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x == 1 then [] else x%16 :: digits n (x/16)

def unpack (w : Nat) (p : List Nat) (a : Nat) (e : List Nat) : Row :=
  ⟨digits 9 w, p.map (digits 9), a, e⟩

def cost (f : Slot → Nat) (c : Nat) (u : Slot) := c - f u

theorem three (l : List Slot) (f : Slot → Nat) (c b : Nat)
    (h : b + (l.map (cost f c)).sum ≤ 3*c)
    (u : Fin 3 → Slot) (inj : Function.Injective u) (mem : ∀ i, u i ∈ l) :
    b ≤ ∑ i, f (u i) := by
  let d := cost f c
  have sub : Finset.univ.image u ⊆ l.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (mem i)
  have aux (s : List Slot) : ∑ x ∈ s.toFinset, d x ≤ (s.map d).sum := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hx : x ∈ xs.toFinset
      · rw [Finset.insert_eq_of_mem hx]
        exact ih.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hx]
        exact Nat.add_le_add_left ih _
  have small := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => Nat.zero_le (d x))).trans (aux l)
  rw [Finset.sum_image inj.injOn, Fin.sum_univ_three] at small
  rw [Fin.sum_univ_three]
  change b + (l.map d).sum ≤ 3*c at h
  have lo (i : Fin 3) : c ≤ d (u i) + f (u i) := by unfold d cost; omega
  have := lo 0
  have := lo 1
  have := lo 2
  omega

def passRow (k : Nat) (t : DB) (r : Row) (c : Nat) :=
  decide (r.w.length ≤ k+1) && canon r.w == r.w && !(r.pending.contains []) &&
    decide (r.weight ≤ 256) && (slots r.w).all (localClosed k t r) &&
    (r.weight == 0 || decide (2*r.weight+74 +
      ((slots r.w).map (cost (localScore t r) c)).sum ≤ 3*c))

def pass (k : Nat) (t : DB) (a : Nat × Nat) :=
  match t.lookup a.1 with
  | none => false
  | some r => passRow k t r a.2



-- Any full array extending the sparse records inherits these proofs.
def ExtendsDB (t : Array Row) (s : DB) : Prop :=
  ∀ j r, s.lookup (j+1) = some r → t[j]? = some r

theorem transfer {k : Nat} {t : Array Row} {s : DB} (ext : ExtendsDB t s)
    {r : Row} {u : Slot} (h : localClosed k s r u = true) :
    closed k t r u = true ∧ localScore s r u = score t r u := by
  cases hd : dest r u with
  | none => simp [localClosed, hd] at h
  | some i =>
    cases i with
    | zero => simpa [closed, localClosed, score, localScore, hd] using h
    | succ j =>
      cases hl : s.lookup (j+1) with
      | none => simp [localClosed, hd, hl] at h
      | some a =>
        simpa [closed, localClosed, score, localScore, hd, hl, ext j a hl] using h


deriving instance DecidableEq for Row

structure Chunk where
  db : DB
  work : List (Nat × Nat)

def agrees (t : Array Row) (s : DB) :=
  s.all fun a => decide (0 < a.1 ∧ t[a.1-1]? = some a.2)

theorem extendsOf {t : Array Row} {s : DB} (h : agrees t s = true) : ExtendsDB t s := by
  intro j r
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [agrees, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases a with ⟨i,x⟩
    by_cases e : j+1 = i
    · subst i
      simpa using (show some x = some r → t[j]? = some r from fun eq => by
        rw [← eq]; exact h.1.2)
    · simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr e] using ih h.2

-- Recover the ordered triple checker from the linear deficit certificate.
theorem validOf {t : Array Row} {s : DB} {k c : Nat} {r : Row}
    (ext : ExtendsDB t s) (h : passRow k s r c = true) : valid k t r = true := by
  simp only [passRow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  have step (u) (hu : u ∈ slots r.w) := transfer ext (h.1.2 u hu)
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨h.1.1,fun u hu => (step u hu).1⟩, h.2.imp_right ?_⟩
  intro bound
  simp only [triples, List.all_eq_true, List.mem_map, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
  simp only
  by_cases ab : a = b
  · exact .inl (.inl (.inl ab))
  by_cases ad : a = d
  · exact .inl (.inl (.inr ad))
  by_cases bd : b = d
  · exact .inl (.inr bd)
  right
  let u : Fin 3 → Slot := ![a,b,d]
  have inj : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u,ab,ad,bd,Ne.symm ab,Ne.symm ad,Ne.symm bd]
  have mem : ∀ i, u i ∈ slots r.w := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  have z := three _ _ _ _ bound u inj mem
  rw [Fin.sum_univ_three] at z
  rw [← (step a ha).2, ← (step b hb).2, ← (step d hd).2]
  exact z

def accepted (k : Nat) (t : Array Row) (b : Chunk) :=
  agrees t b.db && b.work.all (pass k b.db)

def header (k : Nat) (t : Array Row) :=
  match t[0]? with
  | none => false
  | some r => decide (2 ≤ k ∧ k ≤ 8) && r.w.isEmpty && r.pending.isEmpty && r.weight == 256

def covers (t : Array Row) (bs : List Chunk) :=
  bs.flatMap (fun b => b.work.map Prod.fst) == (List.range t.size).map Nat.succ

theorem assemble {k : Nat} {t : Array Row} {bs : List Chunk}
    (root : header k t = true) (cover : covers t bs = true)
    (ok : ∀ b ∈ bs, accepted k t b = true) : check k t = true := by
  have all : t.toList.all (valid k t) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
    have read : t[j]? = some r := by
      rw [← Array.getElem?_toList, List.getElem?_eq_getElem hj, eq]
    have key : j+1 ∈ bs.flatMap (fun b => b.work.map Prod.fst) := by
      rw [beq_iff_eq.mp cover]
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by simpa using hj),rfl⟩
    obtain ⟨b,hb,hkey⟩ := List.mem_flatMap.mp key
    obtain ⟨⟨i,c⟩,hw,hi⟩ := List.mem_map.mp hkey
    change i = j+1 at hi
    subst i
    obtain ⟨agree,passes⟩ := Bool.and_eq_true_iff.mp (ok b hb)
    have ext := extendsOf agree
    have hp := List.all_eq_true.mp passes _ hw
    cases e : b.db.lookup (j+1) with
    | none => simp [pass,e] at hp
    | some x =>
      have ex := ext j x e
      rw [read] at ex
      cases Option.some.inj ex
      exact validOf (c := c) ext (by simpa [pass,e] using hp)
  cases e : t[0]? <;> simp [check,header,e,all] at root ⊢
  exact root


theorem join {t : Array Row} {a b : List Chunk}
    (x : a.all (accepted 7 t) = true) (y : b.all (accepted 7 t) = true) :
    (a ++ b).all (accepted 7 t) = true := by simp [x,y]
end Budget
