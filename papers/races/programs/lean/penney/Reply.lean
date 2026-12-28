import Std
namespace Penney
abbrev Pattern := List Nat
def liftAt (b x : Nat) := if x < b then x else x+1
def eraseAt (a x : Nat) := if x < a then x else x-1

/-- Input A = P ++ [a], ranks start at 1. -/
def predAt (P : Pattern) (a b : Nat) :=
  b :: P.map (fun x => liftAt b (eraseAt a x))

def slot (A : Pattern) (a : Nat) :=
  let k := A.length
  let m := k/2
  let flip := fun l : Pattern => l.map (fun i => k+1-i)
  let M := (List.range (k-1)).map (·+2) ++ [1]
  let Z := (List.range m).flatMap (fun i => [i+1,m+i+2]) ++ [m+1]
  if k < 4 then a
  else if A = M then (if k ≤ 5 then 2 else k)
  else if A = flip M then (if k ≤ 5 then k-1 else 1)
  else if k ≥ 5 ∧ k%2 = 1 ∧ A = Z then (if k = 5 then 1 else m+2)
  else if k ≥ 5 ∧ k%2 = 1 ∧ A = flip Z then (if k = 5 then k else m)
  else a

def reply (P : Pattern) (a : Nat) := predAt P a (slot (P ++ [a]) a)

theorem table :
    reply [2,1] 3 = [3,2,1] ∧ reply [2,3,4] 1 = [2,1,3,4] ∧
    reply [2,3,4,5] 1 = [2,1,3,4,5] ∧ reply [1,4,2,5] 3 = [1,2,4,3,5] ∧
    reply [2,3,4,5,6] 1 = [6,1,2,3,4,5] ∧
    reply [1,5,2,6,3,7] 4 = [5,1,4,2,6,3,7] ∧
    reply [7,3,6,2,5,1] 4 = [3,7,4,6,2,5,1] := by decide

variable {P : Pattern} {a b k t : Nat}
theorem slotRange (A : Pattern) (ha : 1 ≤ a) (ak : a ≤ A.length) :
    1 ≤ slot A a ∧ slot A a ≤ A.length := by
  unfold slot
  dsimp only
  repeat' first | split | omega

theorem predecessor (avoid : a ∉ P) (x y : Nat)
    (hx : x ∈ P) (hy : y ∈ P) :
    liftAt b (eraseAt a x) < liftAt b (eraseAt a y) ↔ x < y := by
  have u : x ≠ a := by intro e; subst x; contradiction
  have v : y ≠ a := by intro e; subst y; contradiction
  simp only [liftAt, eraseAt]
  split <;> split <;> split <;> split <;> omega

theorem rotation (avoid : a ∉ P) : predAt P a a = a :: P := by
  unfold predAt
  congr 1
  conv => rhs; rw [← List.map_id P]
  apply List.map_congr_left
  intro x hx
  have u : x ≠ a := by intro e; subst x; contradiction
  simp only [id_eq, liftAt, eraseAt]
  grind

/-- Insert absolute rank t before A, then standardize the first window
    by removing the shifted last rank. -/
def firstWindow (P : Pattern) (a t : Nat) :=
  (t :: P.map (liftAt t)).map (eraseAt (liftAt t a))
def compressed (a t : Nat) := if t ≤ a then t else t-1

theorem window (avoid : a ∉ P) :
    firstWindow P a t = predAt P a (compressed a t) := by
  simp only [firstWindow, predAt, List.map_cons, List.map_map, List.cons.injEq]
  constructor
  · unfold compressed eraseAt liftAt
    split <;> split <;> split <;> omega
  apply List.map_congr_left
  intro x hx
  have u : x ≠ a := by intro e; subst x; contradiction
  simp only [Function.comp_apply, eraseAt, liftAt, compressed]
  grind

/-- Exact fiber of every predecessor. At b=a both t values work.
    Otherwise exactly one works. -/
theorem fiber (avoid : a ∉ P) (ha : 1 ≤ a) :
    firstWindow P a t = predAt P a b ↔
      (b ≤ a ∧ t = b) ∨ (a ≤ b ∧ t = b+1) := by
  rw [window avoid]
  have e : predAt P a (compressed a t) = predAt P a b ↔ compressed a t = b := by
    constructor
    · intro h; exact (List.cons.inj h).1
    · intro h; rw [h]
  rw [e]; unfold compressed; split <;> omega

theorem possible (avoid : a ∉ P) (ha : 1 ≤ a) (ak : a ≤ k) (U : Pattern) :
    (∃ t, 1 ≤ t ∧ t ≤ k+1 ∧ firstWindow P a t = U) ↔
      ∃ b, 1 ≤ b ∧ b ≤ k ∧ predAt P a b = U := by
  constructor
  · rintro ⟨t,h,l,rfl⟩
    refine ⟨compressed a t, ?_, ?_, (window avoid).symm⟩ <;>
      unfold compressed <;> split <;> omega
  · rintro ⟨b,h,l,rfl⟩
    by_cases c : b ≤ a
    · exact ⟨b,h,by omega,(fiber avoid ha).mpr (.inl ⟨c,rfl⟩)⟩
    · exact ⟨b+1,by omega,by omega,(fiber avoid ha).mpr (.inr ⟨by omega,rfl⟩)⟩

#print axioms table
#print axioms slotRange
#print axioms predecessor
#print axioms rotation
#print axioms fiber
#print axioms possible

theorem valid (ha : 1 ≤ a) (ak : a ≤ P.length+1) (avoid : a ∉ P)
    (nd : P.Nodup) (bound : ∀ x ∈ P, 1 ≤ x ∧ x ≤ P.length+1) :
    (reply P a).length = P.length+1 ∧ (reply P a).Nodup ∧
    ∀ x ∈ reply P a, 1 ≤ x ∧ x ≤ P.length+1 := by
  have B := slotRange (P ++ [a]) ha (by simpa)
  simp only [List.length_append, List.length_cons, List.length_nil] at B
  unfold reply predAt
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,_,e⟩ := List.mem_map.mp h
      unfold liftAt at e
      split at e <;> omega
    · unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nd
      intro x y hx hy ne
      have := predecessor (b := slot (P ++ [a]) a) avoid x y hx hy
      have := predecessor (b := slot (P ++ [a]) a) avoid y x hy hx
      omega
  · intro y hy
    rcases List.mem_cons.mp hy with e|h
    · rw [e]; exact B
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have := bound x hx
    have ne : x ≠ a := by intro e; subst x; contradiction
    simp only [liftAt,eraseAt]
    grind
#print axioms valid
end Penney

namespace Penney
private def moved (A : Pattern) (b : Nat) :=
  predAt A.dropLast (A.getLast?.getD 0) b ≠ A

private theorem slotMoves (A : Pattern) (a : Nat) :
    slot A a = a ∨ moved A (slot A a) := by
  unfold slot
  generalize A.length = k
  dsimp only
  split
  · exact .inl rfl
  split
  · right
    subst A
    split
    · rcases (show k = 4 ∨ k = 5 by omega) with e|e <;> subst k <;>
        unfold moved <;> decide
    · intro eq
      have t := congrArg List.head? eq
      rw [show k-1 = (k-2)+1 by omega, List.range_succ_eq_map] at t
      simp [predAt] at t
      omega
  split
  · right
    subst A
    split
    · rcases (show k = 4 ∨ k = 5 by omega) with e|e <;> subst k <;>
        unfold moved <;> decide
    · intro eq
      have t := congrArg List.head? eq
      rw [show k-1 = (k-2)+1 by omega, List.range_succ_eq_map] at t
      simp [predAt] at t
      omega
  split
  · rename_i h
    right
    obtain ⟨_,_,rfl⟩ := h
    split
    · subst k; unfold moved; decide
    · intro eq
      have t := congrArg List.head? eq
      rw [show k/2 = (k/2-1)+1 by omega, List.range_succ_eq_map] at t
      simp [predAt] at t
  split
  · rename_i h
    right
    obtain ⟨_,_,rfl⟩ := h
    split
    · subst k; unfold moved; decide
    · intro eq
      have t := congrArg List.head? eq
      rw [show k/2 = (k/2-1)+1 by omega, List.range_succ_eq_map] at t
      simp [predAt] at t
      omega
  exact .inl rfl

theorem distinct {P : Pattern} {a : Nat} (avoid : a ∉ P) (long : P ≠ []) :
    reply P a ≠ P ++ [a] := by
  unfold reply
  rcases slotMoves (P ++ [a]) a with h|h
  · rw [h, rotation avoid]
    cases P with
    | nil => contradiction
    | cons x xs =>
      intro e
      have u := (List.cons.inj e).1
      exact avoid (by simp [u])
  · simpa only [moved,List.dropLast_concat,List.getLast?_concat,Option.getD_some] using h
#print axioms distinct
end Penney
