import Races30.StopCount

namespace Races.Stopping
open Finset
variable {d m : ℕ}

abbrev Prefix (d : ℕ) := Fin d → ℕ

def key (π : Pattern (d+1+m)) : Prefix d :=
  fun i => (π ⟨i.val,by omega⟩).val

def window (s : Prefix d) (u : ℕ) : Fin (d+1) → ℕ :=
  Fin.cons u (fun i => bump u (s i))

def nextKey (s : Prefix d) (u : ℕ) : Prefix d :=
  fun i => window s u i.castSucc

def fits (v : Pattern (d+1)) (s : Prefix d) (u : ℕ) : Bool :=
  (List.finRange (d+1)).all fun i => (List.finRange (d+1)).all fun j =>
    decide (window s u i < window s u j ↔ v i < v j)

lemma window_eq (π : Pattern (d+1+m)) (u : Fin (d+1+m+1)) (i : Fin (d+1)) :
    window (key (d := d) (m := m) π) u.val i =
      (prependPerm u π ⟨i.val,by omega⟩).val := by
  cases i using Fin.cases with
  | zero => exact (congrArg Fin.val (prependPerm_zero u π)).symm
  | succ i => exact (prependPerm_val_succ u π ⟨i.val,by omega⟩).symm

lemma key_next (π : Pattern (d+1+m)) (u : Fin (d+1+m+1)) :
    key (d := d) (m := m+1) (prependPerm u π) = nextKey (key (d := d) (m := m) π) u.val := by
  funext i
  exact (window_eq π u i.castSucc).symm

lemma fits_eq (v : Pattern (d+1)) (π : Pattern (d+1+m)) (u : Fin (d+1+m+1)) :
    fits v (key (d := d) (m := m) π) u.val =
      formsAt (d+1) v 0 (prependPerm u π) (by omega) := by
  simp only [fits,formsAt,window_eq,zero_add]
  rfl

variable (a b : Pattern (d+1))

def pull (n : ℕ) (f : Prefix d → ℤ) (s : Prefix d) : ℤ :=
  ∑ u : Fin (n+1), if fits a s u.val || fits b s u.val then 0 else f (nextKey s u.val)

def weighted (v : Pattern (d+1)) (m : ℕ) (f : Prefix d → ℤ) :=
  ∑ π : Pattern (d+1+m), if lastHit a b v m π then f (key (d := d) (m := m) π) else 0

def diff (m : ℕ) (f : Prefix d → ℤ) := weighted a b b m f - weighted a b a m f

lemma push (v : Pattern (d+1)) (m : ℕ) (f : Prefix d → ℤ) :
    weighted a b v (m+1) f = weighted a b v m (pull a b (d+1+m) f) := by
  unfold weighted
  let g (π : Pattern (d+1+m+1)) := if lastHit a b v (m+1) π then f (key (d := d) (m := m+1) π) else 0
  change (∑ π, g π) = _
  rw [← Equiv.sum_comp (prependPermEquiv (d+1+m)) g,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : lastHit a b v m π = true
  · rw [if_pos h,pull]
    refine sum_congr rfl fun u _ => ?_
    change (if lastHit a b v (m+1) (prependPerm u π) then
      f (key (d := d) (m := m+1) (prependPerm u π)) else 0) = _
    rw [extend,key_next,fits_eq,fits_eq,hitAt,h]
    split <;> simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro u _
    change (if lastHit a b v (m+1) (prependPerm u π) then
      f (key (d := d) (m := m+1) (prependPerm u π)) else 0) = _
    rw [extend,Bool.eq_false_iff.mpr h]
    simp

lemma transfer (m : ℕ) (f : Prefix d → ℤ) :
    diff a b (m+1) f = diff a b m (pull a b (d+1+m) f) := by
  rw [diff,push,push,diff]

lemma ones (m : ℕ) :
    diff a b m (fun _ => 1) = (count a b b m : ℤ) - count a b a m := by
  simp [diff,weighted,count,← sum_filter]

#print axioms transfer
end Races.Stopping
