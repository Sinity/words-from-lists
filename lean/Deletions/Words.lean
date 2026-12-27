module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Words, squares and words written from offers

The definitions and `good_iff` are copied from `LargeLists/Basic.lean`, so that this library does
not import all of Mathlib.
-/

namespace WordBasics

open Finset
open scoped Classical

variable {α : Type}

/-- A word with no factor `u u`, `u` nonempty. -/
def Good {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- All words of length `n` that can follow the prefix `u`, when the letters
allowed after a word `v` are those in `choices v`. -/
noncomputable def continuations {α : Type} (choices : List α → Finset α) (u : List α) :
    ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (choices u).biUnion fun a =>
      (continuations choices (u ++ [a]) n).image (List.cons a)

/-! ## Squares by position -/

/-- A square of period `p` starting at position `s`. -/
def Sq (w : List α) (s p : ℕ) : Prop :=
  0 < p ∧ s + 2 * p ≤ w.length ∧ ∀ i < p, w[s+i]? = w[s+p+i]?

theorem good_iff (w : List α) : Good w ↔ ∀ s p, ¬ Sq w s p := by
  constructor
  · rintro h s p ⟨hp, hl, he⟩
    apply h (w.take s) ((w.drop s).take p) (w.drop (s+2*p))
    · intro h0
      have := congrArg List.length h0
      simp at this
      omega
    · have e : (w.drop s).take p = (w.drop (s+p)).take p := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < p
        · simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop]
          exact he i hi
        · simp [hi]
      have h1 : w.drop (s+p) = (w.drop (s+p)).take p ++ w.drop (s+2*p) := by
        conv_lhs => rw [← List.take_append_drop p (w.drop (s+p))]
        rw [List.drop_drop]
        congr 2
        omega
      have h2 : w.drop s = (w.drop s).take p ++ w.drop (s+p) := by
        conv_lhs => rw [← List.take_append_drop p (w.drop s)]
        rw [List.drop_drop]
      conv_lhs => rw [← List.take_append_drop s w, h2, h1, ← e]
      simp only [List.append_assoc]
  · rintro h x u y hu rfl
    apply h x.length u.length
    refine ⟨List.length_pos_iff.mpr hu, by simp; omega, ?_⟩
    intro i hi
    have a1 : (x ++ u ++ u ++ y)[x.length + i]? = u[i]? := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), Nat.add_sub_cancel_left]
    have a2 : (x ++ u ++ u ++ y)[x.length + u.length + i]? = u[i]? := by
      rw [List.append_assoc, List.getElem?_append_right (by simp),
        List.getElem?_append_left (by simp; omega), List.length_append, Nat.add_sub_cancel_left]
    rw [a1, a2]

end WordBasics
