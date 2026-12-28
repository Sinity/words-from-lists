module

public import Mathlib

@[expose] public section

/-!
# The price of the first change: definitions and statements

The definitions and statements of `Check/FirstChange.lean` without proofs.
-/

namespace CheckFirstChange

/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. The two long
terms only prove that the positions `start + j` and `start + len + j` are below `n`. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt start)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left len Nat.two_pos) start) h)⟩ ≠
      w ⟨start + len + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (start + len))
          (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc start len len).trans
            (congrArg (start + ·) (Nat.two_mul len).symm))) h)⟩

/-- Square-free words of length `n` over one alphabet of `q` letters. -/
noncomputable def wordCount (q n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin q => SquareFree w)).card

/-- A word with no factor `u u`, `u` nonempty. -/
def Good {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

open scoped Classical in
/-- Let `q ≥ 4`. The list before each of the first `s ≥ 1` letters is `B`, the next list is `L`, and the lists
after that are arbitrary and may depend on the word. All lists have `q` letters. If `r` letters of `B` are
missing in `L`, then at least `(1 + r / (q (q - 1))) * wordCount q n` words of length `n` are square-free. -/
theorem first_change (q : ℕ) (hq : 4 ≤ q) (n s : ℕ) (hs : 1 ≤ s) (hn : s < n) (α : Type)
    (choices : List α → Finset α) (B L : Finset α) (h : ∀ u : List α, (choices u).card = q)
    (first : ∀ u : List α, u.length < s → choices u = B)
    (change : ∀ u : List α, u.length = s → choices u = L) :
    (q * (q - 1) + (Finset.card {a ∈ B | a ∉ L})) * wordCount q n ≤
      q * (q - 1) * Set.ncard {w ∈ paths choices n | Good w} := by
  sorry

open scoped Classical in
/-- Equality for every `r` at length 2: the factor cannot be larger. -/
theorem first_change_sharp (q : ℕ) (α : Type) (choices : List α → Finset α) (B L : Finset α)
    (hB : B.card = q) (hL : L.card = q) (first : choices [] = B) (change : ∀ a : α, choices [a] = L) :
    (q * (q - 1) + (Finset.card {a ∈ B | a ∉ L})) * wordCount q 2 =
      q * (q - 1) * Set.ncard {w ∈ paths choices 2 | Good w} := by
  sorry

end CheckFirstChange
