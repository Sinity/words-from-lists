module

public import FourLists
public import UniqueLists

/-!
# Fixed lists of four or more letters: equality only for equal lists

The definitions and the statement from scratch; reading this file is enough to know what is proved.
The proof joins two parts: the inequality for trees (`FourLists`) and the equality case that
follows from it (`UniqueLists`).
-/

@[expose] public section

namespace CheckUnique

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

/-- Square-free words with the letter at position `i` taken from `L i`. -/
noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

/-- Lists of `q ≥ 4` letters, one for each position, allow exactly as many square-free words as one
constant list if and only if all lists are equal. -/
theorem fixed_lists_unique (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : listCount L = wordCount q n ↔ ∀ i j, L i = L j :=
  UniqueLists.unique hq (LargeLists.adaptive_four q hq n) L hL

end CheckUnique

#print axioms CheckUnique.fixed_lists_unique
