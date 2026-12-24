module

public import Check.FourLists
public import Check.UniqueFour
public import Check.RandomLetters

/-!
The three files with statements for four or more letters together, for Comparator with
`Challenge/FourLetters.lean`. The theorem of `Check/UniqueFour.lean` is repeated with the
definitions of `Check/FourLists.lean`, which are the same.
-/

@[expose] public section

namespace Check

/-- `CheckUnique.fixed_lists_unique` with the definitions of `Check/FourLists.lean`. -/
theorem fixed_lists_unique (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : listCount L = wordCount q n ↔ ∀ i j, L i = L j :=
  CheckUnique.fixed_lists_unique q hq n α L hL

end Check

#print axioms Check.fixed_lists_unique
