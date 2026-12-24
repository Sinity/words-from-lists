module

public import Mathlib

/-!
# Lists of four or more letters, equality for fixed lists, and random letters

The statements of `Check/FourLists.lean`, `Check/UniqueFour.lean` and `Check/RandomLetters.lean`
without proofs, for Comparator with `Check/FourLetters.lean`.
-/

@[expose] public section

namespace Check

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

/-- A word with no factor `u u`, `u` nonempty. -/
def Good {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

theorem fixed_lists (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : wordCount q n ≤ listCount L := by
  sorry

/-- The number of square-free root-to-leaf paths is at least `wordCount q n`. -/
theorem trees (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount q n ≤ Set.ncard {w ∈ paths choices n | Good w} := by
  sorry

/-- Lists of `q ≥ 4` letters, one for each position, allow exactly as many square-free words as one
constant list if and only if all lists are equal. -/
theorem fixed_lists_unique (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = q) : listCount L = wordCount q n ↔ ∀ i j, L i = L j := by
  sorry

end Check

namespace CheckSquareFree

open Finset MeasureTheory ProbabilityTheory

/-- A word with no factor `u u`, `u` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]

/-- The word formed by the first `n` letters. -/
def word (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : List α := List.ofFn fun i : Fin n ↦ X i ω

/-- Whatever word was written before with positive probability, none of the first `n` letters has
conditional probability above `1 / q`. -/
structure Spread (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  le : ∀ i < n, ∀ u, μ {ω | word X i ω = u} ≠ 0 → ∀ a,
    μ[{ω | X i ω = a} | {ω | word X i ω = u}] ≤ (q : ENNReal)⁻¹

/-- The first `n` letters are independent, and none has probability above `1 / q`. -/
structure Independent (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  indep : iIndepFun (fun i : Fin n ↦ X i) μ
  le : ∀ i < n, ∀ a, μ.real {ω | X i ω = a} ≤ 1 / q

/-- The first `n` letters are uniform on one set of `q` letters. -/
def Uniform (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop := by
  classical
  exact ∃ S : Finset α, #S = q ∧
    ∀ i < n, ∀ a, μ.real {ω | X i ω = a} = if a ∈ S then 1 / (q : ℝ) else 0

variable [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
  {n q : ℕ}

/-- **Random letters.** -/
theorem square_free (hq : 4 ≤ q) (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} : ℝ) / q ^ n ≤
      μ.real {ω | SquareFree (word X n ω)} := by
  sorry

/-- Equality for independent letters. -/
theorem square_free_eq (hq : 4 ≤ q) (hn : 2 ≤ n) (hX : Independent μ X n q) :
    μ.real {ω | SquareFree (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ SquareFree w} : ℝ) / q ^ n ↔
        Uniform μ X n q := by
  sorry

end CheckSquareFree
