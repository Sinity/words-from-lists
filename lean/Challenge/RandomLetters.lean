module

public import Mathlib

/-! The statements of `Check/RandomLetters.lean` without proofs, for Comparator. -/

@[expose] public section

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
