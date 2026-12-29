import Tangrams.Formula

/-! # Theorem 1 of "Words that avoid tangrams"

The definitions and the statement are in `Tangrams/Statement.lean`. -/

namespace Tangrams

theorem well_defined : WellDefined := ⟨fun _ => isGreatest_K, isLeast_t⟩

/-- **Theorem 1, first part**: the bounds for `K`. -/
theorem K_growth : ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    1 / 2 * Real.logb 2 q - Real.logb 2 (Real.exp 1) - ε ≤ q * K q / 2 ^ q ∧
      q * K q / 2 ^ q ≤ 1 / 2 * Real.logb 2 q + ε := fun _ hε =>
  Filter.eventually_atTop.mp ((K_lower hε).and (K_upper hε))

/-- **Theorem 1.** -/
theorem theorem_one : TheoremOne := ⟨K_growth, t_formula⟩

end Tangrams
