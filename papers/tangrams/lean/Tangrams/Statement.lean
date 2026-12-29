import Mathlib

/-! # Words that avoid tangrams: definitions and statement

Everything that the final theorem mentions is defined here from Mathlib only. `TheoremOne` is Theorem 1 of
`papers/tangrams/words-that-avoid-tangrams.tex`; it is proved as `Tangrams.theorem_one : TheoremOne` in
`Tangrams/Main.lean`, together with `Tangrams.well_defined : WellDefined`. All logarithms have base 2. -/

namespace Tangrams

/-- The word `w` is a tangram of cut number at most `k`: it can be divided into at most `k + 1` nonempty
pieces `ps`, that is by at most `k` cuts, and the pieces can be ordered as `u` followed by `v` so that
`u` and `v` read the same nonempty word `X`. The order is `X X` with a cut in the middle. -/
def Cut {α : Type*} (w : List α) (k : ℕ) : Prop :=
  ∃ ps u v : List (List α), ps.flatten = w ∧ [] ∉ ps ∧ ps.length ≤ k + 1 ∧
    ps.Perm (u ++ v) ∧ u.flatten = v.flatten ∧ u.flatten ≠ []

/-- No block of `w` is a tangram of cut number at most `k`. -/
def Avoids {α : Type*} (w : List α) (k : ℕ) : Prop :=
  ∀ a f z : List α, w = a ++ f ++ z → ¬ Cut f k

/-- There are arbitrarily long words on `q` letters without tangrams of cut number at most `k`. -/
def Admits (q k : ℕ) : Prop := ∀ n : ℕ, ∃ w : List (Fin q), n ≤ w.length ∧ Avoids w k

/-- `K q` is the largest `k` such that there are arbitrarily long words on `q` letters without tangrams of
cut number at most `k`. (`WellDefined`: for `q ≥ 1` the maximum exists and is `K q`.) -/
noncomputable def K (q : ℕ) : ℕ := sSup {k | Admits q k}

/-- `t k` is the smallest number of letters on which there are arbitrarily long words without tangrams of
cut number at most `k`. (`WellDefined`: the minimum exists and is `t k`.) -/
noncomputable def t (k : ℕ) : ℕ := sInf {q | Admits q k}

/-- `R k = log k + log log k - log log log k`, to base 2. -/
noncomputable def R (k : ℕ) : ℝ :=
  Real.logb 2 k + Real.logb 2 (Real.logb 2 k) - Real.logb 2 (Real.logb 2 (Real.logb 2 k))

/-- The maximum in the definition of `K` and the minimum in the definition of `t` exist. -/
def WellDefined : Prop :=
  (∀ q : ℕ, 1 ≤ q → IsGreatest {k | Admits q k} (K q)) ∧ ∀ k : ℕ, IsLeast {q | Admits q k} (t k)

/-- **Theorem 1.** As `q → ∞`,
`(log q) / 2 - log e - o(1) ≤ q K(q) / 2 ^ q ≤ (log q) / 2 + o(1)`, and
`t(k) = ⌈R(k) + 1 + ε(k)⌉` with `ε(k) = O(1 / log log k)` as `k → ∞`. -/
def TheoremOne : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    1 / 2 * Real.logb 2 q - Real.logb 2 (Real.exp 1) - ε ≤ q * K q / 2 ^ q ∧
      q * K q / 2 ^ q ≤ 1 / 2 * Real.logb 2 q + ε) ∧
  ∃ (ε : ℕ → ℝ) (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k →
    |ε k| ≤ C / Real.logb 2 (Real.logb 2 k) ∧ (t k : ℤ) = ⌈R k + 1 + ε k⌉

end Tangrams
