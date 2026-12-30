import Mathlib.Probability.ProductMeasure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Basic

/-!
# The best reply in races between order patterns (statement)

Paper: *Races between order patterns*, papers/races/races.tex in Sinity/words-from-lists, Theorem 1.

A pattern of length `k` is a permutation `A` of `Fin k`. Places and ranks count from 0, so `A i` is the entry
`a_{i+1}` of the paper minus one. Where a rank of the paper appears below, it is written as `b + 1`.
-/

open MeasureTheory

namespace Races

abbrev Pattern (k : ℕ) := Equiv.Perm (Fin k)

variable {k n : ℕ}

/-- The observations `x t, …, x (t + k - 1)` form the pattern `P`. -/
def Forms (P : Pattern k) (x : ℕ → ℝ) (t : ℕ) : Prop :=
  ∀ i j : Fin k, x (t + i) < x (t + j) ↔ P i < P j

/-- On the stream `x` the pattern `B` is formed, and `A` is not formed until then. -/
def Beats (B A : Pattern k) (x : ℕ → ℝ) : Prop :=
  ∃ t, Forms B x t ∧ ∀ s ≤ t, ¬ Forms A x s

/-- Probability that `B` wins the race against `A` on independent observations with law `μ`. -/
noncomputable def win (μ : Measure ℝ) [IsProbabilityMeasure μ] (B A : Pattern k) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => μ).real {x | Beats B A x}

/-- `B` is a legal reply to `A`, and every other legal reply wins with smaller probability. -/
def IsBest (μ : Measure ℝ) [IsProbabilityMeasure μ] (A B : Pattern k) : Prop :=
  B ≠ A ∧ ∀ C, C ≠ A → C ≠ B → win μ C A < win μ B A

/-- The last entry moves to the front. -/
def rotation (A : Pattern (n + 1)) : Pattern (n + 1) := (finRotate (n + 1)).symm.trans A

/-- `C(b)`: starts with `b` and continues with a pattern in the order of `a_1 ⋯ a_{k-1}`. It is the rotation, with
its first entry `a_k` moved to `b` and the order of the other entries kept. -/
def C (A : Pattern (n + 1)) (b : Fin (n + 1)) : Pattern (n + 1) :=
  (rotation A).trans ((finSuccEquiv' (A (Fin.last n))).trans (finSuccEquiv' b).symm)

/-- The complement replaces every entry `i` by `k + 1 - i`. -/
def co (A : Pattern k) : Pattern k := A.trans Fin.revPerm

/-- `A = M = (2, 3, …, k, 1)`. -/
def IsM (A : Pattern k) : Prop := ∀ i, (A i : ℕ) = (i + 1) % k

/-- `k = 2m + 1` and `A = Z = (1, m+2, 2, m+3, …, m, 2m+1, m+1)`. -/
def IsZ (A : Pattern k) : Prop :=
  k % 2 = 1 ∧ ∀ i, (A i : ℕ) = if (i : ℕ) % 2 = 0 then (i : ℕ) / 2 else k / 2 + 1 + (i : ℕ) / 2

/-- Theorem 1 of the paper, for every law on the line that gives probability 0 to every single value. -/
def BestReplyTheorem : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ) (A : Pattern (n + 1)), 3 ≤ n + 1 →
    -- exactly one reply has the greatest probability of winning
    (∃! B, B ≠ A ∧ ∀ C, C ≠ A → win μ C A ≤ win μ B A) ∧
    -- for k = 3 it is the rotation
    (n + 1 = 3 → IsBest μ A (rotation A)) ∧
    -- for k ≥ 4 it is the rotation exactly when neither the opening nor its complement is M or Z
    (4 ≤ n + 1 → (IsBest μ A (rotation A) ↔ ¬ (IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A)))) ∧
    -- the table
    (IsM A → ∀ b : Fin (n + 1),
      ((n + 1 = 4 ∨ n + 1 = 5) ∧ (b : ℕ) + 1 = 2 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = n + 1) → IsBest μ A (C A b)) ∧
    (IsZ A → ∀ b : Fin (n + 1),
      (n + 1 = 5 ∧ (b : ℕ) + 1 = 1 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = (n + 1) / 2 + 2) → IsBest μ A (C A b)) ∧
    -- the best reply to a complement is the complement of the best reply
    (∀ B, IsBest μ A B → IsBest μ (co A) (co B))

end Races
