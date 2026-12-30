import Races30.StopShort3
import Races30.StopShort4
import Races30.StopOverall

namespace Races.Stopping
open MeasureTheory
open scoped Nat

/-- Theorem 2. At the initial time both probabilities are 1/k!.
At every later time rotation strictly wins the comparison. The error
constant in the asymptotic statement is uniform in the opening, time
and atomless distribution. -/
theorem every_stopping_time (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {d : ℕ} (a : Pattern (d+1)) (hk : 3 ≤ d+1) :
    let k := d+1
    let x := atTime μ a (rotation a) a
    let y := atTime μ a (rotation a) (rotation a)
    (x k = 1/(k ! : ℝ) ∧ y k = 1/(k ! : ℝ)) ∧
    (∀ n, k < n → x n < y n) ∧
    (12 ≤ k → ∀ n, k < n → 0 < x n + y n ∧
      |y n/(x n+y n) - (1/2+(2 + sigma k (toWord a) - epsilon k (toWord a))/(4*(k:ℝ)))| ≤
        20/(k:ℝ)^2) :=
  ⟨tie μ a (rotation a),complete short3 short4 (by omega) a μ,expansion μ a⟩

#print axioms every_stopping_time
#print axioms overall
end Races.Stopping
