import Races30.StopSum
import Races30.StopExpansion

noncomputable section
namespace Races.Stopping
open MeasureTheory
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem overall {d : ℕ} (a : Pattern (d+1)) (hk : 12 ≤ d+1) :
    let k : ℝ := ((d+1 : ℕ) : ℝ)
    |win μ (rotation a) a - (1/2+(2 + sigma (d+1) (toWord a) -
      epsilon (d+1) (toWord a))/(4*k))| ≤ 22/k^2 := by
  let c := 2 + sigma (d+1) (toWord a) - epsilon (d+1) (toWord a)
  have hc : 0 ≤ c ∧ c ≤ 3 := by
    unfold c sigma epsilon
    split <;> split <;> norm_num
  have g := distribution μ (by omega : 0 < d+1) a (rotation a)
    (rotation_ne_self (by omega) a)
  exact average_error (x := fun m => atTime μ a (rotation a) a (m+(d+1)))
    (y := fun m => atTime μ a (rotation a) (rotation a) (m+(d+1)))
    (by omega : 0 < d+1) hc.1 hc.2 (by simpa using tie μ a (rotation a))
    g.1 g.2 (fun m hm => expansion μ a hk _ (by omega))

#print axioms overall
end Races.Stopping
