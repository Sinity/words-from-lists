import Races30.DirectBounds
import Races30.Finite

open MeasureTheory
open scoped Nat
namespace Races.Cert
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (a b v : Pattern k) (d : ℕ) {z : ℕ}

lemma upper_count (hk : 2 ≤ k) (hd : k-1 ≤ d) (h : (dpRun k a b v d).2 = z) :
    Direct.chance μ a b v ≤ (z : ℝ) * (k ! : ℝ) / ((k+d)! : ℝ) := by
  rw [← h]
  exact (score_renewal_dp_bounds μ hk a b v d hd).2

lemma lower_count (hk : 2 ≤ k) (hd : k-1 ≤ d) (h : (dpRun k a b v d).1 = z) :
    (z : ℝ) * (k ! : ℝ) / ((k+d)! : ℝ) ≤ Direct.chance μ a b v := by
  rw [← h]
  exact (score_renewal_dp_bounds μ hk a b v d hd).1

lemma except_list (hk : 2 ≤ k) (hba : b ≠ a) (L : List (Pattern k))
    (screen : (allPerms k).all (fun c => L.contains c || checkRival [] a b c) = true)
    (wins : ∀ c ∈ L, win μ c a < win μ b a) : IsBest μ a b := by
  refine ⟨hba,fun c hca hcb => ?_⟩
  have H := List.all_eq_true.mp screen c (mem_allPerms c)
  simp only [Bool.or_eq_true,List.contains_iff_mem] at H
  exact H.elim (wins c) (checkRival_sound μ hk [] hba hca hcb)

end Races.Cert
