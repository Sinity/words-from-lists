import Races30.Assembly
import Races30.Numeric3
open MeasureTheory
namespace Races.Cert
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
lemma cases3 (a : Pattern 3) :
    a = p012 ∨ a = p021 ∨ a = p102 ∨ a = p120 ∨ a = p201 ∨ a = p210 := by
  have H := mem_allPerms a
  change a ∈ [p012,p021,p102,p120,p201,p210] at H
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using H

theorem bestp012 : IsBest μ p012 (bestReplyRule 2 p012) := by
  have h : bestReplyRule 2 p012 = p201 := by decide +kernel
  rw [h]
  refine ⟨by decide +kernel, fun c hca hcb => ?_⟩
  rcases cases3 c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hca rfl)
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 6 3 (by decide) (by decide) beatp012p021
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 6 4 (by decide) (by decide) beatp012p102
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 6 3 (by decide) (by decide) beatp012p120
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 6 4 (by decide) (by decide) beatp012p210
theorem bestp021 : IsBest μ p021 (bestReplyRule 2 p021) := by
  have h : bestReplyRule 2 p021 = p102 := by decide +kernel
  rw [h]
  refine ⟨by decide +kernel, fun c hca hcb => ?_⟩
  rcases cases3 c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 8 5 (by decide) (by decide) beatp021p012
  · exact False.elim (hca rfl)
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 8 10 (by decide) (by decide) beatp021p120
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 8 6 (by decide) (by decide) beatp021p201
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 8 3 (by decide) (by decide) beatp021p210
theorem bestp102 : IsBest μ p102 (bestReplyRule 2 p102) := by
  have h : bestReplyRule 2 p102 = p210 := by decide +kernel
  rw [h]
  refine ⟨by decide +kernel, fun c hca hcb => ?_⟩
  rcases cases3 c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 7 3 (by decide) (by decide) beatp102p012
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 7 5 (by decide) (by decide) beatp102p021
  · exact False.elim (hca rfl)
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 7 7 (by decide) (by decide) beatp102p120
  · exact win_lt_of_two_depths μ (by decide) (by decide +kernel) hca 7 6 (by decide) (by decide) beatp102p201
  · exact False.elim (hcb rfl)

theorem best3 (a : Pattern 3) : IsBest μ a (bestReplyRule 2 a) := by
  have flip (x : Pattern 3) (y : Pattern 3) (e : co x = y)
      (h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
        IsBest ν x (bestReplyRule 2 x)) : IsBest μ y (bestReplyRule 2 y) := by
    subst y
    rw [bestReplyRule_co 2 (by decide)]
    exact isBest_co_of_forall h μ
  rcases cases3 a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bestp012 μ
  · exact bestp021 μ
  · exact bestp102 μ
  · exact flip p102 p120 (by decide +kernel) bestp102
  · exact flip p021 p201 (by decide +kernel) bestp021
  · exact flip p012 p210 (by decide +kernel) bestp012

#print axioms best3
end Races.Cert
