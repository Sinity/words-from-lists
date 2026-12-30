import Races30.History1203
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp1203 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p1203 (bestReplyRule 3 p1203) := by
  have h : bestReplyRule 3 p1203 = p3120 := by decide +kernel
  have hba : p3120 ≠ p1203 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 5 (by decide) (by decide) beatp1203p0231
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp1203p0312
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hca rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 5 (by decide) (by decide) beatp1203p1230
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp1203p2130
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp1203p2301
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp1203p3012
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp1203p3201
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
#print axioms bestp1203
end Races.Cert
