import Races30.History1230
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp1230 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p1230 (bestReplyRule 3 p1230) := by
  have h : bestReplyRule 3 p1230 = p1023 := by decide +kernel
  have hba : p1023 ≠ p1230 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 7 (by decide) (by decide) beatp1230p0123
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p0132
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p0213
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p0231
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p0312
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p0321
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p1032
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hca rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p1302
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p1320
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 6 (by decide) (by decide) beatp1230p2013
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p2031
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p2103
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p2130
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 7 (by decide) (by decide) beatp1230p3012
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p3021
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p3102
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p3120
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1230p3201
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
#print axioms bestp1230
end Races.Cert
