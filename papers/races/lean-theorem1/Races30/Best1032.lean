import Races30.History1032
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp1032 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p1032 (bestReplyRule 3 p1032) := by
  have h : bestReplyRule 3 p1032 = p2103 := by decide +kernel
  have hba : p2103 ≠ p1032 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p0132
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p0213
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p0231
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hca rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p1203
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p1230
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p2031
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p2130
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 6 (by decide) (by decide) beatp1032p2310
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p3021
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p3102
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p3120
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp1032p3210
#print axioms bestp1032
end Races.Cert
