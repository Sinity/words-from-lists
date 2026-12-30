import Races30.History0321
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp0321 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p0321 (bestReplyRule 3 p0321) := by
  have h : bestReplyRule 3 p0321 = p1032 := by decide +kernel
  have hba : p1032 ≠ p0321 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 6 (by decide) (by decide) beatp0321p0132
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p0213
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hca rfl)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 5 (by decide) (by decide) beatp0321p1203
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p1230
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p1302
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p1320
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p2013
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 5 (by decide) (by decide) beatp0321p2031
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p2103
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p2130
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p2301
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p2310
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 6 (by decide) (by decide) beatp0321p3021
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 7 3 (by decide) (by decide) beatp0321p3120
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
#print axioms bestp0321
end Races.Cert
