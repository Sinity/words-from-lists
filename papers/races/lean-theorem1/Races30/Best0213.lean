import Races30.History0213
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp0213 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p0213 (bestReplyRule 3 p0213) := by
  have h : bestReplyRule 3 p0213 = p3021 := by decide +kernel
  have hba : p3021 ≠ p0213 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p0132
  · exact False.elim (hca rfl)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p1302
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p2031
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p2301
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hcb rfl)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p3102
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 5 3 (by decide) (by decide) beatp0213p3201
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
#print axioms bestp0213
end Races.Cert
