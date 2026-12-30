import Races30.History1023
import Races30.FourCases
namespace Races.Cert
open MeasureTheory
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
theorem bestp1023 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p1023 (bestReplyRule 3 p1023) := by
  have h : bestReplyRule 3 p1023 = p3102 := by decide +kernel
  have hba : p3102 ≠ p1023 := by decide +kernel
  rw [h]
  refine ⟨hba,fun c hca hcb => ?_⟩
  rcases cases4 c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1023p0213
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hca rfl)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1023p1203
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1023p2103
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact win_lt_of_two_depths μ (by decide) hba hca 6 3 (by decide) (by decide) beatp1023p2310
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact False.elim (hcb rfl)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
  · exact ovBeats_sound μ (by decide) hba hca (by decide +kernel)
#print axioms bestp1023
end Races.Cert
