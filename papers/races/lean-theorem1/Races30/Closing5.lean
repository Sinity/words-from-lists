import Races30.Best03142
import Races30.Best12340
import Races30.Batch5Row4

open MeasureTheory
namespace Races.Cert

theorem best5 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : Pattern 5) : IsBest μ x (bestReplyRule 4 x) := by
  refine from_batches (m := 3) (by decide) batches5 ?_ μ x
  intro ν _ _ y h
  rcases h with h | h
  · have e : y = p12340 := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    subst y
    exact bestp12340 ν
  · have e : y = p03142 := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h.2 i]
      fin_cases i <;> decide +kernel
    subst y
    exact bestp03142 ν

#print axioms best5
end Races.Cert
