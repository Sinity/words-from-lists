import Races30.Six
import Races30.Batch6Row5

open MeasureTheory
namespace Races.Cert

theorem best6 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : Pattern 6) : IsBest μ x (bestReplyRule 5 x) := by
  refine from_batches (m := 4) (by decide) batches6 ?_ μ x
  intro ν _ _ y h
  rcases h with h | h
  · exact Direct.Six.reduce ν y h
  · exact False.elim ((by decide : ¬ (6 : ℕ) % 2 = 1) h.1)

#print axioms best6
end Races.Cert
