import Races30.Best0123
import Races30.Best0132
import Races30.Best0213
import Races30.Best0231
import Races30.Best0312
import Races30.Best0321
import Races30.Best1023
import Races30.Best1032
import Races30.Best1203
import Races30.Best1230
import Races30.Best1302
import Races30.Best1320
open MeasureTheory
namespace Races.Cert
theorem best4 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a : Pattern 4) : IsBest μ a (bestReplyRule 3 a) := by
  have flip (x y : Pattern 4) (e : co x = y)
      (h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
        IsBest ν x (bestReplyRule 3 x)) : IsBest μ y (bestReplyRule 3 y) := by
    subst y
    rw [bestReplyRule_co 3 (by decide)]
    exact isBest_co_of_forall h μ
  rcases cases4 a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bestp0123 μ
  · exact bestp0132 μ
  · exact bestp0213 μ
  · exact bestp0231 μ
  · exact bestp0312 μ
  · exact bestp0321 μ
  · exact bestp1023 μ
  · exact bestp1032 μ
  · exact bestp1203 μ
  · exact bestp1230 μ
  · exact bestp1302 μ
  · exact bestp1320 μ
  · exact flip p1320 p2013 (by decide +kernel) bestp1320
  · exact flip p1302 p2031 (by decide +kernel) bestp1302
  · exact flip p1230 p2103 (by decide +kernel) bestp1230
  · exact flip p1203 p2130 (by decide +kernel) bestp1203
  · exact flip p1032 p2301 (by decide +kernel) bestp1032
  · exact flip p1023 p2310 (by decide +kernel) bestp1023
  · exact flip p0321 p3012 (by decide +kernel) bestp0321
  · exact flip p0312 p3021 (by decide +kernel) bestp0312
  · exact flip p0231 p3102 (by decide +kernel) bestp0231
  · exact flip p0213 p3120 (by decide +kernel) bestp0213
  · exact flip p0132 p3201 (by decide +kernel) bestp0132
  · exact flip p0123 p3210 (by decide +kernel) bestp0123
#print axioms best4
end Races.Cert
