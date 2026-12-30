import Races30.History03142
import Races30.Flexible
namespace Races.Cert
open MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem bestp03142 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p03142 (bestReplyRule 4 p03142) := by
  rw [show bestReplyRule 4 p03142 = p01324 by decide +kernel]
  refine except_list μ p03142 p01324 (by decide) (by decide +kernel) [p10324,p20314,p24031,p30214,p40213,p42031] (by decide +kernel) ?_
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Direct.compare μ p03142 p01324 (c := p10324) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p10324 p03142 4 (by decide) (by decide) p03142p10324p03142q0r4)
      (upper_count μ p03142 p10324 p10324 6 (by decide) (by decide) p03142p10324p10324q1r6)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p03142 p01324 (c := p20314) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p20314 p03142 4 (by decide) (by decide) p03142p20314p03142q0r4)
      (upper_count μ p03142 p20314 p20314 5 (by decide) (by decide) p03142p20314p20314q1r5)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p03142 p01324 (c := p24031) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p24031 p03142 4 (by decide) (by decide) p03142p24031p03142q0r4)
      (upper_count μ p03142 p24031 p24031 4 (by decide) (by decide) p03142p24031p24031q1r4)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p03142 p01324 (c := p30214) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p30214 p03142 4 (by decide) (by decide) p03142p30214p03142q0r4)
      (upper_count μ p03142 p30214 p30214 8 (by decide) (by decide) p03142p30214p30214q1r8)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p03142 p01324 (c := p40213) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p40213 p03142 4 (by decide) (by decide) p03142p40213p03142q0r4)
      (upper_count μ p03142 p40213 p40213 8 (by decide) (by decide) p03142p40213p40213q1r8)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p03142 p01324 (c := p42031) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p03142 p01324 p03142 7 (by decide) (by decide) p03142p01324p03142q1r7)
      (lower_count μ p03142 p01324 p01324 4 (by decide) (by decide) p03142p01324p01324q0r4)
      (lower_count μ p03142 p42031 p03142 4 (by decide) (by decide) p03142p42031p03142q0r4)
      (upper_count μ p03142 p42031 p42031 4 (by decide) (by decide) p03142p42031p42031q1r4)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
#print axioms bestp03142
end Races.Cert
