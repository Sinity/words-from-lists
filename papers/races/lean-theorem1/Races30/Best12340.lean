import Races30.History12340
import Races30.Flexible
namespace Races.Cert
open MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem bestp12340 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ p12340 (bestReplyRule 4 p12340) := by
  rw [show bestReplyRule 4 p12340 = p10234 by decide +kernel]
  refine except_list μ p12340 p10234 (by decide) (by decide +kernel) [p01234,p04123,p20134,p30124,p40123] (by decide +kernel) ?_
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Direct.compare μ p12340 p10234 (c := p01234) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p12340 p10234 p12340 8 (by decide) (by decide) p12340p10234p12340q1r8)
      (lower_count μ p12340 p10234 p10234 10 (by decide) (by decide) p12340p10234p10234q0r10)
      (lower_count μ p12340 p01234 p12340 4 (by decide) (by decide) p12340p01234p12340q0r4)
      (upper_count μ p12340 p01234 p01234 5 (by decide) (by decide) p12340p01234p01234q1r5)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p12340 p10234 (c := p04123) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p12340 p10234 p12340 8 (by decide) (by decide) p12340p10234p12340q1r8)
      (lower_count μ p12340 p10234 p10234 10 (by decide) (by decide) p12340p10234p10234q0r10)
      (lower_count μ p12340 p04123 p12340 4 (by decide) (by decide) p12340p04123p12340q0r4)
      (upper_count μ p12340 p04123 p04123 4 (by decide) (by decide) p12340p04123p04123q1r4)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p12340 p10234 (c := p20134) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p12340 p10234 p12340 8 (by decide) (by decide) p12340p10234p12340q1r8)
      (lower_count μ p12340 p10234 p10234 10 (by decide) (by decide) p12340p10234p10234q0r10)
      (lower_count μ p12340 p20134 p12340 4 (by decide) (by decide) p12340p20134p12340q0r4)
      (upper_count μ p12340 p20134 p20134 4 (by decide) (by decide) p12340p20134p20134q1r4)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p12340 p10234 (c := p30124) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p12340 p10234 p12340 8 (by decide) (by decide) p12340p10234p12340q1r8)
      (lower_count μ p12340 p10234 p10234 10 (by decide) (by decide) p12340p10234p10234q0r10)
      (lower_count μ p12340 p30124 p12340 4 (by decide) (by decide) p12340p30124p12340q0r4)
      (upper_count μ p12340 p30124 p30124 4 (by decide) (by decide) p12340p30124p30124q1r4)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
  · exact Direct.compare μ p12340 p10234 (c := p40123) (by decide) (by decide +kernel) (by decide +kernel)
      (upper_count μ p12340 p10234 p12340 8 (by decide) (by decide) p12340p10234p12340q1r8)
      (lower_count μ p12340 p10234 p10234 10 (by decide) (by decide) p12340p10234p10234q0r10)
      (lower_count μ p12340 p40123 p12340 10 (by decide) (by decide) p12340p40123p12340q0r10)
      (upper_count μ p12340 p40123 p40123 8 (by decide) (by decide) p12340p40123p40123q1r8)
      (by positivity) (by positivity) (by norm_num [Nat.factorial])
#print axioms bestp12340
end Races.Cert
