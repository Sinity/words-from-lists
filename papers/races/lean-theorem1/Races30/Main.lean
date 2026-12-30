import Races30.Closing3
import Races30.Closing4
import Races30.Closing5
import Races30.Closing6
import Races30.Last

/-! Theorem 1. The large-pattern argument leaves four short lengths
and one exceptional opening at length seven. The imported certificates
compare the proposed reply strictly with every legal alternative. -/
namespace Races

/-- Best replies for all patterns of length at least three, including
uniqueness, the rotation criterion and the exceptional replies. -/
theorem bestReply : BestReplyTheorem := by
  apply reduce_to_short
  · intro n hn hu a μ _ _
    have H : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases H with rfl|rfl|rfl|rfl
    · exact Cert.best3 μ a
    · exact Cert.best4 μ a
    · exact Cert.best5 μ a
    · exact Cert.best6 μ a
  · intro a ha μ _ _
    exact Direct.Seven.bestZ μ a ha

#print axioms bestReply
end Races
