import Races30.Stop4_1320
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem short4 (a : Pattern 4) : Wins (d := 3) a := by
  apply by_cover [a0123,a0132,a0213,a0231,a0312,a0321,a1023,a1032,a1203,a1230,a1302,a1320] _ _ a
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact win_a0123
    · exact win_a0132
    · exact win_a0213
    · exact win_a0231
    · exact win_a0312
    · exact win_a0321
    · exact win_a1023
    · exact win_a1032
    · exact win_a1203
    · exact win_a1230
    · exact win_a1302
    · exact win_a1320
#print axioms short4
end Races.Stopping
