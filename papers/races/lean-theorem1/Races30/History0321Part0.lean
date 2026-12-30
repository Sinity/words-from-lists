import Races30.FourBase
import Races30.History0312
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1032q1n6d5m7u0 : value p0321 p1032 1 6 5 (.live [0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u1_0 : value p0321 p1032 1 6 5 (.live [1, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u2_0 : value p0321 p1032 1 6 5 (.live [2, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u3_0 : value p0321 p1032 1 6 5 (.live [3, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u4_0 : value p0321 p1032 1 6 5 (.live [4, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u5_0 : value p0321 p1032 1 6 5 (.live [5, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n5d6m3u0 : value p0321 p1032 1 5 6 (.live [0] 3) = 332640 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n6d5m7u0 (join4 p0321p1032q1n6d5m7u1_0 (join4 p0321p1032q1n6d5m7u2_0 (join4 p0321p1032q1n6d5m7u3_0 (join4 p0321p1032q1n6d5m7u4_0 (join4 p0321p1032q1n6d5m7u5_0 doneSum4))))))
theorem p0321p1032q1n7d4m8u0 : value p0321 p1032 1 7 4 (.live [0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_0 : value p0321 p1032 1 7 4 (.live [1, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u2_0 : value p0321 p1032 1 7 4 (.live [2, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u3_0 : value p0321 p1032 1 7 4 (.live [3, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u4_0 : value p0321 p1032 1 7 4 (.live [4, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u5_0 : value p0321 p1032 1 7 4 (.live [5, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u6_0 : value p0321 p1032 1 7 4 (.live [6, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u0_2_1 : value p0321 p1032 1 6 5 (.live [0, 2, 1] 4) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0 (join4 p0321p1032q1n7d4m8u1_0 (join4 p0321p1032q1n7d4m8u2_0 (join4 p0321p1032q1n7d4m8u3_0 (join4 p0321p1032q1n7d4m8u4_0 (join4 p0321p1032q1n7d4m8u5_0 (join4 p0321p1032q1n7d4m8u6_0 doneSum4)))))))
theorem p0321p1032q1n7d4m8u1 : value p0321 p1032 1 7 4 (.live [1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u2_1 : value p0321 p1032 1 7 4 (.live [2, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u3_1 : value p0321 p1032 1 7 4 (.live [3, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u4_1 : value p0321 p1032 1 7 4 (.live [4, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u5_1 : value p0321 p1032 1 7 4 (.live [5, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u6_1 : value p0321 p1032 1 7 4 (.live [6, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u1 : value p0321 p1032 1 6 5 (.live [1] 4) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0 (join4 p0321p1032q1n7d4m8u1 (join4 p0321p1032q1n7d4m8u2_1 (join4 p0321p1032q1n7d4m8u3_1 (join4 p0321p1032q1n7d4m8u4_1 (join4 p0321p1032q1n7d4m8u5_1 (join4 p0321p1032q1n7d4m8u6_1 doneSum4)))))))
theorem p0321p1032q1n8d3m1u1_0 : value p0321 p1032 1 8 3 (.live [1, 0] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 0] (by decide +kernel)
theorem p0321p1032q1n8d3m1u2_0 : value p0321 p1032 1 8 3 (.live [2, 0] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 0] (by decide +kernel)
theorem p0321p1032q1n7d4m8u0_3_2 : value p0321 p1032 1 7 4 (.live [0, 3, 2] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_1 : value p0321 p1032 1 8 3 (.live [2, 1] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 1] (by decide +kernel)
theorem p0321p1032q1n7d4m8u1_3_2 : value p0321 p1032 1 7 4 (.live [1, 3, 2] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u2 : value p0321 p1032 1 7 4 (.live [2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_4_3 : value p0321 p1032 1 8 3 (.live [0, 4, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 4, 3] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_4_3 : value p0321 p1032 1 8 3 (.live [1, 4, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 4, 3] (by decide +kernel)
theorem p0321p1032q1n7d4m8u3_2_1 : value p0321 p1032 1 7 4 (.live [3, 2, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 3] 1), (.live [1, 4, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_4_3 (join4 p0321p1032q1n8d3m1u1_4_3 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_5_3 : value p0321 p1032 1 8 3 (.live [0, 5, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 5, 3] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_5_3 : value p0321 p1032 1 8 3 (.live [1, 5, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 5, 3] (by decide +kernel)
theorem p0321p1032q1n7d4m8u4_2_1 : value p0321 p1032 1 7 4 (.live [4, 2, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 3] 1), (.live [1, 5, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_5_3 (join4 p0321p1032q1n8d3m1u1_5_3 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_6_3 : value p0321 p1032 1 8 3 (.live [0, 6, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 6, 3] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_6_3 : value p0321 p1032 1 8 3 (.live [1, 6, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 6, 3] (by decide +kernel)
theorem p0321p1032q1n7d4m8u5_2_1 : value p0321 p1032 1 7 4 (.live [5, 2, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 3] 1), (.live [1, 6, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_6_3 (join4 p0321p1032q1n8d3m1u1_6_3 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_7_3 : value p0321 p1032 1 8 3 (.live [0, 7, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 7, 3] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_7_3 : value p0321 p1032 1 8 3 (.live [1, 7, 3] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 7, 3] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_2_1 : value p0321 p1032 1 7 4 (.live [6, 2, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 3] 1), (.live [1, 7, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_3 (join4 p0321p1032q1n8d3m1u1_7_3 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u2_1_0 : value p0321 p1032 1 6 5 (.live [2, 1, 0] 4) = 10890 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_3_2 (join4 p0321p1032q1n7d4m8u1_3_2 (join4 p0321p1032q1n7d4m8u2 (join4 p0321p1032q1n7d4m8u3_2_1 (join4 p0321p1032q1n7d4m8u4_2_1 (join4 p0321p1032q1n7d4m8u5_2_1 (join4 p0321p1032q1n7d4m8u6_2_1 doneSum4)))))))
theorem p0321p1032q1n7d4m8u0_4_2 : value p0321 p1032 1 7 4 (.live [0, 4, 2] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_4_2 : value p0321 p1032 1 7 4 (.live [1, 4, 2] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u3 : value p0321 p1032 1 7 4 (.live [3] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_5_4 : value p0321 p1032 1 8 3 (.live [0, 5, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 5, 4] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_5_4 : value p0321 p1032 1 8 3 (.live [1, 5, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 5, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u4_3_1 : value p0321 p1032 1 7 4 (.live [4, 3, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 4] 1), (.live [1, 5, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_5_4 (join4 p0321p1032q1n8d3m1u1_5_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_6_4 : value p0321 p1032 1 8 3 (.live [0, 6, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 6, 4] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_6_4 : value p0321 p1032 1 8 3 (.live [1, 6, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 6, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u5_3_1 : value p0321 p1032 1 7 4 (.live [5, 3, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 4] 1), (.live [1, 6, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_6_4 (join4 p0321p1032q1n8d3m1u1_6_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_7_4 : value p0321 p1032 1 8 3 (.live [0, 7, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 7, 4] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_7_4 : value p0321 p1032 1 8 3 (.live [1, 7, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 7, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_3_1 : value p0321 p1032 1 7 4 (.live [6, 3, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 4] 1), (.live [1, 7, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_4 (join4 p0321p1032q1n8d3m1u1_7_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u3_1_0 : value p0321 p1032 1 6 5 (.live [3, 1, 0] 4) = 8910 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_4_2 (join4 p0321p1032q1n7d4m8u1_4_2 (join4 p0321p1032q1n7d4m8u2 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4_3_1 (join4 p0321p1032q1n7d4m8u5_3_1 (join4 p0321p1032q1n7d4m8u6_3_1 doneSum4)))))))
theorem p0321p1032q1n7d4m8u0_5_2 : value p0321 p1032 1 7 4 (.live [0, 5, 2] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_5_2 : value p0321 p1032 1 7 4 (.live [1, 5, 2] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u4 : value p0321 p1032 1 7 4 (.live [4] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_6_5 : value p0321 p1032 1 8 3 (.live [0, 6, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 6, 5] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_6_5 : value p0321 p1032 1 8 3 (.live [1, 6, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 6, 5] (by decide +kernel)
theorem p0321p1032q1n7d4m8u5_4_1 : value p0321 p1032 1 7 4 (.live [5, 4, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 1), (.live [1, 6, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_6_5 (join4 p0321p1032q1n8d3m1u1_6_5 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_7_5 : value p0321 p1032 1 8 3 (.live [0, 7, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 7, 5] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_7_5 : value p0321 p1032 1 8 3 (.live [1, 7, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 7, 5] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_4_1 : value p0321 p1032 1 7 4 (.live [6, 4, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 5] 1), (.live [1, 7, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_5 (join4 p0321p1032q1n8d3m1u1_7_5 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u4_1_0 : value p0321 p1032 1 6 5 (.live [4, 1, 0] 4) = 6930 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_5_2 (join4 p0321p1032q1n7d4m8u1_5_2 (join4 p0321p1032q1n7d4m8u2 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4 (join4 p0321p1032q1n7d4m8u5_4_1 (join4 p0321p1032q1n7d4m8u6_4_1 doneSum4)))))))
theorem p0321p1032q1n7d4m8u0_6_2 : value p0321 p1032 1 7 4 (.live [0, 6, 2] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_6_2 : value p0321 p1032 1 7 4 (.live [1, 6, 2] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u5 : value p0321 p1032 1 7 4 (.live [5] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u0_7_6 : value p0321 p1032 1 8 3 (.live [0, 7, 6] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [0, 7, 6] (by decide +kernel)
theorem p0321p1032q1n8d3m1u1_7_6 : value p0321 p1032 1 8 3 (.live [1, 7, 6] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [1, 7, 6] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_5_1 : value p0321 p1032 1 7 4 (.live [6, 5, 1] 8) = 1980 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 1), (.live [1, 7, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_6 (join4 p0321p1032q1n8d3m1u1_7_6 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u5_1_0 : value p0321 p1032 1 6 5 (.live [5, 1, 0] 4) = 4950 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_6_2 (join4 p0321p1032q1n7d4m8u1_6_2 (join4 p0321p1032q1n7d4m8u2 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4 (join4 p0321p1032q1n7d4m8u5 (join4 p0321p1032q1n7d4m8u6_5_1 doneSum4)))))))
theorem p0321p1032q1n5d6m2u1_0 : value p0321 p1032 1 5 6 (.live [1, 0] 2) = 31680 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 4), (.live [1] 4), (.live [2, 1, 0] 4), (.live [3, 1, 0] 4), (.live [4, 1, 0] 4), (.live [5, 1, 0] 4)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n6d5m4u0_2_1 (join4 p0321p1032q1n6d5m4u1 (join4 p0321p1032q1n6d5m4u2_1_0 (join4 p0321p1032q1n6d5m4u3_1_0 (join4 p0321p1032q1n6d5m4u4_1_0 (join4 p0321p1032q1n6d5m4u5_1_0 doneSum4))))))
theorem p0321p1032q1n6d5m4u0_3_1 : value p0321 p1032 1 6 5 (.live [0, 3, 1] 4) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0 (join4 p0321p1032q1n7d4m8u1_0 (join4 p0321p1032q1n7d4m8u2_0 (join4 p0321p1032q1n7d4m8u3_0 (join4 p0321p1032q1n7d4m8u4_0 (join4 p0321p1032q1n7d4m8u5_0 (join4 p0321p1032q1n7d4m8u6_0 doneSum4)))))))
theorem p0321p1032q1n7d4m8u3_2 : value p0321 p1032 1 7 4 (.live [3, 2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u4_2 : value p0321 p1032 1 7 4 (.live [4, 2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u5_2 : value p0321 p1032 1 7 4 (.live [5, 2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u6_2 : value p0321 p1032 1 7 4 (.live [6, 2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u2 : value p0321 p1032 1 6 5 (.live [2] 4) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0 (join4 p0321p1032q1n7d4m8u1 (join4 p0321p1032q1n7d4m8u2 (join4 p0321p1032q1n7d4m8u3_2 (join4 p0321p1032q1n7d4m8u4_2 (join4 p0321p1032q1n7d4m8u5_2 (join4 p0321p1032q1n7d4m8u6_2 doneSum4)))))))
theorem p0321p1032q1n8d3m1u3_0 : value p0321 p1032 1 8 3 (.live [3, 0] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [3, 0] (by decide +kernel)
theorem p0321p1032q1n7d4m8u0_4_3 : value p0321 p1032 1 7 4 (.live [0, 4, 3] 8) = 2970 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 p0321p1032q1n8d3m1u3_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u3_1 : value p0321 p1032 1 8 3 (.live [3, 1] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [3, 1] (by decide +kernel)
theorem p0321p1032q1n7d4m8u1_4_3 : value p0321 p1032 1 7 4 (.live [1, 4, 3] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 p0321p1032q1n8d3m1u3_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u3_2 : value p0321 p1032 1 8 3 (.live [3, 2] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [3, 2] (by decide +kernel)
theorem p0321p1032q1n7d4m8u2_4_3 : value p0321 p1032 1 7 4 (.live [2, 4, 3] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u3_2 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_5_4 : value p0321 p1032 1 8 3 (.live [2, 5, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 5, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u4_3_2 : value p0321 p1032 1 7 4 (.live [4, 3, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 4] 1), (.live [1, 5, 4] 1), (.live [2, 5, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_5_4 (join4 p0321p1032q1n8d3m1u1_5_4 (join4 p0321p1032q1n8d3m1u2_5_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_6_4 : value p0321 p1032 1 8 3 (.live [2, 6, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 6, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u5_3_2 : value p0321 p1032 1 7 4 (.live [5, 3, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 4] 1), (.live [1, 6, 4] 1), (.live [2, 6, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_6_4 (join4 p0321p1032q1n8d3m1u1_6_4 (join4 p0321p1032q1n8d3m1u2_6_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_7_4 : value p0321 p1032 1 8 3 (.live [2, 7, 4] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 7, 4] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_3_2 : value p0321 p1032 1 7 4 (.live [6, 3, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 4] 1), (.live [1, 7, 4] 1), (.live [2, 7, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_4 (join4 p0321p1032q1n8d3m1u1_7_4 (join4 p0321p1032q1n8d3m1u2_7_4 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u3_2_0 : value p0321 p1032 1 6 5 (.live [3, 2, 0] 4) = 14850 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 8), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_4_3 (join4 p0321p1032q1n7d4m8u1_4_3 (join4 p0321p1032q1n7d4m8u2_4_3 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4_3_2 (join4 p0321p1032q1n7d4m8u5_3_2 (join4 p0321p1032q1n7d4m8u6_3_2 doneSum4)))))))
theorem p0321p1032q1n7d4m8u0_5_3 : value p0321 p1032 1 7 4 (.live [0, 5, 3] 8) = 2970 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 p0321p1032q1n8d3m1u3_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_5_3 : value p0321 p1032 1 7 4 (.live [1, 5, 3] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 p0321p1032q1n8d3m1u3_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u2_5_3 : value p0321 p1032 1 7 4 (.live [2, 5, 3] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u3_2 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_6_5 : value p0321 p1032 1 8 3 (.live [2, 6, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 6, 5] (by decide +kernel)
theorem p0321p1032q1n7d4m8u5_4_2 : value p0321 p1032 1 7 4 (.live [5, 4, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 1), (.live [1, 6, 5] 1), (.live [2, 6, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_6_5 (join4 p0321p1032q1n8d3m1u1_6_5 (join4 p0321p1032q1n8d3m1u2_6_5 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_7_5 : value p0321 p1032 1 8 3 (.live [2, 7, 5] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 7, 5] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_4_2 : value p0321 p1032 1 7 4 (.live [6, 4, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 5] 1), (.live [1, 7, 5] 1), (.live [2, 7, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_5 (join4 p0321p1032q1n8d3m1u1_7_5 (join4 p0321p1032q1n8d3m1u2_7_5 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u4_2_0 : value p0321 p1032 1 6 5 (.live [4, 2, 0] 4) = 11880 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_5_3 (join4 p0321p1032q1n7d4m8u1_5_3 (join4 p0321p1032q1n7d4m8u2_5_3 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4 (join4 p0321p1032q1n7d4m8u5_4_2 (join4 p0321p1032q1n7d4m8u6_4_2 doneSum4)))))))
theorem p0321p1032q1n7d4m8u0_6_3 : value p0321 p1032 1 7 4 (.live [0, 6, 3] 8) = 2970 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u1_0 (join4 p0321p1032q1n8d3m1u2_0 (join4 p0321p1032q1n8d3m1u3_0 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u1_6_3 : value p0321 p1032 1 7 4 (.live [1, 6, 3] 8) = 1980 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u2_1 (join4 p0321p1032q1n8d3m1u3_1 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n7d4m8u2_6_3 : value p0321 p1032 1 7 4 (.live [2, 6, 3] 8) = 990 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 p0321p1032q1n8d3m1u3_2 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n8d3m1u2_7_6 : value p0321 p1032 1 8 3 (.live [2, 7, 6] 1) = 990 :=
  forced_value p0321 p1032 1 8 3 1 [2, 7, 6] (by decide +kernel)
theorem p0321p1032q1n7d4m8u6_5_2 : value p0321 p1032 1 7 4 (.live [6, 5, 2] 8) = 2970 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 1), (.live [1, 7, 6] 1), (.live [2, 7, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m1u0_7_6 (join4 p0321p1032q1n8d3m1u1_7_6 (join4 p0321p1032q1n8d3m1u2_7_6 (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) (join4 (dead p0321 p1032 1 8 3) doneSum4))))))))
theorem p0321p1032q1n6d5m4u5_2_0 : value p0321 p1032 1 6 5 (.live [5, 2, 0] 4) = 8910 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m8u0_6_3 (join4 p0321p1032q1n7d4m8u1_6_3 (join4 p0321p1032q1n7d4m8u2_6_3 (join4 p0321p1032q1n7d4m8u3 (join4 p0321p1032q1n7d4m8u4 (join4 p0321p1032q1n7d4m8u5 (join4 p0321p1032q1n7d4m8u6_5_2 doneSum4)))))))
theorem p0321p1032q1n5d6m2u2_0 : value p0321 p1032 1 5 6 (.live [2, 0] 2) = 35640 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3, 2, 0] 4), (.live [4, 2, 0] 4), (.live [5, 2, 0] 4)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n6d5m4u0_3_1 (join4 p0321p1032q1n6d5m4u1 (join4 p0321p1032q1n6d5m4u2 (join4 p0321p1032q1n6d5m4u3_2_0 (join4 p0321p1032q1n6d5m4u4_2_0 (join4 p0321p1032q1n6d5m4u5_2_0 doneSum4))))))
theorem p0321p1032q1n9d2m8u0 : value p0321 p1032 1 9 2 (.live [0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m9u1_0 : value p0321 p1032 1 9 2 (.live [1, 0] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [1, 0] (by decide +kernel)
theorem p0321p1032q1n9d2m8u2_0 : value p0321 p1032 1 9 2 (.live [2, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u3_0 : value p0321 p1032 1 9 2 (.live [3, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u4_0 : value p0321 p1032 1 9 2 (.live [4, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u5_0 : value p0321 p1032 1 9 2 (.live [5, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u6_0 : value p0321 p1032 1 9 2 (.live [6, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u7_0 : value p0321 p1032 1 9 2 (.live [7, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u8_0 : value p0321 p1032 1 9 2 (.live [8, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u0_2_1 : value p0321 p1032 1 8 3 (.live [0, 2, 1] 12) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0 (join4 p0321p1032q1n9d2m9u1_0 (join4 p0321p1032q1n9d2m8u2_0 (join4 p0321p1032q1n9d2m8u3_0 (join4 p0321p1032q1n9d2m8u4_0 (join4 p0321p1032q1n9d2m8u5_0 (join4 p0321p1032q1n9d2m8u6_0 (join4 p0321p1032q1n9d2m8u7_0 (join4 p0321p1032q1n9d2m8u8_0 doneSum4)))))))))
theorem p0321p1032q1n9d2m8u1 : value p0321 p1032 1 9 2 (.live [1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u2_1 : value p0321 p1032 1 9 2 (.live [2, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u3_1 : value p0321 p1032 1 9 2 (.live [3, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u4_1 : value p0321 p1032 1 9 2 (.live [4, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u5_1 : value p0321 p1032 1 9 2 (.live [5, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u6_1 : value p0321 p1032 1 9 2 (.live [6, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u7_1 : value p0321 p1032 1 9 2 (.live [7, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u8_1 : value p0321 p1032 1 9 2 (.live [8, 1] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u1 : value p0321 p1032 1 8 3 (.live [1] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0 (join4 p0321p1032q1n9d2m8u1 (join4 p0321p1032q1n9d2m8u2_1 (join4 p0321p1032q1n9d2m8u3_1 (join4 p0321p1032q1n9d2m8u4_1 (join4 p0321p1032q1n9d2m8u5_1 (join4 p0321p1032q1n9d2m8u6_1 (join4 p0321p1032q1n9d2m8u7_1 (join4 p0321p1032q1n9d2m8u8_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_3_2 : value p0321 p1032 1 9 2 (.live [0, 3, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 3, 2] (by decide +kernel)
theorem p0321p1032q1n10d1m1u2_1 : value p0321 p1032 1 10 1 (.live [2, 1] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [2, 1] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_3_2 : value p0321 p1032 1 9 2 (.live [1, 3, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u2 : value p0321 p1032 1 9 2 (.live [2] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_4_3 : value p0321 p1032 1 10 1 (.live [0, 4, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 4, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_4_3 : value p0321 p1032 1 10 1 (.live [1, 4, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 4, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u3_2_1 : value p0321 p1032 1 9 2 (.live [3, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 3] 1), (.live [1, 4, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_4_3 (join4 p0321p1032q1n10d1m1u1_4_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_5_3 : value p0321 p1032 1 10 1 (.live [0, 5, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 5, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_5_3 : value p0321 p1032 1 10 1 (.live [1, 5, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 5, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u4_2_1 : value p0321 p1032 1 9 2 (.live [4, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 3] 1), (.live [1, 5, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_5_3 (join4 p0321p1032q1n10d1m1u1_5_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_6_3 : value p0321 p1032 1 10 1 (.live [0, 6, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 6, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_6_3 : value p0321 p1032 1 10 1 (.live [1, 6, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 6, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u5_2_1 : value p0321 p1032 1 9 2 (.live [5, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 3] 1), (.live [1, 6, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_6_3 (join4 p0321p1032q1n10d1m1u1_6_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_7_3 : value p0321 p1032 1 10 1 (.live [0, 7, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 7, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_7_3 : value p0321 p1032 1 10 1 (.live [1, 7, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 7, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u6_2_1 : value p0321 p1032 1 9 2 (.live [6, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 3] 1), (.live [1, 7, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_7_3 (join4 p0321p1032q1n10d1m1u1_7_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_8_3 : value p0321 p1032 1 10 1 (.live [0, 8, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 8, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_8_3 : value p0321 p1032 1 10 1 (.live [1, 8, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 8, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u7_2_1 : value p0321 p1032 1 9 2 (.live [7, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 3] 1), (.live [1, 8, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_3 (join4 p0321p1032q1n10d1m1u1_8_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_3 : value p0321 p1032 1 10 1 (.live [0, 9, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 3] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_3 : value p0321 p1032 1 10 1 (.live [1, 9, 3] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 3] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_2_1 : value p0321 p1032 1 9 2 (.live [8, 2, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 3] 1), (.live [1, 9, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_3 (join4 p0321p1032q1n10d1m1u1_9_3 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u2_1_0 : value p0321 p1032 1 8 3 (.live [2, 1, 0] 12) = 253 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 2] 9), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8), (.live [7, 2, 1] 8), (.live [8, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_3_2 (join4 p0321p1032q1n9d2m8u1_3_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3_2_1 (join4 p0321p1032q1n9d2m8u4_2_1 (join4 p0321p1032q1n9d2m8u5_2_1 (join4 p0321p1032q1n9d2m8u6_2_1 (join4 p0321p1032q1n9d2m8u7_2_1 (join4 p0321p1032q1n9d2m8u8_2_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_4_2 : value p0321 p1032 1 9 2 (.live [0, 4, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 4, 2] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_4_2 : value p0321 p1032 1 9 2 (.live [1, 4, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u3 : value p0321 p1032 1 9 2 (.live [3] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_5_4 : value p0321 p1032 1 10 1 (.live [0, 5, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 5, 4] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_5_4 : value p0321 p1032 1 10 1 (.live [1, 5, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 5, 4] (by decide +kernel)
theorem p0321p1032q1n9d2m8u4_3_1 : value p0321 p1032 1 9 2 (.live [4, 3, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 4] 1), (.live [1, 5, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_5_4 (join4 p0321p1032q1n10d1m1u1_5_4 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_6_4 : value p0321 p1032 1 10 1 (.live [0, 6, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 6, 4] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_6_4 : value p0321 p1032 1 10 1 (.live [1, 6, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 6, 4] (by decide +kernel)
theorem p0321p1032q1n9d2m8u5_3_1 : value p0321 p1032 1 9 2 (.live [5, 3, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 4] 1), (.live [1, 6, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_6_4 (join4 p0321p1032q1n10d1m1u1_6_4 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_7_4 : value p0321 p1032 1 10 1 (.live [0, 7, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 7, 4] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_7_4 : value p0321 p1032 1 10 1 (.live [1, 7, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 7, 4] (by decide +kernel)
theorem p0321p1032q1n9d2m8u6_3_1 : value p0321 p1032 1 9 2 (.live [6, 3, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 4] 1), (.live [1, 7, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_7_4 (join4 p0321p1032q1n10d1m1u1_7_4 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
end Races.Cert
