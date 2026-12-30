import Races30.History1032Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2103q1n8d3m1u4_1_7 : value p1032 p2103 1 8 3 (.live [4, 1, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 1, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_6_4 : value p1032 p2103 1 7 4 (.live [1, 6, 4] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 7] 1), (.live [3, 1, 7] 1), (.live [4, 1, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1_7 (join4 p1032p2103q1n8d3m1u3_1_7 (join4 p1032p2103q1n8d3m1u4_1_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_2_7 : value p1032 p2103 1 8 3 (.live [4, 2, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 2, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_6_4 : value p1032 p2103 1 7 4 (.live [2, 6, 4] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 7] 1), (.live [4, 2, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2_7 (join4 p1032p2103q1n8d3m1u4_2_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_3_7 : value p1032 p2103 1 8 3 (.live [4, 3, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 3, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u3_6_4 : value p1032 p2103 1 7 4 (.live [3, 6, 4] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u5_3 : value p1032 p2103 1 6 5 (.live [5, 3] 4) = 9900 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_6_4 (join4 p1032p2103q1n7d4m8u1_6_4 (join4 p1032p2103q1n7d4m8u2_6_4 (join4 p1032p2103q1n7d4m8u3_6_4 (join4 p1032p2103q1n7d4m8u4_6 (join4 p1032p2103q1n7d4m8u5_6 (join4 p1032p2103q1n7d4m8u6_5 doneSum4)))))))
theorem p1032p2103q1n5d6m2u3_1 : value p1032 p2103 1 5 6 (.live [3, 1] 2) = 39600 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 2] 4), (.live [1, 4, 2] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n6d5m4u0_4_2 (join4 p1032p2103q1n6d5m4u1_4_2 (join4 p1032p2103q1n6d5m4u2_4 (join4 p1032p2103q1n6d5m4u3_4 (join4 p1032p2103q1n6d5m4u4_3 (join4 p1032p2103q1n6d5m4u5_3 doneSum4))))))
theorem p1032p2103q1n9d2m9u1_0_3 : value p1032 p2103 1 9 2 (.live [1, 0, 3] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [1, 0, 3] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_2 : value p1032 p2103 1 10 1 (.live [3, 2] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 2] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_0_3 : value p1032 p2103 1 9 2 (.live [2, 0, 3] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u3_0 : value p1032 p2103 1 9 2 (.live [3, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_0 : value p1032 p2103 1 9 2 (.live [4, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u0_2_1 : value p1032 p2103 1 8 3 (.live [0, 2, 1] 12) = 121 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 3] 9), (.live [2, 0, 3] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_1 (join4 p1032p2103q1n9d2m9u1_0_3 (join4 p1032p2103q1n9d2m8u2_0_3 (join4 p1032p2103q1n9d2m8u3_0 (join4 p1032p2103q1n9d2m8u4_0 (join4 p1032p2103q1n9d2m8u5_0 (join4 p1032p2103q1n9d2m8u6_0 (join4 p1032p2103q1n9d2m8u7_0 (join4 p1032p2103q1n9d2m8u8_0 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u2_1_3 : value p1032 p2103 1 9 2 (.live [2, 1, 3] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u3_1 : value p1032 p2103 1 9 2 (.live [3, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_1 : value p1032 p2103 1 9 2 (.live [4, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u1_2 : value p1032 p2103 1 8 3 (.live [1, 2] 12) = 11 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 3] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_2 (join4 p1032p2103q1n9d2m8u1_2 (join4 p1032p2103q1n9d2m8u2_1_3 (join4 p1032p2103q1n9d2m8u3_1 (join4 p1032p2103q1n9d2m8u4_1 (join4 p1032p2103q1n9d2m8u5_1 (join4 p1032p2103q1n9d2m8u6_1 (join4 p1032p2103q1n9d2m8u7_1 (join4 p1032p2103q1n9d2m8u8_1 doneSum4)))))))))
theorem p1032p2103q1n8d3m13u2_1 : value p1032 p2103 1 8 3 (.live [2, 1] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [2, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m13u3_1 : value p1032 p2103 1 8 3 (.live [3, 1] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [3, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m13u4_1 : value p1032 p2103 1 8 3 (.live [4, 1] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [4, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m13u5_1 : value p1032 p2103 1 8 3 (.live [5, 1] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [5, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m13u6_1 : value p1032 p2103 1 8 3 (.live [6, 1] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [6, 1] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_8_2 : value p1032 p2103 1 9 2 (.live [0, 8, 2] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 9] 1), (.live [2, 0, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_9 (join4 p1032p2103q1n10d1m1u2_0_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u1_8_2 : value p1032 p2103 1 9 2 (.live [1, 8, 2] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u2_8 : value p1032 p2103 1 9 2 (.live [2, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u3_8 : value p1032 p2103 1 9 2 (.live [3, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u7_1 : value p1032 p2103 1 8 3 (.live [7, 1] 12) = 33 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 2] 8), (.live [1, 8, 2] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8] 8), (.live [5, 8] 8), (.live [6, 8] 8), (.live [7, 8] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_8_2 (join4 p1032p2103q1n9d2m8u1_8_2 (join4 p1032p2103q1n9d2m8u2_8 (join4 p1032p2103q1n9d2m8u3_8 (join4 p1032p2103q1n9d2m8u4_8 (join4 p1032p2103q1n9d2m8u5_8 (join4 p1032p2103q1n9d2m8u6_8 (join4 p1032p2103q1n9d2m8u7_8 (join4 p1032p2103q1n9d2m8u8_7 doneSum4)))))))))
theorem p1032p2103q1n7d4m14u1_0_6 : value p1032 p2103 1 7 4 (.live [1, 0, 6] 14) = 5115 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 12), (.live [1, 2] 12), (.live [2, 1] 13), (.live [3, 1] 13), (.live [4, 1] 13), (.live [5, 1] 13), (.live [6, 1] 13), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m12u0_2_1 (join4 p1032p2103q1n8d3m12u1_2 (join4 p1032p2103q1n8d3m13u2_1 (join4 p1032p2103q1n8d3m13u3_1 (join4 p1032p2103q1n8d3m13u4_1 (join4 p1032p2103q1n8d3m13u5_1 (join4 p1032p2103q1n8d3m13u6_1 (join4 p1032p2103q1n8d3m12u7_1 doneSum4))))))))
theorem p1032p2103q1n9d2m9u1_0_4 : value p1032 p2103 1 9 2 (.live [1, 0, 4] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [1, 0, 4] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_2 : value p1032 p2103 1 10 1 (.live [4, 2] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 2] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_0_4 : value p1032 p2103 1 9 2 (.live [2, 0, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2 (join4 p1032p2103q1n10d1m1u4_2 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u4_3 : value p1032 p2103 1 10 1 (.live [4, 3] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 3] (by decide +kernel)
theorem p1032p2103q1n9d2m8u3_0_4 : value p1032 p2103 1 9 2 (.live [3, 0, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u0_3_1 : value p1032 p2103 1 8 3 (.live [0, 3, 1] 12) = 143 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 9), (.live [2, 0, 4] 8), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_1 (join4 p1032p2103q1n9d2m9u1_0_4 (join4 p1032p2103q1n9d2m8u2_0_4 (join4 p1032p2103q1n9d2m8u3_0_4 (join4 p1032p2103q1n9d2m8u4_0 (join4 p1032p2103q1n9d2m8u5_0 (join4 p1032p2103q1n9d2m8u6_0 (join4 p1032p2103q1n9d2m8u7_0 (join4 p1032p2103q1n9d2m8u8_0 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u2_1_4 : value p1032 p2103 1 9 2 (.live [2, 1, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2 (join4 p1032p2103q1n10d1m1u4_2 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u3_1_4 : value p1032 p2103 1 9 2 (.live [3, 1, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u1_3 : value p1032 p2103 1 8 3 (.live [1, 3] 12) = 33 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 8), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_2 (join4 p1032p2103q1n9d2m8u1_2 (join4 p1032p2103q1n9d2m8u2_1_4 (join4 p1032p2103q1n9d2m8u3_1_4 (join4 p1032p2103q1n9d2m8u4_1 (join4 p1032p2103q1n9d2m8u5_1 (join4 p1032p2103q1n9d2m8u6_1 (join4 p1032p2103q1n9d2m8u7_1 (join4 p1032p2103q1n9d2m8u8_1 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u3_2_4 : value p1032 p2103 1 9 2 (.live [3, 2, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_2 : value p1032 p2103 1 9 2 (.live [4, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u2_3 : value p1032 p2103 1 8 3 (.live [2, 3] 12) = 11 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 4] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_3 (join4 p1032p2103q1n9d2m8u1_3 (join4 p1032p2103q1n9d2m8u2_3 (join4 p1032p2103q1n9d2m8u3_2_4 (join4 p1032p2103q1n9d2m8u4_2 (join4 p1032p2103q1n9d2m8u5_2 (join4 p1032p2103q1n9d2m8u6_2 (join4 p1032p2103q1n9d2m8u7_2 (join4 p1032p2103q1n9d2m8u8_2 doneSum4)))))))))
theorem p1032p2103q1n8d3m13u3_2 : value p1032 p2103 1 8 3 (.live [3, 2] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [3, 2] (by decide +kernel)
theorem p1032p2103q1n8d3m13u4_2 : value p1032 p2103 1 8 3 (.live [4, 2] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [4, 2] (by decide +kernel)
theorem p1032p2103q1n8d3m13u5_2 : value p1032 p2103 1 8 3 (.live [5, 2] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [5, 2] (by decide +kernel)
theorem p1032p2103q1n8d3m13u6_2 : value p1032 p2103 1 8 3 (.live [6, 2] 13) = 990 :=
  forced_value p1032 p2103 1 8 3 13 [6, 2] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_8_3 : value p1032 p2103 1 9 2 (.live [0, 8, 3] 8) = 33 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 9] 1), (.live [2, 0, 9] 1), (.live [3, 0, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_9 (join4 p1032p2103q1n10d1m1u2_0_9 (join4 p1032p2103q1n10d1m1u3_0_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u1_8_3 : value p1032 p2103 1 9 2 (.live [1, 8, 3] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 9] 1), (.live [3, 1, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_9 (join4 p1032p2103q1n10d1m1u3_1_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u2_8_3 : value p1032 p2103 1 9 2 (.live [2, 8, 3] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u7_2 : value p1032 p2103 1 8 3 (.live [7, 2] 12) = 66 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 3] 8), (.live [1, 8, 3] 8), (.live [2, 8, 3] 8), (.live [3, 8] 8), (.live [4, 8] 8), (.live [5, 8] 8), (.live [6, 8] 8), (.live [7, 8] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_8_3 (join4 p1032p2103q1n9d2m8u1_8_3 (join4 p1032p2103q1n9d2m8u2_8_3 (join4 p1032p2103q1n9d2m8u3_8 (join4 p1032p2103q1n9d2m8u4_8 (join4 p1032p2103q1n9d2m8u5_8 (join4 p1032p2103q1n9d2m8u6_8 (join4 p1032p2103q1n9d2m8u7_8 (join4 p1032p2103q1n9d2m8u8_7 doneSum4)))))))))
theorem p1032p2103q1n7d4m14u2_0_6 : value p1032 p2103 1 7 4 (.live [2, 0, 6] 14) = 4213 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 1] 12), (.live [1, 3] 12), (.live [2, 3] 12), (.live [3, 2] 13), (.live [4, 2] 13), (.live [5, 2] 13), (.live [6, 2] 13), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m12u0_3_1 (join4 p1032p2103q1n8d3m12u1_3 (join4 p1032p2103q1n8d3m12u2_3 (join4 p1032p2103q1n8d3m13u3_2 (join4 p1032p2103q1n8d3m13u4_2 (join4 p1032p2103q1n8d3m13u5_2 (join4 p1032p2103q1n8d3m13u6_2 (join4 p1032p2103q1n8d3m12u7_2 doneSum4))))))))
theorem p1032p2103q1n6d5m7u0_5_2 : value p1032 p2103 1 6 5 (.live [0, 5, 2] 7) = 48928 := by
  refine node p1032 p2103 (states := [.full, (.live [1, 0, 6] 14), (.live [2, 0, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 p1032p2103q1n7d4m14u1_0_6 (join4 p1032p2103q1n7d4m14u2_0_6 (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n9d2m9u2_0_4 : value p1032 p2103 1 9 2 (.live [2, 0, 4] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [2, 0, 4] (by decide +kernel)
theorem p1032p2103q1n8d3m12u0_3_2 : value p1032 p2103 1 8 3 (.live [0, 3, 2] 12) = 231 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 9), (.live [2, 0, 4] 9), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_1 (join4 p1032p2103q1n9d2m9u1_0_4 (join4 p1032p2103q1n9d2m9u2_0_4 (join4 p1032p2103q1n9d2m8u3_0_4 (join4 p1032p2103q1n9d2m8u4_0 (join4 p1032p2103q1n9d2m8u5_0 (join4 p1032p2103q1n9d2m8u6_0 (join4 p1032p2103q1n9d2m8u7_0 (join4 p1032p2103q1n9d2m8u8_0 doneSum4)))))))))
theorem p1032p2103q1n9d2m9u2_1_4 : value p1032 p2103 1 9 2 (.live [2, 1, 4] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [2, 1, 4] (by decide +kernel)
theorem p1032p2103q1n8d3m12u1_3_2 : value p1032 p2103 1 8 3 (.live [1, 3, 2] 12) = 121 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 9), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_2 (join4 p1032p2103q1n9d2m8u1_2 (join4 p1032p2103q1n9d2m9u2_1_4 (join4 p1032p2103q1n9d2m8u3_1_4 (join4 p1032p2103q1n9d2m8u4_1 (join4 p1032p2103q1n9d2m8u5_1 (join4 p1032p2103q1n9d2m8u6_1 (join4 p1032p2103q1n9d2m8u7_1 (join4 p1032p2103q1n9d2m8u8_1 doneSum4)))))))))
theorem p1032p2103q1n7d4m14u2_1_6 : value p1032 p2103 1 7 4 (.live [2, 1, 6] 14) = 4389 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 12), (.live [1, 3, 2] 12), (.live [2, 3] 12), (.live [3, 2] 13), (.live [4, 2] 13), (.live [5, 2] 13), (.live [6, 2] 13), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m12u0_3_2 (join4 p1032p2103q1n8d3m12u1_3_2 (join4 p1032p2103q1n8d3m12u2_3 (join4 p1032p2103q1n8d3m13u3_2 (join4 p1032p2103q1n8d3m13u4_2 (join4 p1032p2103q1n8d3m13u5_2 (join4 p1032p2103q1n8d3m13u6_2 (join4 p1032p2103q1n8d3m12u7_2 doneSum4))))))))
theorem p1032p2103q1n6d5m7u1_5_2 : value p1032 p2103 1 6 5 (.live [1, 5, 2] 7) = 51909 := by
  refine node p1032 p2103 (states := [.full, .full, (.live [2, 1, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 p1032p2103q1n7d4m14u2_1_6 (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u2_5 : value p1032 p2103 1 6 5 (.live [2, 5] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u3_5 : value p1032 p2103 1 6 5 (.live [3, 5] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u4_5 : value p1032 p2103 1 6 5 (.live [4, 5] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u5_4 : value p1032 p2103 1 6 5 (.live [5, 4] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n5d6m3u4_1 : value p1032 p2103 1 5 6 (.live [4, 1] 3) = 322597 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n6d5m7u0_5_2 (join4 p1032p2103q1n6d5m7u1_5_2 (join4 p1032p2103q1n6d5m7u2_5 (join4 p1032p2103q1n6d5m7u3_5 (join4 p1032p2103q1n6d5m7u4_5 (join4 p1032p2103q1n6d5m7u5_4 doneSum4))))))
theorem p1032p2103q1n4d7m1u1_0_3 : value p1032 p2103 1 4 7 (.live [1, 0, 3] 1) = 989065 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n5d6m3u0_2_1 (join4 p1032p2103q1n5d6m3u1_2 (join4 p1032p2103q1n5d6m2u2_1 (join4 p1032p2103q1n5d6m2u3_1 (join4 p1032p2103q1n5d6m3u4_1 doneSum4)))))
theorem p1032p2103p1032q1r7 : (dpRun 4 p1032 p2103 p1032 7).2 = 989065 := by
  exact high_end p1032 p2103 p1032 7 (u := [1, 0, 3]) (by decide) (by decide +kernel) p1032p2103q1n4d7m1u1_0_3
theorem p1032p0132q1n4d3m1u0 : value p1032 p0132 1 4 3 (.live [0] 1) = 210 :=
  forced_value p1032 p0132 1 4 3 1 [0] (by decide +kernel)
theorem p1032p0132p0132q1r3 : (dpRun 4 p1032 p0132 p0132 3).2 = 210 := by
  exact high_end p1032 p0132 p0132 3 (u := [0]) (by decide) (by decide +kernel) p1032p0132q1n4d3m1u0
theorem p1032p2103q0n6d5m7u0_1 : value p1032 p2103 0 6 5 (.live [0, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n8d3m8u0_1 : value p1032 p2103 0 8 3 (.live [0, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 1] (by decide +kernel)
theorem p1032p2103q0n10d1m7u0_1 : value p1032 p2103 0 10 1 (.live [0, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m6u1_0_3 : value p1032 p2103 0 10 1 (.live [1, 0, 3] 6) = 0 :=
  forced_value p1032 p2103 0 10 1 6 [1, 0, 3] (by decide +kernel)
theorem p1032p2103q0n10d1m7u2_0_3 : value p1032 p2103 0 10 1 (.live [2, 0, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_0 : value p1032 p2103 0 10 1 (.live [3, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_0 : value p1032 p2103 0 10 1 (.live [4, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_0 : value p1032 p2103 0 10 1 (.live [5, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_0 : value p1032 p2103 0 10 1 (.live [6, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_0 : value p1032 p2103 0 10 1 (.live [7, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_0 : value p1032 p2103 0 10 1 (.live [8, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_0 : value p1032 p2103 0 10 1 (.live [9, 0] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u0_2_1 : value p1032 p2103 0 9 2 (.live [0, 2, 1] 3) = 98 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 6), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m6u1_0_3 (join4 p1032p2103q0n10d1m7u2_0_3 (join4 p1032p2103q0n10d1m7u3_0 (join4 p1032p2103q0n10d1m7u4_0 (join4 p1032p2103q0n10d1m7u5_0 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_2 : value p1032 p2103 0 10 1 (.live [0, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_2 : value p1032 p2103 0 10 1 (.live [1, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_1_3 : value p1032 p2103 0 10 1 (.live [2, 1, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_1 : value p1032 p2103 0 10 1 (.live [3, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_1 : value p1032 p2103 0 10 1 (.live [4, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_1 : value p1032 p2103 0 10 1 (.live [5, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_1 : value p1032 p2103 0 10 1 (.live [6, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_1 : value p1032 p2103 0 10 1 (.live [7, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_1 : value p1032 p2103 0 10 1 (.live [8, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_1 : value p1032 p2103 0 10 1 (.live [9, 1] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u1_2 : value p1032 p2103 0 9 2 (.live [1, 2] 3) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_3 (join4 p1032p2103q0n10d1m7u3_1 (join4 p1032p2103q0n10d1m7u4_1 (join4 p1032p2103q0n10d1m7u5_1 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_3_2 : value p1032 p2103 0 10 1 (.live [0, 3, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_3_2 : value p1032 p2103 0 10 1 (.live [1, 3, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_3 : value p1032 p2103 0 10 1 (.live [2, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_2 : value p1032 p2103 0 10 1 (.live [3, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_2 : value p1032 p2103 0 10 1 (.live [4, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_2 : value p1032 p2103 0 10 1 (.live [5, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_2 : value p1032 p2103 0 10 1 (.live [6, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_2 : value p1032 p2103 0 10 1 (.live [7, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_2 : value p1032 p2103 0 10 1 (.live [8, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_2 : value p1032 p2103 0 10 1 (.live [9, 2] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u2_1 : value p1032 p2103 0 9 2 (.live [2, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3_2 (join4 p1032p2103q0n10d1m7u1_3_2 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2 (join4 p1032p2103q0n10d1m7u4_2 (join4 p1032p2103q0n10d1m7u5_2 (join4 p1032p2103q0n10d1m7u6_2 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_4_2 : value p1032 p2103 0 10 1 (.live [0, 4, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_4_2 : value p1032 p2103 0 10 1 (.live [1, 4, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_4 : value p1032 p2103 0 10 1 (.live [2, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_4 : value p1032 p2103 0 10 1 (.live [3, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_3 : value p1032 p2103 0 10 1 (.live [4, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_3 : value p1032 p2103 0 10 1 (.live [5, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_3 : value p1032 p2103 0 10 1 (.live [6, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_3 : value p1032 p2103 0 10 1 (.live [7, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_3 : value p1032 p2103 0 10 1 (.live [8, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_3 : value p1032 p2103 0 10 1 (.live [9, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u3_1 : value p1032 p2103 0 9 2 (.live [3, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4_2 (join4 p1032p2103q0n10d1m7u1_4_2 (join4 p1032p2103q0n10d1m7u2_4 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3 (join4 p1032p2103q0n10d1m7u5_3 (join4 p1032p2103q0n10d1m7u6_3 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_5_2 : value p1032 p2103 0 10 1 (.live [0, 5, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_5_2 : value p1032 p2103 0 10 1 (.live [1, 5, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_5 : value p1032 p2103 0 10 1 (.live [2, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_5 : value p1032 p2103 0 10 1 (.live [3, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_5 : value p1032 p2103 0 10 1 (.live [4, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_4 : value p1032 p2103 0 10 1 (.live [5, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_4 : value p1032 p2103 0 10 1 (.live [6, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_4 : value p1032 p2103 0 10 1 (.live [7, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_4 : value p1032 p2103 0 10 1 (.live [8, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_4 : value p1032 p2103 0 10 1 (.live [9, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u4_1 : value p1032 p2103 0 9 2 (.live [4, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5_2 (join4 p1032p2103q0n10d1m7u1_5_2 (join4 p1032p2103q0n10d1m7u2_5 (join4 p1032p2103q0n10d1m7u3_5 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4 (join4 p1032p2103q0n10d1m7u6_4 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_6_2 : value p1032 p2103 0 10 1 (.live [0, 6, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_6_2 : value p1032 p2103 0 10 1 (.live [1, 6, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_6 : value p1032 p2103 0 10 1 (.live [2, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_6 : value p1032 p2103 0 10 1 (.live [3, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_6 : value p1032 p2103 0 10 1 (.live [4, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_6 : value p1032 p2103 0 10 1 (.live [5, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_5 : value p1032 p2103 0 10 1 (.live [6, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_5 : value p1032 p2103 0 10 1 (.live [7, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_5 : value p1032 p2103 0 10 1 (.live [8, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_5 : value p1032 p2103 0 10 1 (.live [9, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u5_1 : value p1032 p2103 0 9 2 (.live [5, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 2] 7), (.live [1, 6, 2] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6_2 (join4 p1032p2103q0n10d1m7u1_6_2 (join4 p1032p2103q0n10d1m7u2_6 (join4 p1032p2103q0n10d1m7u3_6 (join4 p1032p2103q0n10d1m7u4_6 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_7_2 : value p1032 p2103 0 10 1 (.live [0, 7, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_7_2 : value p1032 p2103 0 10 1 (.live [1, 7, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_7 : value p1032 p2103 0 10 1 (.live [2, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_7 : value p1032 p2103 0 10 1 (.live [3, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_7 : value p1032 p2103 0 10 1 (.live [4, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_7 : value p1032 p2103 0 10 1 (.live [5, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_7 : value p1032 p2103 0 10 1 (.live [6, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_6 : value p1032 p2103 0 10 1 (.live [7, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_6 : value p1032 p2103 0 10 1 (.live [8, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_6 : value p1032 p2103 0 10 1 (.live [9, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u6_1 : value p1032 p2103 0 9 2 (.live [6, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 2] 7), (.live [1, 7, 2] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_2 (join4 p1032p2103q0n10d1m7u1_7_2 (join4 p1032p2103q0n10d1m7u2_7 (join4 p1032p2103q0n10d1m7u3_7 (join4 p1032p2103q0n10d1m7u4_7 (join4 p1032p2103q0n10d1m7u5_7 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_8_2 : value p1032 p2103 0 10 1 (.live [0, 8, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_8_2 : value p1032 p2103 0 10 1 (.live [1, 8, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_8 : value p1032 p2103 0 10 1 (.live [2, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_8 : value p1032 p2103 0 10 1 (.live [3, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_8 : value p1032 p2103 0 10 1 (.live [4, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_8 : value p1032 p2103 0 10 1 (.live [5, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_8 : value p1032 p2103 0 10 1 (.live [6, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_8 : value p1032 p2103 0 10 1 (.live [7, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_7 : value p1032 p2103 0 10 1 (.live [8, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_7 : value p1032 p2103 0 10 1 (.live [9, 7] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u7_1 : value p1032 p2103 0 9 2 (.live [7, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 2] 7), (.live [1, 8, 2] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_2 (join4 p1032p2103q0n10d1m7u1_8_2 (join4 p1032p2103q0n10d1m7u2_8 (join4 p1032p2103q0n10d1m7u3_8 (join4 p1032p2103q0n10d1m7u4_8 (join4 p1032p2103q0n10d1m7u5_8 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_9_2 : value p1032 p2103 0 10 1 (.live [0, 9, 2] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_9_2 : value p1032 p2103 0 10 1 (.live [1, 9, 2] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_9 : value p1032 p2103 0 10 1 (.live [2, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_9 : value p1032 p2103 0 10 1 (.live [3, 9] 7) = 11 := by
  decide +kernel
end Races.Cert
