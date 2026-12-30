import Races30.History1230Part14
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p3012q1n9d2m1u2_7_8 : value p1230 p3012 1 9 2 (.live [2, 7, 8] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [2, 7, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m1u3_7_8 : value p1230 p3012 1 9 2 (.live [3, 7, 8] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [3, 7, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m1u4_7_8 : value p1230 p3012 1 9 2 (.live [4, 7, 8] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [4, 7, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m1u5_7_8 : value p1230 p3012 1 9 2 (.live [5, 7, 8] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [5, 7, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m1u6_7_8 : value p1230 p3012 1 9 2 (.live [6, 7, 8] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [6, 7, 8] (by decide +kernel)
theorem p1230p3012q1n8d3m8u6_7_1 : value p1230 p3012 1 8 3 (.live [6, 7, 1] 8) = 550 := by
  refine node p1230 p3012 (states := [.dead, .dead, (.live [2, 7, 8] 1), (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u2_7_8 (join4 p1230p3012q1n9d2m1u3_7_8 (join4 p1230p3012q1n9d2m1u4_7_8 (join4 p1230p3012q1n9d2m1u5_7_8 (join4 p1230p3012q1n9d2m1u6_7_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u7_6 : value p1230 p3012 1 8 3 (.live [7, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u6_1 : value p1230 p3012 1 7 4 (.live [6, 1] 12) = 1650 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7, 1] 8), (.live [3, 7, 1] 8), (.live [4, 7, 1] 8), (.live [5, 7, 1] 8), (.live [6, 7, 1] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_7 (join4 p1230p3012q1n8d3m8u1_7 (join4 p1230p3012q1n8d3m8u2_7_1 (join4 p1230p3012q1n8d3m8u3_7_1 (join4 p1230p3012q1n8d3m8u4_7_1 (join4 p1230p3012q1n8d3m8u5_7_1 (join4 p1230p3012q1n8d3m8u6_7_1 (join4 p1230p3012q1n8d3m8u7_6 doneSum4))))))))
theorem p1230p3012q1n6d5m6u1_2_5 : value p1230 p3012 1 6 5 (.live [1, 2, 5] 6) = 13420 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 12), (.live [1, 2, 3] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_2_3 (join4 p1230p3012q1n7d4m12u1_2_3 (join4 p1230p3012q1n7d4m12u2_1 (join4 p1230p3012q1n7d4m12u3_1 (join4 p1230p3012q1n7d4m12u4_1 (join4 p1230p3012q1n7d4m12u5_1 (join4 p1230p3012q1n7d4m12u6_1 doneSum4)))))))
theorem p1230p3012q1n6d5m7u2_1 : value p1230 p3012 1 6 5 (.live [2, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u3_1 : value p1230 p3012 1 6 5 (.live [3, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u4_1 : value p1230 p3012 1 6 5 (.live [4, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u5_1 : value p1230 p3012 1 6 5 (.live [5, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n5d6m3u1_4_0 : value p1230 p3012 1 5 6 (.live [1, 4, 0] 3) = 285098 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 6), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n6d5m7u0_2_5 (join4 p1230p3012q1n6d5m6u1_2_5 (join4 p1230p3012q1n6d5m7u2_1 (join4 p1230p3012q1n6d5m7u3_1 (join4 p1230p3012q1n6d5m7u4_1 (join4 p1230p3012q1n6d5m7u5_1 doneSum4))))))
theorem p1230p3012q1n6d5m7u0_3_5 : value p1230 p3012 1 6 5 (.live [0, 3, 5] 7) = 49918 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 p1230p3012q1n7d4m14u6_0 doneSum4)))))))
theorem p1230p3012q1n8d3m8u4_0 : value p1230 p3012 1 8 3 (.live [4, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u0_2_4 : value p1230 p3012 1 7 4 (.live [0, 2, 4] 12) = 3520 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_1_3 (join4 p1230p3012q1n8d3m8u1_0 (join4 p1230p3012q1n8d3m8u2_0 (join4 p1230p3012q1n8d3m8u3_0 (join4 p1230p3012q1n8d3m8u4_0 (join4 p1230p3012q1n8d3m9u5_0 (join4 p1230p3012q1n8d3m9u6_0 (join4 p1230p3012q1n8d3m9u7_0 doneSum4))))))))
theorem p1230p3012q1n8d3m8u4_1 : value p1230 p3012 1 8 3 (.live [4, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u1_2_4 : value p1230 p3012 1 7 4 (.live [1, 2, 4] 12) = 4070 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_2_3 (join4 p1230p3012q1n8d3m8u1_2_3 (join4 p1230p3012q1n8d3m8u2_1 (join4 p1230p3012q1n8d3m8u3_1 (join4 p1230p3012q1n8d3m8u4_1 (join4 p1230p3012q1n8d3m9u5_1 (join4 p1230p3012q1n8d3m9u6_1 (join4 p1230p3012q1n8d3m9u7_1 doneSum4))))))))
theorem p1230p3012q1n6d5m6u1_3_5 : value p1230 p3012 1 6 5 (.live [1, 3, 5] 6) = 11440 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 4] 12), (.live [1, 2, 4] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_2_4 (join4 p1230p3012q1n7d4m12u1_2_4 (join4 p1230p3012q1n7d4m12u2_1 (join4 p1230p3012q1n7d4m12u3_1 (join4 p1230p3012q1n7d4m12u4_1 (join4 p1230p3012q1n7d4m12u5_1 (join4 p1230p3012q1n7d4m12u6_1 doneSum4)))))))
theorem p1230p3012q1n8d3m8u0_1_4 : value p1230 p3012 1 8 3 (.live [0, 1, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_0 (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n7d4m12u0_3_4 : value p1230 p3012 1 7 4 (.live [0, 3, 4] 12) = 3410 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_1_4 (join4 p1230p3012q1n8d3m8u1_0 (join4 p1230p3012q1n8d3m8u2_0 (join4 p1230p3012q1n8d3m8u3_0 (join4 p1230p3012q1n8d3m8u4_0 (join4 p1230p3012q1n8d3m9u5_0 (join4 p1230p3012q1n8d3m9u6_0 (join4 p1230p3012q1n8d3m9u7_0 doneSum4))))))))
theorem p1230p3012q1n8d3m8u0_2_4 : value p1230 p3012 1 8 3 (.live [0, 2, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_0 (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u1_2_4 : value p1230 p3012 1 8 3 (.live [1, 2, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1), (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_1 (join4 p1230p3012q1n9d2m1u6_1 (join4 p1230p3012q1n9d2m1u7_1 (join4 p1230p3012q1n9d2m1u8_1 doneSum4)))))))))
theorem p1230p3012q1n7d4m12u1_3_4 : value p1230 p3012 1 7 4 (.live [1, 3, 4] 12) = 3850 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_2_4 (join4 p1230p3012q1n8d3m8u1_2_4 (join4 p1230p3012q1n8d3m8u2_1 (join4 p1230p3012q1n8d3m8u3_1 (join4 p1230p3012q1n8d3m8u4_1 (join4 p1230p3012q1n8d3m9u5_1 (join4 p1230p3012q1n8d3m9u6_1 (join4 p1230p3012q1n8d3m9u7_1 doneSum4))))))))
theorem p1230p3012q1n8d3m8u0_3_4 : value p1230 p3012 1 8 3 (.live [0, 3, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_0 (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u1_3_4 : value p1230 p3012 1 8 3 (.live [1, 3, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1), (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_1 (join4 p1230p3012q1n9d2m1u6_1 (join4 p1230p3012q1n9d2m1u7_1 (join4 p1230p3012q1n9d2m1u8_1 doneSum4)))))))))
theorem p1230p3012q1n9d2m1u5_2 : value p1230 p3012 1 9 2 (.live [5, 2] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [5, 2] (by decide +kernel)
theorem p1230p3012q1n9d2m1u6_2 : value p1230 p3012 1 9 2 (.live [6, 2] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [6, 2] (by decide +kernel)
theorem p1230p3012q1n9d2m1u7_2 : value p1230 p3012 1 9 2 (.live [7, 2] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [7, 2] (by decide +kernel)
theorem p1230p3012q1n9d2m1u8_2 : value p1230 p3012 1 9 2 (.live [8, 2] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [8, 2] (by decide +kernel)
theorem p1230p3012q1n8d3m8u2_3_4 : value p1230 p3012 1 8 3 (.live [2, 3, 4] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 2] 1), (.live [6, 2] 1), (.live [7, 2] 1), (.live [8, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u5_2 (join4 p1230p3012q1n9d2m1u6_2 (join4 p1230p3012q1n9d2m1u7_2 (join4 p1230p3012q1n9d2m1u8_2 doneSum4)))))))))
theorem p1230p3012q1n8d3m9u5_2 : value p1230 p3012 1 8 3 (.live [5, 2] 9) = 990 :=
  forced_value p1230 p3012 1 8 3 9 [5, 2] (by decide +kernel)
theorem p1230p3012q1n8d3m9u6_2 : value p1230 p3012 1 8 3 (.live [6, 2] 9) = 990 :=
  forced_value p1230 p3012 1 8 3 9 [6, 2] (by decide +kernel)
theorem p1230p3012q1n8d3m9u7_2 : value p1230 p3012 1 8 3 (.live [7, 2] 9) = 990 :=
  forced_value p1230 p3012 1 8 3 9 [7, 2] (by decide +kernel)
theorem p1230p3012q1n7d4m12u2_3_4 : value p1230 p3012 1 7 4 (.live [2, 3, 4] 12) = 4290 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 9), (.live [6, 2] 9), (.live [7, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_3_4 (join4 p1230p3012q1n8d3m8u1_3_4 (join4 p1230p3012q1n8d3m8u2_3_4 (join4 p1230p3012q1n8d3m8u3_2 (join4 p1230p3012q1n8d3m8u4_2 (join4 p1230p3012q1n8d3m9u5_2 (join4 p1230p3012q1n8d3m9u6_2 (join4 p1230p3012q1n8d3m9u7_2 doneSum4))))))))
theorem p1230p3012q1n8d3m8u2_4 : value p1230 p3012 1 8 3 (.live [2, 4] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u3_4_2 : value p1230 p3012 1 8 3 (.live [3, 4, 2] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_4_5 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u3_2 : value p1230 p3012 1 7 4 (.live [3, 2] 12) = 110 := by
  refine node p1230 p3012 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_4 (join4 p1230p3012q1n8d3m8u1_4 (join4 p1230p3012q1n8d3m8u2_4 (join4 p1230p3012q1n8d3m8u3_4_2 (join4 p1230p3012q1n8d3m8u4_3 (join4 p1230p3012q1n8d3m8u5_3 (join4 p1230p3012q1n8d3m8u6_3 (join4 p1230p3012q1n8d3m8u7_3 doneSum4))))))))
theorem p1230p3012q1n8d3m8u2_5 : value p1230 p3012 1 8 3 (.live [2, 5] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u3_5_2 : value p1230 p3012 1 8 3 (.live [3, 5, 2] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_4_6 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_5_2 : value p1230 p3012 1 8 3 (.live [4, 5, 2] 8) = 220 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_5_6 (join4 p1230p3012q1n9d2m1u4_5_6 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u4_2 : value p1230 p3012 1 7 4 (.live [4, 2] 12) = 330 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_5 (join4 p1230p3012q1n8d3m8u1_5 (join4 p1230p3012q1n8d3m8u2_5 (join4 p1230p3012q1n8d3m8u3_5_2 (join4 p1230p3012q1n8d3m8u4_5_2 (join4 p1230p3012q1n8d3m8u5_4 (join4 p1230p3012q1n8d3m8u6_4 (join4 p1230p3012q1n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q1n8d3m8u2_6 : value p1230 p3012 1 8 3 (.live [2, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u3_6_2 : value p1230 p3012 1 8 3 (.live [3, 6, 2] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_4_7 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_6_2 : value p1230 p3012 1 8 3 (.live [4, 6, 2] 8) = 220 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_5_7 (join4 p1230p3012q1n9d2m1u4_5_7 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u5_6_2 : value p1230 p3012 1 8 3 (.live [5, 6, 2] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_6_7 (join4 p1230p3012q1n9d2m1u4_6_7 (join4 p1230p3012q1n9d2m1u5_6_7 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u5_2 : value p1230 p3012 1 7 4 (.live [5, 2] 12) = 660 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_6 (join4 p1230p3012q1n8d3m8u1_6 (join4 p1230p3012q1n8d3m8u2_6 (join4 p1230p3012q1n8d3m8u3_6_2 (join4 p1230p3012q1n8d3m8u4_6_2 (join4 p1230p3012q1n8d3m8u5_6_2 (join4 p1230p3012q1n8d3m8u6_5 (join4 p1230p3012q1n8d3m8u7_5 doneSum4))))))))
theorem p1230p3012q1n8d3m8u2_7 : value p1230 p3012 1 8 3 (.live [2, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u3_7_2 : value p1230 p3012 1 8 3 (.live [3, 7, 2] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_4_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_7_2 : value p1230 p3012 1 8 3 (.live [4, 7, 2] 8) = 220 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_5_8 (join4 p1230p3012q1n9d2m1u4_5_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u5_7_2 : value p1230 p3012 1 8 3 (.live [5, 7, 2] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_6_8 (join4 p1230p3012q1n9d2m1u4_6_8 (join4 p1230p3012q1n9d2m1u5_6_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u6_7_2 : value p1230 p3012 1 8 3 (.live [6, 7, 2] 8) = 440 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u3_7_8 (join4 p1230p3012q1n9d2m1u4_7_8 (join4 p1230p3012q1n9d2m1u5_7_8 (join4 p1230p3012q1n9d2m1u6_7_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u6_2 : value p1230 p3012 1 7 4 (.live [6, 2] 12) = 1100 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_7 (join4 p1230p3012q1n8d3m8u1_7 (join4 p1230p3012q1n8d3m8u2_7 (join4 p1230p3012q1n8d3m8u3_7_2 (join4 p1230p3012q1n8d3m8u4_7_2 (join4 p1230p3012q1n8d3m8u5_7_2 (join4 p1230p3012q1n8d3m8u6_7_2 (join4 p1230p3012q1n8d3m8u7_6 doneSum4))))))))
theorem p1230p3012q1n6d5m6u2_3_5 : value p1230 p3012 1 6 5 (.live [2, 3, 5] 6) = 13750 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_3_4 (join4 p1230p3012q1n7d4m12u1_3_4 (join4 p1230p3012q1n7d4m12u2_3_4 (join4 p1230p3012q1n7d4m12u3_2 (join4 p1230p3012q1n7d4m12u4_2 (join4 p1230p3012q1n7d4m12u5_2 (join4 p1230p3012q1n7d4m12u6_2 doneSum4)))))))
theorem p1230p3012q1n6d5m7u3_2 : value p1230 p3012 1 6 5 (.live [3, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u4_2 : value p1230 p3012 1 6 5 (.live [4, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u5_2 : value p1230 p3012 1 6 5 (.live [5, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n5d6m3u2_4_0 : value p1230 p3012 1 5 6 (.live [2, 4, 0] 3) = 241428 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 6), (.live [2, 3, 5] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n6d5m7u0_3_5 (join4 p1230p3012q1n6d5m6u1_3_5 (join4 p1230p3012q1n6d5m6u2_3_5 (join4 p1230p3012q1n6d5m7u3_2 (join4 p1230p3012q1n6d5m7u4_2 (join4 p1230p3012q1n6d5m7u5_2 doneSum4))))))
theorem p1230p3012q1n6d5m7u0_4_5 : value p1230 p3012 1 6 5 (.live [0, 4, 5] 7) = 49918 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 p1230p3012q1n7d4m14u6_0 doneSum4)))))))
theorem p1230p3012q1n8d3m8u5_0 : value p1230 p3012 1 8 3 (.live [5, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u0_2_5 : value p1230 p3012 1 7 4 (.live [0, 2, 5] 12) = 2530 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_1_3 (join4 p1230p3012q1n8d3m8u1_0 (join4 p1230p3012q1n8d3m8u2_0 (join4 p1230p3012q1n8d3m8u3_0 (join4 p1230p3012q1n8d3m8u4_0 (join4 p1230p3012q1n8d3m8u5_0 (join4 p1230p3012q1n8d3m9u6_0 (join4 p1230p3012q1n8d3m9u7_0 doneSum4))))))))
theorem p1230p3012q1n8d3m8u5_1 : value p1230 p3012 1 8 3 (.live [5, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u1_2_5 : value p1230 p3012 1 7 4 (.live [1, 2, 5] 12) = 3080 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_2_3 (join4 p1230p3012q1n8d3m8u1_2_3 (join4 p1230p3012q1n8d3m8u2_1 (join4 p1230p3012q1n8d3m8u3_1 (join4 p1230p3012q1n8d3m8u4_1 (join4 p1230p3012q1n8d3m8u5_1 (join4 p1230p3012q1n8d3m9u6_1 (join4 p1230p3012q1n8d3m9u7_1 doneSum4))))))))
theorem p1230p3012q1n6d5m6u1_4_5 : value p1230 p3012 1 6 5 (.live [1, 4, 5] 6) = 9460 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 5] 12), (.live [1, 2, 5] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_2_5 (join4 p1230p3012q1n7d4m12u1_2_5 (join4 p1230p3012q1n7d4m12u2_1 (join4 p1230p3012q1n7d4m12u3_1 (join4 p1230p3012q1n7d4m12u4_1 (join4 p1230p3012q1n7d4m12u5_1 (join4 p1230p3012q1n7d4m12u6_1 doneSum4)))))))
theorem p1230p3012q1n7d4m12u0_3_5 : value p1230 p3012 1 7 4 (.live [0, 3, 5] 12) = 2420 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_1_4 (join4 p1230p3012q1n8d3m8u1_0 (join4 p1230p3012q1n8d3m8u2_0 (join4 p1230p3012q1n8d3m8u3_0 (join4 p1230p3012q1n8d3m8u4_0 (join4 p1230p3012q1n8d3m8u5_0 (join4 p1230p3012q1n8d3m9u6_0 (join4 p1230p3012q1n8d3m9u7_0 doneSum4))))))))
theorem p1230p3012q1n7d4m12u1_3_5 : value p1230 p3012 1 7 4 (.live [1, 3, 5] 12) = 2860 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_2_4 (join4 p1230p3012q1n8d3m8u1_2_4 (join4 p1230p3012q1n8d3m8u2_1 (join4 p1230p3012q1n8d3m8u3_1 (join4 p1230p3012q1n8d3m8u4_1 (join4 p1230p3012q1n8d3m8u5_1 (join4 p1230p3012q1n8d3m9u6_1 (join4 p1230p3012q1n8d3m9u7_1 doneSum4))))))))
theorem p1230p3012q1n7d4m12u2_3_5 : value p1230 p3012 1 7 4 (.live [2, 3, 5] 12) = 3300 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 9), (.live [7, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_3_4 (join4 p1230p3012q1n8d3m8u1_3_4 (join4 p1230p3012q1n8d3m8u2_3_4 (join4 p1230p3012q1n8d3m8u3_2 (join4 p1230p3012q1n8d3m8u4_2 (join4 p1230p3012q1n8d3m8u5_2 (join4 p1230p3012q1n8d3m9u6_2 (join4 p1230p3012q1n8d3m9u7_2 doneSum4))))))))
theorem p1230p3012q1n6d5m6u2_4_5 : value p1230 p3012 1 6 5 (.live [2, 4, 5] 6) = 10780 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 12), (.live [1, 3, 5] 12), (.live [2, 3, 5] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_3_5 (join4 p1230p3012q1n7d4m12u1_3_5 (join4 p1230p3012q1n7d4m12u2_3_5 (join4 p1230p3012q1n7d4m12u3_2 (join4 p1230p3012q1n7d4m12u4_2 (join4 p1230p3012q1n7d4m12u5_2 (join4 p1230p3012q1n7d4m12u6_2 doneSum4)))))))
theorem p1230p3012q1n8d3m8u0_1_5 : value p1230 p3012 1 8 3 (.live [0, 1, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n7d4m12u0_4_5 : value p1230 p3012 1 7 4 (.live [0, 4, 5] 12) = 2310 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_1_5 (join4 p1230p3012q1n8d3m8u1_0 (join4 p1230p3012q1n8d3m8u2_0 (join4 p1230p3012q1n8d3m8u3_0 (join4 p1230p3012q1n8d3m8u4_0 (join4 p1230p3012q1n8d3m8u5_0 (join4 p1230p3012q1n8d3m9u6_0 (join4 p1230p3012q1n8d3m9u7_0 doneSum4))))))))
theorem p1230p3012q1n8d3m8u0_2_5 : value p1230 p3012 1 8 3 (.live [0, 2, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u1_2_5 : value p1230 p3012 1 8 3 (.live [1, 2, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_1 (join4 p1230p3012q1n9d2m1u7_1 (join4 p1230p3012q1n9d2m1u8_1 doneSum4)))))))))
theorem p1230p3012q1n7d4m12u1_4_5 : value p1230 p3012 1 7 4 (.live [1, 4, 5] 12) = 2640 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_2_5 (join4 p1230p3012q1n8d3m8u1_2_5 (join4 p1230p3012q1n8d3m8u2_1 (join4 p1230p3012q1n8d3m8u3_1 (join4 p1230p3012q1n8d3m8u4_1 (join4 p1230p3012q1n8d3m8u5_1 (join4 p1230p3012q1n8d3m9u6_1 (join4 p1230p3012q1n8d3m9u7_1 doneSum4))))))))
theorem p1230p3012q1n8d3m8u0_3_5 : value p1230 p3012 1 8 3 (.live [0, 3, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u1_3_5 : value p1230 p3012 1 8 3 (.live [1, 3, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_1 (join4 p1230p3012q1n9d2m1u7_1 (join4 p1230p3012q1n9d2m1u8_1 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u2_3_5 : value p1230 p3012 1 8 3 (.live [2, 3, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 2] 1), (.live [7, 2] 1), (.live [8, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_2 (join4 p1230p3012q1n9d2m1u7_2 (join4 p1230p3012q1n9d2m1u8_2 doneSum4)))))))))
theorem p1230p3012q1n7d4m12u2_4_5 : value p1230 p3012 1 7 4 (.live [2, 4, 5] 12) = 2970 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 9), (.live [7, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_3_5 (join4 p1230p3012q1n8d3m8u1_3_5 (join4 p1230p3012q1n8d3m8u2_3_5 (join4 p1230p3012q1n8d3m8u3_2 (join4 p1230p3012q1n8d3m8u4_2 (join4 p1230p3012q1n8d3m8u5_2 (join4 p1230p3012q1n8d3m9u6_2 (join4 p1230p3012q1n8d3m9u7_2 doneSum4))))))))
theorem p1230p3012q1n8d3m8u0_4_5 : value p1230 p3012 1 8 3 (.live [0, 4, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_0 (join4 p1230p3012q1n9d2m1u7_0 (join4 p1230p3012q1n9d2m1u8_0 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u1_4_5 : value p1230 p3012 1 8 3 (.live [1, 4, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_1 (join4 p1230p3012q1n9d2m1u7_1 (join4 p1230p3012q1n9d2m1u8_1 doneSum4)))))))))
theorem p1230p3012q1n8d3m8u2_4_5 : value p1230 p3012 1 8 3 (.live [2, 4, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 2] 1), (.live [7, 2] 1), (.live [8, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_2 (join4 p1230p3012q1n9d2m1u7_2 (join4 p1230p3012q1n9d2m1u8_2 doneSum4)))))))))
theorem p1230p3012q1n9d2m1u6_3 : value p1230 p3012 1 9 2 (.live [6, 3] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [6, 3] (by decide +kernel)
theorem p1230p3012q1n9d2m1u7_3 : value p1230 p3012 1 9 2 (.live [7, 3] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [7, 3] (by decide +kernel)
theorem p1230p3012q1n9d2m1u8_3 : value p1230 p3012 1 9 2 (.live [8, 3] 1) = 110 :=
  forced_value p1230 p3012 1 9 2 1 [8, 3] (by decide +kernel)
theorem p1230p3012q1n8d3m8u3_4_5 : value p1230 p3012 1 8 3 (.live [3, 4, 5] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 3] 1), (.live [7, 3] 1), (.live [8, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u6_3 (join4 p1230p3012q1n9d2m1u7_3 (join4 p1230p3012q1n9d2m1u8_3 doneSum4)))))))))
theorem p1230p3012q1n8d3m9u6_3 : value p1230 p3012 1 8 3 (.live [6, 3] 9) = 990 :=
  forced_value p1230 p3012 1 8 3 9 [6, 3] (by decide +kernel)
theorem p1230p3012q1n8d3m9u7_3 : value p1230 p3012 1 8 3 (.live [7, 3] 9) = 990 :=
  forced_value p1230 p3012 1 8 3 9 [7, 3] (by decide +kernel)
theorem p1230p3012q1n7d4m12u3_4_5 : value p1230 p3012 1 7 4 (.live [3, 4, 5] 12) = 3300 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 9), (.live [7, 3] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_4_5 (join4 p1230p3012q1n8d3m8u1_4_5 (join4 p1230p3012q1n8d3m8u2_4_5 (join4 p1230p3012q1n8d3m8u3_4_5 (join4 p1230p3012q1n8d3m8u4_3 (join4 p1230p3012q1n8d3m8u5_3 (join4 p1230p3012q1n8d3m9u6_3 (join4 p1230p3012q1n8d3m9u7_3 doneSum4))))))))
theorem p1230p3012q1n8d3m8u3_5 : value p1230 p3012 1 8 3 (.live [3, 5] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_5_3 : value p1230 p3012 1 8 3 (.live [4, 5, 3] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_5_6 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u4_3 : value p1230 p3012 1 7 4 (.live [4, 3] 12) = 110 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5, 3] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_5 (join4 p1230p3012q1n8d3m8u1_5 (join4 p1230p3012q1n8d3m8u2_5 (join4 p1230p3012q1n8d3m8u3_5 (join4 p1230p3012q1n8d3m8u4_5_3 (join4 p1230p3012q1n8d3m8u5_4 (join4 p1230p3012q1n8d3m8u6_4 (join4 p1230p3012q1n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q1n8d3m8u3_6 : value p1230 p3012 1 8 3 (.live [3, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_6_3 : value p1230 p3012 1 8 3 (.live [4, 6, 3] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_5_7 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u5_6_3 : value p1230 p3012 1 8 3 (.live [5, 6, 3] 8) = 220 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_6_7 (join4 p1230p3012q1n9d2m1u5_6_7 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u5_3 : value p1230 p3012 1 7 4 (.live [5, 3] 12) = 330 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6, 3] 8), (.live [5, 6, 3] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_6 (join4 p1230p3012q1n8d3m8u1_6 (join4 p1230p3012q1n8d3m8u2_6 (join4 p1230p3012q1n8d3m8u3_6 (join4 p1230p3012q1n8d3m8u4_6_3 (join4 p1230p3012q1n8d3m8u5_6_3 (join4 p1230p3012q1n8d3m8u6_5 (join4 p1230p3012q1n8d3m8u7_5 doneSum4))))))))
theorem p1230p3012q1n8d3m8u3_7 : value p1230 p3012 1 8 3 (.live [3, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u4_7_3 : value p1230 p3012 1 8 3 (.live [4, 7, 3] 8) = 110 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_5_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u5_7_3 : value p1230 p3012 1 8 3 (.live [5, 7, 3] 8) = 220 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_6_8 (join4 p1230p3012q1n9d2m1u5_6_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n8d3m8u6_7_3 : value p1230 p3012 1 8 3 (.live [6, 7, 3] 8) = 330 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) (join4 p1230p3012q1n9d2m1u4_7_8 (join4 p1230p3012q1n9d2m1u5_7_8 (join4 p1230p3012q1n9d2m1u6_7_8 (join4 (dead p1230 p3012 1 9 2) (join4 (dead p1230 p3012 1 9 2) doneSum4)))))))))
theorem p1230p3012q1n7d4m12u6_3 : value p1230 p3012 1 7 4 (.live [6, 3] 12) = 660 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7, 3] 8), (.live [5, 7, 3] 8), (.live [6, 7, 3] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m8u0_7 (join4 p1230p3012q1n8d3m8u1_7 (join4 p1230p3012q1n8d3m8u2_7 (join4 p1230p3012q1n8d3m8u3_7 (join4 p1230p3012q1n8d3m8u4_7_3 (join4 p1230p3012q1n8d3m8u5_7_3 (join4 p1230p3012q1n8d3m8u6_7_3 (join4 p1230p3012q1n8d3m8u7_6 doneSum4))))))))
theorem p1230p3012q1n6d5m6u3_4_5 : value p1230 p3012 1 6 5 (.live [3, 4, 5] 6) = 12320 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n7d4m12u0_4_5 (join4 p1230p3012q1n7d4m12u1_4_5 (join4 p1230p3012q1n7d4m12u2_4_5 (join4 p1230p3012q1n7d4m12u3_4_5 (join4 p1230p3012q1n7d4m12u4_3 (join4 p1230p3012q1n7d4m12u5_3 (join4 p1230p3012q1n7d4m12u6_3 doneSum4)))))))
theorem p1230p3012q1n6d5m7u4_3 : value p1230 p3012 1 6 5 (.live [4, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u5_3 : value p1230 p3012 1 6 5 (.live [5, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n5d6m3u3_4_0 : value p1230 p3012 1 5 6 (.live [3, 4, 0] 3) = 193358 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 6), (.live [2, 4, 5] 6), (.live [3, 4, 5] 6), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n6d5m7u0_4_5 (join4 p1230p3012q1n6d5m6u1_4_5 (join4 p1230p3012q1n6d5m6u2_4_5 (join4 p1230p3012q1n6d5m6u3_4_5 (join4 p1230p3012q1n6d5m7u4_3 (join4 p1230p3012q1n6d5m7u5_3 doneSum4))))))
theorem p1230p3012q1n6d5m7u0_5 : value p1230 p3012 1 6 5 (.live [0, 5] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u1_5 : value p1230 p3012 1 6 5 (.live [1, 5] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u2_5 : value p1230 p3012 1 6 5 (.live [2, 5] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u3_5 : value p1230 p3012 1 6 5 (.live [3, 5] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n10d1m1u7_0 : value p1230 p3012 1 10 1 (.live [7, 0] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [7, 0] (by decide +kernel)
theorem p1230p3012q1n10d1m1u8_0 : value p1230 p3012 1 10 1 (.live [8, 0] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [8, 0] (by decide +kernel)
theorem p1230p3012q1n9d2m8u0_1_6 : value p1230 p3012 1 9 2 (.live [0, 1, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_0 (join4 p1230p3012q1n10d1m1u8_0 (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u7_0 : value p1230 p3012 1 9 2 (.live [7, 0] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [7, 0] (by decide +kernel)
theorem p1230p3012q1n9d2m9u8_0 : value p1230 p3012 1 9 2 (.live [8, 0] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [8, 0] (by decide +kernel)
theorem p1230p3012q1n8d3m12u0_5_6 : value p1230 p3012 1 8 3 (.live [0, 5, 6] 12) = 253 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 6] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_1_6 (join4 p1230p3012q1n9d2m8u1_0 (join4 p1230p3012q1n9d2m8u2_0 (join4 p1230p3012q1n9d2m8u3_0 (join4 p1230p3012q1n9d2m8u4_0 (join4 p1230p3012q1n9d2m8u5_0 (join4 p1230p3012q1n9d2m8u6_0 (join4 p1230p3012q1n9d2m9u7_0 (join4 p1230p3012q1n9d2m9u8_0 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_2_6 : value p1230 p3012 1 9 2 (.live [0, 2, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_0 (join4 p1230p3012q1n10d1m1u8_0 (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n10d1m1u7_1 : value p1230 p3012 1 10 1 (.live [7, 1] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [7, 1] (by decide +kernel)
theorem p1230p3012q1n10d1m1u8_1 : value p1230 p3012 1 10 1 (.live [8, 1] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [8, 1] (by decide +kernel)
theorem p1230p3012q1n10d1m1u9_1 : value p1230 p3012 1 10 1 (.live [9, 1] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [9, 1] (by decide +kernel)
theorem p1230p3012q1n9d2m8u1_2_6 : value p1230 p3012 1 9 2 (.live [1, 2, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_1 (join4 p1230p3012q1n10d1m1u8_1 (join4 p1230p3012q1n10d1m1u9_1 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u7_1 : value p1230 p3012 1 9 2 (.live [7, 1] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [7, 1] (by decide +kernel)
theorem p1230p3012q1n9d2m9u8_1 : value p1230 p3012 1 9 2 (.live [8, 1] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [8, 1] (by decide +kernel)
theorem p1230p3012q1n8d3m12u1_5_6 : value p1230 p3012 1 8 3 (.live [1, 5, 6] 12) = 286 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_2_6 (join4 p1230p3012q1n9d2m8u1_2_6 (join4 p1230p3012q1n9d2m8u2_1 (join4 p1230p3012q1n9d2m8u3_1 (join4 p1230p3012q1n9d2m8u4_1 (join4 p1230p3012q1n9d2m8u5_1 (join4 p1230p3012q1n9d2m8u6_1 (join4 p1230p3012q1n9d2m9u7_1 (join4 p1230p3012q1n9d2m9u8_1 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_3_6 : value p1230 p3012 1 9 2 (.live [0, 3, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_0 (join4 p1230p3012q1n10d1m1u8_0 (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_3_6 : value p1230 p3012 1 9 2 (.live [1, 3, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_1 (join4 p1230p3012q1n10d1m1u8_1 (join4 p1230p3012q1n10d1m1u9_1 doneSum4))))))))))
theorem p1230p3012q1n10d1m1u7_2 : value p1230 p3012 1 10 1 (.live [7, 2] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [7, 2] (by decide +kernel)
theorem p1230p3012q1n10d1m1u8_2 : value p1230 p3012 1 10 1 (.live [8, 2] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [8, 2] (by decide +kernel)
theorem p1230p3012q1n10d1m1u9_2 : value p1230 p3012 1 10 1 (.live [9, 2] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [9, 2] (by decide +kernel)
theorem p1230p3012q1n9d2m8u2_3_6 : value p1230 p3012 1 9 2 (.live [2, 3, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1), (.live [8, 2] 1), (.live [9, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_2 (join4 p1230p3012q1n10d1m1u8_2 (join4 p1230p3012q1n10d1m1u9_2 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u7_2 : value p1230 p3012 1 9 2 (.live [7, 2] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [7, 2] (by decide +kernel)
theorem p1230p3012q1n9d2m9u8_2 : value p1230 p3012 1 9 2 (.live [8, 2] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [8, 2] (by decide +kernel)
theorem p1230p3012q1n8d3m12u2_5_6 : value p1230 p3012 1 8 3 (.live [2, 5, 6] 12) = 319 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 9), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_3_6 (join4 p1230p3012q1n9d2m8u1_3_6 (join4 p1230p3012q1n9d2m8u2_3_6 (join4 p1230p3012q1n9d2m8u3_2 (join4 p1230p3012q1n9d2m8u4_2 (join4 p1230p3012q1n9d2m8u5_2 (join4 p1230p3012q1n9d2m8u6_2 (join4 p1230p3012q1n9d2m9u7_2 (join4 p1230p3012q1n9d2m9u8_2 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_4_6 : value p1230 p3012 1 9 2 (.live [0, 4, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_0 (join4 p1230p3012q1n10d1m1u8_0 (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_4_6 : value p1230 p3012 1 9 2 (.live [1, 4, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_1 (join4 p1230p3012q1n10d1m1u8_1 (join4 p1230p3012q1n10d1m1u9_1 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u2_4_6 : value p1230 p3012 1 9 2 (.live [2, 4, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1), (.live [8, 2] 1), (.live [9, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_2 (join4 p1230p3012q1n10d1m1u8_2 (join4 p1230p3012q1n10d1m1u9_2 doneSum4))))))))))
theorem p1230p3012q1n10d1m1u7_3 : value p1230 p3012 1 10 1 (.live [7, 3] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [7, 3] (by decide +kernel)
theorem p1230p3012q1n10d1m1u8_3 : value p1230 p3012 1 10 1 (.live [8, 3] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [8, 3] (by decide +kernel)
theorem p1230p3012q1n10d1m1u9_3 : value p1230 p3012 1 10 1 (.live [9, 3] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [9, 3] (by decide +kernel)
theorem p1230p3012q1n9d2m8u3_4_6 : value p1230 p3012 1 9 2 (.live [3, 4, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 3] 1), (.live [8, 3] 1), (.live [9, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_3 (join4 p1230p3012q1n10d1m1u8_3 (join4 p1230p3012q1n10d1m1u9_3 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u7_3 : value p1230 p3012 1 9 2 (.live [7, 3] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [7, 3] (by decide +kernel)
theorem p1230p3012q1n9d2m9u8_3 : value p1230 p3012 1 9 2 (.live [8, 3] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [8, 3] (by decide +kernel)
theorem p1230p3012q1n8d3m12u3_5_6 : value p1230 p3012 1 8 3 (.live [3, 5, 6] 12) = 352 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 9), (.live [8, 3] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_4_6 (join4 p1230p3012q1n9d2m8u1_4_6 (join4 p1230p3012q1n9d2m8u2_4_6 (join4 p1230p3012q1n9d2m8u3_4_6 (join4 p1230p3012q1n9d2m8u4_3 (join4 p1230p3012q1n9d2m8u5_3 (join4 p1230p3012q1n9d2m8u6_3 (join4 p1230p3012q1n9d2m9u7_3 (join4 p1230p3012q1n9d2m9u8_3 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_5_6 : value p1230 p3012 1 9 2 (.live [0, 5, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_0 (join4 p1230p3012q1n10d1m1u8_0 (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_5_6 : value p1230 p3012 1 9 2 (.live [1, 5, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_1 (join4 p1230p3012q1n10d1m1u8_1 (join4 p1230p3012q1n10d1m1u9_1 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u2_5_6 : value p1230 p3012 1 9 2 (.live [2, 5, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1), (.live [8, 2] 1), (.live [9, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_2 (join4 p1230p3012q1n10d1m1u8_2 (join4 p1230p3012q1n10d1m1u9_2 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u3_5_6 : value p1230 p3012 1 9 2 (.live [3, 5, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 3] 1), (.live [8, 3] 1), (.live [9, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_3 (join4 p1230p3012q1n10d1m1u8_3 (join4 p1230p3012q1n10d1m1u9_3 doneSum4))))))))))
theorem p1230p3012q1n10d1m1u7_4 : value p1230 p3012 1 10 1 (.live [7, 4] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [7, 4] (by decide +kernel)
theorem p1230p3012q1n10d1m1u8_4 : value p1230 p3012 1 10 1 (.live [8, 4] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [8, 4] (by decide +kernel)
theorem p1230p3012q1n10d1m1u9_4 : value p1230 p3012 1 10 1 (.live [9, 4] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [9, 4] (by decide +kernel)
theorem p1230p3012q1n9d2m8u4_5_6 : value p1230 p3012 1 9 2 (.live [4, 5, 6] 8) = 33 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 4] 1), (.live [8, 4] 1), (.live [9, 4] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u7_4 (join4 p1230p3012q1n10d1m1u8_4 (join4 p1230p3012q1n10d1m1u9_4 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u7_4 : value p1230 p3012 1 9 2 (.live [7, 4] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [7, 4] (by decide +kernel)
theorem p1230p3012q1n9d2m9u8_4 : value p1230 p3012 1 9 2 (.live [8, 4] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [8, 4] (by decide +kernel)
theorem p1230p3012q1n8d3m12u4_5_6 : value p1230 p3012 1 8 3 (.live [4, 5, 6] 12) = 385 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 9), (.live [8, 4] 9)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_5_6 (join4 p1230p3012q1n9d2m8u1_5_6 (join4 p1230p3012q1n9d2m8u2_5_6 (join4 p1230p3012q1n9d2m8u3_5_6 (join4 p1230p3012q1n9d2m8u4_5_6 (join4 p1230p3012q1n9d2m8u5_4 (join4 p1230p3012q1n9d2m8u6_4 (join4 p1230p3012q1n9d2m9u7_4 (join4 p1230p3012q1n9d2m9u8_4 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_6 : value p1230 p3012 1 9 2 (.live [0, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_6 : value p1230 p3012 1 9 2 (.live [1, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u2_6 : value p1230 p3012 1 9 2 (.live [2, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u3_6 : value p1230 p3012 1 9 2 (.live [3, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u4_6 : value p1230 p3012 1 9 2 (.live [4, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n10d1m1u5_6_7 : value p1230 p3012 1 10 1 (.live [5, 6, 7] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [5, 6, 7] (by decide +kernel)
theorem p1230p3012q1n9d2m8u5_6_4 : value p1230 p3012 1 9 2 (.live [5, 6, 4] 8) = 11 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u5_6_7 (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n8d3m12u5_4 : value p1230 p3012 1 8 3 (.live [5, 4] 12) = 11 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6, 4] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_6 (join4 p1230p3012q1n9d2m8u1_6 (join4 p1230p3012q1n9d2m8u2_6 (join4 p1230p3012q1n9d2m8u3_6 (join4 p1230p3012q1n9d2m8u4_6 (join4 p1230p3012q1n9d2m8u5_6_4 (join4 p1230p3012q1n9d2m8u6_5 (join4 p1230p3012q1n9d2m8u7_5 (join4 p1230p3012q1n9d2m8u8_5 doneSum4)))))))))
end Races.Cert
