import Races30.History1230Part3
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p0123q1n9d2m8u5_8_1 : value p1230 p0123 1 9 2 (.live [5, 8, 1] 8) = 44 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 6, 9] 1), (.live [3, 6, 9] 1), (.live [4, 6, 9] 1), (.live [5, 6, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u2_6_9 (join4 p1230p0123q1n10d1m1u3_6_9 (join4 p1230p0123q1n10d1m1u4_6_9 (join4 p1230p0123q1n10d1m1u5_6_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n10d1m1u2_7_9 : value p1230 p0123 1 10 1 (.live [2, 7, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [2, 7, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u3_7_9 : value p1230 p0123 1 10 1 (.live [3, 7, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [3, 7, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u4_7_9 : value p1230 p0123 1 10 1 (.live [4, 7, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [4, 7, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u5_7_9 : value p1230 p0123 1 10 1 (.live [5, 7, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [5, 7, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u6_7_9 : value p1230 p0123 1 10 1 (.live [6, 7, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [6, 7, 9] (by decide +kernel)
theorem p1230p0123q1n9d2m8u6_8_1 : value p1230 p0123 1 9 2 (.live [6, 8, 1] 8) = 55 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 7, 9] 1), (.live [3, 7, 9] 1), (.live [4, 7, 9] 1), (.live [5, 7, 9] 1), (.live [6, 7, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u2_7_9 (join4 p1230p0123q1n10d1m1u3_7_9 (join4 p1230p0123q1n10d1m1u4_7_9 (join4 p1230p0123q1n10d1m1u5_7_9 (join4 p1230p0123q1n10d1m1u6_7_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n10d1m1u2_8_9 : value p1230 p0123 1 10 1 (.live [2, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [2, 8, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u3_8_9 : value p1230 p0123 1 10 1 (.live [3, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [3, 8, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u4_8_9 : value p1230 p0123 1 10 1 (.live [4, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [4, 8, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u5_8_9 : value p1230 p0123 1 10 1 (.live [5, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [5, 8, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u6_8_9 : value p1230 p0123 1 10 1 (.live [6, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [6, 8, 9] (by decide +kernel)
theorem p1230p0123q1n10d1m1u7_8_9 : value p1230 p0123 1 10 1 (.live [7, 8, 9] 1) = 11 :=
  forced_value p1230 p0123 1 10 1 1 [7, 8, 9] (by decide +kernel)
theorem p1230p0123q1n9d2m8u7_8_1 : value p1230 p0123 1 9 2 (.live [7, 8, 1] 8) = 66 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 8, 9] 1), (.live [3, 8, 9] 1), (.live [4, 8, 9] 1), (.live [5, 8, 9] 1), (.live [6, 8, 9] 1), (.live [7, 8, 9] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u2_8_9 (join4 p1230p0123q1n10d1m1u3_8_9 (join4 p1230p0123q1n10d1m1u4_8_9 (join4 p1230p0123q1n10d1m1u5_8_9 (join4 p1230p0123q1n10d1m1u6_8_9 (join4 p1230p0123q1n10d1m1u7_8_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u8_7 : value p1230 p0123 1 9 2 (.live [8, 7] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u7_1 : value p1230 p0123 1 8 3 (.live [7, 1] 12) = 231 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8, 1] 8), (.live [3, 8, 1] 8), (.live [4, 8, 1] 8), (.live [5, 8, 1] 8), (.live [6, 8, 1] 8), (.live [7, 8, 1] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_8 (join4 p1230p0123q1n9d2m8u1_8 (join4 p1230p0123q1n9d2m8u2_8_1 (join4 p1230p0123q1n9d2m8u3_8_1 (join4 p1230p0123q1n9d2m8u4_8_1 (join4 p1230p0123q1n9d2m8u5_8_1 (join4 p1230p0123q1n9d2m8u6_8_1 (join4 p1230p0123q1n9d2m8u7_8_1 (join4 p1230p0123q1n9d2m8u8_7 doneSum4)))))))))
theorem p1230p0123q1n7d4m14u1_2_3 : value p1230 p0123 1 7 4 (.live [1, 2, 3] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 13), (.live [1, 2, 3] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_3 (join4 p1230p0123q1n8d3m13u1_2_3 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n6d5m7u1_2_0 : value p1230 p0123 1 6 5 (.live [1, 2, 0] 7) = 50116 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 2, 3] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_2_3 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u2_1 : value p1230 p0123 1 6 5 (.live [2, 1] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u3_1 : value p1230 p0123 1 6 5 (.live [3, 1] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u4_1 : value p1230 p0123 1 6 5 (.live [4, 1] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u5_1 : value p1230 p0123 1 6 5 (.live [5, 1] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n5d6m3u1_0 : value p1230 p0123 1 5 6 (.live [1, 0] 3) = 327316 := by
  refine node p1230 p0123 (states := [(.live [0, 2] 7), (.live [1, 2, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n6d5m7u0_2 (join4 p1230p0123q1n6d5m7u1_2_0 (join4 p1230p0123q1n6d5m7u2_1 (join4 p1230p0123q1n6d5m7u3_1 (join4 p1230p0123q1n6d5m7u4_1 (join4 p1230p0123q1n6d5m7u5_1 doneSum4))))))
theorem p1230p0123q1n6d5m7u0_3 : value p1230 p0123 1 6 5 (.live [0, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_2_4 : value p1230 p0123 1 7 4 (.live [1, 2, 4] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 13), (.live [1, 2, 3] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_3 (join4 p1230p0123q1n8d3m13u1_2_3 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n6d5m7u1_3_0 : value p1230 p0123 1 6 5 (.live [1, 3, 0] 7) = 50116 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 2, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_2_4 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n8d3m13u0_2_4 : value p1230 p0123 1 8 3 (.live [0, 2, 4] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 2, 4] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_2_4 : value p1230 p0123 1 8 3 (.live [1, 2, 4] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 2, 4] (by decide +kernel)
theorem p1230p0123q1n7d4m14u1_3_4 : value p1230 p0123 1 7 4 (.live [1, 3, 4] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 13), (.live [1, 2, 4] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_4 (join4 p1230p0123q1n8d3m13u1_2_4 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_3_4 : value p1230 p0123 1 8 3 (.live [0, 3, 4] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 3, 4] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_3_4 : value p1230 p0123 1 8 3 (.live [1, 3, 4] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 3, 4] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_3_4 : value p1230 p0123 1 8 3 (.live [2, 3, 4] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 3, 4] (by decide +kernel)
theorem p1230p0123q1n9d2m8u2_4 : value p1230 p0123 1 9 2 (.live [2, 4] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u3_4_2 : value p1230 p0123 1 9 2 (.live [3, 4, 2] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_4_5 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u3_2 : value p1230 p0123 1 8 3 (.live [3, 2] 12) = 11 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_4 (join4 p1230p0123q1n9d2m8u1_4 (join4 p1230p0123q1n9d2m8u2_4 (join4 p1230p0123q1n9d2m8u3_4_2 (join4 p1230p0123q1n9d2m8u4_3 (join4 p1230p0123q1n9d2m8u5_3 (join4 p1230p0123q1n9d2m8u6_3 (join4 p1230p0123q1n9d2m8u7_3 (join4 p1230p0123q1n9d2m8u8_3 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u2_5 : value p1230 p0123 1 9 2 (.live [2, 5] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u3_5_2 : value p1230 p0123 1 9 2 (.live [3, 5, 2] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_4_6 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_5_2 : value p1230 p0123 1 9 2 (.live [4, 5, 2] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_5_6 (join4 p1230p0123q1n10d1m1u4_5_6 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u4_2 : value p1230 p0123 1 8 3 (.live [4, 2] 12) = 33 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_5 (join4 p1230p0123q1n9d2m8u1_5 (join4 p1230p0123q1n9d2m8u2_5 (join4 p1230p0123q1n9d2m8u3_5_2 (join4 p1230p0123q1n9d2m8u4_5_2 (join4 p1230p0123q1n9d2m8u5_4 (join4 p1230p0123q1n9d2m8u6_4 (join4 p1230p0123q1n9d2m8u7_4 (join4 p1230p0123q1n9d2m8u8_4 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u2_6 : value p1230 p0123 1 9 2 (.live [2, 6] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u3_6_2 : value p1230 p0123 1 9 2 (.live [3, 6, 2] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_4_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_6_2 : value p1230 p0123 1 9 2 (.live [4, 6, 2] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_5_7 (join4 p1230p0123q1n10d1m1u4_5_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_6_2 : value p1230 p0123 1 9 2 (.live [5, 6, 2] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_6_7 (join4 p1230p0123q1n10d1m1u4_6_7 (join4 p1230p0123q1n10d1m1u5_6_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u5_2 : value p1230 p0123 1 8 3 (.live [5, 2] 12) = 66 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_6 (join4 p1230p0123q1n9d2m8u1_6 (join4 p1230p0123q1n9d2m8u2_6 (join4 p1230p0123q1n9d2m8u3_6_2 (join4 p1230p0123q1n9d2m8u4_6_2 (join4 p1230p0123q1n9d2m8u5_6_2 (join4 p1230p0123q1n9d2m8u6_5 (join4 p1230p0123q1n9d2m8u7_5 (join4 p1230p0123q1n9d2m8u8_5 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u2_7 : value p1230 p0123 1 9 2 (.live [2, 7] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u3_7_2 : value p1230 p0123 1 9 2 (.live [3, 7, 2] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_4_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_7_2 : value p1230 p0123 1 9 2 (.live [4, 7, 2] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_5_8 (join4 p1230p0123q1n10d1m1u4_5_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_7_2 : value p1230 p0123 1 9 2 (.live [5, 7, 2] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_6_8 (join4 p1230p0123q1n10d1m1u4_6_8 (join4 p1230p0123q1n10d1m1u5_6_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_7_2 : value p1230 p0123 1 9 2 (.live [6, 7, 2] 8) = 44 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_7_8 (join4 p1230p0123q1n10d1m1u4_7_8 (join4 p1230p0123q1n10d1m1u5_7_8 (join4 p1230p0123q1n10d1m1u6_7_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u6_2 : value p1230 p0123 1 8 3 (.live [6, 2] 12) = 110 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_7 (join4 p1230p0123q1n9d2m8u1_7 (join4 p1230p0123q1n9d2m8u2_7 (join4 p1230p0123q1n9d2m8u3_7_2 (join4 p1230p0123q1n9d2m8u4_7_2 (join4 p1230p0123q1n9d2m8u5_7_2 (join4 p1230p0123q1n9d2m8u6_7_2 (join4 p1230p0123q1n9d2m8u7_6 (join4 p1230p0123q1n9d2m8u8_6 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u2_8 : value p1230 p0123 1 9 2 (.live [2, 8] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u3_8_2 : value p1230 p0123 1 9 2 (.live [3, 8, 2] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 4, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_4_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_8_2 : value p1230 p0123 1 9 2 (.live [4, 8, 2] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 5, 9] 1), (.live [4, 5, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_5_9 (join4 p1230p0123q1n10d1m1u4_5_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_8_2 : value p1230 p0123 1 9 2 (.live [5, 8, 2] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 6, 9] 1), (.live [4, 6, 9] 1), (.live [5, 6, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_6_9 (join4 p1230p0123q1n10d1m1u4_6_9 (join4 p1230p0123q1n10d1m1u5_6_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_8_2 : value p1230 p0123 1 9 2 (.live [6, 8, 2] 8) = 44 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 7, 9] 1), (.live [4, 7, 9] 1), (.live [5, 7, 9] 1), (.live [6, 7, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_7_9 (join4 p1230p0123q1n10d1m1u4_7_9 (join4 p1230p0123q1n10d1m1u5_7_9 (join4 p1230p0123q1n10d1m1u6_7_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u7_8_2 : value p1230 p0123 1 9 2 (.live [7, 8, 2] 8) = 55 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, (.live [3, 8, 9] 1), (.live [4, 8, 9] 1), (.live [5, 8, 9] 1), (.live [6, 8, 9] 1), (.live [7, 8, 9] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u3_8_9 (join4 p1230p0123q1n10d1m1u4_8_9 (join4 p1230p0123q1n10d1m1u5_8_9 (join4 p1230p0123q1n10d1m1u6_8_9 (join4 p1230p0123q1n10d1m1u7_8_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u7_2 : value p1230 p0123 1 8 3 (.live [7, 2] 12) = 165 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8, 2] 8), (.live [4, 8, 2] 8), (.live [5, 8, 2] 8), (.live [6, 8, 2] 8), (.live [7, 8, 2] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_8 (join4 p1230p0123q1n9d2m8u1_8 (join4 p1230p0123q1n9d2m8u2_8 (join4 p1230p0123q1n9d2m8u3_8_2 (join4 p1230p0123q1n9d2m8u4_8_2 (join4 p1230p0123q1n9d2m8u5_8_2 (join4 p1230p0123q1n9d2m8u6_8_2 (join4 p1230p0123q1n9d2m8u7_8_2 (join4 p1230p0123q1n9d2m8u8_7 doneSum4)))))))))
theorem p1230p0123q1n7d4m14u2_3_4 : value p1230 p0123 1 7 4 (.live [2, 3, 4] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_4 (join4 p1230p0123q1n8d3m13u1_3_4 (join4 p1230p0123q1n8d3m13u2_3_4 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n6d5m7u2_3_0 : value p1230 p0123 1 6 5 (.live [2, 3, 0] 7) = 45551 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 3, 4] 14), (.live [2, 3, 4] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_3_4 (join4 p1230p0123q1n7d4m14u2_3_4 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u3_2 : value p1230 p0123 1 6 5 (.live [3, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u4_2 : value p1230 p0123 1 6 5 (.live [4, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u5_2 : value p1230 p0123 1 6 5 (.live [5, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n5d6m3u2_0 : value p1230 p0123 1 5 6 (.live [2, 0] 3) = 317427 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n6d5m7u0_3 (join4 p1230p0123q1n6d5m7u1_3_0 (join4 p1230p0123q1n6d5m7u2_3_0 (join4 p1230p0123q1n6d5m7u3_2 (join4 p1230p0123q1n6d5m7u4_2 (join4 p1230p0123q1n6d5m7u5_2 doneSum4))))))
theorem p1230p0123q1n6d5m7u0_4 : value p1230 p0123 1 6 5 (.live [0, 4] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_2_5 : value p1230 p0123 1 7 4 (.live [1, 2, 5] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 13), (.live [1, 2, 3] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_3 (join4 p1230p0123q1n8d3m13u1_2_3 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n6d5m7u1_4_0 : value p1230 p0123 1 6 5 (.live [1, 4, 0] 7) = 50116 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 2, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_2_5 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_3_5 : value p1230 p0123 1 7 4 (.live [1, 3, 5] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 13), (.live [1, 2, 4] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_4 (join4 p1230p0123q1n8d3m13u1_2_4 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n7d4m14u2_3_5 : value p1230 p0123 1 7 4 (.live [2, 3, 5] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_4 (join4 p1230p0123q1n8d3m13u1_3_4 (join4 p1230p0123q1n8d3m13u2_3_4 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n6d5m7u2_4_0 : value p1230 p0123 1 6 5 (.live [2, 4, 0] 7) = 45551 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 3, 5] 14), (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_3_5 (join4 p1230p0123q1n7d4m14u2_3_5 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n8d3m13u0_2_5 : value p1230 p0123 1 8 3 (.live [0, 2, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 2, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_2_5 : value p1230 p0123 1 8 3 (.live [1, 2, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 2, 5] (by decide +kernel)
theorem p1230p0123q1n7d4m14u1_4_5 : value p1230 p0123 1 7 4 (.live [1, 4, 5] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 13), (.live [1, 2, 5] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_5 (join4 p1230p0123q1n8d3m13u1_2_5 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_3_5 : value p1230 p0123 1 8 3 (.live [0, 3, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 3, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_3_5 : value p1230 p0123 1 8 3 (.live [1, 3, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 3, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_3_5 : value p1230 p0123 1 8 3 (.live [2, 3, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 3, 5] (by decide +kernel)
theorem p1230p0123q1n7d4m14u2_4_5 : value p1230 p0123 1 7 4 (.live [2, 4, 5] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 13), (.live [1, 3, 5] 13), (.live [2, 3, 5] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_5 (join4 p1230p0123q1n8d3m13u1_3_5 (join4 p1230p0123q1n8d3m13u2_3_5 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_4_5 : value p1230 p0123 1 8 3 (.live [0, 4, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 4, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_4_5 : value p1230 p0123 1 8 3 (.live [1, 4, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 4, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_4_5 : value p1230 p0123 1 8 3 (.live [2, 4, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 4, 5] (by decide +kernel)
theorem p1230p0123q1n8d3m13u3_4_5 : value p1230 p0123 1 8 3 (.live [3, 4, 5] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [3, 4, 5] (by decide +kernel)
theorem p1230p0123q1n9d2m8u3_5 : value p1230 p0123 1 9 2 (.live [3, 5] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_5_3 : value p1230 p0123 1 9 2 (.live [4, 5, 3] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_5_6 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u4_3 : value p1230 p0123 1 8 3 (.live [4, 3] 12) = 11 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5, 3] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_5 (join4 p1230p0123q1n9d2m8u1_5 (join4 p1230p0123q1n9d2m8u2_5 (join4 p1230p0123q1n9d2m8u3_5 (join4 p1230p0123q1n9d2m8u4_5_3 (join4 p1230p0123q1n9d2m8u5_4 (join4 p1230p0123q1n9d2m8u6_4 (join4 p1230p0123q1n9d2m8u7_4 (join4 p1230p0123q1n9d2m8u8_4 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u3_6 : value p1230 p0123 1 9 2 (.live [3, 6] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_6_3 : value p1230 p0123 1 9 2 (.live [4, 6, 3] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_5_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_6_3 : value p1230 p0123 1 9 2 (.live [5, 6, 3] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_6_7 (join4 p1230p0123q1n10d1m1u5_6_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u5_3 : value p1230 p0123 1 8 3 (.live [5, 3] 12) = 33 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6, 3] 8), (.live [5, 6, 3] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_6 (join4 p1230p0123q1n9d2m8u1_6 (join4 p1230p0123q1n9d2m8u2_6 (join4 p1230p0123q1n9d2m8u3_6 (join4 p1230p0123q1n9d2m8u4_6_3 (join4 p1230p0123q1n9d2m8u5_6_3 (join4 p1230p0123q1n9d2m8u6_5 (join4 p1230p0123q1n9d2m8u7_5 (join4 p1230p0123q1n9d2m8u8_5 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u3_7 : value p1230 p0123 1 9 2 (.live [3, 7] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_7_3 : value p1230 p0123 1 9 2 (.live [4, 7, 3] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_5_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_7_3 : value p1230 p0123 1 9 2 (.live [5, 7, 3] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_6_8 (join4 p1230p0123q1n10d1m1u5_6_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_7_3 : value p1230 p0123 1 9 2 (.live [6, 7, 3] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_7_8 (join4 p1230p0123q1n10d1m1u5_7_8 (join4 p1230p0123q1n10d1m1u6_7_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u6_3 : value p1230 p0123 1 8 3 (.live [6, 3] 12) = 66 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7, 3] 8), (.live [5, 7, 3] 8), (.live [6, 7, 3] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_7 (join4 p1230p0123q1n9d2m8u1_7 (join4 p1230p0123q1n9d2m8u2_7 (join4 p1230p0123q1n9d2m8u3_7 (join4 p1230p0123q1n9d2m8u4_7_3 (join4 p1230p0123q1n9d2m8u5_7_3 (join4 p1230p0123q1n9d2m8u6_7_3 (join4 p1230p0123q1n9d2m8u7_6 (join4 p1230p0123q1n9d2m8u8_6 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u3_8 : value p1230 p0123 1 9 2 (.live [3, 8] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u4_8_3 : value p1230 p0123 1 9 2 (.live [4, 8, 3] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 5, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_5_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_8_3 : value p1230 p0123 1 9 2 (.live [5, 8, 3] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 9] 1), (.live [5, 6, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_6_9 (join4 p1230p0123q1n10d1m1u5_6_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_8_3 : value p1230 p0123 1 9 2 (.live [6, 8, 3] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 7, 9] 1), (.live [5, 7, 9] 1), (.live [6, 7, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_7_9 (join4 p1230p0123q1n10d1m1u5_7_9 (join4 p1230p0123q1n10d1m1u6_7_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u7_8_3 : value p1230 p0123 1 9 2 (.live [7, 8, 3] 8) = 44 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, (.live [4, 8, 9] 1), (.live [5, 8, 9] 1), (.live [6, 8, 9] 1), (.live [7, 8, 9] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u4_8_9 (join4 p1230p0123q1n10d1m1u5_8_9 (join4 p1230p0123q1n10d1m1u6_8_9 (join4 p1230p0123q1n10d1m1u7_8_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u7_3 : value p1230 p0123 1 8 3 (.live [7, 3] 12) = 110 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8, 3] 8), (.live [5, 8, 3] 8), (.live [6, 8, 3] 8), (.live [7, 8, 3] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_8 (join4 p1230p0123q1n9d2m8u1_8 (join4 p1230p0123q1n9d2m8u2_8 (join4 p1230p0123q1n9d2m8u3_8 (join4 p1230p0123q1n9d2m8u4_8_3 (join4 p1230p0123q1n9d2m8u5_8_3 (join4 p1230p0123q1n9d2m8u6_8_3 (join4 p1230p0123q1n9d2m8u7_8_3 (join4 p1230p0123q1n9d2m8u8_7 doneSum4)))))))))
theorem p1230p0123q1n7d4m14u3_4_5 : value p1230 p0123 1 7 4 (.live [3, 4, 5] 14) = 4180 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 13), (.live [1, 4, 5] 13), (.live [2, 4, 5] 13), (.live [3, 4, 5] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_4_5 (join4 p1230p0123q1n8d3m13u1_4_5 (join4 p1230p0123q1n8d3m13u2_4_5 (join4 p1230p0123q1n8d3m13u3_4_5 (join4 p1230p0123q1n8d3m12u4_3 (join4 p1230p0123q1n8d3m12u5_3 (join4 p1230p0123q1n8d3m12u6_3 (join4 p1230p0123q1n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q1n6d5m7u3_4_0 : value p1230 p0123 1 6 5 (.live [3, 4, 0] 7) = 41811 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 4, 5] 14), (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_4_5 (join4 p1230p0123q1n7d4m14u2_4_5 (join4 p1230p0123q1n7d4m14u3_4_5 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u4_3 : value p1230 p0123 1 6 5 (.live [4, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u5_3 : value p1230 p0123 1 6 5 (.live [5, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n5d6m3u3_0 : value p1230 p0123 1 5 6 (.live [3, 0] 3) = 303798 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n6d5m7u0_4 (join4 p1230p0123q1n6d5m7u1_4_0 (join4 p1230p0123q1n6d5m7u2_4_0 (join4 p1230p0123q1n6d5m7u3_4_0 (join4 p1230p0123q1n6d5m7u4_3 (join4 p1230p0123q1n6d5m7u5_3 doneSum4))))))
theorem p1230p0123q1n6d5m7u0_5 : value p1230 p0123 1 6 5 (.live [0, 5] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_2_6 : value p1230 p0123 1 7 4 (.live [1, 2, 6] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 13), (.live [1, 2, 3] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_3 (join4 p1230p0123q1n8d3m13u1_2_3 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n6d5m7u1_5_0 : value p1230 p0123 1 6 5 (.live [1, 5, 0] 7) = 50116 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 2, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_2_6 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_3_6 : value p1230 p0123 1 7 4 (.live [1, 3, 6] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 13), (.live [1, 2, 4] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_4 (join4 p1230p0123q1n8d3m13u1_2_4 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n7d4m14u2_3_6 : value p1230 p0123 1 7 4 (.live [2, 3, 6] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_4 (join4 p1230p0123q1n8d3m13u1_3_4 (join4 p1230p0123q1n8d3m13u2_3_4 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n6d5m7u2_5_0 : value p1230 p0123 1 6 5 (.live [2, 5, 0] 7) = 45551 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 3, 6] 14), (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_3_6 (join4 p1230p0123q1n7d4m14u2_3_6 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n7d4m14u1_4_6 : value p1230 p0123 1 7 4 (.live [1, 4, 6] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 13), (.live [1, 2, 5] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_5 (join4 p1230p0123q1n8d3m13u1_2_5 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n7d4m14u2_4_6 : value p1230 p0123 1 7 4 (.live [2, 4, 6] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 13), (.live [1, 3, 5] 13), (.live [2, 3, 5] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_5 (join4 p1230p0123q1n8d3m13u1_3_5 (join4 p1230p0123q1n8d3m13u2_3_5 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n7d4m14u3_4_6 : value p1230 p0123 1 7 4 (.live [3, 4, 6] 14) = 4180 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 13), (.live [1, 4, 5] 13), (.live [2, 4, 5] 13), (.live [3, 4, 5] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_4_5 (join4 p1230p0123q1n8d3m13u1_4_5 (join4 p1230p0123q1n8d3m13u2_4_5 (join4 p1230p0123q1n8d3m13u3_4_5 (join4 p1230p0123q1n8d3m12u4_3 (join4 p1230p0123q1n8d3m12u5_3 (join4 p1230p0123q1n8d3m12u6_3 (join4 p1230p0123q1n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q1n6d5m7u3_5_0 : value p1230 p0123 1 6 5 (.live [3, 5, 0] 7) = 41811 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 4, 6] 14), (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_4_6 (join4 p1230p0123q1n7d4m14u2_4_6 (join4 p1230p0123q1n7d4m14u3_4_6 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n8d3m13u0_2_6 : value p1230 p0123 1 8 3 (.live [0, 2, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 2, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_2_6 : value p1230 p0123 1 8 3 (.live [1, 2, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 2, 6] (by decide +kernel)
theorem p1230p0123q1n7d4m14u1_5_6 : value p1230 p0123 1 7 4 (.live [1, 5, 6] 14) = 2596 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 6] 13), (.live [1, 2, 6] 13), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_2_6 (join4 p1230p0123q1n8d3m13u1_2_6 (join4 p1230p0123q1n8d3m12u2_1 (join4 p1230p0123q1n8d3m12u3_1 (join4 p1230p0123q1n8d3m12u4_1 (join4 p1230p0123q1n8d3m12u5_1 (join4 p1230p0123q1n8d3m12u6_1 (join4 p1230p0123q1n8d3m12u7_1 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_3_6 : value p1230 p0123 1 8 3 (.live [0, 3, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 3, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_3_6 : value p1230 p0123 1 8 3 (.live [1, 3, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 3, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_3_6 : value p1230 p0123 1 8 3 (.live [2, 3, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 3, 6] (by decide +kernel)
theorem p1230p0123q1n7d4m14u2_5_6 : value p1230 p0123 1 7 4 (.live [2, 5, 6] 14) = 3355 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 6] 13), (.live [1, 3, 6] 13), (.live [2, 3, 6] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_3_6 (join4 p1230p0123q1n8d3m13u1_3_6 (join4 p1230p0123q1n8d3m13u2_3_6 (join4 p1230p0123q1n8d3m12u3_2 (join4 p1230p0123q1n8d3m12u4_2 (join4 p1230p0123q1n8d3m12u5_2 (join4 p1230p0123q1n8d3m12u6_2 (join4 p1230p0123q1n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_4_6 : value p1230 p0123 1 8 3 (.live [0, 4, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 4, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_4_6 : value p1230 p0123 1 8 3 (.live [1, 4, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 4, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_4_6 : value p1230 p0123 1 8 3 (.live [2, 4, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 4, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u3_4_6 : value p1230 p0123 1 8 3 (.live [3, 4, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [3, 4, 6] (by decide +kernel)
theorem p1230p0123q1n7d4m14u3_5_6 : value p1230 p0123 1 7 4 (.live [3, 5, 6] 14) = 4180 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 6] 13), (.live [1, 4, 6] 13), (.live [2, 4, 6] 13), (.live [3, 4, 6] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_4_6 (join4 p1230p0123q1n8d3m13u1_4_6 (join4 p1230p0123q1n8d3m13u2_4_6 (join4 p1230p0123q1n8d3m13u3_4_6 (join4 p1230p0123q1n8d3m12u4_3 (join4 p1230p0123q1n8d3m12u5_3 (join4 p1230p0123q1n8d3m12u6_3 (join4 p1230p0123q1n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q1n8d3m13u0_5_6 : value p1230 p0123 1 8 3 (.live [0, 5, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [0, 5, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u1_5_6 : value p1230 p0123 1 8 3 (.live [1, 5, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [1, 5, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u2_5_6 : value p1230 p0123 1 8 3 (.live [2, 5, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [2, 5, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u3_5_6 : value p1230 p0123 1 8 3 (.live [3, 5, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [3, 5, 6] (by decide +kernel)
theorem p1230p0123q1n8d3m13u4_5_6 : value p1230 p0123 1 8 3 (.live [4, 5, 6] 13) = 990 :=
  forced_value p1230 p0123 1 8 3 13 [4, 5, 6] (by decide +kernel)
theorem p1230p0123q1n9d2m8u4_6 : value p1230 p0123 1 9 2 (.live [4, 6] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_6_4 : value p1230 p0123 1 9 2 (.live [5, 6, 4] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_6_7 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u5_4 : value p1230 p0123 1 8 3 (.live [5, 4] 12) = 11 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6, 4] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_6 (join4 p1230p0123q1n9d2m8u1_6 (join4 p1230p0123q1n9d2m8u2_6 (join4 p1230p0123q1n9d2m8u3_6 (join4 p1230p0123q1n9d2m8u4_6 (join4 p1230p0123q1n9d2m8u5_6_4 (join4 p1230p0123q1n9d2m8u6_5 (join4 p1230p0123q1n9d2m8u7_5 (join4 p1230p0123q1n9d2m8u8_5 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u4_7 : value p1230 p0123 1 9 2 (.live [4, 7] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_7_4 : value p1230 p0123 1 9 2 (.live [5, 7, 4] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_6_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_7_4 : value p1230 p0123 1 9 2 (.live [6, 7, 4] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_7_8 (join4 p1230p0123q1n10d1m1u6_7_8 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u6_4 : value p1230 p0123 1 8 3 (.live [6, 4] 12) = 33 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7, 4] 8), (.live [6, 7, 4] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_7 (join4 p1230p0123q1n9d2m8u1_7 (join4 p1230p0123q1n9d2m8u2_7 (join4 p1230p0123q1n9d2m8u3_7 (join4 p1230p0123q1n9d2m8u4_7 (join4 p1230p0123q1n9d2m8u5_7_4 (join4 p1230p0123q1n9d2m8u6_7_4 (join4 p1230p0123q1n9d2m8u7_6 (join4 p1230p0123q1n9d2m8u8_6 doneSum4)))))))))
theorem p1230p0123q1n9d2m8u4_8 : value p1230 p0123 1 9 2 (.live [4, 8] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u5_8_4 : value p1230 p0123 1 9 2 (.live [5, 8, 4] 8) = 11 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_6_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u6_8_4 : value p1230 p0123 1 9 2 (.live [6, 8, 4] 8) = 22 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 9] 1), (.live [6, 7, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_7_9 (join4 p1230p0123q1n10d1m1u6_7_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n9d2m8u7_8_4 : value p1230 p0123 1 9 2 (.live [7, 8, 4] 8) = 33 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 8, 9] 1), (.live [6, 8, 9] 1), (.live [7, 8, 9] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) (join4 p1230p0123q1n10d1m1u5_8_9 (join4 p1230p0123q1n10d1m1u6_8_9 (join4 p1230p0123q1n10d1m1u7_8_9 (join4 (dead p1230 p0123 1 10 1) (join4 (dead p1230 p0123 1 10 1) doneSum4))))))))))
theorem p1230p0123q1n8d3m12u7_4 : value p1230 p0123 1 8 3 (.live [7, 4] 12) = 66 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8] 8), (.live [5, 8, 4] 8), (.live [6, 8, 4] 8), (.live [7, 8, 4] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n9d2m8u0_8 (join4 p1230p0123q1n9d2m8u1_8 (join4 p1230p0123q1n9d2m8u2_8 (join4 p1230p0123q1n9d2m8u3_8 (join4 p1230p0123q1n9d2m8u4_8 (join4 p1230p0123q1n9d2m8u5_8_4 (join4 p1230p0123q1n9d2m8u6_8_4 (join4 p1230p0123q1n9d2m8u7_8_4 (join4 p1230p0123q1n9d2m8u8_7 doneSum4)))))))))
theorem p1230p0123q1n7d4m14u4_5_6 : value p1230 p0123 1 7 4 (.live [4, 5, 6] 14) = 5060 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 13), (.live [1, 5, 6] 13), (.live [2, 5, 6] 13), (.live [3, 5, 6] 13), (.live [4, 5, 6] 13), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m13u0_5_6 (join4 p1230p0123q1n8d3m13u1_5_6 (join4 p1230p0123q1n8d3m13u2_5_6 (join4 p1230p0123q1n8d3m13u3_5_6 (join4 p1230p0123q1n8d3m13u4_5_6 (join4 p1230p0123q1n8d3m12u5_4 (join4 p1230p0123q1n8d3m12u6_4 (join4 p1230p0123q1n8d3m12u7_4 doneSum4))))))))
theorem p1230p0123q1n6d5m7u4_5_0 : value p1230 p0123 1 6 5 (.live [4, 5, 0] 7) = 38951 := by
  refine node p1230 p0123 (states := [.full, (.live [1, 5, 6] 14), (.live [2, 5, 6] 14), (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 p1230p0123q1n7d4m14u1_5_6 (join4 p1230p0123q1n7d4m14u2_5_6 (join4 p1230p0123q1n7d4m14u3_5_6 (join4 p1230p0123q1n7d4m14u4_5_6 (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n6d5m7u5_4 : value p1230 p0123 1 6 5 (.live [5, 4] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) (join4 (full p1230 p0123 1 7 4) doneSum4)))))))
theorem p1230p0123q1n5d6m3u4_0 : value p1230 p0123 1 5 6 (.live [4, 0] 3) = 287309 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n6d5m7u0_5 (join4 p1230p0123q1n6d5m7u1_5_0 (join4 p1230p0123q1n6d5m7u2_5_0 (join4 p1230p0123q1n6d5m7u3_5_0 (join4 p1230p0123q1n6d5m7u4_5_0 (join4 p1230p0123q1n6d5m7u5_4 doneSum4))))))
theorem p1230p0123q1n4d7m1u0_1_2 : value p1230 p0123 1 4 7 (.live [0, 1, 2] 1) = 1271490 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n5d6m2u0_1_2 (join4 p1230p0123q1n5d6m3u1_0 (join4 p1230p0123q1n5d6m3u2_0 (join4 p1230p0123q1n5d6m3u3_0 (join4 p1230p0123q1n5d6m3u4_0 doneSum4)))))
theorem p1230p0123p0123q1r7 : (dpRun 4 p1230 p0123 p0123 7).2 = 1271490 := by
  exact high_end p1230 p0123 p0123 7 (u := [0, 1, 2]) (by decide) (by decide +kernel) p1230p0123q1n4d7m1u0_1_2
theorem p1230p1023q0n7d3m14u1_0 : value p1230 p1023 0 7 3 (.live [1, 0] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [1, 0] (by decide +kernel)
theorem p1230p1023q0n6d4m7u0_1_3 : value p1230 p1023 0 6 4 (.live [0, 1, 3] 7) = 4320 := by
  refine node p1230 p1023 (states := [.full, (.live [1, 0] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u1_0 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u1_0 : value p1230 p1023 0 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u2_0 : value p1230 p1023 0 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u3_0 : value p1230 p1023 0 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u4_0 : value p1230 p1023 0 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u5_0 : value p1230 p1023 0 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n5d5m3u0_2 : value p1230 p1023 0 5 5 (.live [0, 2] 3) = 29520 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n6d4m7u0_1_3 (join4 p1230p1023q0n6d4m7u1_0 (join4 p1230p1023q0n6d4m7u2_0 (join4 p1230p1023q0n6d4m7u3_0 (join4 p1230p1023q0n6d4m7u4_0 (join4 p1230p1023q0n6d4m7u5_0 doneSum4))))))
theorem p1230p1023q0n7d3m14u2_0 : value p1230 p1023 0 7 3 (.live [2, 0] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 0] (by decide +kernel)
theorem p1230p1023q0n6d4m7u0_2_3 : value p1230 p1023 0 6 4 (.live [0, 2, 3] 7) = 3600 := by
  refine node p1230 p1023 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u1_0 (join4 p1230p1023q0n7d3m14u2_0 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m6u1_2_3 : value p1230 p1023 0 6 4 (.live [1, 2, 3] 6) = 0 :=
  forced_value p1230 p1023 0 6 4 6 [1, 2, 3] (by decide +kernel)
theorem p1230p1023q0n6d4m7u2_1 : value p1230 p1023 0 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
end Races.Cert
