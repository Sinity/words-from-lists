import Races30.History1230Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p1023q1n7d3m8u1_6 : value p1230 p1023 1 7 3 (.live [1, 6] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u2_6 : value p1230 p1023 1 7 3 (.live [2, 6] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_4_7 : value p1230 p1023 1 8 2 (.live [3, 4, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 4, 7] (by decide +kernel)
theorem p1230p1023q1n7d3m8u3_6_2 : value p1230 p1023 1 7 3 (.live [3, 6, 2] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_4_7 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_5_7 : value p1230 p1023 1 8 2 (.live [3, 5, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 5, 7] (by decide +kernel)
theorem p1230p1023q1n8d2m1u4_5_7 : value p1230 p1023 1 8 2 (.live [4, 5, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [4, 5, 7] (by decide +kernel)
theorem p1230p1023q1n7d3m8u4_6_2 : value p1230 p1023 1 7 3 (.live [4, 6, 2] 8) = 180 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_5_7 (join4 p1230p1023q1n8d2m1u4_5_7 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_6_7 : value p1230 p1023 1 8 2 (.live [3, 6, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 6, 7] (by decide +kernel)
theorem p1230p1023q1n8d2m1u4_6_7 : value p1230 p1023 1 8 2 (.live [4, 6, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [4, 6, 7] (by decide +kernel)
theorem p1230p1023q1n8d2m1u5_6_7 : value p1230 p1023 1 8 2 (.live [5, 6, 7] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [5, 6, 7] (by decide +kernel)
theorem p1230p1023q1n7d3m8u5_6_2 : value p1230 p1023 1 7 3 (.live [5, 6, 2] 8) = 270 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_6_7 (join4 p1230p1023q1n8d2m1u4_6_7 (join4 p1230p1023q1n8d2m1u5_6_7 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_5 : value p1230 p1023 1 7 3 (.live [6, 5] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u5_2 : value p1230 p1023 1 6 4 (.live [5, 2] 4) = 540 := by
  refine node p1230 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_6 (join4 p1230p1023q1n7d3m8u1_6 (join4 p1230p1023q1n7d3m8u2_6 (join4 p1230p1023q1n7d3m8u3_6_2 (join4 p1230p1023q1n7d3m8u4_6_2 (join4 p1230p1023q1n7d3m8u5_6_2 (join4 p1230p1023q1n7d3m8u6_5 doneSum4)))))))
theorem p1230p1023q1n5d5m2u2_1 : value p1230 p1023 1 5 5 (.live [2, 1] 2) = 1800 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3, 1] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n6d4m4u0_3 (join4 p1230p1023q1n6d4m4u1_3 (join4 p1230p1023q1n6d4m4u2_3_1 (join4 p1230p1023q1n6d4m4u3_2 (join4 p1230p1023q1n6d4m4u4_2 (join4 p1230p1023q1n6d4m4u5_2 doneSum4))))))
theorem p1230p1023q1n6d4m7u0_4 : value p1230 p1023 1 6 4 (.live [0, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u1_4 : value p1230 p1023 1 6 4 (.live [1, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n9d1m9u1_0 : value p1230 p1023 1 9 1 (.live [1, 0] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [1, 0] (by decide +kernel)
theorem p1230p1023q1n9d1m9u2_0 : value p1230 p1023 1 9 1 (.live [2, 0] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [2, 0] (by decide +kernel)
theorem p1230p1023q1n9d1m9u3_0 : value p1230 p1023 1 9 1 (.live [3, 0] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [3, 0] (by decide +kernel)
theorem p1230p1023q1n8d2m12u0_3_4 : value p1230 p1023 1 8 2 (.live [0, 3, 4] 12) = 31 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_4 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m8u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n9d1m9u2_1 : value p1230 p1023 1 9 1 (.live [2, 1] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [2, 1] (by decide +kernel)
theorem p1230p1023q1n9d1m9u3_1 : value p1230 p1023 1 9 1 (.live [3, 1] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [3, 1] (by decide +kernel)
theorem p1230p1023q1n8d2m12u1_3_4 : value p1230 p1023 1 8 2 (.live [1, 3, 4] 12) = 23 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_4 (join4 p1230p1023q1n9d1m8u1_2_4 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m8u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_3_4 : value p1230 p1023 1 9 1 (.live [2, 3, 4] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u3_2 : value p1230 p1023 1 9 1 (.live [3, 2] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [3, 2] (by decide +kernel)
theorem p1230p1023q1n8d2m12u2_3_4 : value p1230 p1023 1 8 2 (.live [2, 3, 4] 12) = 16 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 9), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_4 (join4 p1230p1023q1n9d1m8u1_3_4 (join4 p1230p1023q1n9d1m8u2_3_4 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m8u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u3_2 : value p1230 p1023 1 8 2 (.live [3, 2] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [3, 2] (by decide +kernel)
theorem p1230p1023q1n7d3m14u2_3_5 : value p1230 p1023 1 7 3 (.live [2, 3, 5] 14) = 194 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 13), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3_4 (join4 p1230p1023q1n8d2m12u1_3_4 (join4 p1230p1023q1n8d2m12u2_3_4 (join4 p1230p1023q1n8d2m13u3_2 (join4 p1230p1023q1n8d2m12u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n6d4m7u2_4_1 : value p1230 p1023 1 6 4 (.live [2, 4, 1] 7) = 4514 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_3_5 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n8d2m12u0_3_5 : value p1230 p1023 1 8 2 (.live [0, 3, 5] 12) = 31 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_4 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m8u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u1_3_5 : value p1230 p1023 1 8 2 (.live [1, 3, 5] 12) = 23 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_4 (join4 p1230p1023q1n9d1m8u1_2_4 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m8u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u2_3_5 : value p1230 p1023 1 8 2 (.live [2, 3, 5] 12) = 16 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 9), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_4 (join4 p1230p1023q1n9d1m8u1_3_4 (join4 p1230p1023q1n9d1m8u2_3_4 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m8u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u4_2 : value p1230 p1023 1 8 2 (.live [4, 2] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [4, 2] (by decide +kernel)
theorem p1230p1023q1n7d3m14u2_4_5 : value p1230 p1023 1 7 3 (.live [2, 4, 5] 14) = 281 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 5] 12), (.live [1, 3, 5] 12), (.live [2, 3, 5] 12), (.live [3, 2] 13), (.live [4, 2] 13), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3_5 (join4 p1230p1023q1n8d2m12u1_3_5 (join4 p1230p1023q1n8d2m12u2_3_5 (join4 p1230p1023q1n8d2m13u3_2 (join4 p1230p1023q1n8d2m13u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n9d1m8u0_1_5 : value p1230 p1023 1 9 1 (.live [0, 1, 5] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u4_0 : value p1230 p1023 1 9 1 (.live [4, 0] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [4, 0] (by decide +kernel)
theorem p1230p1023q1n8d2m12u0_4_5 : value p1230 p1023 1 8 2 (.live [0, 4, 5] 12) = 41 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_5 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m9u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_2_5 : value p1230 p1023 1 9 1 (.live [0, 2, 5] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_2_5 : value p1230 p1023 1 9 1 (.live [1, 2, 5] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u4_1 : value p1230 p1023 1 9 1 (.live [4, 1] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [4, 1] (by decide +kernel)
theorem p1230p1023q1n8d2m12u1_4_5 : value p1230 p1023 1 8 2 (.live [1, 4, 5] 12) = 33 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 9), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_5 (join4 p1230p1023q1n9d1m8u1_2_5 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m9u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_3_5 : value p1230 p1023 1 9 1 (.live [0, 3, 5] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_3_5 : value p1230 p1023 1 9 1 (.live [1, 3, 5] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u2_3_5 : value p1230 p1023 1 9 1 (.live [2, 3, 5] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u4_2 : value p1230 p1023 1 9 1 (.live [4, 2] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [4, 2] (by decide +kernel)
theorem p1230p1023q1n8d2m12u2_4_5 : value p1230 p1023 1 8 2 (.live [2, 4, 5] 12) = 26 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 9), (.live [4, 2] 9), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_5 (join4 p1230p1023q1n9d1m8u1_3_5 (join4 p1230p1023q1n9d1m8u2_3_5 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m9u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_4_5 : value p1230 p1023 1 9 1 (.live [0, 4, 5] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_4_5 : value p1230 p1023 1 9 1 (.live [1, 4, 5] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u2_4_5 : value p1230 p1023 1 9 1 (.live [2, 4, 5] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_4_5 : value p1230 p1023 1 9 1 (.live [3, 4, 5] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u4_3 : value p1230 p1023 1 9 1 (.live [4, 3] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [4, 3] (by decide +kernel)
theorem p1230p1023q1n8d2m12u3_4_5 : value p1230 p1023 1 8 2 (.live [3, 4, 5] 12) = 20 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 9), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_4_5 (join4 p1230p1023q1n9d1m8u1_4_5 (join4 p1230p1023q1n9d1m8u2_4_5 (join4 p1230p1023q1n9d1m8u3_4_5 (join4 p1230p1023q1n9d1m9u4_3 (join4 p1230p1023q1n9d1m8u5_3 (join4 p1230p1023q1n9d1m8u6_3 (join4 p1230p1023q1n9d1m8u7_3 (join4 p1230p1023q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u4_3 : value p1230 p1023 1 8 2 (.live [4, 3] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [4, 3] (by decide +kernel)
theorem p1230p1023q1n9d1m8u3_6 : value p1230 p1023 1 9 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_6_3 : value p1230 p1023 1 9 1 (.live [4, 6, 3] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_6_3 : value p1230 p1023 1 9 1 (.live [5, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u5_3 : value p1230 p1023 1 8 2 (.live [5, 3] 12) = 3 := by
  refine node p1230 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6, 3] 8), (.live [5, 6, 3] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_6 (join4 p1230p1023q1n9d1m8u1_6 (join4 p1230p1023q1n9d1m8u2_6 (join4 p1230p1023q1n9d1m8u3_6 (join4 p1230p1023q1n9d1m8u4_6_3 (join4 p1230p1023q1n9d1m8u5_6_3 (join4 p1230p1023q1n9d1m8u6_5 (join4 p1230p1023q1n9d1m8u7_5 (join4 p1230p1023q1n9d1m8u8_5 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u3_7 : value p1230 p1023 1 9 1 (.live [3, 7] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_7_3 : value p1230 p1023 1 9 1 (.live [4, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_7_3 : value p1230 p1023 1 9 1 (.live [5, 7, 3] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_7_3 : value p1230 p1023 1 9 1 (.live [6, 7, 3] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u6_3 : value p1230 p1023 1 8 2 (.live [6, 3] 12) = 6 := by
  refine node p1230 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7, 3] 8), (.live [5, 7, 3] 8), (.live [6, 7, 3] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_7 (join4 p1230p1023q1n9d1m8u1_7 (join4 p1230p1023q1n9d1m8u2_7 (join4 p1230p1023q1n9d1m8u3_7 (join4 p1230p1023q1n9d1m8u4_7_3 (join4 p1230p1023q1n9d1m8u5_7_3 (join4 p1230p1023q1n9d1m8u6_7_3 (join4 p1230p1023q1n9d1m8u7_6 (join4 p1230p1023q1n9d1m8u8_6 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u3_8 : value p1230 p1023 1 9 1 (.live [3, 8] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_8_3 : value p1230 p1023 1 9 1 (.live [4, 8, 3] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_8_3 : value p1230 p1023 1 9 1 (.live [5, 8, 3] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_8_3 : value p1230 p1023 1 9 1 (.live [6, 8, 3] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u7_8_3 : value p1230 p1023 1 9 1 (.live [7, 8, 3] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u7_3 : value p1230 p1023 1 8 2 (.live [7, 3] 12) = 10 := by
  refine node p1230 p1023 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8, 3] 8), (.live [5, 8, 3] 8), (.live [6, 8, 3] 8), (.live [7, 8, 3] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_8 (join4 p1230p1023q1n9d1m8u1_8 (join4 p1230p1023q1n9d1m8u2_8 (join4 p1230p1023q1n9d1m8u3_8 (join4 p1230p1023q1n9d1m8u4_8_3 (join4 p1230p1023q1n9d1m8u5_8_3 (join4 p1230p1023q1n9d1m8u6_8_3 (join4 p1230p1023q1n9d1m8u7_8_3 (join4 p1230p1023q1n9d1m8u8_7 doneSum4)))))))))
theorem p1230p1023q1n7d3m14u3_4_5 : value p1230 p1023 1 7 3 (.live [3, 4, 5] 14) = 229 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 13), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_4_5 (join4 p1230p1023q1n8d2m12u1_4_5 (join4 p1230p1023q1n8d2m12u2_4_5 (join4 p1230p1023q1n8d2m12u3_4_5 (join4 p1230p1023q1n8d2m13u4_3 (join4 p1230p1023q1n8d2m12u5_3 (join4 p1230p1023q1n8d2m12u6_3 (join4 p1230p1023q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p1023q1n6d4m7u3_4_1 : value p1230 p1023 1 6 4 (.live [3, 4, 1] 7) = 4110 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_4_5 (join4 p1230p1023q1n7d3m14u3_4_5 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u4_3 : value p1230 p1023 1 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u5_3 : value p1230 p1023 1 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n5d5m3u3_1 : value p1230 p1023 1 5 5 (.live [3, 1] 3) = 28784 := by
  refine node p1230 p1023 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n6d4m7u0_4 (join4 p1230p1023q1n6d4m7u1_4 (join4 p1230p1023q1n6d4m7u2_4_1 (join4 p1230p1023q1n6d4m7u3_4_1 (join4 p1230p1023q1n6d4m7u4_3 (join4 p1230p1023q1n6d4m7u5_3 doneSum4))))))
theorem p1230p1023q1n6d4m7u0_5 : value p1230 p1023 1 6 4 (.live [0, 5] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u1_5 : value p1230 p1023 1 6 4 (.live [1, 5] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n7d3m14u2_3_6 : value p1230 p1023 1 7 3 (.live [2, 3, 6] 14) = 194 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 13), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3_4 (join4 p1230p1023q1n8d2m12u1_3_4 (join4 p1230p1023q1n8d2m12u2_3_4 (join4 p1230p1023q1n8d2m13u3_2 (join4 p1230p1023q1n8d2m12u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n6d4m7u2_5_1 : value p1230 p1023 1 6 4 (.live [2, 5, 1] 7) = 4514 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_3_6 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n7d3m14u2_4_6 : value p1230 p1023 1 7 3 (.live [2, 4, 6] 14) = 281 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 5] 12), (.live [1, 3, 5] 12), (.live [2, 3, 5] 12), (.live [3, 2] 13), (.live [4, 2] 13), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3_5 (join4 p1230p1023q1n8d2m12u1_3_5 (join4 p1230p1023q1n8d2m12u2_3_5 (join4 p1230p1023q1n8d2m13u3_2 (join4 p1230p1023q1n8d2m13u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n7d3m14u3_4_6 : value p1230 p1023 1 7 3 (.live [3, 4, 6] 14) = 229 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 13), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_4_5 (join4 p1230p1023q1n8d2m12u1_4_5 (join4 p1230p1023q1n8d2m12u2_4_5 (join4 p1230p1023q1n8d2m12u3_4_5 (join4 p1230p1023q1n8d2m13u4_3 (join4 p1230p1023q1n8d2m12u5_3 (join4 p1230p1023q1n8d2m12u6_3 (join4 p1230p1023q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p1023q1n6d4m7u3_5_1 : value p1230 p1023 1 6 4 (.live [3, 5, 1] 7) = 4110 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_4_6 (join4 p1230p1023q1n7d3m14u3_4_6 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n8d2m12u0_3_6 : value p1230 p1023 1 8 2 (.live [0, 3, 6] 12) = 31 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_4 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m8u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u1_3_6 : value p1230 p1023 1 8 2 (.live [1, 3, 6] 12) = 23 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_4 (join4 p1230p1023q1n9d1m8u1_2_4 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m8u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u2_3_6 : value p1230 p1023 1 8 2 (.live [2, 3, 6] 12) = 16 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 9), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_4 (join4 p1230p1023q1n9d1m8u1_3_4 (join4 p1230p1023q1n9d1m8u2_3_4 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m8u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u5_2 : value p1230 p1023 1 8 2 (.live [5, 2] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [5, 2] (by decide +kernel)
theorem p1230p1023q1n7d3m14u2_5_6 : value p1230 p1023 1 7 3 (.live [2, 5, 6] 14) = 365 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 6] 12), (.live [1, 3, 6] 12), (.live [2, 3, 6] 12), (.live [3, 2] 13), (.live [4, 2] 13), (.live [5, 2] 13), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3_6 (join4 p1230p1023q1n8d2m12u1_3_6 (join4 p1230p1023q1n8d2m12u2_3_6 (join4 p1230p1023q1n8d2m13u3_2 (join4 p1230p1023q1n8d2m13u4_2 (join4 p1230p1023q1n8d2m13u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n8d2m12u0_4_6 : value p1230 p1023 1 8 2 (.live [0, 4, 6] 12) = 41 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_5 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m9u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u1_4_6 : value p1230 p1023 1 8 2 (.live [1, 4, 6] 12) = 33 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 9), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_5 (join4 p1230p1023q1n9d1m8u1_2_5 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m9u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u2_4_6 : value p1230 p1023 1 8 2 (.live [2, 4, 6] 12) = 26 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 9), (.live [4, 2] 9), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_5 (join4 p1230p1023q1n9d1m8u1_3_5 (join4 p1230p1023q1n9d1m8u2_3_5 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m9u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n8d2m12u3_4_6 : value p1230 p1023 1 8 2 (.live [3, 4, 6] 12) = 20 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 9), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_4_5 (join4 p1230p1023q1n9d1m8u1_4_5 (join4 p1230p1023q1n9d1m8u2_4_5 (join4 p1230p1023q1n9d1m8u3_4_5 (join4 p1230p1023q1n9d1m9u4_3 (join4 p1230p1023q1n9d1m8u5_3 (join4 p1230p1023q1n9d1m8u6_3 (join4 p1230p1023q1n9d1m8u7_3 (join4 p1230p1023q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u5_3 : value p1230 p1023 1 8 2 (.live [5, 3] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [5, 3] (by decide +kernel)
theorem p1230p1023q1n7d3m14u3_5_6 : value p1230 p1023 1 7 3 (.live [3, 5, 6] 14) = 316 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 6] 12), (.live [1, 4, 6] 12), (.live [2, 4, 6] 12), (.live [3, 4, 6] 12), (.live [4, 3] 13), (.live [5, 3] 13), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_4_6 (join4 p1230p1023q1n8d2m12u1_4_6 (join4 p1230p1023q1n8d2m12u2_4_6 (join4 p1230p1023q1n8d2m12u3_4_6 (join4 p1230p1023q1n8d2m13u4_3 (join4 p1230p1023q1n8d2m13u5_3 (join4 p1230p1023q1n8d2m12u6_3 (join4 p1230p1023q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p1023q1n9d1m8u0_1_6 : value p1230 p1023 1 9 1 (.live [0, 1, 6] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u5_0 : value p1230 p1023 1 9 1 (.live [5, 0] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [5, 0] (by decide +kernel)
theorem p1230p1023q1n8d2m12u0_5_6 : value p1230 p1023 1 8 2 (.live [0, 5, 6] 12) = 51 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 6] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 9), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_6 (join4 p1230p1023q1n9d1m9u1_0 (join4 p1230p1023q1n9d1m9u2_0 (join4 p1230p1023q1n9d1m9u3_0 (join4 p1230p1023q1n9d1m9u4_0 (join4 p1230p1023q1n9d1m9u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_2_6 : value p1230 p1023 1 9 1 (.live [0, 2, 6] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_2_6 : value p1230 p1023 1 9 1 (.live [1, 2, 6] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u5_1 : value p1230 p1023 1 9 1 (.live [5, 1] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [5, 1] (by decide +kernel)
theorem p1230p1023q1n8d2m12u1_5_6 : value p1230 p1023 1 8 2 (.live [1, 5, 6] 12) = 43 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 9), (.live [5, 1] 9), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_6 (join4 p1230p1023q1n9d1m8u1_2_6 (join4 p1230p1023q1n9d1m9u2_1 (join4 p1230p1023q1n9d1m9u3_1 (join4 p1230p1023q1n9d1m9u4_1 (join4 p1230p1023q1n9d1m9u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_3_6 : value p1230 p1023 1 9 1 (.live [0, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_3_6 : value p1230 p1023 1 9 1 (.live [1, 3, 6] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u2_3_6 : value p1230 p1023 1 9 1 (.live [2, 3, 6] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u5_2 : value p1230 p1023 1 9 1 (.live [5, 2] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [5, 2] (by decide +kernel)
theorem p1230p1023q1n8d2m12u2_5_6 : value p1230 p1023 1 8 2 (.live [2, 5, 6] 12) = 36 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3, 2] 9), (.live [4, 2] 9), (.live [5, 2] 9), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_6 (join4 p1230p1023q1n9d1m8u1_3_6 (join4 p1230p1023q1n9d1m8u2_3_6 (join4 p1230p1023q1n9d1m9u3_2 (join4 p1230p1023q1n9d1m9u4_2 (join4 p1230p1023q1n9d1m9u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_4_6 : value p1230 p1023 1 9 1 (.live [0, 4, 6] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_4_6 : value p1230 p1023 1 9 1 (.live [1, 4, 6] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u2_4_6 : value p1230 p1023 1 9 1 (.live [2, 4, 6] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_4_6 : value p1230 p1023 1 9 1 (.live [3, 4, 6] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u5_3 : value p1230 p1023 1 9 1 (.live [5, 3] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [5, 3] (by decide +kernel)
theorem p1230p1023q1n8d2m12u3_5_6 : value p1230 p1023 1 8 2 (.live [3, 5, 6] 12) = 30 := by
  refine node p1230 p1023 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3] 9), (.live [5, 3] 9), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_4_6 (join4 p1230p1023q1n9d1m8u1_4_6 (join4 p1230p1023q1n9d1m8u2_4_6 (join4 p1230p1023q1n9d1m8u3_4_6 (join4 p1230p1023q1n9d1m9u4_3 (join4 p1230p1023q1n9d1m9u5_3 (join4 p1230p1023q1n9d1m8u6_3 (join4 p1230p1023q1n9d1m8u7_3 (join4 p1230p1023q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_5_6 : value p1230 p1023 1 9 1 (.live [0, 5, 6] 8) = 5 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u1_5_6 : value p1230 p1023 1 9 1 (.live [1, 5, 6] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u2_5_6 : value p1230 p1023 1 9 1 (.live [2, 5, 6] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_5_6 : value p1230 p1023 1 9 1 (.live [3, 5, 6] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_5_6 : value p1230 p1023 1 9 1 (.live [4, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u5_4 : value p1230 p1023 1 9 1 (.live [5, 4] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [5, 4] (by decide +kernel)
theorem p1230p1023q1n8d2m12u4_5_6 : value p1230 p1023 1 8 2 (.live [4, 5, 6] 12) = 25 := by
  refine node p1230 p1023 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4] 9), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_5_6 (join4 p1230p1023q1n9d1m8u1_5_6 (join4 p1230p1023q1n9d1m8u2_5_6 (join4 p1230p1023q1n9d1m8u3_5_6 (join4 p1230p1023q1n9d1m8u4_5_6 (join4 p1230p1023q1n9d1m9u5_4 (join4 p1230p1023q1n9d1m8u6_4 (join4 p1230p1023q1n9d1m8u7_4 (join4 p1230p1023q1n9d1m8u8_4 doneSum4)))))))))
theorem p1230p1023q1n8d2m13u5_4 : value p1230 p1023 1 8 2 (.live [5, 4] 13) = 90 :=
  forced_value p1230 p1023 1 8 2 13 [5, 4] (by decide +kernel)
theorem p1230p1023q1n9d1m8u4_7 : value p1230 p1023 1 9 1 (.live [4, 7] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_7_4 : value p1230 p1023 1 9 1 (.live [5, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_7_4 : value p1230 p1023 1 9 1 (.live [6, 7, 4] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u6_4 : value p1230 p1023 1 8 2 (.live [6, 4] 12) = 3 := by
  refine node p1230 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7, 4] 8), (.live [6, 7, 4] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_7 (join4 p1230p1023q1n9d1m8u1_7 (join4 p1230p1023q1n9d1m8u2_7 (join4 p1230p1023q1n9d1m8u3_7 (join4 p1230p1023q1n9d1m8u4_7 (join4 p1230p1023q1n9d1m8u5_7_4 (join4 p1230p1023q1n9d1m8u6_7_4 (join4 p1230p1023q1n9d1m8u7_6 (join4 p1230p1023q1n9d1m8u8_6 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u4_8 : value p1230 p1023 1 9 1 (.live [4, 8] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_8_4 : value p1230 p1023 1 9 1 (.live [5, 8, 4] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_8_4 : value p1230 p1023 1 9 1 (.live [6, 8, 4] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u7_8_4 : value p1230 p1023 1 9 1 (.live [7, 8, 4] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u7_4 : value p1230 p1023 1 8 2 (.live [7, 4] 12) = 6 := by
  refine node p1230 p1023 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8] 8), (.live [5, 8, 4] 8), (.live [6, 8, 4] 8), (.live [7, 8, 4] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_8 (join4 p1230p1023q1n9d1m8u1_8 (join4 p1230p1023q1n9d1m8u2_8 (join4 p1230p1023q1n9d1m8u3_8 (join4 p1230p1023q1n9d1m8u4_8 (join4 p1230p1023q1n9d1m8u5_8_4 (join4 p1230p1023q1n9d1m8u6_8_4 (join4 p1230p1023q1n9d1m8u7_8_4 (join4 p1230p1023q1n9d1m8u8_7 doneSum4)))))))))
theorem p1230p1023q1n7d3m14u4_5_6 : value p1230 p1023 1 7 3 (.live [4, 5, 6] 14) = 284 := by
  refine node p1230 p1023 (states := [(.live [0, 5, 6] 12), (.live [1, 5, 6] 12), (.live [2, 5, 6] 12), (.live [3, 5, 6] 12), (.live [4, 5, 6] 12), (.live [5, 4] 13), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_5_6 (join4 p1230p1023q1n8d2m12u1_5_6 (join4 p1230p1023q1n8d2m12u2_5_6 (join4 p1230p1023q1n8d2m12u3_5_6 (join4 p1230p1023q1n8d2m12u4_5_6 (join4 p1230p1023q1n8d2m13u5_4 (join4 p1230p1023q1n8d2m12u6_4 (join4 p1230p1023q1n8d2m12u7_4 doneSum4))))))))
theorem p1230p1023q1n6d4m7u4_5_1 : value p1230 p1023 1 6 4 (.live [4, 5, 1] 7) = 3845 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 5, 6] 14), (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_5_6 (join4 p1230p1023q1n7d3m14u3_5_6 (join4 p1230p1023q1n7d3m14u4_5_6 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u5_4 : value p1230 p1023 1 6 4 (.live [5, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n5d5m3u4_1 : value p1230 p1023 1 5 5 (.live [4, 1] 3) = 27589 := by
  refine node p1230 p1023 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n6d4m7u0_5 (join4 p1230p1023q1n6d4m7u1_5 (join4 p1230p1023q1n6d4m7u2_5_1 (join4 p1230p1023q1n6d4m7u3_5_1 (join4 p1230p1023q1n6d4m7u4_5_1 (join4 p1230p1023q1n6d4m7u5_4 doneSum4))))))
theorem p1230p1023q1n4d6m1u1_2_3 : value p1230 p1023 1 4 6 (.live [1, 2, 3] 1) = 102296 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 2), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n5d5m3u0_2_3 (join4 p1230p1023q1n5d5m3u1_2_3 (join4 p1230p1023q1n5d5m2u2_1 (join4 p1230p1023q1n5d5m3u3_1 (join4 p1230p1023q1n5d5m3u4_1 doneSum4)))))
theorem p1230p1023p1230q1r6 : (dpRun 4 p1230 p1023 p1230 6).2 = 102296 := by
  exact high_end p1230 p1023 p1230 6 (u := [1, 2, 3]) (by decide) (by decide +kernel) p1230p1023q1n4d6m1u1_2_3
theorem p1230p0123q1n8d3m1u0_1_2 : value p1230 p0123 1 8 3 (.live [0, 1, 2] 1) = 990 :=
  forced_value p1230 p0123 1 8 3 1 [0, 1, 2] (by decide +kernel)
theorem p1230p0123q1n7d4m8u0_1_2 : value p1230 p0123 1 7 4 (.live [0, 1, 2] 8) = 990 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n8d3m1u0_1_2 (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u1_0 : value p1230 p0123 1 7 4 (.live [1, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u2_0 : value p1230 p0123 1 7 4 (.live [2, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u3_0 : value p1230 p0123 1 7 4 (.live [3, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u4_0 : value p1230 p0123 1 7 4 (.live [4, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u5_0 : value p1230 p0123 1 7 4 (.live [5, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u6_0 : value p1230 p0123 1 7 4 (.live [6, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n6d5m4u0_1_2 : value p1230 p0123 1 6 5 (.live [0, 1, 2] 4) = 990 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n7d4m8u0_1_2 (join4 p1230p0123q1n7d4m8u1_0 (join4 p1230p0123q1n7d4m8u2_0 (join4 p1230p0123q1n7d4m8u3_0 (join4 p1230p0123q1n7d4m8u4_0 (join4 p1230p0123q1n7d4m8u5_0 (join4 p1230p0123q1n7d4m8u6_0 doneSum4)))))))
theorem p1230p0123q1n7d4m8u0_2 : value p1230 p0123 1 7 4 (.live [0, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n8d3m1u1_2_3 : value p1230 p0123 1 8 3 (.live [1, 2, 3] 1) = 990 :=
  forced_value p1230 p0123 1 8 3 1 [1, 2, 3] (by decide +kernel)
theorem p1230p0123q1n7d4m8u1_2_0 : value p1230 p0123 1 7 4 (.live [1, 2, 0] 8) = 990 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 2, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 p1230p0123q1n8d3m1u1_2_3 (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u2_1 : value p1230 p0123 1 7 4 (.live [2, 1] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u3_1 : value p1230 p0123 1 7 4 (.live [3, 1] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u4_1 : value p1230 p0123 1 7 4 (.live [4, 1] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u5_1 : value p1230 p0123 1 7 4 (.live [5, 1] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u6_1 : value p1230 p0123 1 7 4 (.live [6, 1] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n6d5m4u1_0 : value p1230 p0123 1 6 5 (.live [1, 0] 4) = 990 := by
  refine node p1230 p0123 (states := [(.live [0, 2] 8), (.live [1, 2, 0] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q1n7d4m8u0_2 (join4 p1230p0123q1n7d4m8u1_2_0 (join4 p1230p0123q1n7d4m8u2_1 (join4 p1230p0123q1n7d4m8u3_1 (join4 p1230p0123q1n7d4m8u4_1 (join4 p1230p0123q1n7d4m8u5_1 (join4 p1230p0123q1n7d4m8u6_1 doneSum4)))))))
theorem p1230p0123q1n7d4m8u0_3 : value p1230 p0123 1 7 4 (.live [0, 3] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n8d3m1u1_2_4 : value p1230 p0123 1 8 3 (.live [1, 2, 4] 1) = 990 :=
  forced_value p1230 p0123 1 8 3 1 [1, 2, 4] (by decide +kernel)
theorem p1230p0123q1n7d4m8u1_3_0 : value p1230 p0123 1 7 4 (.live [1, 3, 0] 8) = 990 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 2, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 p1230p0123q1n8d3m1u1_2_4 (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n8d3m1u1_3_4 : value p1230 p0123 1 8 3 (.live [1, 3, 4] 1) = 990 :=
  forced_value p1230 p0123 1 8 3 1 [1, 3, 4] (by decide +kernel)
theorem p1230p0123q1n8d3m1u2_3_4 : value p1230 p0123 1 8 3 (.live [2, 3, 4] 1) = 990 :=
  forced_value p1230 p0123 1 8 3 1 [2, 3, 4] (by decide +kernel)
theorem p1230p0123q1n7d4m8u2_3_0 : value p1230 p0123 1 7 4 (.live [2, 3, 0] 8) = 1980 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 3, 4] 1), (.live [2, 3, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 p1230p0123q1n8d3m1u1_3_4 (join4 p1230p0123q1n8d3m1u2_3_4 (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u3_2 : value p1230 p0123 1 7 4 (.live [3, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u4_2 : value p1230 p0123 1 7 4 (.live [4, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u5_2 : value p1230 p0123 1 7 4 (.live [5, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
theorem p1230p0123q1n7d4m8u6_2 : value p1230 p0123 1 7 4 (.live [6, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) (join4 (dead p1230 p0123 1 8 3) doneSum4))))))))
end Races.Cert
