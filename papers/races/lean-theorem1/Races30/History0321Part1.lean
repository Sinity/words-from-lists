import Races30.History0321Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1032q1n10d1m1u0_8_4 : value p0321 p1032 1 10 1 (.live [0, 8, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 8, 4] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_8_4 : value p0321 p1032 1 10 1 (.live [1, 8, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 8, 4] (by decide +kernel)
theorem p0321p1032q1n9d2m8u7_3_1 : value p0321 p1032 1 9 2 (.live [7, 3, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 4] 1), (.live [1, 8, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_4 (join4 p0321p1032q1n10d1m1u1_8_4 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_4 : value p0321 p1032 1 10 1 (.live [0, 9, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 4] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_4 : value p0321 p1032 1 10 1 (.live [1, 9, 4] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 4] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_3_1 : value p0321 p1032 1 9 2 (.live [8, 3, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 4] 1), (.live [1, 9, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_4 (join4 p0321p1032q1n10d1m1u1_9_4 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u3_1_0 : value p0321 p1032 1 8 3 (.live [3, 1, 0] 12) = 231 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 2] 9), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8), (.live [7, 3, 1] 8), (.live [8, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_4_2 (join4 p0321p1032q1n9d2m8u1_4_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4_3_1 (join4 p0321p1032q1n9d2m8u5_3_1 (join4 p0321p1032q1n9d2m8u6_3_1 (join4 p0321p1032q1n9d2m8u7_3_1 (join4 p0321p1032q1n9d2m8u8_3_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_5_2 : value p0321 p1032 1 9 2 (.live [0, 5, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 5, 2] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_5_2 : value p0321 p1032 1 9 2 (.live [1, 5, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u4 : value p0321 p1032 1 9 2 (.live [4] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_6_5 : value p0321 p1032 1 10 1 (.live [0, 6, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 6, 5] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_6_5 : value p0321 p1032 1 10 1 (.live [1, 6, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 6, 5] (by decide +kernel)
theorem p0321p1032q1n9d2m8u5_4_1 : value p0321 p1032 1 9 2 (.live [5, 4, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 1), (.live [1, 6, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_6_5 (join4 p0321p1032q1n10d1m1u1_6_5 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_7_5 : value p0321 p1032 1 10 1 (.live [0, 7, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 7, 5] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_7_5 : value p0321 p1032 1 10 1 (.live [1, 7, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 7, 5] (by decide +kernel)
theorem p0321p1032q1n9d2m8u6_4_1 : value p0321 p1032 1 9 2 (.live [6, 4, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 5] 1), (.live [1, 7, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_7_5 (join4 p0321p1032q1n10d1m1u1_7_5 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_8_5 : value p0321 p1032 1 10 1 (.live [0, 8, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 8, 5] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_8_5 : value p0321 p1032 1 10 1 (.live [1, 8, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 8, 5] (by decide +kernel)
theorem p0321p1032q1n9d2m8u7_4_1 : value p0321 p1032 1 9 2 (.live [7, 4, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 5] 1), (.live [1, 8, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_5 (join4 p0321p1032q1n10d1m1u1_8_5 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_5 : value p0321 p1032 1 10 1 (.live [0, 9, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 5] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_5 : value p0321 p1032 1 10 1 (.live [1, 9, 5] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 5] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_4_1 : value p0321 p1032 1 9 2 (.live [8, 4, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 5] 1), (.live [1, 9, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_5 (join4 p0321p1032q1n10d1m1u1_9_5 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u4_1_0 : value p0321 p1032 1 8 3 (.live [4, 1, 0] 12) = 209 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 9), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8), (.live [7, 4, 1] 8), (.live [8, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_5_2 (join4 p0321p1032q1n9d2m8u1_5_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5_4_1 (join4 p0321p1032q1n9d2m8u6_4_1 (join4 p0321p1032q1n9d2m8u7_4_1 (join4 p0321p1032q1n9d2m8u8_4_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_6_2 : value p0321 p1032 1 9 2 (.live [0, 6, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 6, 2] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_6_2 : value p0321 p1032 1 9 2 (.live [1, 6, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u5 : value p0321 p1032 1 9 2 (.live [5] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_7_6 : value p0321 p1032 1 10 1 (.live [0, 7, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 7, 6] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_7_6 : value p0321 p1032 1 10 1 (.live [1, 7, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 7, 6] (by decide +kernel)
theorem p0321p1032q1n9d2m8u6_5_1 : value p0321 p1032 1 9 2 (.live [6, 5, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 1), (.live [1, 7, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_7_6 (join4 p0321p1032q1n10d1m1u1_7_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_8_6 : value p0321 p1032 1 10 1 (.live [0, 8, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 8, 6] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_8_6 : value p0321 p1032 1 10 1 (.live [1, 8, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 8, 6] (by decide +kernel)
theorem p0321p1032q1n9d2m8u7_5_1 : value p0321 p1032 1 9 2 (.live [7, 5, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 6] 1), (.live [1, 8, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_6 (join4 p0321p1032q1n10d1m1u1_8_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_6 : value p0321 p1032 1 10 1 (.live [0, 9, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 6] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_6 : value p0321 p1032 1 10 1 (.live [1, 9, 6] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 6] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_5_1 : value p0321 p1032 1 9 2 (.live [8, 5, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 6] 1), (.live [1, 9, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_6 (join4 p0321p1032q1n10d1m1u1_9_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u5_1_0 : value p0321 p1032 1 8 3 (.live [5, 1, 0] 12) = 187 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 2] 9), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8), (.live [7, 5, 1] 8), (.live [8, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_6_2 (join4 p0321p1032q1n9d2m8u1_6_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6_5_1 (join4 p0321p1032q1n9d2m8u7_5_1 (join4 p0321p1032q1n9d2m8u8_5_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_7_2 : value p0321 p1032 1 9 2 (.live [0, 7, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 7, 2] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_7_2 : value p0321 p1032 1 9 2 (.live [1, 7, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u6 : value p0321 p1032 1 9 2 (.live [6] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_8_7 : value p0321 p1032 1 10 1 (.live [0, 8, 7] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 8, 7] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_8_7 : value p0321 p1032 1 10 1 (.live [1, 8, 7] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 8, 7] (by decide +kernel)
theorem p0321p1032q1n9d2m8u7_6_1 : value p0321 p1032 1 9 2 (.live [7, 6, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 7] 1), (.live [1, 8, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_7 (join4 p0321p1032q1n10d1m1u1_8_7 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_7 : value p0321 p1032 1 10 1 (.live [0, 9, 7] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 7] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_7 : value p0321 p1032 1 10 1 (.live [1, 9, 7] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 7] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_6_1 : value p0321 p1032 1 9 2 (.live [8, 6, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 7] 1), (.live [1, 9, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_7 (join4 p0321p1032q1n10d1m1u1_9_7 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u6_1_0 : value p0321 p1032 1 8 3 (.live [6, 1, 0] 12) = 165 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 2] 9), (.live [1, 7, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 1] 8), (.live [8, 6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_7_2 (join4 p0321p1032q1n9d2m8u1_7_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6 (join4 p0321p1032q1n9d2m8u7_6_1 (join4 p0321p1032q1n9d2m8u8_6_1 doneSum4)))))))))
theorem p0321p1032q1n9d2m9u0_8_2 : value p0321 p1032 1 9 2 (.live [0, 8, 2] 9) = 110 :=
  forced_value p0321 p1032 1 9 2 9 [0, 8, 2] (by decide +kernel)
theorem p0321p1032q1n9d2m8u1_8_2 : value p0321 p1032 1 9 2 (.live [1, 8, 2] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u2_1 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u7 : value p0321 p1032 1 9 2 (.live [7] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n10d1m1u0_9_8 : value p0321 p1032 1 10 1 (.live [0, 9, 8] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [0, 9, 8] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_9_8 : value p0321 p1032 1 10 1 (.live [1, 9, 8] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 9, 8] (by decide +kernel)
theorem p0321p1032q1n9d2m8u8_7_1 : value p0321 p1032 1 9 2 (.live [8, 7, 1] 8) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 8] 1), (.live [1, 9, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_8 (join4 p0321p1032q1n10d1m1u1_9_8 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u7_1_0 : value p0321 p1032 1 8 3 (.live [7, 1, 0] 12) = 143 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 2] 9), (.live [1, 8, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8, 7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m9u0_8_2 (join4 p0321p1032q1n9d2m8u1_8_2 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6 (join4 p0321p1032q1n9d2m8u7 (join4 p0321p1032q1n9d2m8u8_7_1 doneSum4)))))))))
theorem p0321p1032q1n7d4m14u1_0 : value p0321 p1032 1 7 4 (.live [1, 0] 14) = 1298 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 12), (.live [1] 12), (.live [2, 1, 0] 12), (.live [3, 1, 0] 12), (.live [4, 1, 0] 12), (.live [5, 1, 0] 12), (.live [6, 1, 0] 12), (.live [7, 1, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m12u0_2_1 (join4 p0321p1032q1n8d3m12u1 (join4 p0321p1032q1n8d3m12u2_1_0 (join4 p0321p1032q1n8d3m12u3_1_0 (join4 p0321p1032q1n8d3m12u4_1_0 (join4 p0321p1032q1n8d3m12u5_1_0 (join4 p0321p1032q1n8d3m12u6_1_0 (join4 p0321p1032q1n8d3m12u7_1_0 doneSum4))))))))
theorem p0321p1032q1n6d5m7u0_4_1 : value p0321 p1032 1 6 5 (.live [0, 4, 1] 7) = 48818 := by
  refine node p0321 p1032 (states := [.full, (.live [1, 0] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 p0321p1032q1n7d4m14u1_0 (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u1 : value p0321 p1032 1 6 5 (.live [1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u2 : value p0321 p1032 1 6 5 (.live [2] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u3 : value p0321 p1032 1 6 5 (.live [3] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n9d2m8u1_0 : value p0321 p1032 1 9 2 (.live [1, 0] 8) = 0 := by
  refine node p0321 p1032 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u0 : value p0321 p1032 1 8 3 (.live [0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0 (join4 p0321p1032q1n9d2m8u1_0 (join4 p0321p1032q1n9d2m8u2_0 (join4 p0321p1032q1n9d2m8u3_0 (join4 p0321p1032q1n9d2m8u4_0 (join4 p0321p1032q1n9d2m8u5_0 (join4 p0321p1032q1n9d2m8u6_0 (join4 p0321p1032q1n9d2m8u7_0 (join4 p0321p1032q1n9d2m8u8_0 doneSum4)))))))))
theorem p0321p1032q1n8d3m13u1_0 : value p0321 p1032 1 8 3 (.live [1, 0] 13) = 990 :=
  forced_value p0321 p1032 1 8 3 13 [1, 0] (by decide +kernel)
theorem p0321p1032q1n8d3m13u2_0 : value p0321 p1032 1 8 3 (.live [2, 0] 13) = 990 :=
  forced_value p0321 p1032 1 8 3 13 [2, 0] (by decide +kernel)
theorem p0321p1032q1n8d3m13u3_0 : value p0321 p1032 1 8 3 (.live [3, 0] 13) = 990 :=
  forced_value p0321 p1032 1 8 3 13 [3, 0] (by decide +kernel)
theorem p0321p1032q1n8d3m13u4_0 : value p0321 p1032 1 8 3 (.live [4, 0] 13) = 990 :=
  forced_value p0321 p1032 1 8 3 13 [4, 0] (by decide +kernel)
theorem p0321p1032q1n10d1m1u1_0 : value p0321 p1032 1 10 1 (.live [1, 0] 1) = 11 :=
  forced_value p0321 p1032 1 10 1 1 [1, 0] (by decide +kernel)
theorem p0321p1032q1n9d2m8u0_6_1 : value p0321 p1032 1 9 2 (.live [0, 6, 1] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u1_0 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u6_5_0 : value p0321 p1032 1 9 2 (.live [6, 5, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_7_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u7_5_0 : value p0321 p1032 1 9 2 (.live [7, 5, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u8_5_0 : value p0321 p1032 1 9 2 (.live [8, 5, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_6 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u5_0 : value p0321 p1032 1 8 3 (.live [5, 0] 12) = 44 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8), (.live [8, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0_6_1 (join4 p0321p1032q1n9d2m8u1 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6_5_0 (join4 p0321p1032q1n9d2m8u7_5_0 (join4 p0321p1032q1n9d2m8u8_5_0 doneSum4)))))))))
theorem p0321p1032q1n9d2m8u0_7_1 : value p0321 p1032 1 9 2 (.live [0, 7, 1] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u1_0 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u7_6_0 : value p0321 p1032 1 9 2 (.live [7, 6, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_8_7 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u8_6_0 : value p0321 p1032 1 9 2 (.live [8, 6, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_7 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u6_0 : value p0321 p1032 1 8 3 (.live [6, 0] 12) = 33 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8), (.live [8, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0_7_1 (join4 p0321p1032q1n9d2m8u1 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6 (join4 p0321p1032q1n9d2m8u7_6_0 (join4 p0321p1032q1n9d2m8u8_6_0 doneSum4)))))))))
theorem p0321p1032q1n9d2m8u0_8_1 : value p0321 p1032 1 9 2 (.live [0, 8, 1] 8) = 11 := by
  refine node p0321 p1032 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p1032 1 10 1) (join4 p0321p1032q1n10d1m1u1_0 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n9d2m8u8_7_0 : value p0321 p1032 1 9 2 (.live [8, 7, 0] 8) = 11 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n10d1m1u0_9_8 (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) (join4 (dead p0321 p1032 1 10 1) doneSum4))))))))))
theorem p0321p1032q1n8d3m12u7_0 : value p0321 p1032 1 8 3 (.live [7, 0] 12) = 22 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8, 7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n9d2m8u0_8_1 (join4 p0321p1032q1n9d2m8u1 (join4 p0321p1032q1n9d2m8u2 (join4 p0321p1032q1n9d2m8u3 (join4 p0321p1032q1n9d2m8u4 (join4 p0321p1032q1n9d2m8u5 (join4 p0321p1032q1n9d2m8u6 (join4 p0321p1032q1n9d2m8u7 (join4 p0321p1032q1n9d2m8u8_7_0 doneSum4)))))))))
theorem p0321p1032q1n7d4m14u0_5_4 : value p0321 p1032 1 7 4 (.live [0, 5, 4] 14) = 4059 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 13), (.live [2, 0] 13), (.live [3, 0] 13), (.live [4, 0] 13), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m12u0 (join4 p0321p1032q1n8d3m13u1_0 (join4 p0321p1032q1n8d3m13u2_0 (join4 p0321p1032q1n8d3m13u3_0 (join4 p0321p1032q1n8d3m13u4_0 (join4 p0321p1032q1n8d3m12u5_0 (join4 p0321p1032q1n8d3m12u6_0 (join4 p0321p1032q1n8d3m12u7_0 doneSum4))))))))
theorem p0321p1032q1n6d5m7u4_3_0 : value p0321 p1032 1 6 5 (.live [4, 3, 0] 7) = 51579 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m14u0_5_4 (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n7d4m14u0_6_4 : value p0321 p1032 1 7 4 (.live [0, 6, 4] 14) = 4059 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 13), (.live [2, 0] 13), (.live [3, 0] 13), (.live [4, 0] 13), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m12u0 (join4 p0321p1032q1n8d3m13u1_0 (join4 p0321p1032q1n8d3m13u2_0 (join4 p0321p1032q1n8d3m13u3_0 (join4 p0321p1032q1n8d3m13u4_0 (join4 p0321p1032q1n8d3m12u5_0 (join4 p0321p1032q1n8d3m12u6_0 (join4 p0321p1032q1n8d3m12u7_0 doneSum4))))))))
theorem p0321p1032q1n6d5m7u5_3_0 : value p0321 p1032 1 6 5 (.live [5, 3, 0] 7) = 51579 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m14u0_6_4 (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n5d6m3u3_0 : value p0321 p1032 1 5 6 (.live [3, 0] 3) = 318296 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n6d5m7u0_4_1 (join4 p0321p1032q1n6d5m7u1 (join4 p0321p1032q1n6d5m7u2 (join4 p0321p1032q1n6d5m7u3 (join4 p0321p1032q1n6d5m7u4_3_0 (join4 p0321p1032q1n6d5m7u5_3_0 doneSum4))))))
theorem p0321p1032q1n6d5m7u0_5_1 : value p0321 p1032 1 6 5 (.live [0, 5, 1] 7) = 48818 := by
  refine node p0321 p1032 (states := [.full, (.live [1, 0] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 p0321p1032q1n7d4m14u1_0 (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n6d5m7u4 : value p0321 p1032 1 6 5 (.live [4] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n8d3m13u5_0 : value p0321 p1032 1 8 3 (.live [5, 0] 13) = 990 :=
  forced_value p0321 p1032 1 8 3 13 [5, 0] (by decide +kernel)
theorem p0321p1032q1n7d4m14u0_6_5 : value p0321 p1032 1 7 4 (.live [0, 6, 5] 14) = 5005 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 13), (.live [2, 0] 13), (.live [3, 0] 13), (.live [4, 0] 13), (.live [5, 0] 13), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n8d3m12u0 (join4 p0321p1032q1n8d3m13u1_0 (join4 p0321p1032q1n8d3m13u2_0 (join4 p0321p1032q1n8d3m13u3_0 (join4 p0321p1032q1n8d3m13u4_0 (join4 p0321p1032q1n8d3m13u5_0 (join4 p0321p1032q1n8d3m12u6_0 (join4 p0321p1032q1n8d3m12u7_0 doneSum4))))))))
theorem p0321p1032q1n6d5m7u5_4_0 : value p0321 p1032 1 6 5 (.live [5, 4, 0] 7) = 52525 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n7d4m14u0_6_5 (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) (join4 (full p0321 p1032 1 7 4) doneSum4)))))))
theorem p0321p1032q1n5d6m3u4_0 : value p0321 p1032 1 5 6 (.live [4, 0] 3) = 323103 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n6d5m7u0_5_1 (join4 p0321p1032q1n6d5m7u1 (join4 p0321p1032q1n6d5m7u2 (join4 p0321p1032q1n6d5m7u3 (join4 p0321p1032q1n6d5m7u4 (join4 p0321p1032q1n6d5m7u5_4_0 doneSum4))))))
theorem p0321p1032q1n4d7m1u0_3_2 : value p0321 p1032 1 4 7 (.live [0, 3, 2] 1) = 1041359 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q1n5d6m3u0 (join4 p0321p1032q1n5d6m2u1_0 (join4 p0321p1032q1n5d6m2u2_0 (join4 p0321p1032q1n5d6m3u3_0 (join4 p0321p1032q1n5d6m3u4_0 doneSum4)))))
theorem p0321p1032p0321q1r7 : (dpRun 4 p0321 p1032 p0321 7).2 = 1041359 := by
  exact high_end p0321 p1032 p0321 7 (u := [0, 3, 2]) (by decide) (by decide +kernel) p0321p1032q1n4d7m1u0_3_2
theorem p0321p0132q1n6d4m7u0 : value p0321 p0132 1 6 4 (.live [0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u1_0 : value p0321 p0132 1 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u2_0 : value p0321 p0132 1 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u3_0 : value p0321 p0132 1 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u4_0 : value p0321 p0132 1 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u5_0 : value p0321 p0132 1 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n5d5m3u0 : value p0321 p0132 1 5 5 (.live [0] 3) = 30240 := by
  refine node p0321 p0132 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n6d4m7u0 (join4 p0321p0132q1n6d4m7u1_0 (join4 p0321p0132q1n6d4m7u2_0 (join4 p0321p0132q1n6d4m7u3_0 (join4 p0321p0132q1n6d4m7u4_0 (join4 p0321p0132q1n6d4m7u5_0 doneSum4))))))
theorem p0321p0132q1n9d1m8u0 : value p0321 p0132 1 9 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u1_0 : value p0321 p0132 1 9 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u2_0 : value p0321 p0132 1 9 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u3_0 : value p0321 p0132 1 9 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u4_0 : value p0321 p0132 1 9 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5_0 : value p0321 p0132 1 9 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_0 : value p0321 p0132 1 9 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_0 : value p0321 p0132 1 9 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_0 : value p0321 p0132 1 9 1 (.live [8, 0] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u0 : value p0321 p0132 1 8 2 (.live [0] 12) = 0 := by
  refine node p0321 p0132 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0 (join4 p0321p0132q1n9d1m8u1_0 (join4 p0321p0132q1n9d1m8u2_0 (join4 p0321p0132q1n9d1m8u3_0 (join4 p0321p0132q1n9d1m8u4_0 (join4 p0321p0132q1n9d1m8u5_0 (join4 p0321p0132q1n9d1m8u6_0 (join4 p0321p0132q1n9d1m8u7_0 (join4 p0321p0132q1n9d1m8u8_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_2_1 : value p0321 p0132 1 9 1 (.live [0, 2, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u1 : value p0321 p0132 1 9 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u2_1_0 : value p0321 p0132 1 9 1 (.live [2, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u3_1_0 : value p0321 p0132 1 9 1 (.live [3, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u4_1_0 : value p0321 p0132 1 9 1 (.live [4, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5_1_0 : value p0321 p0132 1 9 1 (.live [5, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_1_0 : value p0321 p0132 1 9 1 (.live [6, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_1_0 : value p0321 p0132 1 9 1 (.live [7, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_1_0 : value p0321 p0132 1 9 1 (.live [8, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u1_0 : value p0321 p0132 1 8 2 (.live [1, 0] 12) = 8 := by
  refine node p0321 p0132 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8), (.live [7, 1, 0] 8), (.live [8, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_2_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2_1_0 (join4 p0321p0132q1n9d1m8u3_1_0 (join4 p0321p0132q1n9d1m8u4_1_0 (join4 p0321p0132q1n9d1m8u5_1_0 (join4 p0321p0132q1n9d1m8u6_1_0 (join4 p0321p0132q1n9d1m8u7_1_0 (join4 p0321p0132q1n9d1m8u8_1_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_3_1 : value p0321 p0132 1 9 1 (.live [0, 3, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u2 : value p0321 p0132 1 9 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u3_2_0 : value p0321 p0132 1 9 1 (.live [3, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u4_2_0 : value p0321 p0132 1 9 1 (.live [4, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5_2_0 : value p0321 p0132 1 9 1 (.live [5, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_2_0 : value p0321 p0132 1 9 1 (.live [6, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_2_0 : value p0321 p0132 1 9 1 (.live [7, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_2_0 : value p0321 p0132 1 9 1 (.live [8, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u2_0 : value p0321 p0132 1 8 2 (.live [2, 0] 12) = 7 := by
  refine node p0321 p0132 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8), (.live [7, 2, 0] 8), (.live [8, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_3_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3_2_0 (join4 p0321p0132q1n9d1m8u4_2_0 (join4 p0321p0132q1n9d1m8u5_2_0 (join4 p0321p0132q1n9d1m8u6_2_0 (join4 p0321p0132q1n9d1m8u7_2_0 (join4 p0321p0132q1n9d1m8u8_2_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_4_1 : value p0321 p0132 1 9 1 (.live [0, 4, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u3 : value p0321 p0132 1 9 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u4_3_0 : value p0321 p0132 1 9 1 (.live [4, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5_3_0 : value p0321 p0132 1 9 1 (.live [5, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_3_0 : value p0321 p0132 1 9 1 (.live [6, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_3_0 : value p0321 p0132 1 9 1 (.live [7, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_3_0 : value p0321 p0132 1 9 1 (.live [8, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u3_0 : value p0321 p0132 1 8 2 (.live [3, 0] 12) = 6 := by
  refine node p0321 p0132 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8), (.live [7, 3, 0] 8), (.live [8, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_4_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3 (join4 p0321p0132q1n9d1m8u4_3_0 (join4 p0321p0132q1n9d1m8u5_3_0 (join4 p0321p0132q1n9d1m8u6_3_0 (join4 p0321p0132q1n9d1m8u7_3_0 (join4 p0321p0132q1n9d1m8u8_3_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_5_1 : value p0321 p0132 1 9 1 (.live [0, 5, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u4 : value p0321 p0132 1 9 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5_4_0 : value p0321 p0132 1 9 1 (.live [5, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_4_0 : value p0321 p0132 1 9 1 (.live [6, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_4_0 : value p0321 p0132 1 9 1 (.live [7, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_4_0 : value p0321 p0132 1 9 1 (.live [8, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u4_0 : value p0321 p0132 1 8 2 (.live [4, 0] 12) = 5 := by
  refine node p0321 p0132 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8), (.live [7, 4, 0] 8), (.live [8, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_5_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3 (join4 p0321p0132q1n9d1m8u4 (join4 p0321p0132q1n9d1m8u5_4_0 (join4 p0321p0132q1n9d1m8u6_4_0 (join4 p0321p0132q1n9d1m8u7_4_0 (join4 p0321p0132q1n9d1m8u8_4_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_6_1 : value p0321 p0132 1 9 1 (.live [0, 6, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u5 : value p0321 p0132 1 9 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6_5_0 : value p0321 p0132 1 9 1 (.live [6, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_5_0 : value p0321 p0132 1 9 1 (.live [7, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_5_0 : value p0321 p0132 1 9 1 (.live [8, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u5_0 : value p0321 p0132 1 8 2 (.live [5, 0] 12) = 4 := by
  refine node p0321 p0132 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8), (.live [8, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_6_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3 (join4 p0321p0132q1n9d1m8u4 (join4 p0321p0132q1n9d1m8u5 (join4 p0321p0132q1n9d1m8u6_5_0 (join4 p0321p0132q1n9d1m8u7_5_0 (join4 p0321p0132q1n9d1m8u8_5_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_7_1 : value p0321 p0132 1 9 1 (.live [0, 7, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u6 : value p0321 p0132 1 9 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7_6_0 : value p0321 p0132 1 9 1 (.live [7, 6, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_6_0 : value p0321 p0132 1 9 1 (.live [8, 6, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u6_0 : value p0321 p0132 1 8 2 (.live [6, 0] 12) = 3 := by
  refine node p0321 p0132 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8), (.live [8, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_7_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3 (join4 p0321p0132q1n9d1m8u4 (join4 p0321p0132q1n9d1m8u5 (join4 p0321p0132q1n9d1m8u6 (join4 p0321p0132q1n9d1m8u7_6_0 (join4 p0321p0132q1n9d1m8u8_6_0 doneSum4)))))))))
theorem p0321p0132q1n9d1m8u0_8_1 : value p0321 p0132 1 9 1 (.live [0, 8, 1] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u7 : value p0321 p0132 1 9 1 (.live [7] 8) = 0 := by
  decide +kernel
theorem p0321p0132q1n9d1m8u8_7_0 : value p0321 p0132 1 9 1 (.live [8, 7, 0] 8) = 1 := by
  decide +kernel
theorem p0321p0132q1n8d2m12u7_0 : value p0321 p0132 1 8 2 (.live [7, 0] 12) = 2 := by
  refine node p0321 p0132 (states := [(.live [0, 8, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8, 7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n9d1m8u0_8_1 (join4 p0321p0132q1n9d1m8u1 (join4 p0321p0132q1n9d1m8u2 (join4 p0321p0132q1n9d1m8u3 (join4 p0321p0132q1n9d1m8u4 (join4 p0321p0132q1n9d1m8u5 (join4 p0321p0132q1n9d1m8u6 (join4 p0321p0132q1n9d1m8u7 (join4 p0321p0132q1n9d1m8u8_7_0 doneSum4)))))))))
theorem p0321p0132q1n7d3m14u0 : value p0321 p0132 1 7 3 (.live [0] 14) = 35 := by
  refine node p0321 p0132 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n8d2m12u0 (join4 p0321p0132q1n8d2m12u1_0 (join4 p0321p0132q1n8d2m12u2_0 (join4 p0321p0132q1n8d2m12u3_0 (join4 p0321p0132q1n8d2m12u4_0 (join4 p0321p0132q1n8d2m12u5_0 (join4 p0321p0132q1n8d2m12u6_0 (join4 p0321p0132q1n8d2m12u7_0 doneSum4))))))))
theorem p0321p0132q1n6d4m7u0_2_1 : value p0321 p0132 1 6 4 (.live [0, 2, 1] 7) = 4355 := by
  refine node p0321 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q1n7d3m14u0 (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n6d4m7u1 : value p0321 p0132 1 6 4 (.live [1] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) (join4 (full p0321 p0132 1 7 3) doneSum4)))))))
theorem p0321p0132q1n8d2m13u0 : value p0321 p0132 1 8 2 (.live [0] 13) = 90 :=
  forced_value p0321 p0132 1 8 2 13 [0] (by decide +kernel)
end Races.Cert
