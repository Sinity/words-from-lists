import Races30.History1032Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2103q1n9d2m8u8_5 : value p1032 p2103 1 9 2 (.live [8, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u5_3 : value p1032 p2103 1 8 3 (.live [5, 3] 12) = 110 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_6_4 (join4 p1032p2103q1n9d2m8u1_6_4 (join4 p1032p2103q1n9d2m8u2_6_4 (join4 p1032p2103q1n9d2m8u3_6_4 (join4 p1032p2103q1n9d2m8u4_6 (join4 p1032p2103q1n9d2m8u5_6 (join4 p1032p2103q1n9d2m8u6_5 (join4 p1032p2103q1n9d2m8u7_5 (join4 p1032p2103q1n9d2m8u8_5 doneSum4)))))))))
theorem p1032p2103q1n10d1m1u1_0_8 : value p1032 p2103 1 10 1 (.live [1, 0, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [1, 0, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u2_0_8 : value p1032 p2103 1 10 1 (.live [2, 0, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 0, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_0_8 : value p1032 p2103 1 10 1 (.live [3, 0, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 0, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_0_8 : value p1032 p2103 1 10 1 (.live [4, 0, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 0, 8] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_7_4 : value p1032 p2103 1 9 2 (.live [0, 7, 4] 8) = 44 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 8] 1), (.live [2, 0, 8] 1), (.live [3, 0, 8] 1), (.live [4, 0, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_8 (join4 p1032p2103q1n10d1m1u2_0_8 (join4 p1032p2103q1n10d1m1u3_0_8 (join4 p1032p2103q1n10d1m1u4_0_8 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u2_1_8 : value p1032 p2103 1 10 1 (.live [2, 1, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 1, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_1_8 : value p1032 p2103 1 10 1 (.live [3, 1, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 1, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_1_8 : value p1032 p2103 1 10 1 (.live [4, 1, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 1, 8] (by decide +kernel)
theorem p1032p2103q1n9d2m8u1_7_4 : value p1032 p2103 1 9 2 (.live [1, 7, 4] 8) = 33 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 8] 1), (.live [3, 1, 8] 1), (.live [4, 1, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_8 (join4 p1032p2103q1n10d1m1u3_1_8 (join4 p1032p2103q1n10d1m1u4_1_8 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u3_2_8 : value p1032 p2103 1 10 1 (.live [3, 2, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 2, 8] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_2_8 : value p1032 p2103 1 10 1 (.live [4, 2, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 2, 8] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_7_4 : value p1032 p2103 1 9 2 (.live [2, 7, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 8] 1), (.live [4, 2, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2_8 (join4 p1032p2103q1n10d1m1u4_2_8 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u4_3_8 : value p1032 p2103 1 10 1 (.live [4, 3, 8] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 3, 8] (by decide +kernel)
theorem p1032p2103q1n9d2m8u3_7_4 : value p1032 p2103 1 9 2 (.live [3, 7, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3_8 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_7 : value p1032 p2103 1 9 2 (.live [4, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_7 : value p1032 p2103 1 9 2 (.live [5, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_7 : value p1032 p2103 1 9 2 (.live [6, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_6 : value p1032 p2103 1 9 2 (.live [7, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_6 : value p1032 p2103 1 9 2 (.live [8, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u6_3 : value p1032 p2103 1 8 3 (.live [6, 3] 12) = 110 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_7_4 (join4 p1032p2103q1n9d2m8u1_7_4 (join4 p1032p2103q1n9d2m8u2_7_4 (join4 p1032p2103q1n9d2m8u3_7_4 (join4 p1032p2103q1n9d2m8u4_7 (join4 p1032p2103q1n9d2m8u5_7 (join4 p1032p2103q1n9d2m8u6_7 (join4 p1032p2103q1n9d2m8u7_6 (join4 p1032p2103q1n9d2m8u8_6 doneSum4)))))))))
theorem p1032p2103q1n10d1m1u1_0_9 : value p1032 p2103 1 10 1 (.live [1, 0, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [1, 0, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u2_0_9 : value p1032 p2103 1 10 1 (.live [2, 0, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 0, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_0_9 : value p1032 p2103 1 10 1 (.live [3, 0, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 0, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_0_9 : value p1032 p2103 1 10 1 (.live [4, 0, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 0, 9] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_8_4 : value p1032 p2103 1 9 2 (.live [0, 8, 4] 8) = 44 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 9] 1), (.live [2, 0, 9] 1), (.live [3, 0, 9] 1), (.live [4, 0, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_9 (join4 p1032p2103q1n10d1m1u2_0_9 (join4 p1032p2103q1n10d1m1u3_0_9 (join4 p1032p2103q1n10d1m1u4_0_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u2_1_9 : value p1032 p2103 1 10 1 (.live [2, 1, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 1, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_1_9 : value p1032 p2103 1 10 1 (.live [3, 1, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 1, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_1_9 : value p1032 p2103 1 10 1 (.live [4, 1, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 1, 9] (by decide +kernel)
theorem p1032p2103q1n9d2m8u1_8_4 : value p1032 p2103 1 9 2 (.live [1, 8, 4] 8) = 33 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 9] 1), (.live [3, 1, 9] 1), (.live [4, 1, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_9 (join4 p1032p2103q1n10d1m1u3_1_9 (join4 p1032p2103q1n10d1m1u4_1_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u3_2_9 : value p1032 p2103 1 10 1 (.live [3, 2, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 2, 9] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_2_9 : value p1032 p2103 1 10 1 (.live [4, 2, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 2, 9] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_8_4 : value p1032 p2103 1 9 2 (.live [2, 8, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 9] 1), (.live [4, 2, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2_9 (join4 p1032p2103q1n10d1m1u4_2_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u4_3_9 : value p1032 p2103 1 10 1 (.live [4, 3, 9] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 3, 9] (by decide +kernel)
theorem p1032p2103q1n9d2m8u3_8_4 : value p1032 p2103 1 9 2 (.live [3, 8, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3_9 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_8 : value p1032 p2103 1 9 2 (.live [4, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_8 : value p1032 p2103 1 9 2 (.live [5, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_8 : value p1032 p2103 1 9 2 (.live [6, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_8 : value p1032 p2103 1 9 2 (.live [7, 8] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_7 : value p1032 p2103 1 9 2 (.live [8, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u7_3 : value p1032 p2103 1 8 3 (.live [7, 3] 12) = 110 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 4] 8), (.live [1, 8, 4] 8), (.live [2, 8, 4] 8), (.live [3, 8, 4] 8), (.live [4, 8] 8), (.live [5, 8] 8), (.live [6, 8] 8), (.live [7, 8] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_8_4 (join4 p1032p2103q1n9d2m8u1_8_4 (join4 p1032p2103q1n9d2m8u2_8_4 (join4 p1032p2103q1n9d2m8u3_8_4 (join4 p1032p2103q1n9d2m8u4_8 (join4 p1032p2103q1n9d2m8u5_8 (join4 p1032p2103q1n9d2m8u6_8 (join4 p1032p2103q1n9d2m8u7_8 (join4 p1032p2103q1n9d2m8u8_7 doneSum4)))))))))
theorem p1032p2103q1n7d4m14u3_2 : value p1032 p2103 1 7 4 (.live [3, 2] 14) = 1144 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 3] 12), (.live [1, 4, 3] 12), (.live [2, 4, 3] 12), (.live [3, 4] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m12u0_4_3 (join4 p1032p2103q1n8d3m12u1_4_3 (join4 p1032p2103q1n8d3m12u2_4_3 (join4 p1032p2103q1n8d3m12u3_4 (join4 p1032p2103q1n8d3m12u4_3 (join4 p1032p2103q1n8d3m12u5_3 (join4 p1032p2103q1n8d3m12u6_3 (join4 p1032p2103q1n8d3m12u7_3 doneSum4))))))))
theorem p1032p2103q1n6d5m7u2_0_3 : value p1032 p2103 1 6 5 (.live [2, 0, 3] 7) = 48664 := by
  refine node p1032 p2103 (states := [.full, .full, .full, (.live [3, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 p1032p2103q1n7d4m14u3_2 (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u3_0 : value p1032 p2103 1 6 5 (.live [3, 0] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u4_0 : value p1032 p2103 1 6 5 (.live [4, 0] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u5_0 : value p1032 p2103 1 6 5 (.live [5, 0] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n5d6m3u0_2_1 : value p1032 p2103 1 5 6 (.live [0, 2, 1] 3) = 273284 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 6), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n6d5m7u0_1 (join4 p1032p2103q1n6d5m6u1_0_3 (join4 p1032p2103q1n6d5m7u2_0_3 (join4 p1032p2103q1n6d5m7u3_0 (join4 p1032p2103q1n6d5m7u4_0 (join4 p1032p2103q1n6d5m7u5_0 doneSum4))))))
theorem p1032p2103q1n6d5m7u0_2 : value p1032 p2103 1 6 5 (.live [0, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u1_2 : value p1032 p2103 1 6 5 (.live [1, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u2_1_3 : value p1032 p2103 1 6 5 (.live [2, 1, 3] 7) = 48664 := by
  refine node p1032 p2103 (states := [.full, .full, .full, (.live [3, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 p1032p2103q1n7d4m14u3_2 (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u3_1 : value p1032 p2103 1 6 5 (.live [3, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u4_1 : value p1032 p2103 1 6 5 (.live [4, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n6d5m7u5_1 : value p1032 p2103 1 6 5 (.live [5, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n5d6m3u1_2 : value p1032 p2103 1 5 6 (.live [1, 2] 3) = 325864 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n6d5m7u0_2 (join4 p1032p2103q1n6d5m7u1_2 (join4 p1032p2103q1n6d5m7u2_1_3 (join4 p1032p2103q1n6d5m7u3_1 (join4 p1032p2103q1n6d5m7u4_1 (join4 p1032p2103q1n6d5m7u5_1 doneSum4))))))
theorem p1032p2103q1n7d4m8u0_1 : value p1032 p2103 1 7 4 (.live [0, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u2_1 : value p1032 p2103 1 8 3 (.live [2, 1] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_1 : value p1032 p2103 1 8 3 (.live [3, 1] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 1] (by decide +kernel)
theorem p1032p2103q1n8d3m1u4_1 : value p1032 p2103 1 8 3 (.live [4, 1] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 1] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_0_4 : value p1032 p2103 1 7 4 (.live [1, 0, 4] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1 (join4 p1032p2103q1n8d3m1u3_1 (join4 p1032p2103q1n8d3m1u4_1 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u3_2 : value p1032 p2103 1 8 3 (.live [3, 2] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 2] (by decide +kernel)
theorem p1032p2103q1n8d3m1u4_2 : value p1032 p2103 1 8 3 (.live [4, 2] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 2] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_0_4 : value p1032 p2103 1 7 4 (.live [2, 0, 4] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2 (join4 p1032p2103q1n8d3m1u4_2 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_3 : value p1032 p2103 1 8 3 (.live [4, 3] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 3] (by decide +kernel)
theorem p1032p2103q1n7d4m8u3_0_4 : value p1032 p2103 1 7 4 (.live [3, 0, 4] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_0 : value p1032 p2103 1 7 4 (.live [4, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_0 : value p1032 p2103 1 7 4 (.live [5, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_0 : value p1032 p2103 1 7 4 (.live [6, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u0_3_2 : value p1032 p2103 1 6 5 (.live [0, 3, 2] 4) = 5940 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 8), (.live [2, 0, 4] 8), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_1 (join4 p1032p2103q1n7d4m8u1_0_4 (join4 p1032p2103q1n7d4m8u2_0_4 (join4 p1032p2103q1n7d4m8u3_0_4 (join4 p1032p2103q1n7d4m8u4_0 (join4 p1032p2103q1n7d4m8u5_0 (join4 p1032p2103q1n7d4m8u6_0 doneSum4)))))))
theorem p1032p2103q1n7d4m8u0_2 : value p1032 p2103 1 7 4 (.live [0, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u1_2 : value p1032 p2103 1 7 4 (.live [1, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u2_1_4 : value p1032 p2103 1 7 4 (.live [2, 1, 4] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2 (join4 p1032p2103q1n8d3m1u4_2 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_1_4 : value p1032 p2103 1 7 4 (.live [3, 1, 4] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_1 : value p1032 p2103 1 7 4 (.live [4, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_1 : value p1032 p2103 1 7 4 (.live [5, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_1 : value p1032 p2103 1 7 4 (.live [6, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u1_3_2 : value p1032 p2103 1 6 5 (.live [1, 3, 2] 4) = 2970 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 8), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_2 (join4 p1032p2103q1n7d4m8u1_2 (join4 p1032p2103q1n7d4m8u2_1_4 (join4 p1032p2103q1n7d4m8u3_1_4 (join4 p1032p2103q1n7d4m8u4_1 (join4 p1032p2103q1n7d4m8u5_1 (join4 p1032p2103q1n7d4m8u6_1 doneSum4)))))))
theorem p1032p2103q1n7d4m8u0_3 : value p1032 p2103 1 7 4 (.live [0, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u1_3 : value p1032 p2103 1 7 4 (.live [1, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u2_3 : value p1032 p2103 1 7 4 (.live [2, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_2_4 : value p1032 p2103 1 7 4 (.live [3, 2, 4] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_2 : value p1032 p2103 1 7 4 (.live [4, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_2 : value p1032 p2103 1 7 4 (.live [5, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_2 : value p1032 p2103 1 7 4 (.live [6, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u2_3 : value p1032 p2103 1 6 5 (.live [2, 3] 4) = 990 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 4] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_3 (join4 p1032p2103q1n7d4m8u1_3 (join4 p1032p2103q1n7d4m8u2_3 (join4 p1032p2103q1n7d4m8u3_2_4 (join4 p1032p2103q1n7d4m8u4_2 (join4 p1032p2103q1n7d4m8u5_2 (join4 p1032p2103q1n7d4m8u6_2 doneSum4)))))))
theorem p1032p2103q1n8d3m1u1_0_5 : value p1032 p2103 1 8 3 (.live [1, 0, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [1, 0, 5] (by decide +kernel)
theorem p1032p2103q1n8d3m1u2_0_5 : value p1032 p2103 1 8 3 (.live [2, 0, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 0, 5] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_0_5 : value p1032 p2103 1 8 3 (.live [3, 0, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 0, 5] (by decide +kernel)
theorem p1032p2103q1n7d4m8u0_4_3 : value p1032 p2103 1 7 4 (.live [0, 4, 3] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 5] 1), (.live [2, 0, 5] 1), (.live [3, 0, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u1_0_5 (join4 p1032p2103q1n8d3m1u2_0_5 (join4 p1032p2103q1n8d3m1u3_0_5 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u2_1_5 : value p1032 p2103 1 8 3 (.live [2, 1, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 1, 5] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_1_5 : value p1032 p2103 1 8 3 (.live [3, 1, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 1, 5] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_4_3 : value p1032 p2103 1 7 4 (.live [1, 4, 3] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 5] 1), (.live [3, 1, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1_5 (join4 p1032p2103q1n8d3m1u3_1_5 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u3_2_5 : value p1032 p2103 1 8 3 (.live [3, 2, 5] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 2, 5] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_4_3 : value p1032 p2103 1 7 4 (.live [2, 4, 3] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2_5 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_4 : value p1032 p2103 1 7 4 (.live [3, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_3 : value p1032 p2103 1 7 4 (.live [4, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_3 : value p1032 p2103 1 7 4 (.live [5, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_3 : value p1032 p2103 1 7 4 (.live [6, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u3_2 : value p1032 p2103 1 6 5 (.live [3, 2] 4) = 5940 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_4_3 (join4 p1032p2103q1n7d4m8u1_4_3 (join4 p1032p2103q1n7d4m8u2_4_3 (join4 p1032p2103q1n7d4m8u3_4 (join4 p1032p2103q1n7d4m8u4_3 (join4 p1032p2103q1n7d4m8u5_3 (join4 p1032p2103q1n7d4m8u6_3 doneSum4)))))))
theorem p1032p2103q1n8d3m1u1_0_6 : value p1032 p2103 1 8 3 (.live [1, 0, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [1, 0, 6] (by decide +kernel)
theorem p1032p2103q1n8d3m1u2_0_6 : value p1032 p2103 1 8 3 (.live [2, 0, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 0, 6] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_0_6 : value p1032 p2103 1 8 3 (.live [3, 0, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 0, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u0_5_3 : value p1032 p2103 1 7 4 (.live [0, 5, 3] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 6] 1), (.live [2, 0, 6] 1), (.live [3, 0, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u1_0_6 (join4 p1032p2103q1n8d3m1u2_0_6 (join4 p1032p2103q1n8d3m1u3_0_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u2_1_6 : value p1032 p2103 1 8 3 (.live [2, 1, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 1, 6] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_1_6 : value p1032 p2103 1 8 3 (.live [3, 1, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 1, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_5_3 : value p1032 p2103 1 7 4 (.live [1, 5, 3] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 6] 1), (.live [3, 1, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1_6 (join4 p1032p2103q1n8d3m1u3_1_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u3_2_6 : value p1032 p2103 1 8 3 (.live [3, 2, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 2, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_5_3 : value p1032 p2103 1 7 4 (.live [2, 5, 3] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_5 : value p1032 p2103 1 7 4 (.live [3, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_5 : value p1032 p2103 1 7 4 (.live [4, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_4 : value p1032 p2103 1 7 4 (.live [5, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_4 : value p1032 p2103 1 7 4 (.live [6, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u4_2 : value p1032 p2103 1 6 5 (.live [4, 2] 4) = 5940 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_5_3 (join4 p1032p2103q1n7d4m8u1_5_3 (join4 p1032p2103q1n7d4m8u2_5_3 (join4 p1032p2103q1n7d4m8u3_5 (join4 p1032p2103q1n7d4m8u4_5 (join4 p1032p2103q1n7d4m8u5_4 (join4 p1032p2103q1n7d4m8u6_4 doneSum4)))))))
theorem p1032p2103q1n8d3m1u1_0_7 : value p1032 p2103 1 8 3 (.live [1, 0, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [1, 0, 7] (by decide +kernel)
theorem p1032p2103q1n8d3m1u2_0_7 : value p1032 p2103 1 8 3 (.live [2, 0, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 0, 7] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_0_7 : value p1032 p2103 1 8 3 (.live [3, 0, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 0, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u0_6_3 : value p1032 p2103 1 7 4 (.live [0, 6, 3] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 7] 1), (.live [2, 0, 7] 1), (.live [3, 0, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u1_0_7 (join4 p1032p2103q1n8d3m1u2_0_7 (join4 p1032p2103q1n8d3m1u3_0_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u2_1_7 : value p1032 p2103 1 8 3 (.live [2, 1, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [2, 1, 7] (by decide +kernel)
theorem p1032p2103q1n8d3m1u3_1_7 : value p1032 p2103 1 8 3 (.live [3, 1, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 1, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_6_3 : value p1032 p2103 1 7 4 (.live [1, 6, 3] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 7] 1), (.live [3, 1, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1_7 (join4 p1032p2103q1n8d3m1u3_1_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u3_2_7 : value p1032 p2103 1 8 3 (.live [3, 2, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [3, 2, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_6_3 : value p1032 p2103 1 7 4 (.live [2, 6, 3] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_6 : value p1032 p2103 1 7 4 (.live [3, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_6 : value p1032 p2103 1 7 4 (.live [4, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u5_6 : value p1032 p2103 1 7 4 (.live [5, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u6_5 : value p1032 p2103 1 7 4 (.live [6, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u5_2 : value p1032 p2103 1 6 5 (.live [5, 2] 4) = 5940 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_6_3 (join4 p1032p2103q1n7d4m8u1_6_3 (join4 p1032p2103q1n7d4m8u2_6_3 (join4 p1032p2103q1n7d4m8u3_6 (join4 p1032p2103q1n7d4m8u4_6 (join4 p1032p2103q1n7d4m8u5_6 (join4 p1032p2103q1n7d4m8u6_5 doneSum4)))))))
theorem p1032p2103q1n5d6m2u2_1 : value p1032 p2103 1 5 6 (.live [2, 1] 2) = 27720 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 4), (.live [1, 3, 2] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n6d5m4u0_3_2 (join4 p1032p2103q1n6d5m4u1_3_2 (join4 p1032p2103q1n6d5m4u2_3 (join4 p1032p2103q1n6d5m4u3_2 (join4 p1032p2103q1n6d5m4u4_2 (join4 p1032p2103q1n6d5m4u5_2 doneSum4))))))
theorem p1032p2103q1n8d3m1u5_1 : value p1032 p2103 1 8 3 (.live [5, 1] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [5, 1] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_0_5 : value p1032 p2103 1 7 4 (.live [1, 0, 5] 8) = 3960 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1 (join4 p1032p2103q1n8d3m1u3_1 (join4 p1032p2103q1n8d3m1u4_1 (join4 p1032p2103q1n8d3m1u5_1 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u5_2 : value p1032 p2103 1 8 3 (.live [5, 2] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [5, 2] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_0_5 : value p1032 p2103 1 7 4 (.live [2, 0, 5] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2 (join4 p1032p2103q1n8d3m1u4_2 (join4 p1032p2103q1n8d3m1u5_2 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u5_3 : value p1032 p2103 1 8 3 (.live [5, 3] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [5, 3] (by decide +kernel)
theorem p1032p2103q1n7d4m8u3_0_5 : value p1032 p2103 1 7 4 (.live [3, 0, 5] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 p1032p2103q1n8d3m1u5_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u5_4 : value p1032 p2103 1 8 3 (.live [5, 4] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [5, 4] (by decide +kernel)
theorem p1032p2103q1n7d4m8u4_0_5 : value p1032 p2103 1 7 4 (.live [4, 0, 5] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u5_4 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u0_4_2 : value p1032 p2103 1 6 5 (.live [0, 4, 2] 4) = 9900 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 5] 8), (.live [2, 0, 5] 8), (.live [3, 0, 5] 8), (.live [4, 0, 5] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_1 (join4 p1032p2103q1n7d4m8u1_0_5 (join4 p1032p2103q1n7d4m8u2_0_5 (join4 p1032p2103q1n7d4m8u3_0_5 (join4 p1032p2103q1n7d4m8u4_0_5 (join4 p1032p2103q1n7d4m8u5_0 (join4 p1032p2103q1n7d4m8u6_0 doneSum4)))))))
theorem p1032p2103q1n7d4m8u2_1_5 : value p1032 p2103 1 7 4 (.live [2, 1, 5] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2 (join4 p1032p2103q1n8d3m1u4_2 (join4 p1032p2103q1n8d3m1u5_2 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u3_1_5 : value p1032 p2103 1 7 4 (.live [3, 1, 5] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 p1032p2103q1n8d3m1u5_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_1_5 : value p1032 p2103 1 7 4 (.live [4, 1, 5] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u5_4 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u1_4_2 : value p1032 p2103 1 6 5 (.live [1, 4, 2] 4) = 5940 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 5] 8), (.live [3, 1, 5] 8), (.live [4, 1, 5] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_2 (join4 p1032p2103q1n7d4m8u1_2 (join4 p1032p2103q1n7d4m8u2_1_5 (join4 p1032p2103q1n7d4m8u3_1_5 (join4 p1032p2103q1n7d4m8u4_1_5 (join4 p1032p2103q1n7d4m8u5_1 (join4 p1032p2103q1n7d4m8u6_1 doneSum4)))))))
theorem p1032p2103q1n7d4m8u3_2_5 : value p1032 p2103 1 7 4 (.live [3, 2, 5] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3 (join4 p1032p2103q1n8d3m1u5_3 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_2_5 : value p1032 p2103 1 7 4 (.live [4, 2, 5] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u5_4 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u2_4 : value p1032 p2103 1 6 5 (.live [2, 4] 4) = 2970 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 5] 8), (.live [4, 2, 5] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_3 (join4 p1032p2103q1n7d4m8u1_3 (join4 p1032p2103q1n7d4m8u2_3 (join4 p1032p2103q1n7d4m8u3_2_5 (join4 p1032p2103q1n7d4m8u4_2_5 (join4 p1032p2103q1n7d4m8u5_2 (join4 p1032p2103q1n7d4m8u6_2 doneSum4)))))))
theorem p1032p2103q1n7d4m8u0_4 : value p1032 p2103 1 7 4 (.live [0, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u1_4 : value p1032 p2103 1 7 4 (.live [1, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u2_4 : value p1032 p2103 1 7 4 (.live [2, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n7d4m8u4_3_5 : value p1032 p2103 1 7 4 (.live [4, 3, 5] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u5_4 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u3_4 : value p1032 p2103 1 6 5 (.live [3, 4] 4) = 990 := by
  refine node p1032 p2103 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3, 5] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_4 (join4 p1032p2103q1n7d4m8u1_4 (join4 p1032p2103q1n7d4m8u2_4 (join4 p1032p2103q1n7d4m8u3_4 (join4 p1032p2103q1n7d4m8u4_3_5 (join4 p1032p2103q1n7d4m8u5_3 (join4 p1032p2103q1n7d4m8u6_3 doneSum4)))))))
theorem p1032p2103q1n8d3m1u4_0_6 : value p1032 p2103 1 8 3 (.live [4, 0, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 0, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u0_5_4 : value p1032 p2103 1 7 4 (.live [0, 5, 4] 8) = 3960 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 6] 1), (.live [2, 0, 6] 1), (.live [3, 0, 6] 1), (.live [4, 0, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u1_0_6 (join4 p1032p2103q1n8d3m1u2_0_6 (join4 p1032p2103q1n8d3m1u3_0_6 (join4 p1032p2103q1n8d3m1u4_0_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_1_6 : value p1032 p2103 1 8 3 (.live [4, 1, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 1, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u1_5_4 : value p1032 p2103 1 7 4 (.live [1, 5, 4] 8) = 2970 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 6] 1), (.live [3, 1, 6] 1), (.live [4, 1, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u2_1_6 (join4 p1032p2103q1n8d3m1u3_1_6 (join4 p1032p2103q1n8d3m1u4_1_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_2_6 : value p1032 p2103 1 8 3 (.live [4, 2, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 2, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u2_5_4 : value p1032 p2103 1 7 4 (.live [2, 5, 4] 8) = 1980 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 6] 1), (.live [4, 2, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u3_2_6 (join4 p1032p2103q1n8d3m1u4_2_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n8d3m1u4_3_6 : value p1032 p2103 1 8 3 (.live [4, 3, 6] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 3, 6] (by decide +kernel)
theorem p1032p2103q1n7d4m8u3_5_4 : value p1032 p2103 1 7 4 (.live [3, 5, 4] 8) = 990 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u4_3_6 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
theorem p1032p2103q1n6d5m4u4_3 : value p1032 p2103 1 6 5 (.live [4, 3] 4) = 9900 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m8u0_5_4 (join4 p1032p2103q1n7d4m8u1_5_4 (join4 p1032p2103q1n7d4m8u2_5_4 (join4 p1032p2103q1n7d4m8u3_5_4 (join4 p1032p2103q1n7d4m8u4_5 (join4 p1032p2103q1n7d4m8u5_4 (join4 p1032p2103q1n7d4m8u6_4 doneSum4)))))))
theorem p1032p2103q1n8d3m1u4_0_7 : value p1032 p2103 1 8 3 (.live [4, 0, 7] 1) = 990 :=
  forced_value p1032 p2103 1 8 3 1 [4, 0, 7] (by decide +kernel)
theorem p1032p2103q1n7d4m8u0_6_4 : value p1032 p2103 1 7 4 (.live [0, 6, 4] 8) = 3960 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 7] 1), (.live [2, 0, 7] 1), (.live [3, 0, 7] 1), (.live [4, 0, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 8 3) (join4 p1032p2103q1n8d3m1u1_0_7 (join4 p1032p2103q1n8d3m1u2_0_7 (join4 p1032p2103q1n8d3m1u3_0_7 (join4 p1032p2103q1n8d3m1u4_0_7 (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) (join4 (dead p1032 p2103 1 8 3) doneSum4))))))))
end Races.Cert
