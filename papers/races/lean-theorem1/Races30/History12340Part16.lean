import Races30.History12340Part15
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q1n9d4m16u7_8_0 : value p12340 p10234 1 9 4 (.live [7, 8, 0] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u8_7 : value p12340 p10234 1 9 4 (.live [8, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_0 : value p12340 p10234 1 8 5 (.live [7, 0] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8, 0] 16), (.live [2, 8, 0] 16), (.live [3, 8, 0] 16), (.live [4, 8, 0] 16), (.live [5, 8, 0] 16), (.live [6, 8, 0] 16), (.live [7, 8, 0] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8_0 (join5 p12340p10234q1n9d4m16u2_8_0 (join5 p12340p10234q1n9d4m16u3_8_0 (join5 p12340p10234q1n9d4m16u4_8_0 (join5 p12340p10234q1n9d4m16u5_8_0 (join5 p12340p10234q1n9d4m16u6_8_0 (join5 p12340p10234q1n9d4m16u7_8_0 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u0_3 : value p12340 p10234 1 7 6 (.live [0, 3] 4) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_1_4 (join5 p12340p10234q1n8d5m8u1_0 (join5 p12340p10234q1n8d5m8u2_0 (join5 p12340p10234q1n8d5m8u3_0 (join5 p12340p10234q1n8d5m8u4_0 (join5 p12340p10234q1n8d5m8u5_0 (join5 p12340p10234q1n8d5m8u6_0 (join5 p12340p10234q1n8d5m8u7_0 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_3_5 : value p12340 p10234 1 9 4 (.live [0, 1, 3, 5] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u1_0 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_2_4 : value p12340 p10234 1 8 5 (.live [0, 2, 4] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_3_5 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n10d3m1u2_0 : value p12340 p10234 1 10 3 (.live [2, 0] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [2, 0] (by decide +kernel)
theorem p12340p10234q1n9d4m16u0_2_3_5 : value p12340 p10234 1 9 4 (.live [0, 2, 3, 5] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u1_0 (join5 p12340p10234q1n10d3m1u2_0 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u2_1 : value p12340 p10234 1 10 3 (.live [2, 1] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [2, 1] (by decide +kernel)
theorem p12340p10234q1n9d4m16u1_2_3_5 : value p12340 p10234 1 9 4 (.live [1, 2, 3, 5] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u2_1 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_2_4 : value p12340 p10234 1 8 5 (.live [1, 2, 4] 8) = 5148 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 5] 16), (.live [1, 2, 3, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_3_5 (join5 p12340p10234q1n9d4m16u1_2_3_5 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_3 : value p12340 p10234 1 9 4 (.live [1, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_3_1 : value p12340 p10234 1 9 4 (.live [2, 3, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_1 : value p12340 p10234 1 8 5 (.live [2, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3 (join5 p12340p10234q1n9d4m16u1_3 (join5 p12340p10234q1n9d4m16u2_3_1 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_4 : value p12340 p10234 1 9 4 (.live [1, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_4_1 : value p12340 p10234 1 9 4 (.live [2, 4, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_4_1 : value p12340 p10234 1 9 4 (.live [3, 4, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_1 : value p12340 p10234 1 8 5 (.live [3, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4, 1] 16), (.live [3, 4, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4 (join5 p12340p10234q1n9d4m16u1_4 (join5 p12340p10234q1n9d4m16u2_4_1 (join5 p12340p10234q1n9d4m16u3_4_1 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_5 : value p12340 p10234 1 9 4 (.live [1, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_5_1 : value p12340 p10234 1 9 4 (.live [2, 5, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_5_1 : value p12340 p10234 1 9 4 (.live [3, 5, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_5_1 : value p12340 p10234 1 9 4 (.live [4, 5, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_1 : value p12340 p10234 1 8 5 (.live [4, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5, 1] 16), (.live [3, 5, 1] 16), (.live [4, 5, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5 (join5 p12340p10234q1n9d4m16u1_5 (join5 p12340p10234q1n9d4m16u2_5_1 (join5 p12340p10234q1n9d4m16u3_5_1 (join5 p12340p10234q1n9d4m16u4_5_1 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_6 : value p12340 p10234 1 9 4 (.live [1, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_6_1 : value p12340 p10234 1 9 4 (.live [2, 6, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_6_1 : value p12340 p10234 1 9 4 (.live [3, 6, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_6_1 : value p12340 p10234 1 9 4 (.live [4, 6, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_6_1 : value p12340 p10234 1 9 4 (.live [5, 6, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_1 : value p12340 p10234 1 8 5 (.live [5, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6, 1] 16), (.live [3, 6, 1] 16), (.live [4, 6, 1] 16), (.live [5, 6, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6 (join5 p12340p10234q1n9d4m16u1_6 (join5 p12340p10234q1n9d4m16u2_6_1 (join5 p12340p10234q1n9d4m16u3_6_1 (join5 p12340p10234q1n9d4m16u4_6_1 (join5 p12340p10234q1n9d4m16u5_6_1 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_7 : value p12340 p10234 1 9 4 (.live [1, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_7_1 : value p12340 p10234 1 9 4 (.live [2, 7, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_7_1 : value p12340 p10234 1 9 4 (.live [3, 7, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_7_1 : value p12340 p10234 1 9 4 (.live [4, 7, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_7_1 : value p12340 p10234 1 9 4 (.live [5, 7, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_7_1 : value p12340 p10234 1 9 4 (.live [6, 7, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_1 : value p12340 p10234 1 8 5 (.live [6, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7, 1] 16), (.live [3, 7, 1] 16), (.live [4, 7, 1] 16), (.live [5, 7, 1] 16), (.live [6, 7, 1] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7 (join5 p12340p10234q1n9d4m16u1_7 (join5 p12340p10234q1n9d4m16u2_7_1 (join5 p12340p10234q1n9d4m16u3_7_1 (join5 p12340p10234q1n9d4m16u4_7_1 (join5 p12340p10234q1n9d4m16u5_7_1 (join5 p12340p10234q1n9d4m16u6_7_1 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u1_8 : value p12340 p10234 1 9 4 (.live [1, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_8_1 : value p12340 p10234 1 9 4 (.live [2, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_8_1 : value p12340 p10234 1 9 4 (.live [3, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_8_1 : value p12340 p10234 1 9 4 (.live [4, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_8_1 : value p12340 p10234 1 9 4 (.live [5, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_8_1 : value p12340 p10234 1 9 4 (.live [6, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_1 : value p12340 p10234 1 9 4 (.live [7, 8, 1] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_1 : value p12340 p10234 1 8 5 (.live [7, 1] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8, 1] 16), (.live [3, 8, 1] 16), (.live [4, 8, 1] 16), (.live [5, 8, 1] 16), (.live [6, 8, 1] 16), (.live [7, 8, 1] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8_1 (join5 p12340p10234q1n9d4m16u3_8_1 (join5 p12340p10234q1n9d4m16u4_8_1 (join5 p12340p10234q1n9d4m16u5_8_1 (join5 p12340p10234q1n9d4m16u6_8_1 (join5 p12340p10234q1n9d4m16u7_8_1 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u1_3 : value p12340 p10234 1 7 6 (.live [1, 3] 4) = 6864 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_2_4 (join5 p12340p10234q1n8d5m8u1_2_4 (join5 p12340p10234q1n8d5m8u2_1 (join5 p12340p10234q1n8d5m8u3_1 (join5 p12340p10234q1n8d5m8u4_1 (join5 p12340p10234q1n8d5m8u5_1 (join5 p12340p10234q1n8d5m8u6_1 (join5 p12340p10234q1n8d5m8u7_1 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_4_5 : value p12340 p10234 1 9 4 (.live [0, 1, 4, 5] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u1_0 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_3_4 : value p12340 p10234 1 8 5 (.live [0, 3, 4] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_4_5 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_2_4_5 : value p12340 p10234 1 9 4 (.live [0, 2, 4, 5] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u1_0 (join5 p12340p10234q1n10d3m1u2_0 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_2_4_5 : value p12340 p10234 1 9 4 (.live [1, 2, 4, 5] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u2_1 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_3_4 : value p12340 p10234 1 8 5 (.live [1, 3, 4] 8) = 5148 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 16), (.live [1, 2, 4, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_4_5 (join5 p12340p10234q1n9d4m16u1_2_4_5 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n10d3m1u3_0 : value p12340 p10234 1 10 3 (.live [3, 0] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 0] (by decide +kernel)
theorem p12340p10234q1n9d4m16u0_3_4_5 : value p12340 p10234 1 9 4 (.live [0, 3, 4, 5] 16) = 5148 := by
  refine node p12340 p10234 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u1_0 (join5 p12340p10234q1n10d3m1u2_0 (join5 p12340p10234q1n10d3m1u3_0 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_1 : value p12340 p10234 1 10 3 (.live [3, 1] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 1] (by decide +kernel)
theorem p12340p10234q1n9d4m16u1_3_4_5 : value p12340 p10234 1 9 4 (.live [1, 3, 4, 5] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u2_1 (join5 p12340p10234q1n10d3m1u3_1 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_2 : value p12340 p10234 1 10 3 (.live [3, 2] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 2] (by decide +kernel)
theorem p12340p10234q1n9d4m16u2_3_4_5 : value p12340 p10234 1 9 4 (.live [2, 3, 4, 5] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_2 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_3_4_1 : value p12340 p10234 1 8 5 (.live [2, 3, 4, 1] 8) = 10296 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 16), (.live [1, 3, 4, 5] 16), (.live [2, 3, 4, 5] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3_4_5 (join5 p12340p10234q1n9d4m16u1_3_4_5 (join5 p12340p10234q1n9d4m16u2_3_4_5 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u2_4 : value p12340 p10234 1 9 4 (.live [2, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_4_2 : value p12340 p10234 1 9 4 (.live [3, 4, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_2 : value p12340 p10234 1 8 5 (.live [3, 2] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4 (join5 p12340p10234q1n9d4m16u1_4 (join5 p12340p10234q1n9d4m16u2_4 (join5 p12340p10234q1n9d4m16u3_4_2 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u2_5 : value p12340 p10234 1 9 4 (.live [2, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_5_2 : value p12340 p10234 1 9 4 (.live [3, 5, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_5_2 : value p12340 p10234 1 9 4 (.live [4, 5, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_2 : value p12340 p10234 1 8 5 (.live [4, 2] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5, 2] 16), (.live [4, 5, 2] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5 (join5 p12340p10234q1n9d4m16u1_5 (join5 p12340p10234q1n9d4m16u2_5 (join5 p12340p10234q1n9d4m16u3_5_2 (join5 p12340p10234q1n9d4m16u4_5_2 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u2_6 : value p12340 p10234 1 9 4 (.live [2, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_6_2 : value p12340 p10234 1 9 4 (.live [3, 6, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_6_2 : value p12340 p10234 1 9 4 (.live [4, 6, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_6_2 : value p12340 p10234 1 9 4 (.live [5, 6, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_2 : value p12340 p10234 1 8 5 (.live [5, 2] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6, 2] 16), (.live [4, 6, 2] 16), (.live [5, 6, 2] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6 (join5 p12340p10234q1n9d4m16u1_6 (join5 p12340p10234q1n9d4m16u2_6 (join5 p12340p10234q1n9d4m16u3_6_2 (join5 p12340p10234q1n9d4m16u4_6_2 (join5 p12340p10234q1n9d4m16u5_6_2 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u2_7 : value p12340 p10234 1 9 4 (.live [2, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_7_2 : value p12340 p10234 1 9 4 (.live [3, 7, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_7_2 : value p12340 p10234 1 9 4 (.live [4, 7, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_7_2 : value p12340 p10234 1 9 4 (.live [5, 7, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_7_2 : value p12340 p10234 1 9 4 (.live [6, 7, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_2 : value p12340 p10234 1 8 5 (.live [6, 2] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7, 2] 16), (.live [4, 7, 2] 16), (.live [5, 7, 2] 16), (.live [6, 7, 2] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7 (join5 p12340p10234q1n9d4m16u1_7 (join5 p12340p10234q1n9d4m16u2_7 (join5 p12340p10234q1n9d4m16u3_7_2 (join5 p12340p10234q1n9d4m16u4_7_2 (join5 p12340p10234q1n9d4m16u5_7_2 (join5 p12340p10234q1n9d4m16u6_7_2 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u2_8 : value p12340 p10234 1 9 4 (.live [2, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u3_8_2 : value p12340 p10234 1 9 4 (.live [3, 8, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_8_2 : value p12340 p10234 1 9 4 (.live [4, 8, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_8_2 : value p12340 p10234 1 9 4 (.live [5, 8, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_8_2 : value p12340 p10234 1 9 4 (.live [6, 8, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_2 : value p12340 p10234 1 9 4 (.live [7, 8, 2] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_2 : value p12340 p10234 1 8 5 (.live [7, 2] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8, 2] 16), (.live [4, 8, 2] 16), (.live [5, 8, 2] 16), (.live [6, 8, 2] 16), (.live [7, 8, 2] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8 (join5 p12340p10234q1n9d4m16u3_8_2 (join5 p12340p10234q1n9d4m16u4_8_2 (join5 p12340p10234q1n9d4m16u5_8_2 (join5 p12340p10234q1n9d4m16u6_8_2 (join5 p12340p10234q1n9d4m16u7_8_2 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u2_3_1 : value p12340 p10234 1 7 6 (.live [2, 3, 1] 4) = 17160 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4, 1] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_3_4 (join5 p12340p10234q1n8d5m8u1_3_4 (join5 p12340p10234q1n8d5m8u2_3_4_1 (join5 p12340p10234q1n8d5m8u3_2 (join5 p12340p10234q1n8d5m8u4_2 (join5 p12340p10234q1n8d5m8u5_2 (join5 p12340p10234q1n8d5m8u6_2 (join5 p12340p10234q1n8d5m8u7_2 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_5 : value p12340 p10234 1 9 4 (.live [0, 1, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_4 : value p12340 p10234 1 8 5 (.live [0, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_5 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_2_5 : value p12340 p10234 1 9 4 (.live [0, 2, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_2_5 : value p12340 p10234 1 9 4 (.live [1, 2, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_4 : value p12340 p10234 1 8 5 (.live [1, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5] 16), (.live [1, 2, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_5 (join5 p12340p10234q1n9d4m16u1_2_5 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_3_5 : value p12340 p10234 1 9 4 (.live [0, 3, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_3_5 : value p12340 p10234 1 9 4 (.live [1, 3, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_3_5 : value p12340 p10234 1 9 4 (.live [2, 3, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_4 : value p12340 p10234 1 8 5 (.live [2, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5] 16), (.live [1, 3, 5] 16), (.live [2, 3, 5] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3_5 (join5 p12340p10234q1n9d4m16u1_3_5 (join5 p12340p10234q1n9d4m16u2_3_5 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_4_5 : value p12340 p10234 1 9 4 (.live [0, 4, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_4_5 : value p12340 p10234 1 9 4 (.live [1, 4, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_4_5 : value p12340 p10234 1 9 4 (.live [2, 4, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_5_6 : value p12340 p10234 1 10 3 (.live [3, 4, 5, 6] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 5, 6] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_4_5_2 : value p12340 p10234 1 9 4 (.live [3, 4, 5, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_5_6 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_4_2 : value p12340 p10234 1 8 5 (.live [3, 4, 2] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5] 16), (.live [1, 4, 5] 16), (.live [2, 4, 5] 16), (.live [3, 4, 5, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4_5 (join5 p12340p10234q1n9d4m16u1_4_5 (join5 p12340p10234q1n9d4m16u2_4_5 (join5 p12340p10234q1n9d4m16u3_4_5_2 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u3_5 : value p12340 p10234 1 9 4 (.live [3, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_5_3 : value p12340 p10234 1 9 4 (.live [4, 5, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_3 : value p12340 p10234 1 8 5 (.live [4, 3] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5 (join5 p12340p10234q1n9d4m16u1_5 (join5 p12340p10234q1n9d4m16u2_5 (join5 p12340p10234q1n9d4m16u3_5 (join5 p12340p10234q1n9d4m16u4_5_3 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u3_6 : value p12340 p10234 1 9 4 (.live [3, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_6_3 : value p12340 p10234 1 9 4 (.live [4, 6, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_6_3 : value p12340 p10234 1 9 4 (.live [5, 6, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_3 : value p12340 p10234 1 8 5 (.live [5, 3] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6, 3] 16), (.live [5, 6, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6 (join5 p12340p10234q1n9d4m16u1_6 (join5 p12340p10234q1n9d4m16u2_6 (join5 p12340p10234q1n9d4m16u3_6 (join5 p12340p10234q1n9d4m16u4_6_3 (join5 p12340p10234q1n9d4m16u5_6_3 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u3_7 : value p12340 p10234 1 9 4 (.live [3, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_7_3 : value p12340 p10234 1 9 4 (.live [4, 7, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_7_3 : value p12340 p10234 1 9 4 (.live [5, 7, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_7_3 : value p12340 p10234 1 9 4 (.live [6, 7, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_3 : value p12340 p10234 1 8 5 (.live [6, 3] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7, 3] 16), (.live [5, 7, 3] 16), (.live [6, 7, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7 (join5 p12340p10234q1n9d4m16u1_7 (join5 p12340p10234q1n9d4m16u2_7 (join5 p12340p10234q1n9d4m16u3_7 (join5 p12340p10234q1n9d4m16u4_7_3 (join5 p12340p10234q1n9d4m16u5_7_3 (join5 p12340p10234q1n9d4m16u6_7_3 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u3_8 : value p12340 p10234 1 9 4 (.live [3, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u4_8_3 : value p12340 p10234 1 9 4 (.live [4, 8, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_8_3 : value p12340 p10234 1 9 4 (.live [5, 8, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_8_3 : value p12340 p10234 1 9 4 (.live [6, 8, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_3 : value p12340 p10234 1 9 4 (.live [7, 8, 3] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_3 : value p12340 p10234 1 8 5 (.live [7, 3] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8, 3] 16), (.live [5, 8, 3] 16), (.live [6, 8, 3] 16), (.live [7, 8, 3] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8 (join5 p12340p10234q1n9d4m16u3_8 (join5 p12340p10234q1n9d4m16u4_8_3 (join5 p12340p10234q1n9d4m16u5_8_3 (join5 p12340p10234q1n9d4m16u6_8_3 (join5 p12340p10234q1n9d4m16u7_8_3 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u3_2 : value p12340 p10234 1 7 6 (.live [3, 2] 4) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_4 (join5 p12340p10234q1n8d5m8u1_4 (join5 p12340p10234q1n8d5m8u2_4 (join5 p12340p10234q1n8d5m8u3_4_2 (join5 p12340p10234q1n8d5m8u4_3 (join5 p12340p10234q1n8d5m8u5_3 (join5 p12340p10234q1n8d5m8u6_3 (join5 p12340p10234q1n8d5m8u7_3 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_6 : value p12340 p10234 1 9 4 (.live [0, 1, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_5 : value p12340 p10234 1 8 5 (.live [0, 5] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 6] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_6 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_2_6 : value p12340 p10234 1 9 4 (.live [0, 2, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_2_6 : value p12340 p10234 1 9 4 (.live [1, 2, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_5 : value p12340 p10234 1 8 5 (.live [1, 5] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 6] 16), (.live [1, 2, 6] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_6 (join5 p12340p10234q1n9d4m16u1_2_6 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_3_6 : value p12340 p10234 1 9 4 (.live [0, 3, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_3_6 : value p12340 p10234 1 9 4 (.live [1, 3, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_3_6 : value p12340 p10234 1 9 4 (.live [2, 3, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_5 : value p12340 p10234 1 8 5 (.live [2, 5] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 6] 16), (.live [1, 3, 6] 16), (.live [2, 3, 6] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3_6 (join5 p12340p10234q1n9d4m16u1_3_6 (join5 p12340p10234q1n9d4m16u2_3_6 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_4_6 : value p12340 p10234 1 9 4 (.live [0, 4, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_4_6 : value p12340 p10234 1 9 4 (.live [1, 4, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_4_6 : value p12340 p10234 1 9 4 (.live [2, 4, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_5_7 : value p12340 p10234 1 10 3 (.live [3, 4, 5, 7] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 5, 7] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_4_6_2 : value p12340 p10234 1 9 4 (.live [3, 4, 6, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_5_7 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_5_2 : value p12340 p10234 1 8 5 (.live [3, 5, 2] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6] 16), (.live [1, 4, 6] 16), (.live [2, 4, 6] 16), (.live [3, 4, 6, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4_6 (join5 p12340p10234q1n9d4m16u1_4_6 (join5 p12340p10234q1n9d4m16u2_4_6 (join5 p12340p10234q1n9d4m16u3_4_6_2 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_5_6 : value p12340 p10234 1 9 4 (.live [0, 5, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_5_6 : value p12340 p10234 1 9 4 (.live [1, 5, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_5_6 : value p12340 p10234 1 9 4 (.live [2, 5, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_6_7 : value p12340 p10234 1 10 3 (.live [3, 4, 6, 7] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 6, 7] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_5_6_2 : value p12340 p10234 1 9 4 (.live [3, 5, 6, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 6, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_6_7 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_6_7 : value p12340 p10234 1 10 3 (.live [3, 5, 6, 7] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_6_7 : value p12340 p10234 1 10 3 (.live [4, 5, 6, 7] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_5_6_2 : value p12340 p10234 1 9 4 (.live [4, 5, 6, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 6, 7] 1), (.live [4, 5, 6, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_6_7 (join5 p12340p10234q1n10d3m1u4_5_6_7 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_5_2 : value p12340 p10234 1 8 5 (.live [4, 5, 2] 8) = 5148 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6] 16), (.live [1, 5, 6] 16), (.live [2, 5, 6] 16), (.live [3, 5, 6, 2] 16), (.live [4, 5, 6, 2] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5_6 (join5 p12340p10234q1n9d4m16u1_5_6 (join5 p12340p10234q1n9d4m16u2_5_6 (join5 p12340p10234q1n9d4m16u3_5_6_2 (join5 p12340p10234q1n9d4m16u4_5_6_2 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u4_6 : value p12340 p10234 1 9 4 (.live [4, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_6_4 : value p12340 p10234 1 9 4 (.live [5, 6, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_4 : value p12340 p10234 1 8 5 (.live [5, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6, 4] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6 (join5 p12340p10234q1n9d4m16u1_6 (join5 p12340p10234q1n9d4m16u2_6 (join5 p12340p10234q1n9d4m16u3_6 (join5 p12340p10234q1n9d4m16u4_6 (join5 p12340p10234q1n9d4m16u5_6_4 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u4_7 : value p12340 p10234 1 9 4 (.live [4, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_7_4 : value p12340 p10234 1 9 4 (.live [5, 7, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_7_4 : value p12340 p10234 1 9 4 (.live [6, 7, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_4 : value p12340 p10234 1 8 5 (.live [6, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7, 4] 16), (.live [6, 7, 4] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7 (join5 p12340p10234q1n9d4m16u1_7 (join5 p12340p10234q1n9d4m16u2_7 (join5 p12340p10234q1n9d4m16u3_7 (join5 p12340p10234q1n9d4m16u4_7 (join5 p12340p10234q1n9d4m16u5_7_4 (join5 p12340p10234q1n9d4m16u6_7_4 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u4_8 : value p12340 p10234 1 9 4 (.live [4, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u5_8_4 : value p12340 p10234 1 9 4 (.live [5, 8, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_8_4 : value p12340 p10234 1 9 4 (.live [6, 8, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_4 : value p12340 p10234 1 9 4 (.live [7, 8, 4] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_4 : value p12340 p10234 1 8 5 (.live [7, 4] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8, 4] 16), (.live [6, 8, 4] 16), (.live [7, 8, 4] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8 (join5 p12340p10234q1n9d4m16u3_8 (join5 p12340p10234q1n9d4m16u4_8 (join5 p12340p10234q1n9d4m16u5_8_4 (join5 p12340p10234q1n9d4m16u6_8_4 (join5 p12340p10234q1n9d4m16u7_8_4 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u4_2 : value p12340 p10234 1 7 6 (.live [4, 2] 4) = 6864 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_5 (join5 p12340p10234q1n8d5m8u1_5 (join5 p12340p10234q1n8d5m8u2_5 (join5 p12340p10234q1n8d5m8u3_5_2 (join5 p12340p10234q1n8d5m8u4_5_2 (join5 p12340p10234q1n8d5m8u5_4 (join5 p12340p10234q1n8d5m8u6_4 (join5 p12340p10234q1n8d5m8u7_4 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_7 : value p12340 p10234 1 9 4 (.live [0, 1, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_6 : value p12340 p10234 1 8 5 (.live [0, 6] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 7] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_7 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_2_7 : value p12340 p10234 1 9 4 (.live [0, 2, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_2_7 : value p12340 p10234 1 9 4 (.live [1, 2, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_6 : value p12340 p10234 1 8 5 (.live [1, 6] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 7] 16), (.live [1, 2, 7] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_7 (join5 p12340p10234q1n9d4m16u1_2_7 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_3_7 : value p12340 p10234 1 9 4 (.live [0, 3, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
end Races.Cert
