import Races30.History12340Part16
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q1n9d4m16u1_3_7 : value p12340 p10234 1 9 4 (.live [1, 3, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_3_7 : value p12340 p10234 1 9 4 (.live [2, 3, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_6 : value p12340 p10234 1 8 5 (.live [2, 6] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 7] 16), (.live [1, 3, 7] 16), (.live [2, 3, 7] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3_7 (join5 p12340p10234q1n9d4m16u1_3_7 (join5 p12340p10234q1n9d4m16u2_3_7 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_4_7 : value p12340 p10234 1 9 4 (.live [0, 4, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_4_7 : value p12340 p10234 1 9 4 (.live [1, 4, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_4_7 : value p12340 p10234 1 9 4 (.live [2, 4, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_5_8 : value p12340 p10234 1 10 3 (.live [3, 4, 5, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 5, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_4_7_2 : value p12340 p10234 1 9 4 (.live [3, 4, 7, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_5_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_6_2 : value p12340 p10234 1 8 5 (.live [3, 6, 2] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 7] 16), (.live [1, 4, 7] 16), (.live [2, 4, 7] 16), (.live [3, 4, 7, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4_7 (join5 p12340p10234q1n9d4m16u1_4_7 (join5 p12340p10234q1n9d4m16u2_4_7 (join5 p12340p10234q1n9d4m16u3_4_7_2 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_5_7 : value p12340 p10234 1 9 4 (.live [0, 5, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_5_7 : value p12340 p10234 1 9 4 (.live [1, 5, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_5_7 : value p12340 p10234 1 9 4 (.live [2, 5, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_6_8 : value p12340 p10234 1 10 3 (.live [3, 4, 6, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 6, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_5_7_2 : value p12340 p10234 1 9 4 (.live [3, 5, 7, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 6, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_6_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_6_8 : value p12340 p10234 1 10 3 (.live [3, 5, 6, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 6, 8] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_6_8 : value p12340 p10234 1 10 3 (.live [4, 5, 6, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 6, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_5_7_2 : value p12340 p10234 1 9 4 (.live [4, 5, 7, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 6, 8] 1), (.live [4, 5, 6, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_6_8 (join5 p12340p10234q1n10d3m1u4_5_6_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_6_2 : value p12340 p10234 1 8 5 (.live [4, 6, 2] 8) = 5148 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 7] 16), (.live [1, 5, 7] 16), (.live [2, 5, 7] 16), (.live [3, 5, 7, 2] 16), (.live [4, 5, 7, 2] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5_7 (join5 p12340p10234q1n9d4m16u1_5_7 (join5 p12340p10234q1n9d4m16u2_5_7 (join5 p12340p10234q1n9d4m16u3_5_7_2 (join5 p12340p10234q1n9d4m16u4_5_7_2 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_6_7 : value p12340 p10234 1 9 4 (.live [0, 6, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_6_7 : value p12340 p10234 1 9 4 (.live [1, 6, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_6_7 : value p12340 p10234 1 9 4 (.live [2, 6, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_7_8 : value p12340 p10234 1 10 3 (.live [3, 4, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 7, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_6_7_2 : value p12340 p10234 1 9 4 (.live [3, 6, 7, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 7, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_7_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_7_8 : value p12340 p10234 1 10 3 (.live [3, 5, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 7, 8] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_7_8 : value p12340 p10234 1 10 3 (.live [4, 5, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 7, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_6_7_2 : value p12340 p10234 1 9 4 (.live [4, 6, 7, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 7, 8] 1), (.live [4, 5, 7, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_7_8 (join5 p12340p10234q1n10d3m1u4_5_7_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_6_7_8 : value p12340 p10234 1 10 3 (.live [3, 6, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 6, 7, 8] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_6_7_8 : value p12340 p10234 1 10 3 (.live [4, 6, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 6, 7, 8] (by decide +kernel)
theorem p12340p10234q1n10d3m1u5_6_7_8 : value p12340 p10234 1 10 3 (.live [5, 6, 7, 8] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [5, 6, 7, 8] (by decide +kernel)
theorem p12340p10234q1n9d4m16u5_6_7_2 : value p12340 p10234 1 9 4 (.live [5, 6, 7, 2] 16) = 5148 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 6, 7, 8] 1), (.live [4, 6, 7, 8] 1), (.live [5, 6, 7, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_6_7_8 (join5 p12340p10234q1n10d3m1u4_6_7_8 (join5 p12340p10234q1n10d3m1u5_6_7_8 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_6_2 : value p12340 p10234 1 8 5 (.live [5, 6, 2] 8) = 10296 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 7] 16), (.live [1, 6, 7] 16), (.live [2, 6, 7] 16), (.live [3, 6, 7, 2] 16), (.live [4, 6, 7, 2] 16), (.live [5, 6, 7, 2] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6_7 (join5 p12340p10234q1n9d4m16u1_6_7 (join5 p12340p10234q1n9d4m16u2_6_7 (join5 p12340p10234q1n9d4m16u3_6_7_2 (join5 p12340p10234q1n9d4m16u4_6_7_2 (join5 p12340p10234q1n9d4m16u5_6_7_2 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u5_7 : value p12340 p10234 1 9 4 (.live [5, 7] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_7_5 : value p12340 p10234 1 9 4 (.live [6, 7, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_5 : value p12340 p10234 1 8 5 (.live [6, 5] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7, 5] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7 (join5 p12340p10234q1n9d4m16u1_7 (join5 p12340p10234q1n9d4m16u2_7 (join5 p12340p10234q1n9d4m16u3_7 (join5 p12340p10234q1n9d4m16u4_7 (join5 p12340p10234q1n9d4m16u5_7 (join5 p12340p10234q1n9d4m16u6_7_5 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u5_8 : value p12340 p10234 1 9 4 (.live [5, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u6_8_5 : value p12340 p10234 1 9 4 (.live [6, 8, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_5 : value p12340 p10234 1 9 4 (.live [7, 8, 5] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_5 : value p12340 p10234 1 8 5 (.live [7, 5] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8, 5] 16), (.live [7, 8, 5] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8 (join5 p12340p10234q1n9d4m16u3_8 (join5 p12340p10234q1n9d4m16u4_8 (join5 p12340p10234q1n9d4m16u5_8 (join5 p12340p10234q1n9d4m16u6_8_5 (join5 p12340p10234q1n9d4m16u7_8_5 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u5_2 : value p12340 p10234 1 7 6 (.live [5, 2] 4) = 17160 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_6 (join5 p12340p10234q1n8d5m8u1_6 (join5 p12340p10234q1n8d5m8u2_6 (join5 p12340p10234q1n8d5m8u3_6_2 (join5 p12340p10234q1n8d5m8u4_6_2 (join5 p12340p10234q1n8d5m8u5_6_2 (join5 p12340p10234q1n8d5m8u6_5 (join5 p12340p10234q1n8d5m8u7_5 doneSum5))))))))
theorem p12340p10234q1n9d4m16u0_1_8 : value p12340 p10234 1 9 4 (.live [0, 1, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u0_7 : value p12340 p10234 1 8 5 (.live [0, 7] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_1_8 (join5 p12340p10234q1n9d4m16u1_0 (join5 p12340p10234q1n9d4m16u2_0 (join5 p12340p10234q1n9d4m16u3_0 (join5 p12340p10234q1n9d4m16u4_0 (join5 p12340p10234q1n9d4m16u5_0 (join5 p12340p10234q1n9d4m16u6_0 (join5 p12340p10234q1n9d4m16u7_0 (join5 p12340p10234q1n9d4m16u8_0 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_2_8 : value p12340 p10234 1 9 4 (.live [0, 2, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_2_8 : value p12340 p10234 1 9 4 (.live [1, 2, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u1_7 : value p12340 p10234 1 8 5 (.live [1, 7] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 8] 16), (.live [1, 2, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_2_8 (join5 p12340p10234q1n9d4m16u1_2_8 (join5 p12340p10234q1n9d4m16u2_1 (join5 p12340p10234q1n9d4m16u3_1 (join5 p12340p10234q1n9d4m16u4_1 (join5 p12340p10234q1n9d4m16u5_1 (join5 p12340p10234q1n9d4m16u6_1 (join5 p12340p10234q1n9d4m16u7_1 (join5 p12340p10234q1n9d4m16u8_1 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_3_8 : value p12340 p10234 1 9 4 (.live [0, 3, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_3_8 : value p12340 p10234 1 9 4 (.live [1, 3, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_3_8 : value p12340 p10234 1 9 4 (.live [2, 3, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u2_7 : value p12340 p10234 1 8 5 (.live [2, 7] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 8] 16), (.live [1, 3, 8] 16), (.live [2, 3, 8] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_3_8 (join5 p12340p10234q1n9d4m16u1_3_8 (join5 p12340p10234q1n9d4m16u2_3_8 (join5 p12340p10234q1n9d4m16u3_2 (join5 p12340p10234q1n9d4m16u4_2 (join5 p12340p10234q1n9d4m16u5_2 (join5 p12340p10234q1n9d4m16u6_2 (join5 p12340p10234q1n9d4m16u7_2 (join5 p12340p10234q1n9d4m16u8_2 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_4_8 : value p12340 p10234 1 9 4 (.live [0, 4, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_4_8 : value p12340 p10234 1 9 4 (.live [1, 4, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_4_8 : value p12340 p10234 1 9 4 (.live [2, 4, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_5_9 : value p12340 p10234 1 10 3 (.live [3, 4, 5, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 5, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_4_8_2 : value p12340 p10234 1 9 4 (.live [3, 4, 8, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_5_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u3_7_2 : value p12340 p10234 1 8 5 (.live [3, 7, 2] 8) = 1716 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 8] 16), (.live [1, 4, 8] 16), (.live [2, 4, 8] 16), (.live [3, 4, 8, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_4_8 (join5 p12340p10234q1n9d4m16u1_4_8 (join5 p12340p10234q1n9d4m16u2_4_8 (join5 p12340p10234q1n9d4m16u3_4_8_2 (join5 p12340p10234q1n9d4m16u4_3 (join5 p12340p10234q1n9d4m16u5_3 (join5 p12340p10234q1n9d4m16u6_3 (join5 p12340p10234q1n9d4m16u7_3 (join5 p12340p10234q1n9d4m16u8_3 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_5_8 : value p12340 p10234 1 9 4 (.live [0, 5, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_5_8 : value p12340 p10234 1 9 4 (.live [1, 5, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_5_8 : value p12340 p10234 1 9 4 (.live [2, 5, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_6_9 : value p12340 p10234 1 10 3 (.live [3, 4, 6, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 6, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_5_8_2 : value p12340 p10234 1 9 4 (.live [3, 5, 8, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 6, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_6_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_6_9 : value p12340 p10234 1 10 3 (.live [3, 5, 6, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 6, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_6_9 : value p12340 p10234 1 10 3 (.live [4, 5, 6, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 6, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_5_8_2 : value p12340 p10234 1 9 4 (.live [4, 5, 8, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 6, 9] 1), (.live [4, 5, 6, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_6_9 (join5 p12340p10234q1n10d3m1u4_5_6_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u4_7_2 : value p12340 p10234 1 8 5 (.live [4, 7, 2] 8) = 5148 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 8] 16), (.live [1, 5, 8] 16), (.live [2, 5, 8] 16), (.live [3, 5, 8, 2] 16), (.live [4, 5, 8, 2] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_5_8 (join5 p12340p10234q1n9d4m16u1_5_8 (join5 p12340p10234q1n9d4m16u2_5_8 (join5 p12340p10234q1n9d4m16u3_5_8_2 (join5 p12340p10234q1n9d4m16u4_5_8_2 (join5 p12340p10234q1n9d4m16u5_4 (join5 p12340p10234q1n9d4m16u6_4 (join5 p12340p10234q1n9d4m16u7_4 (join5 p12340p10234q1n9d4m16u8_4 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_6_8 : value p12340 p10234 1 9 4 (.live [0, 6, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_6_8 : value p12340 p10234 1 9 4 (.live [1, 6, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_6_8 : value p12340 p10234 1 9 4 (.live [2, 6, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_7_9 : value p12340 p10234 1 10 3 (.live [3, 4, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 7, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_6_8_2 : value p12340 p10234 1 9 4 (.live [3, 6, 8, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 7, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_7_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_7_9 : value p12340 p10234 1 10 3 (.live [3, 5, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 7, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_7_9 : value p12340 p10234 1 10 3 (.live [4, 5, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 7, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_6_8_2 : value p12340 p10234 1 9 4 (.live [4, 6, 8, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 7, 9] 1), (.live [4, 5, 7, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_7_9 (join5 p12340p10234q1n10d3m1u4_5_7_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_6_7_9 : value p12340 p10234 1 10 3 (.live [3, 6, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 6, 7, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_6_7_9 : value p12340 p10234 1 10 3 (.live [4, 6, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 6, 7, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u5_6_7_9 : value p12340 p10234 1 10 3 (.live [5, 6, 7, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [5, 6, 7, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u5_6_8_2 : value p12340 p10234 1 9 4 (.live [5, 6, 8, 2] 16) = 5148 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 6, 7, 9] 1), (.live [4, 6, 7, 9] 1), (.live [5, 6, 7, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_6_7_9 (join5 p12340p10234q1n10d3m1u4_6_7_9 (join5 p12340p10234q1n10d3m1u5_6_7_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u5_7_2 : value p12340 p10234 1 8 5 (.live [5, 7, 2] 8) = 10296 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 8] 16), (.live [1, 6, 8] 16), (.live [2, 6, 8] 16), (.live [3, 6, 8, 2] 16), (.live [4, 6, 8, 2] 16), (.live [5, 6, 8, 2] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_6_8 (join5 p12340p10234q1n9d4m16u1_6_8 (join5 p12340p10234q1n9d4m16u2_6_8 (join5 p12340p10234q1n9d4m16u3_6_8_2 (join5 p12340p10234q1n9d4m16u4_6_8_2 (join5 p12340p10234q1n9d4m16u5_6_8_2 (join5 p12340p10234q1n9d4m16u6_5 (join5 p12340p10234q1n9d4m16u7_5 (join5 p12340p10234q1n9d4m16u8_5 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u0_7_8 : value p12340 p10234 1 9 4 (.live [0, 7, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u1_7_8 : value p12340 p10234 1 9 4 (.live [1, 7, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u2_7_8 : value p12340 p10234 1 9 4 (.live [2, 7, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_4_8_9 : value p12340 p10234 1 10 3 (.live [3, 4, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 4, 8, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u3_7_8_2 : value p12340 p10234 1 9 4 (.live [3, 7, 8, 2] 16) = 1716 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 4, 8, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_4_8_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_5_8_9 : value p12340 p10234 1 10 3 (.live [3, 5, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 5, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_5_8_9 : value p12340 p10234 1 10 3 (.live [4, 5, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 5, 8, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u4_7_8_2 : value p12340 p10234 1 9 4 (.live [4, 7, 8, 2] 16) = 3432 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 5, 8, 9] 1), (.live [4, 5, 8, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_5_8_9 (join5 p12340p10234q1n10d3m1u4_5_8_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_6_8_9 : value p12340 p10234 1 10 3 (.live [3, 6, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 6, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_6_8_9 : value p12340 p10234 1 10 3 (.live [4, 6, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 6, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u5_6_8_9 : value p12340 p10234 1 10 3 (.live [5, 6, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [5, 6, 8, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u5_7_8_2 : value p12340 p10234 1 9 4 (.live [5, 7, 8, 2] 16) = 5148 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 6, 8, 9] 1), (.live [4, 6, 8, 9] 1), (.live [5, 6, 8, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_6_8_9 (join5 p12340p10234q1n10d3m1u4_6_8_9 (join5 p12340p10234q1n10d3m1u5_6_8_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n10d3m1u3_7_8_9 : value p12340 p10234 1 10 3 (.live [3, 7, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [3, 7, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u4_7_8_9 : value p12340 p10234 1 10 3 (.live [4, 7, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [4, 7, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u5_7_8_9 : value p12340 p10234 1 10 3 (.live [5, 7, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [5, 7, 8, 9] (by decide +kernel)
theorem p12340p10234q1n10d3m1u6_7_8_9 : value p12340 p10234 1 10 3 (.live [6, 7, 8, 9] 1) = 1716 :=
  forced_value p12340 p10234 1 10 3 1 [6, 7, 8, 9] (by decide +kernel)
theorem p12340p10234q1n9d4m16u6_7_8_2 : value p12340 p10234 1 9 4 (.live [6, 7, 8, 2] 16) = 6864 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, (.live [3, 7, 8, 9] 1), (.live [4, 7, 8, 9] 1), (.live [5, 7, 8, 9] 1), (.live [6, 7, 8, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 p12340p10234q1n10d3m1u3_7_8_9 (join5 p12340p10234q1n10d3m1u4_7_8_9 (join5 p12340p10234q1n10d3m1u5_7_8_9 (join5 p12340p10234q1n10d3m1u6_7_8_9 (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u6_7_2 : value p12340 p10234 1 8 5 (.live [6, 7, 2] 8) = 17160 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 8] 16), (.live [1, 7, 8] 16), (.live [2, 7, 8] 16), (.live [3, 7, 8, 2] 16), (.live [4, 7, 8, 2] 16), (.live [5, 7, 8, 2] 16), (.live [6, 7, 8, 2] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_7_8 (join5 p12340p10234q1n9d4m16u1_7_8 (join5 p12340p10234q1n9d4m16u2_7_8 (join5 p12340p10234q1n9d4m16u3_7_8_2 (join5 p12340p10234q1n9d4m16u4_7_8_2 (join5 p12340p10234q1n9d4m16u5_7_8_2 (join5 p12340p10234q1n9d4m16u6_7_8_2 (join5 p12340p10234q1n9d4m16u7_6 (join5 p12340p10234q1n9d4m16u8_6 doneSum5)))))))))
theorem p12340p10234q1n9d4m16u6_8 : value p12340 p10234 1 9 4 (.live [6, 8] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n9d4m16u7_8_6 : value p12340 p10234 1 9 4 (.live [7, 8, 6] 16) = 0 := by
  refine node p12340 p10234 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) (join5 (dead p12340 p10234 1 10 3) doneSum5))))))))))
theorem p12340p10234q1n8d5m8u7_6 : value p12340 p10234 1 8 5 (.live [7, 6] 8) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8, 6] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n9d4m16u0_8 (join5 p12340p10234q1n9d4m16u1_8 (join5 p12340p10234q1n9d4m16u2_8 (join5 p12340p10234q1n9d4m16u3_8 (join5 p12340p10234q1n9d4m16u4_8 (join5 p12340p10234q1n9d4m16u5_8 (join5 p12340p10234q1n9d4m16u6_8 (join5 p12340p10234q1n9d4m16u7_8_6 (join5 p12340p10234q1n9d4m16u8_7 doneSum5)))))))))
theorem p12340p10234q1n7d6m4u6_2 : value p12340 p10234 1 7 6 (.live [6, 2] 4) = 34320 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m8u0_7 (join5 p12340p10234q1n8d5m8u1_7 (join5 p12340p10234q1n8d5m8u2_7 (join5 p12340p10234q1n8d5m8u3_7_2 (join5 p12340p10234q1n8d5m8u4_7_2 (join5 p12340p10234q1n8d5m8u5_7_2 (join5 p12340p10234q1n8d5m8u6_7_2 (join5 p12340p10234q1n8d5m8u7_6 doneSum5))))))))
theorem p12340p10234q1n6d7m2u2_1 : value p12340 p10234 1 6 7 (.live [2, 1] 2) = 85800 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3, 1] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n7d6m4u0_3 (join5 p12340p10234q1n7d6m4u1_3 (join5 p12340p10234q1n7d6m4u2_3_1 (join5 p12340p10234q1n7d6m4u3_2 (join5 p12340p10234q1n7d6m4u4_2 (join5 p12340p10234q1n7d6m4u5_2 (join5 p12340p10234q1n7d6m4u6_2 doneSum5)))))))
theorem p12340p10234q1n8d5m15u0_1_5 : value p12340 p10234 1 8 5 (.live [0, 1, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u1_0 : value p12340 p10234 1 8 5 (.live [1, 0] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u0_4 : value p12340 p10234 1 7 6 (.live [0, 4] 7) = 1235520 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_1_5 (join5 p12340p10234q1n8d5m15u1_0 (join5 p12340p10234q1n8d5m15u2_0 (join5 p12340p10234q1n8d5m15u3_0 (join5 p12340p10234q1n8d5m15u4_0 (join5 p12340p10234q1n8d5m15u5_0 (join5 p12340p10234q1n8d5m15u6_0 (join5 p12340p10234q1n8d5m15u7_0 doneSum5))))))))
theorem p12340p10234q1n8d5m15u0_2_5 : value p12340 p10234 1 8 5 (.live [0, 2, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u1_2_5 : value p12340 p10234 1 8 5 (.live [1, 2, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u2_1 : value p12340 p10234 1 8 5 (.live [2, 1] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u1_4 : value p12340 p10234 1 7 6 (.live [1, 4] 7) = 1235520 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5] 15), (.live [1, 2, 5] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_2_5 (join5 p12340p10234q1n8d5m15u1_2_5 (join5 p12340p10234q1n8d5m15u2_1 (join5 p12340p10234q1n8d5m15u3_1 (join5 p12340p10234q1n8d5m15u4_1 (join5 p12340p10234q1n8d5m15u5_1 (join5 p12340p10234q1n8d5m15u6_1 (join5 p12340p10234q1n8d5m15u7_1 doneSum5))))))))
theorem p12340p10234q1n8d5m15u0_3_5 : value p12340 p10234 1 8 5 (.live [0, 3, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u1_3_5 : value p12340 p10234 1 8 5 (.live [1, 3, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n12d1m17u1_0 : value p12340 p10234 1 12 1 (.live [1, 0] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [1, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m24u0_1_4_5 : value p12340 p10234 1 11 2 (.live [0, 1, 4, 5] 24) = 14 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 5] 16), (.live [1, 0] 17), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_2_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u1_0 : value p12340 p10234 1 11 2 (.live [1, 0] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [1, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m25u2_0 : value p12340 p10234 1 11 2 (.live [2, 0] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [2, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m25u3_0 : value p12340 p10234 1 11 2 (.live [3, 0] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [3, 0] (by decide +kernel)
theorem p12340p10234q1n10d3m28u0_3_4_5 : value p12340 p10234 1 10 3 (.live [0, 3, 4, 5] 28) = 482 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 24), (.live [1, 0] 25), (.live [2, 0] 25), (.live [3, 0] 25), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_1_4_5 (join5 p12340p10234q1n11d2m25u1_0 (join5 p12340p10234q1n11d2m25u2_0 (join5 p12340p10234q1n11d2m25u3_0 (join5 p12340p10234q1n11d2m24u4_0 (join5 p12340p10234q1n11d2m24u5_0 (join5 p12340p10234q1n11d2m24u6_0 (join5 p12340p10234q1n11d2m24u7_0 (join5 p12340p10234q1n11d2m24u8_0 (join5 p12340p10234q1n11d2m24u9_0 (join5 p12340p10234q1n11d2m24u10_0 doneSum5)))))))))))
theorem p12340p10234q1n12d1m17u2_0 : value p12340 p10234 1 12 1 (.live [2, 0] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [2, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m24u0_2_4_5 : value p12340 p10234 1 11 2 (.live [0, 2, 4, 5] 24) = 27 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 5] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_3_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m17u2_1 : value p12340 p10234 1 12 1 (.live [2, 1] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [2, 1] (by decide +kernel)
theorem p12340p10234q1n11d2m24u1_2_4_5 : value p12340 p10234 1 11 2 (.live [1, 2, 4, 5] 24) = 16 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 5] 16), (.live [1, 2, 3, 5] 16), (.live [2, 1] 17), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_3_5 (join5 p12340p10234q1n12d1m16u1_2_3_5 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u2_1 : value p12340 p10234 1 11 2 (.live [2, 1] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [2, 1] (by decide +kernel)
theorem p12340p10234q1n11d2m25u3_1 : value p12340 p10234 1 11 2 (.live [3, 1] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [3, 1] (by decide +kernel)
theorem p12340p10234q1n10d3m28u1_3_4_5 : value p12340 p10234 1 10 3 (.live [1, 3, 4, 5] 28) = 355 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 24), (.live [1, 2, 4, 5] 24), (.live [2, 1] 25), (.live [3, 1] 25), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_2_4_5 (join5 p12340p10234q1n11d2m24u1_2_4_5 (join5 p12340p10234q1n11d2m25u2_1 (join5 p12340p10234q1n11d2m25u3_1 (join5 p12340p10234q1n11d2m24u4_1 (join5 p12340p10234q1n11d2m24u5_1 (join5 p12340p10234q1n11d2m24u6_1 (join5 p12340p10234q1n11d2m24u7_1 (join5 p12340p10234q1n11d2m24u8_1 (join5 p12340p10234q1n11d2m24u9_1 (join5 p12340p10234q1n11d2m24u10_1 doneSum5)))))))))))
theorem p12340p10234q1n12d1m17u3_0 : value p12340 p10234 1 12 1 (.live [3, 0] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [3, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m24u0_3_4_5 : value p12340 p10234 1 11 2 (.live [0, 3, 4, 5] 24) = 40 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 17), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_4_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m17u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m17u3_1 : value p12340 p10234 1 12 1 (.live [3, 1] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [3, 1] (by decide +kernel)
theorem p12340p10234q1n11d2m24u1_3_4_5 : value p12340 p10234 1 11 2 (.live [1, 3, 4, 5] 24) = 29 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 16), (.live [1, 2, 4, 5] 16), (.live [2, 1] 17), (.live [3, 1] 17), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_4_5 (join5 p12340p10234q1n12d1m16u1_2_4_5 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m17u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u2_3_4_5 : value p12340 p10234 1 12 1 (.live [2, 3, 4, 5] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m17u3_2 : value p12340 p10234 1 12 1 (.live [3, 2] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [3, 2] (by decide +kernel)
theorem p12340p10234q1n11d2m24u2_3_4_5 : value p12340 p10234 1 11 2 (.live [2, 3, 4, 5] 24) = 19 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 16), (.live [1, 3, 4, 5] 16), (.live [2, 3, 4, 5] 16), (.live [3, 2] 17), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_4_5 (join5 p12340p10234q1n12d1m16u1_3_4_5 (join5 p12340p10234q1n12d1m16u2_3_4_5 (join5 p12340p10234q1n12d1m17u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u3_2 : value p12340 p10234 1 11 2 (.live [3, 2] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [3, 2] (by decide +kernel)
theorem p12340p10234q1n10d3m28u2_3_4_5 : value p12340 p10234 1 10 3 (.live [2, 3, 4, 5] 28) = 244 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 24), (.live [1, 3, 4, 5] 24), (.live [2, 3, 4, 5] 24), (.live [3, 2] 25), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_3_4_5 (join5 p12340p10234q1n11d2m24u1_3_4_5 (join5 p12340p10234q1n11d2m24u2_3_4_5 (join5 p12340p10234q1n11d2m25u3_2 (join5 p12340p10234q1n11d2m24u4_2 (join5 p12340p10234q1n11d2m24u5_2 (join5 p12340p10234q1n11d2m24u6_2 (join5 p12340p10234q1n11d2m24u7_2 (join5 p12340p10234q1n11d2m24u8_2 (join5 p12340p10234q1n11d2m24u9_2 (join5 p12340p10234q1n11d2m24u10_2 doneSum5)))))))))))
theorem p12340p10234q1n10d3m29u3_2 : value p12340 p10234 1 10 3 (.live [3, 2] 29) = 1716 :=
  forced_value p12340 p10234 1 10 3 29 [3, 2] (by decide +kernel)
theorem p12340p10234q1n9d4m30u2_3_4_6 : value p12340 p10234 1 9 4 (.live [2, 3, 4, 6] 30) = 3006 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 28), (.live [1, 3, 4, 5] 28), (.live [2, 3, 4, 5] 28), (.live [3, 2] 29), (.live [4, 2] 28), (.live [5, 2] 28), (.live [6, 2] 28), (.live [7, 2] 28), (.live [8, 2] 28), (.live [9, 2] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n10d3m28u0_3_4_5 (join5 p12340p10234q1n10d3m28u1_3_4_5 (join5 p12340p10234q1n10d3m28u2_3_4_5 (join5 p12340p10234q1n10d3m29u3_2 (join5 p12340p10234q1n10d3m28u4_2 (join5 p12340p10234q1n10d3m28u5_2 (join5 p12340p10234q1n10d3m28u6_2 (join5 p12340p10234q1n10d3m28u7_2 (join5 p12340p10234q1n10d3m28u8_2 (join5 p12340p10234q1n10d3m28u9_2 doneSum5))))))))))
theorem p12340p10234q1n8d5m15u2_3_5_1 : value p12340 p10234 1 8 5 (.live [2, 3, 5, 1] 15) = 140286 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 3, 4, 6] 30), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 p12340p10234q1n9d4m30u2_3_4_6 (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u3_2 : value p12340 p10234 1 8 5 (.live [3, 2] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u4_2 : value p12340 p10234 1 8 5 (.live [4, 2] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u5_2 : value p12340 p10234 1 8 5 (.live [5, 2] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u6_2 : value p12340 p10234 1 8 5 (.live [6, 2] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u7_2 : value p12340 p10234 1 8 5 (.live [7, 2] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u2_4_1 : value p12340 p10234 1 7 6 (.live [2, 4, 1] 7) = 1221366 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5] 15), (.live [1, 3, 5] 15), (.live [2, 3, 5, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_3_5 (join5 p12340p10234q1n8d5m15u1_3_5 (join5 p12340p10234q1n8d5m15u2_3_5_1 (join5 p12340p10234q1n8d5m15u3_2 (join5 p12340p10234q1n8d5m15u4_2 (join5 p12340p10234q1n8d5m15u5_2 (join5 p12340p10234q1n8d5m15u6_2 (join5 p12340p10234q1n8d5m15u7_2 doneSum5))))))))
theorem p12340p10234q1n8d5m15u0_4_5 : value p12340 p10234 1 8 5 (.live [0, 4, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u1_4_5 : value p12340 p10234 1 8 5 (.live [1, 4, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n10d3m28u0_3_4_6 : value p12340 p10234 1 10 3 (.live [0, 3, 4, 6] 28) = 482 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 24), (.live [1, 0] 25), (.live [2, 0] 25), (.live [3, 0] 25), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_1_4_5 (join5 p12340p10234q1n11d2m25u1_0 (join5 p12340p10234q1n11d2m25u2_0 (join5 p12340p10234q1n11d2m25u3_0 (join5 p12340p10234q1n11d2m24u4_0 (join5 p12340p10234q1n11d2m24u5_0 (join5 p12340p10234q1n11d2m24u6_0 (join5 p12340p10234q1n11d2m24u7_0 (join5 p12340p10234q1n11d2m24u8_0 (join5 p12340p10234q1n11d2m24u9_0 (join5 p12340p10234q1n11d2m24u10_0 doneSum5)))))))))))
theorem p12340p10234q1n10d3m28u1_3_4_6 : value p12340 p10234 1 10 3 (.live [1, 3, 4, 6] 28) = 355 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 24), (.live [1, 2, 4, 5] 24), (.live [2, 1] 25), (.live [3, 1] 25), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_2_4_5 (join5 p12340p10234q1n11d2m24u1_2_4_5 (join5 p12340p10234q1n11d2m25u2_1 (join5 p12340p10234q1n11d2m25u3_1 (join5 p12340p10234q1n11d2m24u4_1 (join5 p12340p10234q1n11d2m24u5_1 (join5 p12340p10234q1n11d2m24u6_1 (join5 p12340p10234q1n11d2m24u7_1 (join5 p12340p10234q1n11d2m24u8_1 (join5 p12340p10234q1n11d2m24u9_1 (join5 p12340p10234q1n11d2m24u10_1 doneSum5)))))))))))
theorem p12340p10234q1n10d3m28u2_3_4_6 : value p12340 p10234 1 10 3 (.live [2, 3, 4, 6] 28) = 244 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 24), (.live [1, 3, 4, 5] 24), (.live [2, 3, 4, 5] 24), (.live [3, 2] 25), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_3_4_5 (join5 p12340p10234q1n11d2m24u1_3_4_5 (join5 p12340p10234q1n11d2m24u2_3_4_5 (join5 p12340p10234q1n11d2m25u3_2 (join5 p12340p10234q1n11d2m24u4_2 (join5 p12340p10234q1n11d2m24u5_2 (join5 p12340p10234q1n11d2m24u6_2 (join5 p12340p10234q1n11d2m24u7_2 (join5 p12340p10234q1n11d2m24u8_2 (join5 p12340p10234q1n11d2m24u9_2 (join5 p12340p10234q1n11d2m24u10_2 doneSum5)))))))))))
theorem p12340p10234q1n9d4m30u2_3_5_6 : value p12340 p10234 1 9 4 (.live [2, 3, 5, 6] 30) = 3006 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 6] 28), (.live [1, 3, 4, 6] 28), (.live [2, 3, 4, 6] 28), (.live [3, 2] 29), (.live [4, 2] 28), (.live [5, 2] 28), (.live [6, 2] 28), (.live [7, 2] 28), (.live [8, 2] 28), (.live [9, 2] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n10d3m28u0_3_4_6 (join5 p12340p10234q1n10d3m28u1_3_4_6 (join5 p12340p10234q1n10d3m28u2_3_4_6 (join5 p12340p10234q1n10d3m29u3_2 (join5 p12340p10234q1n10d3m28u4_2 (join5 p12340p10234q1n10d3m28u5_2 (join5 p12340p10234q1n10d3m28u6_2 (join5 p12340p10234q1n10d3m28u7_2 (join5 p12340p10234q1n10d3m28u8_2 (join5 p12340p10234q1n10d3m28u9_2 doneSum5))))))))))
theorem p12340p10234q1n8d5m15u2_4_5_1 : value p12340 p10234 1 8 5 (.live [2, 4, 5, 1] 15) = 140286 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 3, 5, 6] 30), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 p12340p10234q1n9d4m30u2_3_5_6 (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n11d2m24u0_1_4_6 : value p12340 p10234 1 11 2 (.live [0, 1, 4, 6] 24) = 14 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 5] 16), (.live [1, 0] 17), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_2_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u0_3_5_6 : value p12340 p10234 1 10 3 (.live [0, 3, 5, 6] 28) = 482 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 6] 24), (.live [1, 0] 25), (.live [2, 0] 25), (.live [3, 0] 25), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_1_4_6 (join5 p12340p10234q1n11d2m25u1_0 (join5 p12340p10234q1n11d2m25u2_0 (join5 p12340p10234q1n11d2m25u3_0 (join5 p12340p10234q1n11d2m24u4_0 (join5 p12340p10234q1n11d2m24u5_0 (join5 p12340p10234q1n11d2m24u6_0 (join5 p12340p10234q1n11d2m24u7_0 (join5 p12340p10234q1n11d2m24u8_0 (join5 p12340p10234q1n11d2m24u9_0 (join5 p12340p10234q1n11d2m24u10_0 doneSum5)))))))))))
theorem p12340p10234q1n11d2m24u0_2_4_6 : value p12340 p10234 1 11 2 (.live [0, 2, 4, 6] 24) = 27 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 5] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_3_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n11d2m24u1_2_4_6 : value p12340 p10234 1 11 2 (.live [1, 2, 4, 6] 24) = 16 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 5] 16), (.live [1, 2, 3, 5] 16), (.live [2, 1] 17), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_3_5 (join5 p12340p10234q1n12d1m16u1_2_3_5 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u1_3_5_6 : value p12340 p10234 1 10 3 (.live [1, 3, 5, 6] 28) = 355 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 6] 24), (.live [1, 2, 4, 6] 24), (.live [2, 1] 25), (.live [3, 1] 25), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_2_4_6 (join5 p12340p10234q1n11d2m24u1_2_4_6 (join5 p12340p10234q1n11d2m25u2_1 (join5 p12340p10234q1n11d2m25u3_1 (join5 p12340p10234q1n11d2m24u4_1 (join5 p12340p10234q1n11d2m24u5_1 (join5 p12340p10234q1n11d2m24u6_1 (join5 p12340p10234q1n11d2m24u7_1 (join5 p12340p10234q1n11d2m24u8_1 (join5 p12340p10234q1n11d2m24u9_1 (join5 p12340p10234q1n11d2m24u10_1 doneSum5)))))))))))
theorem p12340p10234q1n11d2m24u0_3_4_6 : value p12340 p10234 1 11 2 (.live [0, 3, 4, 6] 24) = 40 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 17), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_4_5 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m17u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n11d2m24u1_3_4_6 : value p12340 p10234 1 11 2 (.live [1, 3, 4, 6] 24) = 29 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 16), (.live [1, 2, 4, 5] 16), (.live [2, 1] 17), (.live [3, 1] 17), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_4_5 (join5 p12340p10234q1n12d1m16u1_2_4_5 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m17u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n11d2m24u2_3_4_6 : value p12340 p10234 1 11 2 (.live [2, 3, 4, 6] 24) = 19 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 16), (.live [1, 3, 4, 5] 16), (.live [2, 3, 4, 5] 16), (.live [3, 2] 17), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_4_5 (join5 p12340p10234q1n12d1m16u1_3_4_5 (join5 p12340p10234q1n12d1m16u2_3_4_5 (join5 p12340p10234q1n12d1m17u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u2_3_5_6 : value p12340 p10234 1 10 3 (.live [2, 3, 5, 6] 28) = 244 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 6] 24), (.live [1, 3, 4, 6] 24), (.live [2, 3, 4, 6] 24), (.live [3, 2] 25), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_3_4_6 (join5 p12340p10234q1n11d2m24u1_3_4_6 (join5 p12340p10234q1n11d2m24u2_3_4_6 (join5 p12340p10234q1n11d2m25u3_2 (join5 p12340p10234q1n11d2m24u4_2 (join5 p12340p10234q1n11d2m24u5_2 (join5 p12340p10234q1n11d2m24u6_2 (join5 p12340p10234q1n11d2m24u7_2 (join5 p12340p10234q1n11d2m24u8_2 (join5 p12340p10234q1n11d2m24u9_2 (join5 p12340p10234q1n11d2m24u10_2 doneSum5)))))))))))
theorem p12340p10234q1n10d3m29u4_2 : value p12340 p10234 1 10 3 (.live [4, 2] 29) = 1716 :=
  forced_value p12340 p10234 1 10 3 29 [4, 2] (by decide +kernel)
theorem p12340p10234q1n9d4m30u2_4_5_6 : value p12340 p10234 1 9 4 (.live [2, 4, 5, 6] 30) = 4718 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5, 6] 28), (.live [1, 3, 5, 6] 28), (.live [2, 3, 5, 6] 28), (.live [3, 2] 29), (.live [4, 2] 29), (.live [5, 2] 28), (.live [6, 2] 28), (.live [7, 2] 28), (.live [8, 2] 28), (.live [9, 2] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n10d3m28u0_3_5_6 (join5 p12340p10234q1n10d3m28u1_3_5_6 (join5 p12340p10234q1n10d3m28u2_3_5_6 (join5 p12340p10234q1n10d3m29u3_2 (join5 p12340p10234q1n10d3m29u4_2 (join5 p12340p10234q1n10d3m28u5_2 (join5 p12340p10234q1n10d3m28u6_2 (join5 p12340p10234q1n10d3m28u7_2 (join5 p12340p10234q1n10d3m28u8_2 (join5 p12340p10234q1n10d3m28u9_2 doneSum5))))))))))
theorem p12340p10234q1n12d1m16u0_1_2_6 : value p12340 p10234 1 12 1 (.live [0, 1, 2, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_1_5_6 : value p12340 p10234 1 11 2 (.live [0, 1, 5, 6] 24) = 14 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 6] 16), (.live [1, 0] 17), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_2_6 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u4_0 : value p12340 p10234 1 11 2 (.live [4, 0] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [4, 0] (by decide +kernel)
end Races.Cert
