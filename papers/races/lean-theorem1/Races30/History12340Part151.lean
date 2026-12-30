import Races30.History12340Part150
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q1n11d2m16u4_8_10_1 : value p12340 p40123 1 11 2 (.live [4, 8, 10, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 9, 11] 1), (.live [3, 5, 9, 11] 1), (.live [4, 5, 9, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_9_11 (join5 p12340p40123q1n12d1m1u3_5_9_11 (join5 p12340p40123q1n12d1m1u4_5_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_6_9_11 : value p12340 p40123 1 12 1 (.live [2, 6, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_6_9_11 : value p12340 p40123 1 12 1 (.live [3, 6, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_6_9_11 : value p12340 p40123 1 12 1 (.live [4, 6, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_6_9_11 : value p12340 p40123 1 12 1 (.live [5, 6, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u5_8_10_1 : value p12340 p40123 1 11 2 (.live [5, 8, 10, 1] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 6, 9, 11] 1), (.live [3, 6, 9, 11] 1), (.live [4, 6, 9, 11] 1), (.live [5, 6, 9, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_6_9_11 (join5 p12340p40123q1n12d1m1u3_6_9_11 (join5 p12340p40123q1n12d1m1u4_6_9_11 (join5 p12340p40123q1n12d1m1u5_6_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_7_9_11 : value p12340 p40123 1 12 1 (.live [2, 7, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_7_9_11 : value p12340 p40123 1 12 1 (.live [3, 7, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_7_9_11 : value p12340 p40123 1 12 1 (.live [4, 7, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_7_9_11 : value p12340 p40123 1 12 1 (.live [5, 7, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_7_9_11 : value p12340 p40123 1 12 1 (.live [6, 7, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u6_8_10_1 : value p12340 p40123 1 11 2 (.live [6, 8, 10, 1] 16) = 65 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 7, 9, 11] 1), (.live [3, 7, 9, 11] 1), (.live [4, 7, 9, 11] 1), (.live [5, 7, 9, 11] 1), (.live [6, 7, 9, 11] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_7_9_11 (join5 p12340p40123q1n12d1m1u3_7_9_11 (join5 p12340p40123q1n12d1m1u4_7_9_11 (join5 p12340p40123q1n12d1m1u5_7_9_11 (join5 p12340p40123q1n12d1m1u6_7_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_8_9_11 : value p12340 p40123 1 12 1 (.live [2, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_8_9_11 : value p12340 p40123 1 12 1 (.live [3, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_8_9_11 : value p12340 p40123 1 12 1 (.live [4, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_8_9_11 : value p12340 p40123 1 12 1 (.live [5, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_8_9_11 : value p12340 p40123 1 12 1 (.live [6, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u7_8_9_11 : value p12340 p40123 1 12 1 (.live [7, 8, 9, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [7, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u7_8_10_1 : value p12340 p40123 1 11 2 (.live [7, 8, 10, 1] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 8, 9, 11] 1), (.live [3, 8, 9, 11] 1), (.live [4, 8, 9, 11] 1), (.live [5, 8, 9, 11] 1), (.live [6, 8, 9, 11] 1), (.live [7, 8, 9, 11] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_8_9_11 (join5 p12340p40123q1n12d1m1u3_8_9_11 (join5 p12340p40123q1n12d1m1u4_8_9_11 (join5 p12340p40123q1n12d1m1u5_8_9_11 (join5 p12340p40123q1n12d1m1u6_8_9_11 (join5 p12340p40123q1n12d1m1u7_8_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u7_9_1 : value p12340 p40123 1 10 3 (.live [7, 9, 1] 24) = 273 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 10] 16), (.live [1, 8, 10] 16), (.live [2, 8, 10, 1] 16), (.live [3, 8, 10, 1] 16), (.live [4, 8, 10, 1] 16), (.live [5, 8, 10, 1] 16), (.live [6, 8, 10, 1] 16), (.live [7, 8, 10, 1] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_8_10 (join5 p12340p40123q1n11d2m16u1_8_10 (join5 p12340p40123q1n11d2m16u2_8_10_1 (join5 p12340p40123q1n11d2m16u3_8_10_1 (join5 p12340p40123q1n11d2m16u4_8_10_1 (join5 p12340p40123q1n11d2m16u5_8_10_1 (join5 p12340p40123q1n11d2m16u6_8_10_1 (join5 p12340p40123q1n11d2m16u7_8_10_1 (join5 p12340p40123q1n11d2m16u8_7 (join5 p12340p40123q1n11d2m16u9_7 (join5 p12340p40123q1n11d2m16u10_7 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_9_10 : value p12340 p40123 1 11 2 (.live [0, 9, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_9_10 : value p12340 p40123 1 11 2 (.live [1, 9, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_10_11 : value p12340 p40123 1 12 1 (.live [2, 3, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_9_10_1 : value p12340 p40123 1 11 2 (.live [2, 9, 10, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 10, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_10_11 : value p12340 p40123 1 12 1 (.live [2, 4, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_10_11 : value p12340 p40123 1 12 1 (.live [3, 4, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_9_10_1 : value p12340 p40123 1 11 2 (.live [3, 9, 10, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 10, 11] 1), (.live [3, 4, 10, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_10_11 (join5 p12340p40123q1n12d1m1u3_4_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_10_11 : value p12340 p40123 1 12 1 (.live [2, 5, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_10_11 : value p12340 p40123 1 12 1 (.live [3, 5, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_10_11 : value p12340 p40123 1 12 1 (.live [4, 5, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_9_10_1 : value p12340 p40123 1 11 2 (.live [4, 9, 10, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 10, 11] 1), (.live [3, 5, 10, 11] 1), (.live [4, 5, 10, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_10_11 (join5 p12340p40123q1n12d1m1u3_5_10_11 (join5 p12340p40123q1n12d1m1u4_5_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_6_10_11 : value p12340 p40123 1 12 1 (.live [2, 6, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_6_10_11 : value p12340 p40123 1 12 1 (.live [3, 6, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_6_10_11 : value p12340 p40123 1 12 1 (.live [4, 6, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_6_10_11 : value p12340 p40123 1 12 1 (.live [5, 6, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u5_9_10_1 : value p12340 p40123 1 11 2 (.live [5, 9, 10, 1] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 6, 10, 11] 1), (.live [3, 6, 10, 11] 1), (.live [4, 6, 10, 11] 1), (.live [5, 6, 10, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_6_10_11 (join5 p12340p40123q1n12d1m1u3_6_10_11 (join5 p12340p40123q1n12d1m1u4_6_10_11 (join5 p12340p40123q1n12d1m1u5_6_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_7_10_11 : value p12340 p40123 1 12 1 (.live [2, 7, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_7_10_11 : value p12340 p40123 1 12 1 (.live [3, 7, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_7_10_11 : value p12340 p40123 1 12 1 (.live [4, 7, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_7_10_11 : value p12340 p40123 1 12 1 (.live [5, 7, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_7_10_11 : value p12340 p40123 1 12 1 (.live [6, 7, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u6_9_10_1 : value p12340 p40123 1 11 2 (.live [6, 9, 10, 1] 16) = 65 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 7, 10, 11] 1), (.live [3, 7, 10, 11] 1), (.live [4, 7, 10, 11] 1), (.live [5, 7, 10, 11] 1), (.live [6, 7, 10, 11] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_7_10_11 (join5 p12340p40123q1n12d1m1u3_7_10_11 (join5 p12340p40123q1n12d1m1u4_7_10_11 (join5 p12340p40123q1n12d1m1u5_7_10_11 (join5 p12340p40123q1n12d1m1u6_7_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_8_10_11 : value p12340 p40123 1 12 1 (.live [2, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_8_10_11 : value p12340 p40123 1 12 1 (.live [3, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_8_10_11 : value p12340 p40123 1 12 1 (.live [4, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_8_10_11 : value p12340 p40123 1 12 1 (.live [5, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_8_10_11 : value p12340 p40123 1 12 1 (.live [6, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u7_8_10_11 : value p12340 p40123 1 12 1 (.live [7, 8, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [7, 8, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u7_9_10_1 : value p12340 p40123 1 11 2 (.live [7, 9, 10, 1] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 8, 10, 11] 1), (.live [3, 8, 10, 11] 1), (.live [4, 8, 10, 11] 1), (.live [5, 8, 10, 11] 1), (.live [6, 8, 10, 11] 1), (.live [7, 8, 10, 11] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_8_10_11 (join5 p12340p40123q1n12d1m1u3_8_10_11 (join5 p12340p40123q1n12d1m1u4_8_10_11 (join5 p12340p40123q1n12d1m1u5_8_10_11 (join5 p12340p40123q1n12d1m1u6_8_10_11 (join5 p12340p40123q1n12d1m1u7_8_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_9_10_11 : value p12340 p40123 1 12 1 (.live [2, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_9_10_11 : value p12340 p40123 1 12 1 (.live [3, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_9_10_11 : value p12340 p40123 1 12 1 (.live [4, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_9_10_11 : value p12340 p40123 1 12 1 (.live [5, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_9_10_11 : value p12340 p40123 1 12 1 (.live [6, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u7_9_10_11 : value p12340 p40123 1 12 1 (.live [7, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [7, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m1u8_9_10_11 : value p12340 p40123 1 12 1 (.live [8, 9, 10, 11] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [8, 9, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m16u8_9_10_1 : value p12340 p40123 1 11 2 (.live [8, 9, 10, 1] 16) = 91 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 9, 10, 11] 1), (.live [3, 9, 10, 11] 1), (.live [4, 9, 10, 11] 1), (.live [5, 9, 10, 11] 1), (.live [6, 9, 10, 11] 1), (.live [7, 9, 10, 11] 1), (.live [8, 9, 10, 11] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_9_10_11 (join5 p12340p40123q1n12d1m1u3_9_10_11 (join5 p12340p40123q1n12d1m1u4_9_10_11 (join5 p12340p40123q1n12d1m1u5_9_10_11 (join5 p12340p40123q1n12d1m1u6_9_10_11 (join5 p12340p40123q1n12d1m1u7_9_10_11 (join5 p12340p40123q1n12d1m1u8_9_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u8_9_1 : value p12340 p40123 1 10 3 (.live [8, 9, 1] 24) = 364 := by
  refine node p12340 p40123 (states := [(.live [0, 9, 10] 16), (.live [1, 9, 10] 16), (.live [2, 9, 10, 1] 16), (.live [3, 9, 10, 1] 16), (.live [4, 9, 10, 1] 16), (.live [5, 9, 10, 1] 16), (.live [6, 9, 10, 1] 16), (.live [7, 9, 10, 1] 16), (.live [8, 9, 10, 1] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_9_10 (join5 p12340p40123q1n11d2m16u1_9_10 (join5 p12340p40123q1n11d2m16u2_9_10_1 (join5 p12340p40123q1n11d2m16u3_9_10_1 (join5 p12340p40123q1n11d2m16u4_9_10_1 (join5 p12340p40123q1n11d2m16u5_9_10_1 (join5 p12340p40123q1n11d2m16u6_9_10_1 (join5 p12340p40123q1n11d2m16u7_9_10_1 (join5 p12340p40123q1n11d2m16u8_9_10_1 (join5 p12340p40123q1n11d2m16u9_8 (join5 p12340p40123q1n11d2m16u10_8 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u8_10 : value p12340 p40123 1 11 2 (.live [8, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u9_10_8 : value p12340 p40123 1 11 2 (.live [9, 10, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u9_8 : value p12340 p40123 1 10 3 (.live [9, 8] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10, 8] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_10 (join5 p12340p40123q1n11d2m16u1_10 (join5 p12340p40123q1n11d2m16u2_10 (join5 p12340p40123q1n11d2m16u3_10 (join5 p12340p40123q1n11d2m16u4_10 (join5 p12340p40123q1n11d2m16u5_10 (join5 p12340p40123q1n11d2m16u6_10 (join5 p12340p40123q1n11d2m16u7_10 (join5 p12340p40123q1n11d2m16u8_10 (join5 p12340p40123q1n11d2m16u9_10_8 (join5 p12340p40123q1n11d2m16u10_9 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u8_1 : value p12340 p40123 1 9 4 (.live [8, 1] 28) = 1092 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 24), (.live [1, 9] 24), (.live [2, 9, 1] 24), (.live [3, 9, 1] 24), (.live [4, 9, 1] 24), (.live [5, 9, 1] 24), (.live [6, 9, 1] 24), (.live [7, 9, 1] 24), (.live [8, 9, 1] 24), (.live [9, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_9 (join5 p12340p40123q1n10d3m24u1_9 (join5 p12340p40123q1n10d3m24u2_9_1 (join5 p12340p40123q1n10d3m24u3_9_1 (join5 p12340p40123q1n10d3m24u4_9_1 (join5 p12340p40123q1n10d3m24u5_9_1 (join5 p12340p40123q1n10d3m24u6_9_1 (join5 p12340p40123q1n10d3m24u7_9_1 (join5 p12340p40123q1n10d3m24u8_9_1 (join5 p12340p40123q1n10d3m24u9_8 doneSum5))))))))))
theorem p12340p40123q1n8d5m14u1_2_3_7 : value p12340 p40123 1 8 5 (.live [1, 2, 3, 7] 14) = 23062 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 4] 28), (.live [1, 2, 3, 4] 28), (.live [2, 1] 28), (.live [3, 1] 28), (.live [4, 1] 28), (.live [5, 1] 28), (.live [6, 1] 28), (.live [7, 1] 28), (.live [8, 1] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n9d4m28u0_2_3_4 (join5 p12340p40123q1n9d4m28u1_2_3_4 (join5 p12340p40123q1n9d4m28u2_1 (join5 p12340p40123q1n9d4m28u3_1 (join5 p12340p40123q1n9d4m28u4_1 (join5 p12340p40123q1n9d4m28u5_1 (join5 p12340p40123q1n9d4m28u6_1 (join5 p12340p40123q1n9d4m28u7_1 (join5 p12340p40123q1n9d4m28u8_1 doneSum5)))))))))
theorem p12340p40123q1n7d6m7u1_2_6_0 : value p12340 p40123 1 7 6 (.live [1, 2, 6, 0] 7) = 1088588 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 7] 15), (.live [1, 2, 3, 7] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_2_3_7 (join5 p12340p40123q1n8d5m14u1_2_3_7 (join5 p12340p40123q1n8d5m15u2_1 (join5 p12340p40123q1n8d5m15u3_1 (join5 p12340p40123q1n8d5m15u4_1 (join5 p12340p40123q1n8d5m15u5_1 (join5 p12340p40123q1n8d5m15u6_1 (join5 p12340p40123q1n8d5m15u7_1 doneSum5))))))))
theorem p12340p40123q1n8d5m15u1_3 : value p12340 p40123 1 8 5 (.live [1, 3] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_3_1 : value p12340 p40123 1 8 5 (.live [2, 3, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u2_1 : value p12340 p40123 1 7 6 (.live [2, 1] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_3 (join5 p12340p40123q1n8d5m15u1_3 (join5 p12340p40123q1n8d5m15u2_3_1 (join5 p12340p40123q1n8d5m15u3_2 (join5 p12340p40123q1n8d5m15u4_2 (join5 p12340p40123q1n8d5m15u5_2 (join5 p12340p40123q1n8d5m15u6_2 (join5 p12340p40123q1n8d5m15u7_2 doneSum5))))))))
theorem p12340p40123q1n8d5m15u1_4 : value p12340 p40123 1 8 5 (.live [1, 4] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_4_1 : value p12340 p40123 1 8 5 (.live [2, 4, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_4_1 : value p12340 p40123 1 8 5 (.live [3, 4, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u3_1 : value p12340 p40123 1 7 6 (.live [3, 1] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4, 1] 15), (.live [3, 4, 1] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_4 (join5 p12340p40123q1n8d5m15u1_4 (join5 p12340p40123q1n8d5m15u2_4_1 (join5 p12340p40123q1n8d5m15u3_4_1 (join5 p12340p40123q1n8d5m15u4_3 (join5 p12340p40123q1n8d5m15u5_3 (join5 p12340p40123q1n8d5m15u6_3 (join5 p12340p40123q1n8d5m15u7_3 doneSum5))))))))
theorem p12340p40123q1n8d5m15u1_5 : value p12340 p40123 1 8 5 (.live [1, 5] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_5_1 : value p12340 p40123 1 8 5 (.live [2, 5, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_5_1 : value p12340 p40123 1 8 5 (.live [3, 5, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u4_5_1 : value p12340 p40123 1 8 5 (.live [4, 5, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u4_1 : value p12340 p40123 1 7 6 (.live [4, 1] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5, 1] 15), (.live [3, 5, 1] 15), (.live [4, 5, 1] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_5 (join5 p12340p40123q1n8d5m15u1_5 (join5 p12340p40123q1n8d5m15u2_5_1 (join5 p12340p40123q1n8d5m15u3_5_1 (join5 p12340p40123q1n8d5m15u4_5_1 (join5 p12340p40123q1n8d5m15u5_4 (join5 p12340p40123q1n8d5m15u6_4 (join5 p12340p40123q1n8d5m15u7_4 doneSum5))))))))
theorem p12340p40123q1n8d5m15u1_6 : value p12340 p40123 1 8 5 (.live [1, 6] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_6_1 : value p12340 p40123 1 8 5 (.live [2, 6, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_6_1 : value p12340 p40123 1 8 5 (.live [3, 6, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u4_6_1 : value p12340 p40123 1 8 5 (.live [4, 6, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u5_6_1 : value p12340 p40123 1 8 5 (.live [5, 6, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u5_1 : value p12340 p40123 1 7 6 (.live [5, 1] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6, 1] 15), (.live [3, 6, 1] 15), (.live [4, 6, 1] 15), (.live [5, 6, 1] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_6 (join5 p12340p40123q1n8d5m15u1_6 (join5 p12340p40123q1n8d5m15u2_6_1 (join5 p12340p40123q1n8d5m15u3_6_1 (join5 p12340p40123q1n8d5m15u4_6_1 (join5 p12340p40123q1n8d5m15u5_6_1 (join5 p12340p40123q1n8d5m15u6_5 (join5 p12340p40123q1n8d5m15u7_5 doneSum5))))))))
theorem p12340p40123q1n8d5m15u1_7 : value p12340 p40123 1 8 5 (.live [1, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_7_1 : value p12340 p40123 1 8 5 (.live [2, 7, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_7_1 : value p12340 p40123 1 8 5 (.live [3, 7, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u4_7_1 : value p12340 p40123 1 8 5 (.live [4, 7, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u5_7_1 : value p12340 p40123 1 8 5 (.live [5, 7, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u6_7_1 : value p12340 p40123 1 8 5 (.live [6, 7, 1] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u6_1 : value p12340 p40123 1 7 6 (.live [6, 1] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7, 1] 15), (.live [3, 7, 1] 15), (.live [4, 7, 1] 15), (.live [5, 7, 1] 15), (.live [6, 7, 1] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_7 (join5 p12340p40123q1n8d5m15u1_7 (join5 p12340p40123q1n8d5m15u2_7_1 (join5 p12340p40123q1n8d5m15u3_7_1 (join5 p12340p40123q1n8d5m15u4_7_1 (join5 p12340p40123q1n8d5m15u5_7_1 (join5 p12340p40123q1n8d5m15u6_7_1 (join5 p12340p40123q1n8d5m15u7_6 doneSum5))))))))
theorem p12340p40123q1n6d7m3u1_5_0 : value p12340 p40123 1 6 7 (.live [1, 5, 0] 3) = 8486154 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 6] 7), (.live [1, 2, 6, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n7d6m7u0_2_6 (join5 p12340p40123q1n7d6m7u1_2_6_0 (join5 p12340p40123q1n7d6m7u2_1 (join5 p12340p40123q1n7d6m7u3_1 (join5 p12340p40123q1n7d6m7u4_1 (join5 p12340p40123q1n7d6m7u5_1 (join5 p12340p40123q1n7d6m7u6_1 doneSum5)))))))
theorem p12340p40123q1n8d5m15u0_1_4_7 : value p12340 p40123 1 8 5 (.live [0, 1, 4, 7] 15) = 138886 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 p12340p40123q1n9d4m30u8_0 doneSum5)))))))))
theorem p12340p40123q1n7d6m7u0_3_6 : value p12340 p40123 1 7 6 (.live [0, 3, 6] 7) = 1219966 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 4, 7] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_1_4_7 (join5 p12340p40123q1n8d5m15u1_0 (join5 p12340p40123q1n8d5m15u2_0 (join5 p12340p40123q1n8d5m15u3_0 (join5 p12340p40123q1n8d5m15u4_0 (join5 p12340p40123q1n8d5m15u5_0 (join5 p12340p40123q1n8d5m15u6_0 (join5 p12340p40123q1n8d5m15u7_0 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_2_4_7 : value p12340 p40123 1 8 5 (.live [0, 2, 4, 7] 15) = 138886 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 p12340p40123q1n9d4m30u8_0 doneSum5)))))))))
theorem p12340p40123q1n11d2m16u1_6_0 : value p12340 p40123 1 11 2 (.live [1, 6, 0] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u2_6_0 : value p12340 p40123 1 11 2 (.live [2, 6, 0] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u3_6_0 : value p12340 p40123 1 11 2 (.live [3, 6, 0] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u4_6_0 : value p12340 p40123 1 11 2 (.live [4, 6, 0] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_6_0 : value p12340 p40123 1 11 2 (.live [5, 6, 0] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u5_0 : value p12340 p40123 1 10 3 (.live [5, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 16), (.live [1, 6, 0] 16), (.live [2, 6, 0] 16), (.live [3, 6, 0] 16), (.live [4, 6, 0] 16), (.live [5, 6, 0] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_6 (join5 p12340p40123q1n11d2m16u1_6_0 (join5 p12340p40123q1n11d2m16u2_6_0 (join5 p12340p40123q1n11d2m16u3_6_0 (join5 p12340p40123q1n11d2m16u4_6_0 (join5 p12340p40123q1n11d2m16u5_6_0 (join5 p12340p40123q1n11d2m16u6_5 (join5 p12340p40123q1n11d2m16u7_5 (join5 p12340p40123q1n11d2m16u8_5 (join5 p12340p40123q1n11d2m16u9_5 (join5 p12340p40123q1n11d2m16u10_5 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u0_2_3_5 : value p12340 p40123 1 9 4 (.live [0, 2, 3, 5] 28) = 7891 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 4] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 25), (.live [7, 0] 25), (.live [8, 0] 25), (.live [9, 0] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_1_3_4 (join5 p12340p40123q1n10d3m24u1_0 (join5 p12340p40123q1n10d3m24u2_0 (join5 p12340p40123q1n10d3m24u3_0 (join5 p12340p40123q1n10d3m24u4_0 (join5 p12340p40123q1n10d3m24u5_0 (join5 p12340p40123q1n10d3m25u6_0 (join5 p12340p40123q1n10d3m25u7_0 (join5 p12340p40123q1n10d3m25u8_0 (join5 p12340p40123q1n10d3m25u9_0 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u2_6_1 : value p12340 p40123 1 11 2 (.live [2, 6, 1] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u3_6_1 : value p12340 p40123 1 11 2 (.live [3, 6, 1] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u4_6_1 : value p12340 p40123 1 11 2 (.live [4, 6, 1] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_6_1 : value p12340 p40123 1 11 2 (.live [5, 6, 1] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u5_1 : value p12340 p40123 1 10 3 (.live [5, 1] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6, 1] 16), (.live [3, 6, 1] 16), (.live [4, 6, 1] 16), (.live [5, 6, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_6 (join5 p12340p40123q1n11d2m16u1_6 (join5 p12340p40123q1n11d2m16u2_6_1 (join5 p12340p40123q1n11d2m16u3_6_1 (join5 p12340p40123q1n11d2m16u4_6_1 (join5 p12340p40123q1n11d2m16u5_6_1 (join5 p12340p40123q1n11d2m16u6_5 (join5 p12340p40123q1n11d2m16u7_5 (join5 p12340p40123q1n11d2m16u8_5 (join5 p12340p40123q1n11d2m16u9_5 (join5 p12340p40123q1n11d2m16u10_5 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u1_2_3_5 : value p12340 p40123 1 9 4 (.live [1, 2, 3, 5] 28) = 9009 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 4] 24), (.live [1, 2, 3, 4] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 25), (.live [7, 1] 25), (.live [8, 1] 25), (.live [9, 1] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_2_3_4 (join5 p12340p40123q1n10d3m24u1_2_3_4 (join5 p12340p40123q1n10d3m24u2_1 (join5 p12340p40123q1n10d3m24u3_1 (join5 p12340p40123q1n10d3m24u4_1 (join5 p12340p40123q1n10d3m24u5_1 (join5 p12340p40123q1n10d3m25u6_1 (join5 p12340p40123q1n10d3m25u7_1 (join5 p12340p40123q1n10d3m25u8_1 (join5 p12340p40123q1n10d3m25u9_1 doneSum5))))))))))
theorem p12340p40123q1n8d5m14u1_2_4_7 : value p12340 p40123 1 8 5 (.live [1, 2, 4, 7] 14) = 19630 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 5] 28), (.live [1, 2, 3, 5] 28), (.live [2, 1] 28), (.live [3, 1] 28), (.live [4, 1] 28), (.live [5, 1] 28), (.live [6, 1] 28), (.live [7, 1] 28), (.live [8, 1] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n9d4m28u0_2_3_5 (join5 p12340p40123q1n9d4m28u1_2_3_5 (join5 p12340p40123q1n9d4m28u2_1 (join5 p12340p40123q1n9d4m28u3_1 (join5 p12340p40123q1n9d4m28u4_1 (join5 p12340p40123q1n9d4m28u5_1 (join5 p12340p40123q1n9d4m28u6_1 (join5 p12340p40123q1n9d4m28u7_1 (join5 p12340p40123q1n9d4m28u8_1 doneSum5)))))))))
theorem p12340p40123q1n7d6m7u1_3_6_0 : value p12340 p40123 1 7 6 (.live [1, 3, 6, 0] 7) = 1085156 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 7] 15), (.live [1, 2, 4, 7] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_2_4_7 (join5 p12340p40123q1n8d5m14u1_2_4_7 (join5 p12340p40123q1n8d5m15u2_1 (join5 p12340p40123q1n8d5m15u3_1 (join5 p12340p40123q1n8d5m15u4_1 (join5 p12340p40123q1n8d5m15u5_1 (join5 p12340p40123q1n8d5m15u6_1 (join5 p12340p40123q1n8d5m15u7_1 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_3_4_7 : value p12340 p40123 1 8 5 (.live [0, 3, 4, 7] 15) = 138886 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 p12340p40123q1n9d4m30u8_0 doneSum5)))))))))
theorem p12340p40123q1n10d3m24u0_1_3_5 : value p12340 p40123 1 10 3 (.live [0, 1, 3, 5] 24) = 871 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 2, 4] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_2_4 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m17u6_0 (join5 p12340p40123q1n11d2m17u7_0 (join5 p12340p40123q1n11d2m17u8_0 (join5 p12340p40123q1n11d2m17u9_0 (join5 p12340p40123q1n11d2m17u10_0 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u0_2_4_5 : value p12340 p40123 1 9 4 (.live [0, 2, 4, 5] 28) = 7735 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 5] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 25), (.live [7, 0] 25), (.live [8, 0] 25), (.live [9, 0] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_1_3_5 (join5 p12340p40123q1n10d3m24u1_0 (join5 p12340p40123q1n10d3m24u2_0 (join5 p12340p40123q1n10d3m24u3_0 (join5 p12340p40123q1n10d3m24u4_0 (join5 p12340p40123q1n10d3m24u5_0 (join5 p12340p40123q1n10d3m25u6_0 (join5 p12340p40123q1n10d3m25u7_0 (join5 p12340p40123q1n10d3m25u8_0 (join5 p12340p40123q1n10d3m25u9_0 doneSum5))))))))))
theorem p12340p40123q1n10d3m24u0_2_3_5 : value p12340 p40123 1 10 3 (.live [0, 2, 3, 5] 24) = 871 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 4] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_3_4 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m17u6_0 (join5 p12340p40123q1n11d2m17u7_0 (join5 p12340p40123q1n11d2m17u8_0 (join5 p12340p40123q1n11d2m17u9_0 (join5 p12340p40123q1n11d2m17u10_0 doneSum5)))))))))))
theorem p12340p40123q1n10d3m24u1_2_3_5 : value p12340 p40123 1 10 3 (.live [1, 2, 3, 5] 24) = 962 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 4] 16), (.live [1, 2, 3, 4] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 17), (.live [7, 1] 17), (.live [8, 1] 17), (.live [9, 1] 17), (.live [10, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_2_3_4 (join5 p12340p40123q1n11d2m16u1_2_3_4 (join5 p12340p40123q1n11d2m16u2_1 (join5 p12340p40123q1n11d2m16u3_1 (join5 p12340p40123q1n11d2m16u4_1 (join5 p12340p40123q1n11d2m16u5_1 (join5 p12340p40123q1n11d2m17u6_1 (join5 p12340p40123q1n11d2m17u7_1 (join5 p12340p40123q1n11d2m17u8_1 (join5 p12340p40123q1n11d2m17u9_1 (join5 p12340p40123q1n11d2m17u10_1 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u1_2_4_5 : value p12340 p40123 1 9 4 (.live [1, 2, 4, 5] 28) = 8697 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 5] 24), (.live [1, 2, 3, 5] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 25), (.live [7, 1] 25), (.live [8, 1] 25), (.live [9, 1] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_2_3_5 (join5 p12340p40123q1n10d3m24u1_2_3_5 (join5 p12340p40123q1n10d3m24u2_1 (join5 p12340p40123q1n10d3m24u3_1 (join5 p12340p40123q1n10d3m24u4_1 (join5 p12340p40123q1n10d3m24u5_1 (join5 p12340p40123q1n10d3m25u6_1 (join5 p12340p40123q1n10d3m25u7_1 (join5 p12340p40123q1n10d3m25u8_1 (join5 p12340p40123q1n10d3m25u9_1 doneSum5))))))))))
theorem p12340p40123q1n8d5m14u1_3_4_7 : value p12340 p40123 1 8 5 (.live [1, 3, 4, 7] 14) = 19162 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 5] 28), (.live [1, 2, 4, 5] 28), (.live [2, 1] 28), (.live [3, 1] 28), (.live [4, 1] 28), (.live [5, 1] 28), (.live [6, 1] 28), (.live [7, 1] 28), (.live [8, 1] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n9d4m28u0_2_4_5 (join5 p12340p40123q1n9d4m28u1_2_4_5 (join5 p12340p40123q1n9d4m28u2_1 (join5 p12340p40123q1n9d4m28u3_1 (join5 p12340p40123q1n9d4m28u4_1 (join5 p12340p40123q1n9d4m28u5_1 (join5 p12340p40123q1n9d4m28u6_1 (join5 p12340p40123q1n9d4m28u7_1 (join5 p12340p40123q1n9d4m28u8_1 doneSum5)))))))))
theorem p12340p40123q1n11d2m16u0_1_2_5 : value p12340 p40123 1 11 2 (.live [0, 1, 2, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u0_1_4_5 : value p12340 p40123 1 10 3 (.live [0, 1, 4, 5] 24) = 858 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 2, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_2_5 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m17u6_0 (join5 p12340p40123q1n11d2m17u7_0 (join5 p12340p40123q1n11d2m17u8_0 (join5 p12340p40123q1n11d2m17u9_0 (join5 p12340p40123q1n11d2m17u10_0 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u0_3_4_5 : value p12340 p40123 1 9 4 (.live [0, 3, 4, 5] 28) = 7722 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 4, 5] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 25), (.live [7, 0] 25), (.live [8, 0] 25), (.live [9, 0] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_1_4_5 (join5 p12340p40123q1n10d3m24u1_0 (join5 p12340p40123q1n10d3m24u2_0 (join5 p12340p40123q1n10d3m24u3_0 (join5 p12340p40123q1n10d3m24u4_0 (join5 p12340p40123q1n10d3m24u5_0 (join5 p12340p40123q1n10d3m25u6_0 (join5 p12340p40123q1n10d3m25u7_0 (join5 p12340p40123q1n10d3m25u8_0 (join5 p12340p40123q1n10d3m25u9_0 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u0_1_3_5 : value p12340 p40123 1 11 2 (.live [0, 1, 3, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u0_2_4_5 : value p12340 p40123 1 10 3 (.live [0, 2, 4, 5] 24) = 858 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_3_5 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m17u6_0 (join5 p12340p40123q1n11d2m17u7_0 (join5 p12340p40123q1n11d2m17u8_0 (join5 p12340p40123q1n11d2m17u9_0 (join5 p12340p40123q1n11d2m17u10_0 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_2_3_5 : value p12340 p40123 1 11 2 (.live [0, 2, 3, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_2_3_5 : value p12340 p40123 1 11 2 (.live [1, 2, 3, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1), (.live [10, 1] 1), (.live [11, 1] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_1 (join5 p12340p40123q1n12d1m1u7_1 (join5 p12340p40123q1n12d1m1u8_1 (join5 p12340p40123q1n12d1m1u9_1 (join5 p12340p40123q1n12d1m1u10_1 (join5 p12340p40123q1n12d1m1u11_1 doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u1_2_4_5 : value p12340 p40123 1 10 3 (.live [1, 2, 4, 5] 24) = 936 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 5] 16), (.live [1, 2, 3, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 17), (.live [7, 1] 17), (.live [8, 1] 17), (.live [9, 1] 17), (.live [10, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_2_3_5 (join5 p12340p40123q1n11d2m16u1_2_3_5 (join5 p12340p40123q1n11d2m16u2_1 (join5 p12340p40123q1n11d2m16u3_1 (join5 p12340p40123q1n11d2m16u4_1 (join5 p12340p40123q1n11d2m16u5_1 (join5 p12340p40123q1n11d2m17u6_1 (join5 p12340p40123q1n11d2m17u7_1 (join5 p12340p40123q1n11d2m17u8_1 (join5 p12340p40123q1n11d2m17u9_1 (join5 p12340p40123q1n11d2m17u10_1 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u1_3_4_5 : value p12340 p40123 1 9 4 (.live [1, 3, 4, 5] 28) = 8658 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 5] 24), (.live [1, 2, 4, 5] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 25), (.live [7, 1] 25), (.live [8, 1] 25), (.live [9, 1] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_2_4_5 (join5 p12340p40123q1n10d3m24u1_2_4_5 (join5 p12340p40123q1n10d3m24u2_1 (join5 p12340p40123q1n10d3m24u3_1 (join5 p12340p40123q1n10d3m24u4_1 (join5 p12340p40123q1n10d3m24u5_1 (join5 p12340p40123q1n10d3m25u6_1 (join5 p12340p40123q1n10d3m25u7_1 (join5 p12340p40123q1n10d3m25u8_1 (join5 p12340p40123q1n10d3m25u9_1 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u0_1_4_5 : value p12340 p40123 1 11 2 (.live [0, 1, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u0_3_4_5 : value p12340 p40123 1 10 3 (.live [0, 3, 4, 5] 24) = 858 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 4, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_4_5 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m17u6_0 (join5 p12340p40123q1n11d2m17u7_0 (join5 p12340p40123q1n11d2m17u8_0 (join5 p12340p40123q1n11d2m17u9_0 (join5 p12340p40123q1n11d2m17u10_0 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_2_4_5 : value p12340 p40123 1 11 2 (.live [0, 2, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_2_4_5 : value p12340 p40123 1 11 2 (.live [1, 2, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1), (.live [10, 1] 1), (.live [11, 1] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_1 (join5 p12340p40123q1n12d1m1u7_1 (join5 p12340p40123q1n12d1m1u8_1 (join5 p12340p40123q1n12d1m1u9_1 (join5 p12340p40123q1n12d1m1u10_1 (join5 p12340p40123q1n12d1m1u11_1 doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u1_3_4_5 : value p12340 p40123 1 10 3 (.live [1, 3, 4, 5] 24) = 936 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 5] 16), (.live [1, 2, 4, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 17), (.live [7, 1] 17), (.live [8, 1] 17), (.live [9, 1] 17), (.live [10, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_2_4_5 (join5 p12340p40123q1n11d2m16u1_2_4_5 (join5 p12340p40123q1n11d2m16u2_1 (join5 p12340p40123q1n11d2m16u3_1 (join5 p12340p40123q1n11d2m16u4_1 (join5 p12340p40123q1n11d2m16u5_1 (join5 p12340p40123q1n11d2m17u6_1 (join5 p12340p40123q1n11d2m17u7_1 (join5 p12340p40123q1n11d2m17u8_1 (join5 p12340p40123q1n11d2m17u9_1 (join5 p12340p40123q1n11d2m17u10_1 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_3_4_5 : value p12340 p40123 1 11 2 (.live [0, 3, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_0 (join5 p12340p40123q1n12d1m1u7_0 (join5 p12340p40123q1n12d1m1u8_0 (join5 p12340p40123q1n12d1m1u9_0 (join5 p12340p40123q1n12d1m1u10_0 (join5 p12340p40123q1n12d1m1u11_0 doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_3_4_5 : value p12340 p40123 1 11 2 (.live [1, 3, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1), (.live [7, 1] 1), (.live [8, 1] 1), (.live [9, 1] 1), (.live [10, 1] 1), (.live [11, 1] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_1 (join5 p12340p40123q1n12d1m1u7_1 (join5 p12340p40123q1n12d1m1u8_1 (join5 p12340p40123q1n12d1m1u9_1 (join5 p12340p40123q1n12d1m1u10_1 (join5 p12340p40123q1n12d1m1u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u6_2 : value p12340 p40123 1 12 1 (.live [6, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m1u7_2 : value p12340 p40123 1 12 1 (.live [7, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [7, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m1u8_2 : value p12340 p40123 1 12 1 (.live [8, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [8, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m1u9_2 : value p12340 p40123 1 12 1 (.live [9, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [9, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m1u10_2 : value p12340 p40123 1 12 1 (.live [10, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [10, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m1u11_2 : value p12340 p40123 1 12 1 (.live [11, 2] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [11, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_3_4_5 : value p12340 p40123 1 11 2 (.live [2, 3, 4, 5] 16) = 78 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 2] 1), (.live [7, 2] 1), (.live [8, 2] 1), (.live [9, 2] 1), (.live [10, 2] 1), (.live [11, 2] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u6_2 (join5 p12340p40123q1n12d1m1u7_2 (join5 p12340p40123q1n12d1m1u8_2 (join5 p12340p40123q1n12d1m1u9_2 (join5 p12340p40123q1n12d1m1u10_2 (join5 p12340p40123q1n12d1m1u11_2 doneSum5))))))))))))
theorem p12340p40123q1n11d2m17u6_2 : value p12340 p40123 1 11 2 (.live [6, 2] 17) = 156 :=
  forced_value p12340 p40123 1 11 2 17 [6, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m17u7_2 : value p12340 p40123 1 11 2 (.live [7, 2] 17) = 156 :=
  forced_value p12340 p40123 1 11 2 17 [7, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m17u8_2 : value p12340 p40123 1 11 2 (.live [8, 2] 17) = 156 :=
  forced_value p12340 p40123 1 11 2 17 [8, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m17u9_2 : value p12340 p40123 1 11 2 (.live [9, 2] 17) = 156 :=
  forced_value p12340 p40123 1 11 2 17 [9, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m17u10_2 : value p12340 p40123 1 11 2 (.live [10, 2] 17) = 156 :=
  forced_value p12340 p40123 1 11 2 17 [10, 2] (by decide +kernel)
theorem p12340p40123q1n10d3m24u2_3_4_5 : value p12340 p40123 1 10 3 (.live [2, 3, 4, 5] 24) = 1014 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 4, 5] 16), (.live [1, 3, 4, 5] 16), (.live [2, 3, 4, 5] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 17), (.live [7, 2] 17), (.live [8, 2] 17), (.live [9, 2] 17), (.live [10, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_3_4_5 (join5 p12340p40123q1n11d2m16u1_3_4_5 (join5 p12340p40123q1n11d2m16u2_3_4_5 (join5 p12340p40123q1n11d2m16u3_2 (join5 p12340p40123q1n11d2m16u4_2 (join5 p12340p40123q1n11d2m16u5_2 (join5 p12340p40123q1n11d2m17u6_2 (join5 p12340p40123q1n11d2m17u7_2 (join5 p12340p40123q1n11d2m17u8_2 (join5 p12340p40123q1n11d2m17u9_2 (join5 p12340p40123q1n11d2m17u10_2 doneSum5)))))))))))
theorem p12340p40123q1n10d3m25u6_2 : value p12340 p40123 1 10 3 (.live [6, 2] 25) = 1716 :=
  forced_value p12340 p40123 1 10 3 25 [6, 2] (by decide +kernel)
theorem p12340p40123q1n10d3m25u7_2 : value p12340 p40123 1 10 3 (.live [7, 2] 25) = 1716 :=
  forced_value p12340 p40123 1 10 3 25 [7, 2] (by decide +kernel)
theorem p12340p40123q1n10d3m25u8_2 : value p12340 p40123 1 10 3 (.live [8, 2] 25) = 1716 :=
  forced_value p12340 p40123 1 10 3 25 [8, 2] (by decide +kernel)
theorem p12340p40123q1n10d3m25u9_2 : value p12340 p40123 1 10 3 (.live [9, 2] 25) = 1716 :=
  forced_value p12340 p40123 1 10 3 25 [9, 2] (by decide +kernel)
theorem p12340p40123q1n9d4m28u2_3_4_5 : value p12340 p40123 1 9 4 (.live [2, 3, 4, 5] 28) = 9672 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 4, 5] 24), (.live [1, 3, 4, 5] 24), (.live [2, 3, 4, 5] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 25), (.live [7, 2] 25), (.live [8, 2] 25), (.live [9, 2] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_3_4_5 (join5 p12340p40123q1n10d3m24u1_3_4_5 (join5 p12340p40123q1n10d3m24u2_3_4_5 (join5 p12340p40123q1n10d3m24u3_2 (join5 p12340p40123q1n10d3m24u4_2 (join5 p12340p40123q1n10d3m24u5_2 (join5 p12340p40123q1n10d3m25u6_2 (join5 p12340p40123q1n10d3m25u7_2 (join5 p12340p40123q1n10d3m25u8_2 (join5 p12340p40123q1n10d3m25u9_2 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u2_3_5 : value p12340 p40123 1 11 2 (.live [2, 3, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u2_4 : value p12340 p40123 1 10 3 (.live [2, 4] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 5] 16), (.live [1, 3, 5] 16), (.live [2, 3, 5] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_3_5 (join5 p12340p40123q1n11d2m16u1_3_5 (join5 p12340p40123q1n11d2m16u2_3_5 (join5 p12340p40123q1n11d2m16u3_2 (join5 p12340p40123q1n11d2m16u4_2 (join5 p12340p40123q1n11d2m16u5_2 (join5 p12340p40123q1n11d2m16u6_2 (join5 p12340p40123q1n11d2m16u7_2 (join5 p12340p40123q1n11d2m16u8_2 (join5 p12340p40123q1n11d2m16u9_2 (join5 p12340p40123q1n11d2m16u10_2 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u2_4_5 : value p12340 p40123 1 11 2 (.live [2, 4, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u3_4_5_2 : value p12340 p40123 1 11 2 (.live [3, 4, 5, 2] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u3_4_5_6 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u3_4_2 : value p12340 p40123 1 10 3 (.live [3, 4, 2] 24) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 5] 16), (.live [1, 4, 5] 16), (.live [2, 4, 5] 16), (.live [3, 4, 5, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_4_5 (join5 p12340p40123q1n11d2m16u1_4_5 (join5 p12340p40123q1n11d2m16u2_4_5 (join5 p12340p40123q1n11d2m16u3_4_5_2 (join5 p12340p40123q1n11d2m16u4_3 (join5 p12340p40123q1n11d2m16u5_3 (join5 p12340p40123q1n11d2m16u6_3 (join5 p12340p40123q1n11d2m16u7_3 (join5 p12340p40123q1n11d2m16u8_3 (join5 p12340p40123q1n11d2m16u9_3 (join5 p12340p40123q1n11d2m16u10_3 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u3_2 : value p12340 p40123 1 9 4 (.live [3, 2] 28) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4, 2] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_4 (join5 p12340p40123q1n10d3m24u1_4 (join5 p12340p40123q1n10d3m24u2_4 (join5 p12340p40123q1n10d3m24u3_4_2 (join5 p12340p40123q1n10d3m24u4_3 (join5 p12340p40123q1n10d3m24u5_3 (join5 p12340p40123q1n10d3m24u6_3 (join5 p12340p40123q1n10d3m24u7_3 (join5 p12340p40123q1n10d3m24u8_3 (join5 p12340p40123q1n10d3m24u9_3 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u2_3_6 : value p12340 p40123 1 11 2 (.live [2, 3, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u2_5 : value p12340 p40123 1 10 3 (.live [2, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 6] 16), (.live [1, 3, 6] 16), (.live [2, 3, 6] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_3_6 (join5 p12340p40123q1n11d2m16u1_3_6 (join5 p12340p40123q1n11d2m16u2_3_6 (join5 p12340p40123q1n11d2m16u3_2 (join5 p12340p40123q1n11d2m16u4_2 (join5 p12340p40123q1n11d2m16u5_2 (join5 p12340p40123q1n11d2m16u6_2 (join5 p12340p40123q1n11d2m16u7_2 (join5 p12340p40123q1n11d2m16u8_2 (join5 p12340p40123q1n11d2m16u9_2 (join5 p12340p40123q1n11d2m16u10_2 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u2_4_6 : value p12340 p40123 1 11 2 (.live [2, 4, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u3_4_6_2 : value p12340 p40123 1 11 2 (.live [3, 4, 6, 2] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, (.live [3, 4, 5, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u3_4_5_7 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u3_5_2 : value p12340 p40123 1 10 3 (.live [3, 5, 2] 24) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 6] 16), (.live [1, 4, 6] 16), (.live [2, 4, 6] 16), (.live [3, 4, 6, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_4_6 (join5 p12340p40123q1n11d2m16u1_4_6 (join5 p12340p40123q1n11d2m16u2_4_6 (join5 p12340p40123q1n11d2m16u3_4_6_2 (join5 p12340p40123q1n11d2m16u4_3 (join5 p12340p40123q1n11d2m16u5_3 (join5 p12340p40123q1n11d2m16u6_3 (join5 p12340p40123q1n11d2m16u7_3 (join5 p12340p40123q1n11d2m16u8_3 (join5 p12340p40123q1n11d2m16u9_3 (join5 p12340p40123q1n11d2m16u10_3 doneSum5)))))))))))
end Races.Cert
