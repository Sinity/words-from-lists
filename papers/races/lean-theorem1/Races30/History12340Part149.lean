import Races30.History12340Part148
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q1n10d3m24u3_6_1 : value p12340 p40123 1 10 3 (.live [3, 6, 1] 24) = 39 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 7] 16), (.live [1, 4, 7] 16), (.live [2, 4, 7, 1] 16), (.live [3, 4, 7, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_4_7 (join5 p12340p40123q1n11d2m16u1_4_7 (join5 p12340p40123q1n11d2m16u2_4_7_1 (join5 p12340p40123q1n11d2m16u3_4_7_1 (join5 p12340p40123q1n11d2m16u4_3 (join5 p12340p40123q1n11d2m16u5_3 (join5 p12340p40123q1n11d2m16u6_3 (join5 p12340p40123q1n11d2m16u7_3 (join5 p12340p40123q1n11d2m16u8_3 (join5 p12340p40123q1n11d2m16u9_3 (join5 p12340p40123q1n11d2m16u10_3 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_5_7 : value p12340 p40123 1 11 2 (.live [0, 5, 7] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_5_7 : value p12340 p40123 1 11 2 (.live [1, 5, 7] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_6_8 : value p12340 p40123 1 12 1 (.live [2, 3, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 6, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_5_7_1 : value p12340 p40123 1 11 2 (.live [2, 5, 7, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 6, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_6_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_6_8 : value p12340 p40123 1 12 1 (.live [2, 4, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 6, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_6_8 : value p12340 p40123 1 12 1 (.live [3, 4, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 6, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_5_7_1 : value p12340 p40123 1 11 2 (.live [3, 5, 7, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 6, 8] 1), (.live [3, 4, 6, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_6_8 (join5 p12340p40123q1n12d1m1u3_4_6_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_6_8 : value p12340 p40123 1 12 1 (.live [2, 5, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 6, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_6_8 : value p12340 p40123 1 12 1 (.live [3, 5, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 6, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_6_8 : value p12340 p40123 1 12 1 (.live [4, 5, 6, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 6, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_5_7_1 : value p12340 p40123 1 11 2 (.live [4, 5, 7, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 6, 8] 1), (.live [3, 5, 6, 8] 1), (.live [4, 5, 6, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_6_8 (join5 p12340p40123q1n12d1m1u3_5_6_8 (join5 p12340p40123q1n12d1m1u4_5_6_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u4_6_1 : value p12340 p40123 1 10 3 (.live [4, 6, 1] 24) = 78 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 7] 16), (.live [1, 5, 7] 16), (.live [2, 5, 7, 1] 16), (.live [3, 5, 7, 1] 16), (.live [4, 5, 7, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_5_7 (join5 p12340p40123q1n11d2m16u1_5_7 (join5 p12340p40123q1n11d2m16u2_5_7_1 (join5 p12340p40123q1n11d2m16u3_5_7_1 (join5 p12340p40123q1n11d2m16u4_5_7_1 (join5 p12340p40123q1n11d2m16u5_4 (join5 p12340p40123q1n11d2m16u6_4 (join5 p12340p40123q1n11d2m16u7_4 (join5 p12340p40123q1n11d2m16u8_4 (join5 p12340p40123q1n11d2m16u9_4 (join5 p12340p40123q1n11d2m16u10_4 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_6_7 : value p12340 p40123 1 11 2 (.live [0, 6, 7] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_6_7 : value p12340 p40123 1 11 2 (.live [1, 6, 7] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_7_8 : value p12340 p40123 1 12 1 (.live [2, 3, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 7, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_6_7_1 : value p12340 p40123 1 11 2 (.live [2, 6, 7, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 7, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_7_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_7_8 : value p12340 p40123 1 12 1 (.live [2, 4, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_7_8 : value p12340 p40123 1 12 1 (.live [3, 4, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 7, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_6_7_1 : value p12340 p40123 1 11 2 (.live [3, 6, 7, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 7, 8] 1), (.live [3, 4, 7, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_7_8 (join5 p12340p40123q1n12d1m1u3_4_7_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_7_8 : value p12340 p40123 1 12 1 (.live [2, 5, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_7_8 : value p12340 p40123 1 12 1 (.live [3, 5, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_7_8 : value p12340 p40123 1 12 1 (.live [4, 5, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 7, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_6_7_1 : value p12340 p40123 1 11 2 (.live [4, 6, 7, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 7, 8] 1), (.live [3, 5, 7, 8] 1), (.live [4, 5, 7, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_7_8 (join5 p12340p40123q1n12d1m1u3_5_7_8 (join5 p12340p40123q1n12d1m1u4_5_7_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_6_7_8 : value p12340 p40123 1 12 1 (.live [2, 6, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 6, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_6_7_8 : value p12340 p40123 1 12 1 (.live [3, 6, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 6, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_6_7_8 : value p12340 p40123 1 12 1 (.live [4, 6, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 6, 7, 8] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_6_7_8 : value p12340 p40123 1 12 1 (.live [5, 6, 7, 8] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 6, 7, 8] (by decide +kernel)
theorem p12340p40123q1n11d2m16u5_6_7_1 : value p12340 p40123 1 11 2 (.live [5, 6, 7, 1] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 6, 7, 8] 1), (.live [3, 6, 7, 8] 1), (.live [4, 6, 7, 8] 1), (.live [5, 6, 7, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_6_7_8 (join5 p12340p40123q1n12d1m1u3_6_7_8 (join5 p12340p40123q1n12d1m1u4_6_7_8 (join5 p12340p40123q1n12d1m1u5_6_7_8 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u5_6_1 : value p12340 p40123 1 10 3 (.live [5, 6, 1] 24) = 130 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 7] 16), (.live [1, 6, 7] 16), (.live [2, 6, 7, 1] 16), (.live [3, 6, 7, 1] 16), (.live [4, 6, 7, 1] 16), (.live [5, 6, 7, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_6_7 (join5 p12340p40123q1n11d2m16u1_6_7 (join5 p12340p40123q1n11d2m16u2_6_7_1 (join5 p12340p40123q1n11d2m16u3_6_7_1 (join5 p12340p40123q1n11d2m16u4_6_7_1 (join5 p12340p40123q1n11d2m16u5_6_7_1 (join5 p12340p40123q1n11d2m16u6_5 (join5 p12340p40123q1n11d2m16u7_5 (join5 p12340p40123q1n11d2m16u8_5 (join5 p12340p40123q1n11d2m16u9_5 (join5 p12340p40123q1n11d2m16u10_5 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u5_7 : value p12340 p40123 1 11 2 (.live [5, 7] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_7_5 : value p12340 p40123 1 11 2 (.live [6, 7, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u6_5 : value p12340 p40123 1 10 3 (.live [6, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7, 5] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_7 (join5 p12340p40123q1n11d2m16u1_7 (join5 p12340p40123q1n11d2m16u2_7 (join5 p12340p40123q1n11d2m16u3_7 (join5 p12340p40123q1n11d2m16u4_7 (join5 p12340p40123q1n11d2m16u5_7 (join5 p12340p40123q1n11d2m16u6_7_5 (join5 p12340p40123q1n11d2m16u7_6 (join5 p12340p40123q1n11d2m16u8_6 (join5 p12340p40123q1n11d2m16u9_6 (join5 p12340p40123q1n11d2m16u10_6 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u5_8 : value p12340 p40123 1 11 2 (.live [5, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_8_5 : value p12340 p40123 1 11 2 (.live [6, 8, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_8_5 : value p12340 p40123 1 11 2 (.live [7, 8, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u7_5 : value p12340 p40123 1 10 3 (.live [7, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8, 5] 16), (.live [7, 8, 5] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_8 (join5 p12340p40123q1n11d2m16u1_8 (join5 p12340p40123q1n11d2m16u2_8 (join5 p12340p40123q1n11d2m16u3_8 (join5 p12340p40123q1n11d2m16u4_8 (join5 p12340p40123q1n11d2m16u5_8 (join5 p12340p40123q1n11d2m16u6_8_5 (join5 p12340p40123q1n11d2m16u7_8_5 (join5 p12340p40123q1n11d2m16u8_7 (join5 p12340p40123q1n11d2m16u9_7 (join5 p12340p40123q1n11d2m16u10_7 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u5_9 : value p12340 p40123 1 11 2 (.live [5, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_9_5 : value p12340 p40123 1 11 2 (.live [6, 9, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_9_5 : value p12340 p40123 1 11 2 (.live [7, 9, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u8_9_5 : value p12340 p40123 1 11 2 (.live [8, 9, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u8_5 : value p12340 p40123 1 10 3 (.live [8, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9, 5] 16), (.live [7, 9, 5] 16), (.live [8, 9, 5] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_9 (join5 p12340p40123q1n11d2m16u1_9 (join5 p12340p40123q1n11d2m16u2_9 (join5 p12340p40123q1n11d2m16u3_9 (join5 p12340p40123q1n11d2m16u4_9 (join5 p12340p40123q1n11d2m16u5_9 (join5 p12340p40123q1n11d2m16u6_9_5 (join5 p12340p40123q1n11d2m16u7_9_5 (join5 p12340p40123q1n11d2m16u8_9_5 (join5 p12340p40123q1n11d2m16u9_8 (join5 p12340p40123q1n11d2m16u10_8 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u5_10 : value p12340 p40123 1 11 2 (.live [5, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_10_5 : value p12340 p40123 1 11 2 (.live [6, 10, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_10_5 : value p12340 p40123 1 11 2 (.live [7, 10, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u8_10_5 : value p12340 p40123 1 11 2 (.live [8, 10, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u9_10_5 : value p12340 p40123 1 11 2 (.live [9, 10, 5] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u9_5 : value p12340 p40123 1 10 3 (.live [9, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10, 5] 16), (.live [7, 10, 5] 16), (.live [8, 10, 5] 16), (.live [9, 10, 5] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_10 (join5 p12340p40123q1n11d2m16u1_10 (join5 p12340p40123q1n11d2m16u2_10 (join5 p12340p40123q1n11d2m16u3_10 (join5 p12340p40123q1n11d2m16u4_10 (join5 p12340p40123q1n11d2m16u5_10 (join5 p12340p40123q1n11d2m16u6_10_5 (join5 p12340p40123q1n11d2m16u7_10_5 (join5 p12340p40123q1n11d2m16u8_10_5 (join5 p12340p40123q1n11d2m16u9_10_5 (join5 p12340p40123q1n11d2m16u10_9 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u5_1 : value p12340 p40123 1 9 4 (.live [5, 1] 28) = 260 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 24), (.live [1, 6] 24), (.live [2, 6, 1] 24), (.live [3, 6, 1] 24), (.live [4, 6, 1] 24), (.live [5, 6, 1] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_6 (join5 p12340p40123q1n10d3m24u1_6 (join5 p12340p40123q1n10d3m24u2_6_1 (join5 p12340p40123q1n10d3m24u3_6_1 (join5 p12340p40123q1n10d3m24u4_6_1 (join5 p12340p40123q1n10d3m24u5_6_1 (join5 p12340p40123q1n10d3m24u6_5 (join5 p12340p40123q1n10d3m24u7_5 (join5 p12340p40123q1n10d3m24u8_5 (join5 p12340p40123q1n10d3m24u9_5 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u0_1_8 : value p12340 p40123 1 11 2 (.live [0, 1, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u0_7 : value p12340 p40123 1 10 3 (.live [0, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_8 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m16u6_0 (join5 p12340p40123q1n11d2m16u7_0 (join5 p12340p40123q1n11d2m16u8_0 (join5 p12340p40123q1n11d2m16u9_0 (join5 p12340p40123q1n11d2m16u10_0 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_2_8 : value p12340 p40123 1 11 2 (.live [0, 2, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_2_8 : value p12340 p40123 1 11 2 (.live [1, 2, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u1_7 : value p12340 p40123 1 10 3 (.live [1, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 8] 16), (.live [1, 2, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_2_8 (join5 p12340p40123q1n11d2m16u1_2_8 (join5 p12340p40123q1n11d2m16u2_1 (join5 p12340p40123q1n11d2m16u3_1 (join5 p12340p40123q1n11d2m16u4_1 (join5 p12340p40123q1n11d2m16u5_1 (join5 p12340p40123q1n11d2m16u6_1 (join5 p12340p40123q1n11d2m16u7_1 (join5 p12340p40123q1n11d2m16u8_1 (join5 p12340p40123q1n11d2m16u9_1 (join5 p12340p40123q1n11d2m16u10_1 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_3_8 : value p12340 p40123 1 11 2 (.live [0, 3, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_3_8 : value p12340 p40123 1 11 2 (.live [1, 3, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_4_9 : value p12340 p40123 1 12 1 (.live [2, 3, 4, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 4, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_3_8_1 : value p12340 p40123 1 11 2 (.live [2, 3, 8, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 4, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_4_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u2_7_1 : value p12340 p40123 1 10 3 (.live [2, 7, 1] 24) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 8] 16), (.live [1, 3, 8] 16), (.live [2, 3, 8, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_3_8 (join5 p12340p40123q1n11d2m16u1_3_8 (join5 p12340p40123q1n11d2m16u2_3_8_1 (join5 p12340p40123q1n11d2m16u3_2 (join5 p12340p40123q1n11d2m16u4_2 (join5 p12340p40123q1n11d2m16u5_2 (join5 p12340p40123q1n11d2m16u6_2 (join5 p12340p40123q1n11d2m16u7_2 (join5 p12340p40123q1n11d2m16u8_2 (join5 p12340p40123q1n11d2m16u9_2 (join5 p12340p40123q1n11d2m16u10_2 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_4_8 : value p12340 p40123 1 11 2 (.live [0, 4, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_4_8 : value p12340 p40123 1 11 2 (.live [1, 4, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_5_9 : value p12340 p40123 1 12 1 (.live [2, 3, 5, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 5, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_4_8_1 : value p12340 p40123 1 11 2 (.live [2, 4, 8, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 5, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_5_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_5_9 : value p12340 p40123 1 12 1 (.live [2, 4, 5, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 5, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_5_9 : value p12340 p40123 1 12 1 (.live [3, 4, 5, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 5, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_4_8_1 : value p12340 p40123 1 11 2 (.live [3, 4, 8, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 5, 9] 1), (.live [3, 4, 5, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_5_9 (join5 p12340p40123q1n12d1m1u3_4_5_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u3_7_1 : value p12340 p40123 1 10 3 (.live [3, 7, 1] 24) = 39 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 8] 16), (.live [1, 4, 8] 16), (.live [2, 4, 8, 1] 16), (.live [3, 4, 8, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_4_8 (join5 p12340p40123q1n11d2m16u1_4_8 (join5 p12340p40123q1n11d2m16u2_4_8_1 (join5 p12340p40123q1n11d2m16u3_4_8_1 (join5 p12340p40123q1n11d2m16u4_3 (join5 p12340p40123q1n11d2m16u5_3 (join5 p12340p40123q1n11d2m16u6_3 (join5 p12340p40123q1n11d2m16u7_3 (join5 p12340p40123q1n11d2m16u8_3 (join5 p12340p40123q1n11d2m16u9_3 (join5 p12340p40123q1n11d2m16u10_3 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_5_8 : value p12340 p40123 1 11 2 (.live [0, 5, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_5_8 : value p12340 p40123 1 11 2 (.live [1, 5, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_6_9 : value p12340 p40123 1 12 1 (.live [2, 3, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 6, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_5_8_1 : value p12340 p40123 1 11 2 (.live [2, 5, 8, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 6, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_6_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_6_9 : value p12340 p40123 1 12 1 (.live [2, 4, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 6, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_6_9 : value p12340 p40123 1 12 1 (.live [3, 4, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 6, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_5_8_1 : value p12340 p40123 1 11 2 (.live [3, 5, 8, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 6, 9] 1), (.live [3, 4, 6, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_6_9 (join5 p12340p40123q1n12d1m1u3_4_6_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_6_9 : value p12340 p40123 1 12 1 (.live [2, 5, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 6, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_6_9 : value p12340 p40123 1 12 1 (.live [3, 5, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 6, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_6_9 : value p12340 p40123 1 12 1 (.live [4, 5, 6, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 6, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_5_8_1 : value p12340 p40123 1 11 2 (.live [4, 5, 8, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 6, 9] 1), (.live [3, 5, 6, 9] 1), (.live [4, 5, 6, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_6_9 (join5 p12340p40123q1n12d1m1u3_5_6_9 (join5 p12340p40123q1n12d1m1u4_5_6_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u4_7_1 : value p12340 p40123 1 10 3 (.live [4, 7, 1] 24) = 78 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 8] 16), (.live [1, 5, 8] 16), (.live [2, 5, 8, 1] 16), (.live [3, 5, 8, 1] 16), (.live [4, 5, 8, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_5_8 (join5 p12340p40123q1n11d2m16u1_5_8 (join5 p12340p40123q1n11d2m16u2_5_8_1 (join5 p12340p40123q1n11d2m16u3_5_8_1 (join5 p12340p40123q1n11d2m16u4_5_8_1 (join5 p12340p40123q1n11d2m16u5_4 (join5 p12340p40123q1n11d2m16u6_4 (join5 p12340p40123q1n11d2m16u7_4 (join5 p12340p40123q1n11d2m16u8_4 (join5 p12340p40123q1n11d2m16u9_4 (join5 p12340p40123q1n11d2m16u10_4 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_6_8 : value p12340 p40123 1 11 2 (.live [0, 6, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_6_8 : value p12340 p40123 1 11 2 (.live [1, 6, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_7_9 : value p12340 p40123 1 12 1 (.live [2, 3, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 7, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_6_8_1 : value p12340 p40123 1 11 2 (.live [2, 6, 8, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 7, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_7_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_7_9 : value p12340 p40123 1 12 1 (.live [2, 4, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_7_9 : value p12340 p40123 1 12 1 (.live [3, 4, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 7, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_6_8_1 : value p12340 p40123 1 11 2 (.live [3, 6, 8, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 7, 9] 1), (.live [3, 4, 7, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_7_9 (join5 p12340p40123q1n12d1m1u3_4_7_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_7_9 : value p12340 p40123 1 12 1 (.live [2, 5, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_7_9 : value p12340 p40123 1 12 1 (.live [3, 5, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_7_9 : value p12340 p40123 1 12 1 (.live [4, 5, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 7, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_6_8_1 : value p12340 p40123 1 11 2 (.live [4, 6, 8, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 7, 9] 1), (.live [3, 5, 7, 9] 1), (.live [4, 5, 7, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_7_9 (join5 p12340p40123q1n12d1m1u3_5_7_9 (join5 p12340p40123q1n12d1m1u4_5_7_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_6_7_9 : value p12340 p40123 1 12 1 (.live [2, 6, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 6, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_6_7_9 : value p12340 p40123 1 12 1 (.live [3, 6, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 6, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_6_7_9 : value p12340 p40123 1 12 1 (.live [4, 6, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 6, 7, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_6_7_9 : value p12340 p40123 1 12 1 (.live [5, 6, 7, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 6, 7, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u5_6_8_1 : value p12340 p40123 1 11 2 (.live [5, 6, 8, 1] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 6, 7, 9] 1), (.live [3, 6, 7, 9] 1), (.live [4, 6, 7, 9] 1), (.live [5, 6, 7, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_6_7_9 (join5 p12340p40123q1n12d1m1u3_6_7_9 (join5 p12340p40123q1n12d1m1u4_6_7_9 (join5 p12340p40123q1n12d1m1u5_6_7_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u5_7_1 : value p12340 p40123 1 10 3 (.live [5, 7, 1] 24) = 130 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 8] 16), (.live [1, 6, 8] 16), (.live [2, 6, 8, 1] 16), (.live [3, 6, 8, 1] 16), (.live [4, 6, 8, 1] 16), (.live [5, 6, 8, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_6_8 (join5 p12340p40123q1n11d2m16u1_6_8 (join5 p12340p40123q1n11d2m16u2_6_8_1 (join5 p12340p40123q1n11d2m16u3_6_8_1 (join5 p12340p40123q1n11d2m16u4_6_8_1 (join5 p12340p40123q1n11d2m16u5_6_8_1 (join5 p12340p40123q1n11d2m16u6_5 (join5 p12340p40123q1n11d2m16u7_5 (join5 p12340p40123q1n11d2m16u8_5 (join5 p12340p40123q1n11d2m16u9_5 (join5 p12340p40123q1n11d2m16u10_5 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_7_8 : value p12340 p40123 1 11 2 (.live [0, 7, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_7_8 : value p12340 p40123 1 11 2 (.live [1, 7, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_8_9 : value p12340 p40123 1 12 1 (.live [2, 3, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 8, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_7_8_1 : value p12340 p40123 1 11 2 (.live [2, 7, 8, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 8, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_8_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_8_9 : value p12340 p40123 1 12 1 (.live [2, 4, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_8_9 : value p12340 p40123 1 12 1 (.live [3, 4, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 8, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_7_8_1 : value p12340 p40123 1 11 2 (.live [3, 7, 8, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 8, 9] 1), (.live [3, 4, 8, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_8_9 (join5 p12340p40123q1n12d1m1u3_4_8_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_8_9 : value p12340 p40123 1 12 1 (.live [2, 5, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_8_9 : value p12340 p40123 1 12 1 (.live [3, 5, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_8_9 : value p12340 p40123 1 12 1 (.live [4, 5, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 8, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u4_7_8_1 : value p12340 p40123 1 11 2 (.live [4, 7, 8, 1] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 5, 8, 9] 1), (.live [3, 5, 8, 9] 1), (.live [4, 5, 8, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_5_8_9 (join5 p12340p40123q1n12d1m1u3_5_8_9 (join5 p12340p40123q1n12d1m1u4_5_8_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_6_8_9 : value p12340 p40123 1 12 1 (.live [2, 6, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 6, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_6_8_9 : value p12340 p40123 1 12 1 (.live [3, 6, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 6, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_6_8_9 : value p12340 p40123 1 12 1 (.live [4, 6, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 6, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_6_8_9 : value p12340 p40123 1 12 1 (.live [5, 6, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 6, 8, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u5_7_8_1 : value p12340 p40123 1 11 2 (.live [5, 7, 8, 1] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 6, 8, 9] 1), (.live [3, 6, 8, 9] 1), (.live [4, 6, 8, 9] 1), (.live [5, 6, 8, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_6_8_9 (join5 p12340p40123q1n12d1m1u3_6_8_9 (join5 p12340p40123q1n12d1m1u4_6_8_9 (join5 p12340p40123q1n12d1m1u5_6_8_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_7_8_9 : value p12340 p40123 1 12 1 (.live [2, 7, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 7, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_7_8_9 : value p12340 p40123 1 12 1 (.live [3, 7, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 7, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_7_8_9 : value p12340 p40123 1 12 1 (.live [4, 7, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 7, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u5_7_8_9 : value p12340 p40123 1 12 1 (.live [5, 7, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [5, 7, 8, 9] (by decide +kernel)
theorem p12340p40123q1n12d1m1u6_7_8_9 : value p12340 p40123 1 12 1 (.live [6, 7, 8, 9] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [6, 7, 8, 9] (by decide +kernel)
theorem p12340p40123q1n11d2m16u6_7_8_1 : value p12340 p40123 1 11 2 (.live [6, 7, 8, 1] 16) = 65 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 7, 8, 9] 1), (.live [3, 7, 8, 9] 1), (.live [4, 7, 8, 9] 1), (.live [5, 7, 8, 9] 1), (.live [6, 7, 8, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_7_8_9 (join5 p12340p40123q1n12d1m1u3_7_8_9 (join5 p12340p40123q1n12d1m1u4_7_8_9 (join5 p12340p40123q1n12d1m1u5_7_8_9 (join5 p12340p40123q1n12d1m1u6_7_8_9 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u6_7_1 : value p12340 p40123 1 10 3 (.live [6, 7, 1] 24) = 195 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 8] 16), (.live [1, 7, 8] 16), (.live [2, 7, 8, 1] 16), (.live [3, 7, 8, 1] 16), (.live [4, 7, 8, 1] 16), (.live [5, 7, 8, 1] 16), (.live [6, 7, 8, 1] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_7_8 (join5 p12340p40123q1n11d2m16u1_7_8 (join5 p12340p40123q1n11d2m16u2_7_8_1 (join5 p12340p40123q1n11d2m16u3_7_8_1 (join5 p12340p40123q1n11d2m16u4_7_8_1 (join5 p12340p40123q1n11d2m16u5_7_8_1 (join5 p12340p40123q1n11d2m16u6_7_8_1 (join5 p12340p40123q1n11d2m16u7_6 (join5 p12340p40123q1n11d2m16u8_6 (join5 p12340p40123q1n11d2m16u9_6 (join5 p12340p40123q1n11d2m16u10_6 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u6_8 : value p12340 p40123 1 11 2 (.live [6, 8] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_8_6 : value p12340 p40123 1 11 2 (.live [7, 8, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u7_6 : value p12340 p40123 1 10 3 (.live [7, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8, 6] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_8 (join5 p12340p40123q1n11d2m16u1_8 (join5 p12340p40123q1n11d2m16u2_8 (join5 p12340p40123q1n11d2m16u3_8 (join5 p12340p40123q1n11d2m16u4_8 (join5 p12340p40123q1n11d2m16u5_8 (join5 p12340p40123q1n11d2m16u6_8 (join5 p12340p40123q1n11d2m16u7_8_6 (join5 p12340p40123q1n11d2m16u8_7 (join5 p12340p40123q1n11d2m16u9_7 (join5 p12340p40123q1n11d2m16u10_7 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u6_9 : value p12340 p40123 1 11 2 (.live [6, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_9_6 : value p12340 p40123 1 11 2 (.live [7, 9, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u8_9_6 : value p12340 p40123 1 11 2 (.live [8, 9, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u8_6 : value p12340 p40123 1 10 3 (.live [8, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9, 6] 16), (.live [8, 9, 6] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_9 (join5 p12340p40123q1n11d2m16u1_9 (join5 p12340p40123q1n11d2m16u2_9 (join5 p12340p40123q1n11d2m16u3_9 (join5 p12340p40123q1n11d2m16u4_9 (join5 p12340p40123q1n11d2m16u5_9 (join5 p12340p40123q1n11d2m16u6_9 (join5 p12340p40123q1n11d2m16u7_9_6 (join5 p12340p40123q1n11d2m16u8_9_6 (join5 p12340p40123q1n11d2m16u9_8 (join5 p12340p40123q1n11d2m16u10_8 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u6_10 : value p12340 p40123 1 11 2 (.live [6, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_10_6 : value p12340 p40123 1 11 2 (.live [7, 10, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u8_10_6 : value p12340 p40123 1 11 2 (.live [8, 10, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u9_10_6 : value p12340 p40123 1 11 2 (.live [9, 10, 6] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u9_6 : value p12340 p40123 1 10 3 (.live [9, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10, 6] 16), (.live [8, 10, 6] 16), (.live [9, 10, 6] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_10 (join5 p12340p40123q1n11d2m16u1_10 (join5 p12340p40123q1n11d2m16u2_10 (join5 p12340p40123q1n11d2m16u3_10 (join5 p12340p40123q1n11d2m16u4_10 (join5 p12340p40123q1n11d2m16u5_10 (join5 p12340p40123q1n11d2m16u6_10 (join5 p12340p40123q1n11d2m16u7_10_6 (join5 p12340p40123q1n11d2m16u8_10_6 (join5 p12340p40123q1n11d2m16u9_10_6 (join5 p12340p40123q1n11d2m16u10_9 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u6_1 : value p12340 p40123 1 9 4 (.live [6, 1] 28) = 455 := by
  refine node p12340 p40123 (states := [(.live [0, 7] 24), (.live [1, 7] 24), (.live [2, 7, 1] 24), (.live [3, 7, 1] 24), (.live [4, 7, 1] 24), (.live [5, 7, 1] 24), (.live [6, 7, 1] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_7 (join5 p12340p40123q1n10d3m24u1_7 (join5 p12340p40123q1n10d3m24u2_7_1 (join5 p12340p40123q1n10d3m24u3_7_1 (join5 p12340p40123q1n10d3m24u4_7_1 (join5 p12340p40123q1n10d3m24u5_7_1 (join5 p12340p40123q1n10d3m24u6_7_1 (join5 p12340p40123q1n10d3m24u7_6 (join5 p12340p40123q1n10d3m24u8_6 (join5 p12340p40123q1n10d3m24u9_6 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u0_1_9 : value p12340 p40123 1 11 2 (.live [0, 1, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u0_8 : value p12340 p40123 1 10 3 (.live [0, 8] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 9] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_1_9 (join5 p12340p40123q1n11d2m16u1_0 (join5 p12340p40123q1n11d2m16u2_0 (join5 p12340p40123q1n11d2m16u3_0 (join5 p12340p40123q1n11d2m16u4_0 (join5 p12340p40123q1n11d2m16u5_0 (join5 p12340p40123q1n11d2m16u6_0 (join5 p12340p40123q1n11d2m16u7_0 (join5 p12340p40123q1n11d2m16u8_0 (join5 p12340p40123q1n11d2m16u9_0 (join5 p12340p40123q1n11d2m16u10_0 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_2_9 : value p12340 p40123 1 11 2 (.live [0, 2, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_2_9 : value p12340 p40123 1 11 2 (.live [1, 2, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u1_8 : value p12340 p40123 1 10 3 (.live [1, 8] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 9] 16), (.live [1, 2, 9] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_2_9 (join5 p12340p40123q1n11d2m16u1_2_9 (join5 p12340p40123q1n11d2m16u2_1 (join5 p12340p40123q1n11d2m16u3_1 (join5 p12340p40123q1n11d2m16u4_1 (join5 p12340p40123q1n11d2m16u5_1 (join5 p12340p40123q1n11d2m16u6_1 (join5 p12340p40123q1n11d2m16u7_1 (join5 p12340p40123q1n11d2m16u8_1 (join5 p12340p40123q1n11d2m16u9_1 (join5 p12340p40123q1n11d2m16u10_1 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_3_9 : value p12340 p40123 1 11 2 (.live [0, 3, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_3_9 : value p12340 p40123 1 11 2 (.live [1, 3, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_4_10 : value p12340 p40123 1 12 1 (.live [2, 3, 4, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 4, 10] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_3_9_1 : value p12340 p40123 1 11 2 (.live [2, 3, 9, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 4, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_4_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u2_8_1 : value p12340 p40123 1 10 3 (.live [2, 8, 1] 24) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 9] 16), (.live [1, 3, 9] 16), (.live [2, 3, 9, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_3_9 (join5 p12340p40123q1n11d2m16u1_3_9 (join5 p12340p40123q1n11d2m16u2_3_9_1 (join5 p12340p40123q1n11d2m16u3_2 (join5 p12340p40123q1n11d2m16u4_2 (join5 p12340p40123q1n11d2m16u5_2 (join5 p12340p40123q1n11d2m16u6_2 (join5 p12340p40123q1n11d2m16u7_2 (join5 p12340p40123q1n11d2m16u8_2 (join5 p12340p40123q1n11d2m16u9_2 (join5 p12340p40123q1n11d2m16u10_2 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_4_9 : value p12340 p40123 1 11 2 (.live [0, 4, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_4_9 : value p12340 p40123 1 11 2 (.live [1, 4, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_5_10 : value p12340 p40123 1 12 1 (.live [2, 3, 5, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 5, 10] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_4_9_1 : value p12340 p40123 1 11 2 (.live [2, 4, 9, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 5, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_5_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_5_10 : value p12340 p40123 1 12 1 (.live [2, 4, 5, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 5, 10] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_5_10 : value p12340 p40123 1 12 1 (.live [3, 4, 5, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 5, 10] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_4_9_1 : value p12340 p40123 1 11 2 (.live [3, 4, 9, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 5, 10] 1), (.live [3, 4, 5, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_5_10 (join5 p12340p40123q1n12d1m1u3_4_5_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u3_8_1 : value p12340 p40123 1 10 3 (.live [3, 8, 1] 24) = 39 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 9] 16), (.live [1, 4, 9] 16), (.live [2, 4, 9, 1] 16), (.live [3, 4, 9, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_4_9 (join5 p12340p40123q1n11d2m16u1_4_9 (join5 p12340p40123q1n11d2m16u2_4_9_1 (join5 p12340p40123q1n11d2m16u3_4_9_1 (join5 p12340p40123q1n11d2m16u4_3 (join5 p12340p40123q1n11d2m16u5_3 (join5 p12340p40123q1n11d2m16u6_3 (join5 p12340p40123q1n11d2m16u7_3 (join5 p12340p40123q1n11d2m16u8_3 (join5 p12340p40123q1n11d2m16u9_3 (join5 p12340p40123q1n11d2m16u10_3 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u0_5_9 : value p12340 p40123 1 11 2 (.live [0, 5, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u1_5_9 : value p12340 p40123 1 11 2 (.live [1, 5, 9] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_3_6_10 : value p12340 p40123 1 12 1 (.live [2, 3, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 3, 6, 10] (by decide +kernel)
theorem p12340p40123q1n11d2m16u2_5_9_1 : value p12340 p40123 1 11 2 (.live [2, 5, 9, 1] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 3, 6, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_3_6_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_4_6_10 : value p12340 p40123 1 12 1 (.live [2, 4, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 4, 6, 10] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_4_6_10 : value p12340 p40123 1 12 1 (.live [3, 4, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 4, 6, 10] (by decide +kernel)
theorem p12340p40123q1n11d2m16u3_5_9_1 : value p12340 p40123 1 11 2 (.live [3, 5, 9, 1] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, (.live [2, 4, 6, 10] 1), (.live [3, 4, 6, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u2_4_6_10 (join5 p12340p40123q1n12d1m1u3_4_6_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n12d1m1u2_5_6_10 : value p12340 p40123 1 12 1 (.live [2, 5, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [2, 5, 6, 10] (by decide +kernel)
theorem p12340p40123q1n12d1m1u3_5_6_10 : value p12340 p40123 1 12 1 (.live [3, 5, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [3, 5, 6, 10] (by decide +kernel)
theorem p12340p40123q1n12d1m1u4_5_6_10 : value p12340 p40123 1 12 1 (.live [4, 5, 6, 10] 1) = 13 :=
  forced_value p12340 p40123 1 12 1 1 [4, 5, 6, 10] (by decide +kernel)
end Races.Cert
