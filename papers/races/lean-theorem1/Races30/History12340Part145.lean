import Races30.History12340Part144
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q1n12d1m16u7_10_5 : value p12340 p40123 1 12 1 (.live [7, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_10_5 : value p12340 p40123 1 12 1 (.live [8, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_10_5 : value p12340 p40123 1 12 1 (.live [9, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u9_5 : value p12340 p40123 1 11 2 (.live [9, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10, 5] 16), (.live [7, 10, 5] 16), (.live [8, 10, 5] 16), (.live [9, 10, 5] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_10 (join5 p12340p40123q1n12d1m16u1_10 (join5 p12340p40123q1n12d1m16u2_10 (join5 p12340p40123q1n12d1m16u3_10 (join5 p12340p40123q1n12d1m16u4_10 (join5 p12340p40123q1n12d1m16u5_10 (join5 p12340p40123q1n12d1m16u6_10_5 (join5 p12340p40123q1n12d1m16u7_10_5 (join5 p12340p40123q1n12d1m16u8_10_5 (join5 p12340p40123q1n12d1m16u9_10_5 (join5 p12340p40123q1n12d1m16u10_9 (join5 p12340p40123q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u5_11 : value p12340 p40123 1 12 1 (.live [5, 11] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u6_11_5 : value p12340 p40123 1 12 1 (.live [6, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u7_11_5 : value p12340 p40123 1 12 1 (.live [7, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_11_5 : value p12340 p40123 1 12 1 (.live [8, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_11_5 : value p12340 p40123 1 12 1 (.live [9, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u10_11_5 : value p12340 p40123 1 12 1 (.live [10, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u10_5 : value p12340 p40123 1 11 2 (.live [10, 5] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11] 16), (.live [5, 11] 16), (.live [6, 11, 5] 16), (.live [7, 11, 5] 16), (.live [8, 11, 5] 16), (.live [9, 11, 5] 16), (.live [10, 11, 5] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_11 (join5 p12340p40123q1n12d1m16u1_11 (join5 p12340p40123q1n12d1m16u2_11 (join5 p12340p40123q1n12d1m16u3_11 (join5 p12340p40123q1n12d1m16u4_11 (join5 p12340p40123q1n12d1m16u5_11 (join5 p12340p40123q1n12d1m16u6_11_5 (join5 p12340p40123q1n12d1m16u7_11_5 (join5 p12340p40123q1n12d1m16u8_11_5 (join5 p12340p40123q1n12d1m16u9_11_5 (join5 p12340p40123q1n12d1m16u10_11_5 (join5 p12340p40123q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p40123q1n10d3m28u5_9_0 : value p12340 p40123 1 10 3 (.live [5, 9, 0] 28) = 201 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 10] 24), (.live [1, 6, 10, 0] 24), (.live [2, 6, 10, 0] 24), (.live [3, 6, 10, 0] 24), (.live [4, 6, 10, 0] 24), (.live [5, 6, 10, 0] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_6_10 (join5 p12340p40123q1n11d2m24u1_6_10_0 (join5 p12340p40123q1n11d2m24u2_6_10_0 (join5 p12340p40123q1n11d2m24u3_6_10_0 (join5 p12340p40123q1n11d2m24u4_6_10_0 (join5 p12340p40123q1n11d2m24u5_6_10_0 (join5 p12340p40123q1n11d2m24u6_5 (join5 p12340p40123q1n11d2m24u7_5 (join5 p12340p40123q1n11d2m24u8_5 (join5 p12340p40123q1n11d2m24u9_5 (join5 p12340p40123q1n11d2m24u10_5 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_8_11 : value p12340 p40123 1 12 1 (.live [0, 1, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_7_10 : value p12340 p40123 1 11 2 (.live [0, 7, 10] 24) = 1 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 8, 11] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_8_11 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m16u9_0 (join5 p12340p40123q1n12d1m16u10_0 (join5 p12340p40123q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_8_11 : value p12340 p40123 1 12 1 (.live [0, 2, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_2_8_11 : value p12340 p40123 1 12 1 (.live [1, 2, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 2, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u1_7_10_0 : value p12340 p40123 1 11 2 (.live [1, 7, 10, 0] 24) = 14 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 8, 11] 16), (.live [1, 2, 8, 11] 17), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_8_11 (join5 p12340p40123q1n12d1m17u1_2_8_11 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m16u9_1 (join5 p12340p40123q1n12d1m16u10_1 (join5 p12340p40123q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_8_11 : value p12340 p40123 1 12 1 (.live [0, 3, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_3_8_11 : value p12340 p40123 1 12 1 (.live [1, 3, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 3, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_3_8_11 : value p12340 p40123 1 12 1 (.live [2, 3, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 3, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u2_7_10_0 : value p12340 p40123 1 11 2 (.live [2, 7, 10, 0] 24) = 27 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 8, 11] 16), (.live [1, 3, 8, 11] 17), (.live [2, 3, 8, 11] 17), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_8_11 (join5 p12340p40123q1n12d1m17u1_3_8_11 (join5 p12340p40123q1n12d1m17u2_3_8_11 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m16u9_2 (join5 p12340p40123q1n12d1m16u10_2 (join5 p12340p40123q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_8_11 : value p12340 p40123 1 12 1 (.live [0, 4, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_4_8_11 : value p12340 p40123 1 12 1 (.live [1, 4, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_4_8_11 : value p12340 p40123 1 12 1 (.live [2, 4, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_4_8_11 : value p12340 p40123 1 12 1 (.live [3, 4, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u3_7_10_0 : value p12340 p40123 1 11 2 (.live [3, 7, 10, 0] 24) = 40 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 8, 11] 16), (.live [1, 4, 8, 11] 17), (.live [2, 4, 8, 11] 17), (.live [3, 4, 8, 11] 17), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_8_11 (join5 p12340p40123q1n12d1m17u1_4_8_11 (join5 p12340p40123q1n12d1m17u2_4_8_11 (join5 p12340p40123q1n12d1m17u3_4_8_11 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m16u9_3 (join5 p12340p40123q1n12d1m16u10_3 (join5 p12340p40123q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_5_8_11 : value p12340 p40123 1 12 1 (.live [0, 5, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_5_8_11 : value p12340 p40123 1 12 1 (.live [1, 5, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_5_8_11 : value p12340 p40123 1 12 1 (.live [2, 5, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_5_8_11 : value p12340 p40123 1 12 1 (.live [3, 5, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_5_8_11 : value p12340 p40123 1 12 1 (.live [4, 5, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u4_7_10_0 : value p12340 p40123 1 11 2 (.live [4, 7, 10, 0] 24) = 53 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 8, 11] 16), (.live [1, 5, 8, 11] 17), (.live [2, 5, 8, 11] 17), (.live [3, 5, 8, 11] 17), (.live [4, 5, 8, 11] 17), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_5_8_11 (join5 p12340p40123q1n12d1m17u1_5_8_11 (join5 p12340p40123q1n12d1m17u2_5_8_11 (join5 p12340p40123q1n12d1m17u3_5_8_11 (join5 p12340p40123q1n12d1m17u4_5_8_11 (join5 p12340p40123q1n12d1m16u5_4 (join5 p12340p40123q1n12d1m16u6_4 (join5 p12340p40123q1n12d1m16u7_4 (join5 p12340p40123q1n12d1m16u8_4 (join5 p12340p40123q1n12d1m16u9_4 (join5 p12340p40123q1n12d1m16u10_4 (join5 p12340p40123q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_6_8_11 : value p12340 p40123 1 12 1 (.live [0, 6, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_6_8_11 : value p12340 p40123 1 12 1 (.live [1, 6, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_6_8_11 : value p12340 p40123 1 12 1 (.live [2, 6, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_6_8_11 : value p12340 p40123 1 12 1 (.live [3, 6, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_6_8_11 : value p12340 p40123 1 12 1 (.live [4, 6, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_6_8_11 : value p12340 p40123 1 12 1 (.live [5, 6, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u5_7_10_0 : value p12340 p40123 1 11 2 (.live [5, 7, 10, 0] 24) = 66 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 8, 11] 16), (.live [1, 6, 8, 11] 17), (.live [2, 6, 8, 11] 17), (.live [3, 6, 8, 11] 17), (.live [4, 6, 8, 11] 17), (.live [5, 6, 8, 11] 17), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_6_8_11 (join5 p12340p40123q1n12d1m17u1_6_8_11 (join5 p12340p40123q1n12d1m17u2_6_8_11 (join5 p12340p40123q1n12d1m17u3_6_8_11 (join5 p12340p40123q1n12d1m17u4_6_8_11 (join5 p12340p40123q1n12d1m17u5_6_8_11 (join5 p12340p40123q1n12d1m16u6_5 (join5 p12340p40123q1n12d1m16u7_5 (join5 p12340p40123q1n12d1m16u8_5 (join5 p12340p40123q1n12d1m16u9_5 (join5 p12340p40123q1n12d1m16u10_5 (join5 p12340p40123q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_7_8_11 : value p12340 p40123 1 12 1 (.live [0, 7, 8, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_7_8_11 : value p12340 p40123 1 12 1 (.live [1, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_7_8_11 : value p12340 p40123 1 12 1 (.live [2, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_7_8_11 : value p12340 p40123 1 12 1 (.live [3, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_7_8_11 : value p12340 p40123 1 12 1 (.live [4, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_7_8_11 : value p12340 p40123 1 12 1 (.live [5, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u6_7_8_11 : value p12340 p40123 1 12 1 (.live [6, 7, 8, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [6, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u6_7_10_0 : value p12340 p40123 1 11 2 (.live [6, 7, 10, 0] 24) = 79 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 8, 11] 16), (.live [1, 7, 8, 11] 17), (.live [2, 7, 8, 11] 17), (.live [3, 7, 8, 11] 17), (.live [4, 7, 8, 11] 17), (.live [5, 7, 8, 11] 17), (.live [6, 7, 8, 11] 17), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_7_8_11 (join5 p12340p40123q1n12d1m17u1_7_8_11 (join5 p12340p40123q1n12d1m17u2_7_8_11 (join5 p12340p40123q1n12d1m17u3_7_8_11 (join5 p12340p40123q1n12d1m17u4_7_8_11 (join5 p12340p40123q1n12d1m17u5_7_8_11 (join5 p12340p40123q1n12d1m17u6_7_8_11 (join5 p12340p40123q1n12d1m16u7_6 (join5 p12340p40123q1n12d1m16u8_6 (join5 p12340p40123q1n12d1m16u9_6 (join5 p12340p40123q1n12d1m16u10_6 (join5 p12340p40123q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u6_8 : value p12340 p40123 1 12 1 (.live [6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u7_8_6 : value p12340 p40123 1 12 1 (.live [7, 8, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u7_6 : value p12340 p40123 1 11 2 (.live [7, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8, 6] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_8 (join5 p12340p40123q1n12d1m16u1_8 (join5 p12340p40123q1n12d1m16u2_8 (join5 p12340p40123q1n12d1m16u3_8 (join5 p12340p40123q1n12d1m16u4_8 (join5 p12340p40123q1n12d1m16u5_8 (join5 p12340p40123q1n12d1m16u6_8 (join5 p12340p40123q1n12d1m16u7_8_6 (join5 p12340p40123q1n12d1m16u8_7 (join5 p12340p40123q1n12d1m16u9_7 (join5 p12340p40123q1n12d1m16u10_7 (join5 p12340p40123q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u6_9 : value p12340 p40123 1 12 1 (.live [6, 9] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u7_9_6 : value p12340 p40123 1 12 1 (.live [7, 9, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_9_6 : value p12340 p40123 1 12 1 (.live [8, 9, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u8_6 : value p12340 p40123 1 11 2 (.live [8, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9, 6] 16), (.live [8, 9, 6] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_9 (join5 p12340p40123q1n12d1m16u1_9 (join5 p12340p40123q1n12d1m16u2_9 (join5 p12340p40123q1n12d1m16u3_9 (join5 p12340p40123q1n12d1m16u4_9 (join5 p12340p40123q1n12d1m16u5_9 (join5 p12340p40123q1n12d1m16u6_9 (join5 p12340p40123q1n12d1m16u7_9_6 (join5 p12340p40123q1n12d1m16u8_9_6 (join5 p12340p40123q1n12d1m16u9_8 (join5 p12340p40123q1n12d1m16u10_8 (join5 p12340p40123q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u6_10 : value p12340 p40123 1 12 1 (.live [6, 10] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u7_10_6 : value p12340 p40123 1 12 1 (.live [7, 10, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_10_6 : value p12340 p40123 1 12 1 (.live [8, 10, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_10_6 : value p12340 p40123 1 12 1 (.live [9, 10, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u9_6 : value p12340 p40123 1 11 2 (.live [9, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10, 6] 16), (.live [8, 10, 6] 16), (.live [9, 10, 6] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_10 (join5 p12340p40123q1n12d1m16u1_10 (join5 p12340p40123q1n12d1m16u2_10 (join5 p12340p40123q1n12d1m16u3_10 (join5 p12340p40123q1n12d1m16u4_10 (join5 p12340p40123q1n12d1m16u5_10 (join5 p12340p40123q1n12d1m16u6_10 (join5 p12340p40123q1n12d1m16u7_10_6 (join5 p12340p40123q1n12d1m16u8_10_6 (join5 p12340p40123q1n12d1m16u9_10_6 (join5 p12340p40123q1n12d1m16u10_9 (join5 p12340p40123q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u6_11 : value p12340 p40123 1 12 1 (.live [6, 11] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u7_11_6 : value p12340 p40123 1 12 1 (.live [7, 11, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_11_6 : value p12340 p40123 1 12 1 (.live [8, 11, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_11_6 : value p12340 p40123 1 12 1 (.live [9, 11, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u10_11_6 : value p12340 p40123 1 12 1 (.live [10, 11, 6] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u10_6 : value p12340 p40123 1 11 2 (.live [10, 6] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11] 16), (.live [5, 11] 16), (.live [6, 11] 16), (.live [7, 11, 6] 16), (.live [8, 11, 6] 16), (.live [9, 11, 6] 16), (.live [10, 11, 6] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_11 (join5 p12340p40123q1n12d1m16u1_11 (join5 p12340p40123q1n12d1m16u2_11 (join5 p12340p40123q1n12d1m16u3_11 (join5 p12340p40123q1n12d1m16u4_11 (join5 p12340p40123q1n12d1m16u5_11 (join5 p12340p40123q1n12d1m16u6_11 (join5 p12340p40123q1n12d1m16u7_11_6 (join5 p12340p40123q1n12d1m16u8_11_6 (join5 p12340p40123q1n12d1m16u9_11_6 (join5 p12340p40123q1n12d1m16u10_11_6 (join5 p12340p40123q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p40123q1n10d3m28u6_9_0 : value p12340 p40123 1 10 3 (.live [6, 9, 0] 28) = 280 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 10] 24), (.live [1, 7, 10, 0] 24), (.live [2, 7, 10, 0] 24), (.live [3, 7, 10, 0] 24), (.live [4, 7, 10, 0] 24), (.live [5, 7, 10, 0] 24), (.live [6, 7, 10, 0] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_7_10 (join5 p12340p40123q1n11d2m24u1_7_10_0 (join5 p12340p40123q1n11d2m24u2_7_10_0 (join5 p12340p40123q1n11d2m24u3_7_10_0 (join5 p12340p40123q1n11d2m24u4_7_10_0 (join5 p12340p40123q1n11d2m24u5_7_10_0 (join5 p12340p40123q1n11d2m24u6_7_10_0 (join5 p12340p40123q1n11d2m24u7_6 (join5 p12340p40123q1n11d2m24u8_6 (join5 p12340p40123q1n11d2m24u9_6 (join5 p12340p40123q1n11d2m24u10_6 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_9_11 : value p12340 p40123 1 12 1 (.live [0, 1, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_8_10 : value p12340 p40123 1 11 2 (.live [0, 8, 10] 24) = 1 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 9, 11] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_9_11 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m16u9_0 (join5 p12340p40123q1n12d1m16u10_0 (join5 p12340p40123q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_9_11 : value p12340 p40123 1 12 1 (.live [0, 2, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_2_9_11 : value p12340 p40123 1 12 1 (.live [1, 2, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 2, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u1_8_10_0 : value p12340 p40123 1 11 2 (.live [1, 8, 10, 0] 24) = 14 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 9, 11] 16), (.live [1, 2, 9, 11] 17), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_9_11 (join5 p12340p40123q1n12d1m17u1_2_9_11 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m16u9_1 (join5 p12340p40123q1n12d1m16u10_1 (join5 p12340p40123q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_9_11 : value p12340 p40123 1 12 1 (.live [0, 3, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_3_9_11 : value p12340 p40123 1 12 1 (.live [1, 3, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 3, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_3_9_11 : value p12340 p40123 1 12 1 (.live [2, 3, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 3, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u2_8_10_0 : value p12340 p40123 1 11 2 (.live [2, 8, 10, 0] 24) = 27 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 9, 11] 16), (.live [1, 3, 9, 11] 17), (.live [2, 3, 9, 11] 17), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_9_11 (join5 p12340p40123q1n12d1m17u1_3_9_11 (join5 p12340p40123q1n12d1m17u2_3_9_11 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m16u9_2 (join5 p12340p40123q1n12d1m16u10_2 (join5 p12340p40123q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_9_11 : value p12340 p40123 1 12 1 (.live [0, 4, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_4_9_11 : value p12340 p40123 1 12 1 (.live [1, 4, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_4_9_11 : value p12340 p40123 1 12 1 (.live [2, 4, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_4_9_11 : value p12340 p40123 1 12 1 (.live [3, 4, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u3_8_10_0 : value p12340 p40123 1 11 2 (.live [3, 8, 10, 0] 24) = 40 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 9, 11] 16), (.live [1, 4, 9, 11] 17), (.live [2, 4, 9, 11] 17), (.live [3, 4, 9, 11] 17), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_9_11 (join5 p12340p40123q1n12d1m17u1_4_9_11 (join5 p12340p40123q1n12d1m17u2_4_9_11 (join5 p12340p40123q1n12d1m17u3_4_9_11 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m16u9_3 (join5 p12340p40123q1n12d1m16u10_3 (join5 p12340p40123q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_5_9_11 : value p12340 p40123 1 12 1 (.live [0, 5, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_5_9_11 : value p12340 p40123 1 12 1 (.live [1, 5, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_5_9_11 : value p12340 p40123 1 12 1 (.live [2, 5, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_5_9_11 : value p12340 p40123 1 12 1 (.live [3, 5, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_5_9_11 : value p12340 p40123 1 12 1 (.live [4, 5, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u4_8_10_0 : value p12340 p40123 1 11 2 (.live [4, 8, 10, 0] 24) = 53 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 9, 11] 16), (.live [1, 5, 9, 11] 17), (.live [2, 5, 9, 11] 17), (.live [3, 5, 9, 11] 17), (.live [4, 5, 9, 11] 17), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_5_9_11 (join5 p12340p40123q1n12d1m17u1_5_9_11 (join5 p12340p40123q1n12d1m17u2_5_9_11 (join5 p12340p40123q1n12d1m17u3_5_9_11 (join5 p12340p40123q1n12d1m17u4_5_9_11 (join5 p12340p40123q1n12d1m16u5_4 (join5 p12340p40123q1n12d1m16u6_4 (join5 p12340p40123q1n12d1m16u7_4 (join5 p12340p40123q1n12d1m16u8_4 (join5 p12340p40123q1n12d1m16u9_4 (join5 p12340p40123q1n12d1m16u10_4 (join5 p12340p40123q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_6_9_11 : value p12340 p40123 1 12 1 (.live [0, 6, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_6_9_11 : value p12340 p40123 1 12 1 (.live [1, 6, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_6_9_11 : value p12340 p40123 1 12 1 (.live [2, 6, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_6_9_11 : value p12340 p40123 1 12 1 (.live [3, 6, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_6_9_11 : value p12340 p40123 1 12 1 (.live [4, 6, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_6_9_11 : value p12340 p40123 1 12 1 (.live [5, 6, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u5_8_10_0 : value p12340 p40123 1 11 2 (.live [5, 8, 10, 0] 24) = 66 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 9, 11] 16), (.live [1, 6, 9, 11] 17), (.live [2, 6, 9, 11] 17), (.live [3, 6, 9, 11] 17), (.live [4, 6, 9, 11] 17), (.live [5, 6, 9, 11] 17), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_6_9_11 (join5 p12340p40123q1n12d1m17u1_6_9_11 (join5 p12340p40123q1n12d1m17u2_6_9_11 (join5 p12340p40123q1n12d1m17u3_6_9_11 (join5 p12340p40123q1n12d1m17u4_6_9_11 (join5 p12340p40123q1n12d1m17u5_6_9_11 (join5 p12340p40123q1n12d1m16u6_5 (join5 p12340p40123q1n12d1m16u7_5 (join5 p12340p40123q1n12d1m16u8_5 (join5 p12340p40123q1n12d1m16u9_5 (join5 p12340p40123q1n12d1m16u10_5 (join5 p12340p40123q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_7_9_11 : value p12340 p40123 1 12 1 (.live [0, 7, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_7_9_11 : value p12340 p40123 1 12 1 (.live [1, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_7_9_11 : value p12340 p40123 1 12 1 (.live [2, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_7_9_11 : value p12340 p40123 1 12 1 (.live [3, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_7_9_11 : value p12340 p40123 1 12 1 (.live [4, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_7_9_11 : value p12340 p40123 1 12 1 (.live [5, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u6_7_9_11 : value p12340 p40123 1 12 1 (.live [6, 7, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [6, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u6_8_10_0 : value p12340 p40123 1 11 2 (.live [6, 8, 10, 0] 24) = 79 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 9, 11] 16), (.live [1, 7, 9, 11] 17), (.live [2, 7, 9, 11] 17), (.live [3, 7, 9, 11] 17), (.live [4, 7, 9, 11] 17), (.live [5, 7, 9, 11] 17), (.live [6, 7, 9, 11] 17), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_7_9_11 (join5 p12340p40123q1n12d1m17u1_7_9_11 (join5 p12340p40123q1n12d1m17u2_7_9_11 (join5 p12340p40123q1n12d1m17u3_7_9_11 (join5 p12340p40123q1n12d1m17u4_7_9_11 (join5 p12340p40123q1n12d1m17u5_7_9_11 (join5 p12340p40123q1n12d1m17u6_7_9_11 (join5 p12340p40123q1n12d1m16u7_6 (join5 p12340p40123q1n12d1m16u8_6 (join5 p12340p40123q1n12d1m16u9_6 (join5 p12340p40123q1n12d1m16u10_6 (join5 p12340p40123q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_8_9_11 : value p12340 p40123 1 12 1 (.live [0, 8, 9, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_8_9_11 : value p12340 p40123 1 12 1 (.live [1, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_8_9_11 : value p12340 p40123 1 12 1 (.live [2, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_8_9_11 : value p12340 p40123 1 12 1 (.live [3, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_8_9_11 : value p12340 p40123 1 12 1 (.live [4, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_8_9_11 : value p12340 p40123 1 12 1 (.live [5, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u6_8_9_11 : value p12340 p40123 1 12 1 (.live [6, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [6, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u7_8_9_11 : value p12340 p40123 1 12 1 (.live [7, 8, 9, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [7, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u7_8_10_0 : value p12340 p40123 1 11 2 (.live [7, 8, 10, 0] 24) = 92 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 9, 11] 16), (.live [1, 8, 9, 11] 17), (.live [2, 8, 9, 11] 17), (.live [3, 8, 9, 11] 17), (.live [4, 8, 9, 11] 17), (.live [5, 8, 9, 11] 17), (.live [6, 8, 9, 11] 17), (.live [7, 8, 9, 11] 17), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_8_9_11 (join5 p12340p40123q1n12d1m17u1_8_9_11 (join5 p12340p40123q1n12d1m17u2_8_9_11 (join5 p12340p40123q1n12d1m17u3_8_9_11 (join5 p12340p40123q1n12d1m17u4_8_9_11 (join5 p12340p40123q1n12d1m17u5_8_9_11 (join5 p12340p40123q1n12d1m17u6_8_9_11 (join5 p12340p40123q1n12d1m17u7_8_9_11 (join5 p12340p40123q1n12d1m16u8_7 (join5 p12340p40123q1n12d1m16u9_7 (join5 p12340p40123q1n12d1m16u10_7 (join5 p12340p40123q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u7_9 : value p12340 p40123 1 12 1 (.live [7, 9] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_9_7 : value p12340 p40123 1 12 1 (.live [8, 9, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u8_7 : value p12340 p40123 1 11 2 (.live [8, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9, 7] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_9 (join5 p12340p40123q1n12d1m16u1_9 (join5 p12340p40123q1n12d1m16u2_9 (join5 p12340p40123q1n12d1m16u3_9 (join5 p12340p40123q1n12d1m16u4_9 (join5 p12340p40123q1n12d1m16u5_9 (join5 p12340p40123q1n12d1m16u6_9 (join5 p12340p40123q1n12d1m16u7_9 (join5 p12340p40123q1n12d1m16u8_9_7 (join5 p12340p40123q1n12d1m16u9_8 (join5 p12340p40123q1n12d1m16u10_8 (join5 p12340p40123q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u7_10 : value p12340 p40123 1 12 1 (.live [7, 10] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_10_7 : value p12340 p40123 1 12 1 (.live [8, 10, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_10_7 : value p12340 p40123 1 12 1 (.live [9, 10, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u9_7 : value p12340 p40123 1 11 2 (.live [9, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10, 7] 16), (.live [9, 10, 7] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_10 (join5 p12340p40123q1n12d1m16u1_10 (join5 p12340p40123q1n12d1m16u2_10 (join5 p12340p40123q1n12d1m16u3_10 (join5 p12340p40123q1n12d1m16u4_10 (join5 p12340p40123q1n12d1m16u5_10 (join5 p12340p40123q1n12d1m16u6_10 (join5 p12340p40123q1n12d1m16u7_10 (join5 p12340p40123q1n12d1m16u8_10_7 (join5 p12340p40123q1n12d1m16u9_10_7 (join5 p12340p40123q1n12d1m16u10_9 (join5 p12340p40123q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u7_11 : value p12340 p40123 1 12 1 (.live [7, 11] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u8_11_7 : value p12340 p40123 1 12 1 (.live [8, 11, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u9_11_7 : value p12340 p40123 1 12 1 (.live [9, 11, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u10_11_7 : value p12340 p40123 1 12 1 (.live [10, 11, 7] 16) = 0 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u10_7 : value p12340 p40123 1 11 2 (.live [10, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11] 16), (.live [5, 11] 16), (.live [6, 11] 16), (.live [7, 11] 16), (.live [8, 11, 7] 16), (.live [9, 11, 7] 16), (.live [10, 11, 7] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_11 (join5 p12340p40123q1n12d1m16u1_11 (join5 p12340p40123q1n12d1m16u2_11 (join5 p12340p40123q1n12d1m16u3_11 (join5 p12340p40123q1n12d1m16u4_11 (join5 p12340p40123q1n12d1m16u5_11 (join5 p12340p40123q1n12d1m16u6_11 (join5 p12340p40123q1n12d1m16u7_11 (join5 p12340p40123q1n12d1m16u8_11_7 (join5 p12340p40123q1n12d1m16u9_11_7 (join5 p12340p40123q1n12d1m16u10_11_7 (join5 p12340p40123q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p40123q1n10d3m28u7_9_0 : value p12340 p40123 1 10 3 (.live [7, 9, 0] 28) = 372 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 10] 24), (.live [1, 8, 10, 0] 24), (.live [2, 8, 10, 0] 24), (.live [3, 8, 10, 0] 24), (.live [4, 8, 10, 0] 24), (.live [5, 8, 10, 0] 24), (.live [6, 8, 10, 0] 24), (.live [7, 8, 10, 0] 24), (.live [8, 7] 24), (.live [9, 7] 24), (.live [10, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_8_10 (join5 p12340p40123q1n11d2m24u1_8_10_0 (join5 p12340p40123q1n11d2m24u2_8_10_0 (join5 p12340p40123q1n11d2m24u3_8_10_0 (join5 p12340p40123q1n11d2m24u4_8_10_0 (join5 p12340p40123q1n11d2m24u5_8_10_0 (join5 p12340p40123q1n11d2m24u6_8_10_0 (join5 p12340p40123q1n11d2m24u7_8_10_0 (join5 p12340p40123q1n11d2m24u8_7 (join5 p12340p40123q1n11d2m24u9_7 (join5 p12340p40123q1n11d2m24u10_7 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_10_11 : value p12340 p40123 1 12 1 (.live [0, 1, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_9_10 : value p12340 p40123 1 11 2 (.live [0, 9, 10] 24) = 1 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 10, 11] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_10_11 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m16u9_0 (join5 p12340p40123q1n12d1m16u10_0 (join5 p12340p40123q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_10_11 : value p12340 p40123 1 12 1 (.live [0, 2, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_2_10_11 : value p12340 p40123 1 12 1 (.live [1, 2, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 2, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u1_9_10_0 : value p12340 p40123 1 11 2 (.live [1, 9, 10, 0] 24) = 14 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 10, 11] 16), (.live [1, 2, 10, 11] 17), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_10_11 (join5 p12340p40123q1n12d1m17u1_2_10_11 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m16u9_1 (join5 p12340p40123q1n12d1m16u10_1 (join5 p12340p40123q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_10_11 : value p12340 p40123 1 12 1 (.live [0, 3, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_3_10_11 : value p12340 p40123 1 12 1 (.live [1, 3, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 3, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_3_10_11 : value p12340 p40123 1 12 1 (.live [2, 3, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 3, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u2_9_10_0 : value p12340 p40123 1 11 2 (.live [2, 9, 10, 0] 24) = 27 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 10, 11] 16), (.live [1, 3, 10, 11] 17), (.live [2, 3, 10, 11] 17), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_10_11 (join5 p12340p40123q1n12d1m17u1_3_10_11 (join5 p12340p40123q1n12d1m17u2_3_10_11 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m16u9_2 (join5 p12340p40123q1n12d1m16u10_2 (join5 p12340p40123q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_10_11 : value p12340 p40123 1 12 1 (.live [0, 4, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_4_10_11 : value p12340 p40123 1 12 1 (.live [1, 4, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 4, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_4_10_11 : value p12340 p40123 1 12 1 (.live [2, 4, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 4, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_4_10_11 : value p12340 p40123 1 12 1 (.live [3, 4, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 4, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u3_9_10_0 : value p12340 p40123 1 11 2 (.live [3, 9, 10, 0] 24) = 40 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 10, 11] 16), (.live [1, 4, 10, 11] 17), (.live [2, 4, 10, 11] 17), (.live [3, 4, 10, 11] 17), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_10_11 (join5 p12340p40123q1n12d1m17u1_4_10_11 (join5 p12340p40123q1n12d1m17u2_4_10_11 (join5 p12340p40123q1n12d1m17u3_4_10_11 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m16u9_3 (join5 p12340p40123q1n12d1m16u10_3 (join5 p12340p40123q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_5_10_11 : value p12340 p40123 1 12 1 (.live [0, 5, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_5_10_11 : value p12340 p40123 1 12 1 (.live [1, 5, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_5_10_11 : value p12340 p40123 1 12 1 (.live [2, 5, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_5_10_11 : value p12340 p40123 1 12 1 (.live [3, 5, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_5_10_11 : value p12340 p40123 1 12 1 (.live [4, 5, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 5, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u4_9_10_0 : value p12340 p40123 1 11 2 (.live [4, 9, 10, 0] 24) = 53 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 10, 11] 16), (.live [1, 5, 10, 11] 17), (.live [2, 5, 10, 11] 17), (.live [3, 5, 10, 11] 17), (.live [4, 5, 10, 11] 17), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_5_10_11 (join5 p12340p40123q1n12d1m17u1_5_10_11 (join5 p12340p40123q1n12d1m17u2_5_10_11 (join5 p12340p40123q1n12d1m17u3_5_10_11 (join5 p12340p40123q1n12d1m17u4_5_10_11 (join5 p12340p40123q1n12d1m16u5_4 (join5 p12340p40123q1n12d1m16u6_4 (join5 p12340p40123q1n12d1m16u7_4 (join5 p12340p40123q1n12d1m16u8_4 (join5 p12340p40123q1n12d1m16u9_4 (join5 p12340p40123q1n12d1m16u10_4 (join5 p12340p40123q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_6_10_11 : value p12340 p40123 1 12 1 (.live [0, 6, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_6_10_11 : value p12340 p40123 1 12 1 (.live [1, 6, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_6_10_11 : value p12340 p40123 1 12 1 (.live [2, 6, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_6_10_11 : value p12340 p40123 1 12 1 (.live [3, 6, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_6_10_11 : value p12340 p40123 1 12 1 (.live [4, 6, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_6_10_11 : value p12340 p40123 1 12 1 (.live [5, 6, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 6, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u5_9_10_0 : value p12340 p40123 1 11 2 (.live [5, 9, 10, 0] 24) = 66 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 10, 11] 16), (.live [1, 6, 10, 11] 17), (.live [2, 6, 10, 11] 17), (.live [3, 6, 10, 11] 17), (.live [4, 6, 10, 11] 17), (.live [5, 6, 10, 11] 17), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_6_10_11 (join5 p12340p40123q1n12d1m17u1_6_10_11 (join5 p12340p40123q1n12d1m17u2_6_10_11 (join5 p12340p40123q1n12d1m17u3_6_10_11 (join5 p12340p40123q1n12d1m17u4_6_10_11 (join5 p12340p40123q1n12d1m17u5_6_10_11 (join5 p12340p40123q1n12d1m16u6_5 (join5 p12340p40123q1n12d1m16u7_5 (join5 p12340p40123q1n12d1m16u8_5 (join5 p12340p40123q1n12d1m16u9_5 (join5 p12340p40123q1n12d1m16u10_5 (join5 p12340p40123q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_7_10_11 : value p12340 p40123 1 12 1 (.live [0, 7, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_7_10_11 : value p12340 p40123 1 12 1 (.live [1, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u2_7_10_11 : value p12340 p40123 1 12 1 (.live [2, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [2, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u3_7_10_11 : value p12340 p40123 1 12 1 (.live [3, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [3, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u4_7_10_11 : value p12340 p40123 1 12 1 (.live [4, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [4, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u5_7_10_11 : value p12340 p40123 1 12 1 (.live [5, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [5, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n12d1m17u6_7_10_11 : value p12340 p40123 1 12 1 (.live [6, 7, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [6, 7, 10, 11] (by decide +kernel)
theorem p12340p40123q1n11d2m24u6_9_10_0 : value p12340 p40123 1 11 2 (.live [6, 9, 10, 0] 24) = 79 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 10, 11] 16), (.live [1, 7, 10, 11] 17), (.live [2, 7, 10, 11] 17), (.live [3, 7, 10, 11] 17), (.live [4, 7, 10, 11] 17), (.live [5, 7, 10, 11] 17), (.live [6, 7, 10, 11] 17), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_7_10_11 (join5 p12340p40123q1n12d1m17u1_7_10_11 (join5 p12340p40123q1n12d1m17u2_7_10_11 (join5 p12340p40123q1n12d1m17u3_7_10_11 (join5 p12340p40123q1n12d1m17u4_7_10_11 (join5 p12340p40123q1n12d1m17u5_7_10_11 (join5 p12340p40123q1n12d1m17u6_7_10_11 (join5 p12340p40123q1n12d1m16u7_6 (join5 p12340p40123q1n12d1m16u8_6 (join5 p12340p40123q1n12d1m16u9_6 (join5 p12340p40123q1n12d1m16u10_6 (join5 p12340p40123q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_8_10_11 : value p12340 p40123 1 12 1 (.live [0, 8, 10, 11] 16) = 1 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u1_8_10_11 : value p12340 p40123 1 12 1 (.live [1, 8, 10, 11] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [1, 8, 10, 11] (by decide +kernel)
end Races.Cert
