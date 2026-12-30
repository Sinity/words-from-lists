import Races30.History12340Part17
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q1n10d3m28u0_4_5_6 : value p12340 p10234 1 10 3 (.live [0, 4, 5, 6] 28) = 638 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5, 6] 24), (.live [1, 0] 25), (.live [2, 0] 25), (.live [3, 0] 25), (.live [4, 0] 25), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_1_5_6 (join5 p12340p10234q1n11d2m25u1_0 (join5 p12340p10234q1n11d2m25u2_0 (join5 p12340p10234q1n11d2m25u3_0 (join5 p12340p10234q1n11d2m25u4_0 (join5 p12340p10234q1n11d2m24u5_0 (join5 p12340p10234q1n11d2m24u6_0 (join5 p12340p10234q1n11d2m24u7_0 (join5 p12340p10234q1n11d2m24u8_0 (join5 p12340p10234q1n11d2m24u9_0 (join5 p12340p10234q1n11d2m24u10_0 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_3_6 : value p12340 p10234 1 12 1 (.live [0, 1, 3, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_2_5_6 : value p12340 p10234 1 11 2 (.live [0, 2, 5, 6] 24) = 27 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 6] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_3_6 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_3_6 : value p12340 p10234 1 12 1 (.live [0, 2, 3, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_3_6 : value p12340 p10234 1 12 1 (.live [1, 2, 3, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u1_2_5_6 : value p12340 p10234 1 11 2 (.live [1, 2, 5, 6] 24) = 16 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 6] 16), (.live [1, 2, 3, 6] 16), (.live [2, 1] 17), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_3_6 (join5 p12340p10234q1n12d1m16u1_2_3_6 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u4_1 : value p12340 p10234 1 11 2 (.live [4, 1] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [4, 1] (by decide +kernel)
theorem p12340p10234q1n10d3m28u1_4_5_6 : value p12340 p10234 1 10 3 (.live [1, 4, 5, 6] 28) = 511 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5, 6] 24), (.live [1, 2, 5, 6] 24), (.live [2, 1] 25), (.live [3, 1] 25), (.live [4, 1] 25), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_2_5_6 (join5 p12340p10234q1n11d2m24u1_2_5_6 (join5 p12340p10234q1n11d2m25u2_1 (join5 p12340p10234q1n11d2m25u3_1 (join5 p12340p10234q1n11d2m25u4_1 (join5 p12340p10234q1n11d2m24u5_1 (join5 p12340p10234q1n11d2m24u6_1 (join5 p12340p10234q1n11d2m24u7_1 (join5 p12340p10234q1n11d2m24u8_1 (join5 p12340p10234q1n11d2m24u9_1 (join5 p12340p10234q1n11d2m24u10_1 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_4_6 : value p12340 p10234 1 12 1 (.live [0, 1, 4, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_3_5_6 : value p12340 p10234 1 11 2 (.live [0, 3, 5, 6] 24) = 40 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 6] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 17), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_4_6 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m17u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_4_6 : value p12340 p10234 1 12 1 (.live [0, 2, 4, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_4_6 : value p12340 p10234 1 12 1 (.live [1, 2, 4, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u1_3_5_6 : value p12340 p10234 1 11 2 (.live [1, 3, 5, 6] 24) = 29 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 6] 16), (.live [1, 2, 4, 6] 16), (.live [2, 1] 17), (.live [3, 1] 17), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_4_6 (join5 p12340p10234q1n12d1m16u1_2_4_6 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m17u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_3_4_6 : value p12340 p10234 1 12 1 (.live [0, 3, 4, 6] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_3_4_6 : value p12340 p10234 1 12 1 (.live [1, 3, 4, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_3_4_6 : value p12340 p10234 1 12 1 (.live [2, 3, 4, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u2_3_5_6 : value p12340 p10234 1 11 2 (.live [2, 3, 5, 6] 24) = 19 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 6] 16), (.live [1, 3, 4, 6] 16), (.live [2, 3, 4, 6] 16), (.live [3, 2] 17), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_4_6 (join5 p12340p10234q1n12d1m16u1_3_4_6 (join5 p12340p10234q1n12d1m16u2_3_4_6 (join5 p12340p10234q1n12d1m17u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u4_2 : value p12340 p10234 1 11 2 (.live [4, 2] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [4, 2] (by decide +kernel)
theorem p12340p10234q1n10d3m28u2_4_5_6 : value p12340 p10234 1 10 3 (.live [2, 4, 5, 6] 28) = 400 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5, 6] 24), (.live [1, 3, 5, 6] 24), (.live [2, 3, 5, 6] 24), (.live [3, 2] 25), (.live [4, 2] 25), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_3_5_6 (join5 p12340p10234q1n11d2m24u1_3_5_6 (join5 p12340p10234q1n11d2m24u2_3_5_6 (join5 p12340p10234q1n11d2m25u3_2 (join5 p12340p10234q1n11d2m25u4_2 (join5 p12340p10234q1n11d2m24u5_2 (join5 p12340p10234q1n11d2m24u6_2 (join5 p12340p10234q1n11d2m24u7_2 (join5 p12340p10234q1n11d2m24u8_2 (join5 p12340p10234q1n11d2m24u9_2 (join5 p12340p10234q1n11d2m24u10_2 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_5_6 : value p12340 p10234 1 12 1 (.live [0, 1, 5, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m17u4_0 : value p12340 p10234 1 12 1 (.live [4, 0] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [4, 0] (by decide +kernel)
theorem p12340p10234q1n11d2m24u0_4_5_6 : value p12340 p10234 1 11 2 (.live [0, 4, 5, 6] 24) = 53 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5, 6] 16), (.live [1, 0] 17), (.live [2, 0] 17), (.live [3, 0] 17), (.live [4, 0] 17), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_5_6 (join5 p12340p10234q1n12d1m17u1_0 (join5 p12340p10234q1n12d1m17u2_0 (join5 p12340p10234q1n12d1m17u3_0 (join5 p12340p10234q1n12d1m17u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_5_6 : value p12340 p10234 1 12 1 (.live [0, 2, 5, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_5_6 : value p12340 p10234 1 12 1 (.live [1, 2, 5, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m17u4_1 : value p12340 p10234 1 12 1 (.live [4, 1] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [4, 1] (by decide +kernel)
theorem p12340p10234q1n11d2m24u1_4_5_6 : value p12340 p10234 1 11 2 (.live [1, 4, 5, 6] 24) = 42 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5, 6] 16), (.live [1, 2, 5, 6] 16), (.live [2, 1] 17), (.live [3, 1] 17), (.live [4, 1] 17), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_5_6 (join5 p12340p10234q1n12d1m16u1_2_5_6 (join5 p12340p10234q1n12d1m17u2_1 (join5 p12340p10234q1n12d1m17u3_1 (join5 p12340p10234q1n12d1m17u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_3_5_6 : value p12340 p10234 1 12 1 (.live [0, 3, 5, 6] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_3_5_6 : value p12340 p10234 1 12 1 (.live [1, 3, 5, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_3_5_6 : value p12340 p10234 1 12 1 (.live [2, 3, 5, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m17u4_2 : value p12340 p10234 1 12 1 (.live [4, 2] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [4, 2] (by decide +kernel)
theorem p12340p10234q1n11d2m24u2_4_5_6 : value p12340 p10234 1 11 2 (.live [2, 4, 5, 6] 24) = 32 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5, 6] 16), (.live [1, 3, 5, 6] 16), (.live [2, 3, 5, 6] 16), (.live [3, 2] 17), (.live [4, 2] 17), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_5_6 (join5 p12340p10234q1n12d1m16u1_3_5_6 (join5 p12340p10234q1n12d1m16u2_3_5_6 (join5 p12340p10234q1n12d1m17u3_2 (join5 p12340p10234q1n12d1m17u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_4_5_6 : value p12340 p10234 1 12 1 (.live [0, 4, 5, 6] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_4_5_6 : value p12340 p10234 1 12 1 (.live [1, 4, 5, 6] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_4_5_6 : value p12340 p10234 1 12 1 (.live [2, 4, 5, 6] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_4_5_6 : value p12340 p10234 1 12 1 (.live [3, 4, 5, 6] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m17u4_3 : value p12340 p10234 1 12 1 (.live [4, 3] 17) = 13 :=
  forced_value p12340 p10234 1 12 1 17 [4, 3] (by decide +kernel)
theorem p12340p10234q1n11d2m24u3_4_5_6 : value p12340 p10234 1 11 2 (.live [3, 4, 5, 6] 24) = 23 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5, 6] 16), (.live [1, 4, 5, 6] 16), (.live [2, 4, 5, 6] 16), (.live [3, 4, 5, 6] 16), (.live [4, 3] 17), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_5_6 (join5 p12340p10234q1n12d1m16u1_4_5_6 (join5 p12340p10234q1n12d1m16u2_4_5_6 (join5 p12340p10234q1n12d1m16u3_4_5_6 (join5 p12340p10234q1n12d1m17u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n11d2m25u4_3 : value p12340 p10234 1 11 2 (.live [4, 3] 25) = 156 :=
  forced_value p12340 p10234 1 11 2 25 [4, 3] (by decide +kernel)
theorem p12340p10234q1n10d3m28u3_4_5_6 : value p12340 p10234 1 10 3 (.live [3, 4, 5, 6] 28) = 306 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5, 6] 24), (.live [1, 4, 5, 6] 24), (.live [2, 4, 5, 6] 24), (.live [3, 4, 5, 6] 24), (.live [4, 3] 25), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_4_5_6 (join5 p12340p10234q1n11d2m24u1_4_5_6 (join5 p12340p10234q1n11d2m24u2_4_5_6 (join5 p12340p10234q1n11d2m24u3_4_5_6 (join5 p12340p10234q1n11d2m25u4_3 (join5 p12340p10234q1n11d2m24u5_3 (join5 p12340p10234q1n11d2m24u6_3 (join5 p12340p10234q1n11d2m24u7_3 (join5 p12340p10234q1n11d2m24u8_3 (join5 p12340p10234q1n11d2m24u9_3 (join5 p12340p10234q1n11d2m24u10_3 doneSum5)))))))))))
theorem p12340p10234q1n10d3m29u4_3 : value p12340 p10234 1 10 3 (.live [4, 3] 29) = 1716 :=
  forced_value p12340 p10234 1 10 3 29 [4, 3] (by decide +kernel)
theorem p12340p10234q1n12d1m16u3_4_7 : value p12340 p10234 1 12 1 (.live [3, 4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_6 : value p12340 p10234 1 11 2 (.live [3, 6] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 7] 16), (.live [1, 4, 7] 16), (.live [2, 4, 7] 16), (.live [3, 4, 7] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_7 (join5 p12340p10234q1n12d1m16u1_4_7 (join5 p12340p10234q1n12d1m16u2_4_7 (join5 p12340p10234q1n12d1m16u3_4_7 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_5_7 : value p12340 p10234 1 12 1 (.live [3, 5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_7_3 : value p12340 p10234 1 12 1 (.live [4, 5, 7, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_6_3 : value p12340 p10234 1 11 2 (.live [4, 6, 3] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 7] 16), (.live [1, 5, 7] 16), (.live [2, 5, 7] 16), (.live [3, 5, 7] 16), (.live [4, 5, 7, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_7 (join5 p12340p10234q1n12d1m16u1_5_7 (join5 p12340p10234q1n12d1m16u2_5_7 (join5 p12340p10234q1n12d1m16u3_5_7 (join5 p12340p10234q1n12d1m16u4_5_7_3 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_6_7 : value p12340 p10234 1 12 1 (.live [3, 6, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_7_3 : value p12340 p10234 1 12 1 (.live [4, 6, 7, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_7_3 : value p12340 p10234 1 12 1 (.live [5, 6, 7, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_6_3 : value p12340 p10234 1 11 2 (.live [5, 6, 3] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 7] 16), (.live [1, 6, 7] 16), (.live [2, 6, 7] 16), (.live [3, 6, 7] 16), (.live [4, 6, 7, 3] 16), (.live [5, 6, 7, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_7 (join5 p12340p10234q1n12d1m16u1_6_7 (join5 p12340p10234q1n12d1m16u2_6_7 (join5 p12340p10234q1n12d1m16u3_6_7 (join5 p12340p10234q1n12d1m16u4_6_7_3 (join5 p12340p10234q1n12d1m16u5_6_7_3 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u5_3 : value p12340 p10234 1 10 3 (.live [5, 3] 28) = 4 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 24), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6, 3] 24), (.live [5, 6, 3] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_6 (join5 p12340p10234q1n11d2m24u1_6 (join5 p12340p10234q1n11d2m24u2_6 (join5 p12340p10234q1n11d2m24u3_6 (join5 p12340p10234q1n11d2m24u4_6_3 (join5 p12340p10234q1n11d2m24u5_6_3 (join5 p12340p10234q1n11d2m24u6_5 (join5 p12340p10234q1n11d2m24u7_5 (join5 p12340p10234q1n11d2m24u8_5 (join5 p12340p10234q1n11d2m24u9_5 (join5 p12340p10234q1n11d2m24u10_5 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u3_4_8 : value p12340 p10234 1 12 1 (.live [3, 4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_7 : value p12340 p10234 1 11 2 (.live [3, 7] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 8] 16), (.live [1, 4, 8] 16), (.live [2, 4, 8] 16), (.live [3, 4, 8] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_8 (join5 p12340p10234q1n12d1m16u1_4_8 (join5 p12340p10234q1n12d1m16u2_4_8 (join5 p12340p10234q1n12d1m16u3_4_8 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_5_8 : value p12340 p10234 1 12 1 (.live [3, 5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_8_3 : value p12340 p10234 1 12 1 (.live [4, 5, 8, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_7_3 : value p12340 p10234 1 11 2 (.live [4, 7, 3] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 8] 16), (.live [1, 5, 8] 16), (.live [2, 5, 8] 16), (.live [3, 5, 8] 16), (.live [4, 5, 8, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_8 (join5 p12340p10234q1n12d1m16u1_5_8 (join5 p12340p10234q1n12d1m16u2_5_8 (join5 p12340p10234q1n12d1m16u3_5_8 (join5 p12340p10234q1n12d1m16u4_5_8_3 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_6_8 : value p12340 p10234 1 12 1 (.live [3, 6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_8_3 : value p12340 p10234 1 12 1 (.live [4, 6, 8, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_8_3 : value p12340 p10234 1 12 1 (.live [5, 6, 8, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_7_3 : value p12340 p10234 1 11 2 (.live [5, 7, 3] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 8] 16), (.live [1, 6, 8] 16), (.live [2, 6, 8] 16), (.live [3, 6, 8] 16), (.live [4, 6, 8, 3] 16), (.live [5, 6, 8, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_8 (join5 p12340p10234q1n12d1m16u1_6_8 (join5 p12340p10234q1n12d1m16u2_6_8 (join5 p12340p10234q1n12d1m16u3_6_8 (join5 p12340p10234q1n12d1m16u4_6_8_3 (join5 p12340p10234q1n12d1m16u5_6_8_3 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_7_8 : value p12340 p10234 1 12 1 (.live [3, 7, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_7_8_3 : value p12340 p10234 1 12 1 (.live [4, 7, 8, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_8_3 : value p12340 p10234 1 12 1 (.live [5, 7, 8, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_8_3 : value p12340 p10234 1 12 1 (.live [6, 7, 8, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_7_3 : value p12340 p10234 1 11 2 (.live [6, 7, 3] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 8] 16), (.live [1, 7, 8] 16), (.live [2, 7, 8] 16), (.live [3, 7, 8] 16), (.live [4, 7, 8, 3] 16), (.live [5, 7, 8, 3] 16), (.live [6, 7, 8, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7_8 (join5 p12340p10234q1n12d1m16u1_7_8 (join5 p12340p10234q1n12d1m16u2_7_8 (join5 p12340p10234q1n12d1m16u3_7_8 (join5 p12340p10234q1n12d1m16u4_7_8_3 (join5 p12340p10234q1n12d1m16u5_7_8_3 (join5 p12340p10234q1n12d1m16u6_7_8_3 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u6_3 : value p12340 p10234 1 10 3 (.live [6, 3] 28) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 24), (.live [1, 7] 24), (.live [2, 7] 24), (.live [3, 7] 24), (.live [4, 7, 3] 24), (.live [5, 7, 3] 24), (.live [6, 7, 3] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_7 (join5 p12340p10234q1n11d2m24u1_7 (join5 p12340p10234q1n11d2m24u2_7 (join5 p12340p10234q1n11d2m24u3_7 (join5 p12340p10234q1n11d2m24u4_7_3 (join5 p12340p10234q1n11d2m24u5_7_3 (join5 p12340p10234q1n11d2m24u6_7_3 (join5 p12340p10234q1n11d2m24u7_6 (join5 p12340p10234q1n11d2m24u8_6 (join5 p12340p10234q1n11d2m24u9_6 (join5 p12340p10234q1n11d2m24u10_6 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u3_4_9 : value p12340 p10234 1 12 1 (.live [3, 4, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_8 : value p12340 p10234 1 11 2 (.live [3, 8] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 9] 16), (.live [1, 4, 9] 16), (.live [2, 4, 9] 16), (.live [3, 4, 9] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_9 (join5 p12340p10234q1n12d1m16u1_4_9 (join5 p12340p10234q1n12d1m16u2_4_9 (join5 p12340p10234q1n12d1m16u3_4_9 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_5_9 : value p12340 p10234 1 12 1 (.live [3, 5, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_9_3 : value p12340 p10234 1 12 1 (.live [4, 5, 9, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_8_3 : value p12340 p10234 1 11 2 (.live [4, 8, 3] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 9] 16), (.live [1, 5, 9] 16), (.live [2, 5, 9] 16), (.live [3, 5, 9] 16), (.live [4, 5, 9, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_9 (join5 p12340p10234q1n12d1m16u1_5_9 (join5 p12340p10234q1n12d1m16u2_5_9 (join5 p12340p10234q1n12d1m16u3_5_9 (join5 p12340p10234q1n12d1m16u4_5_9_3 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_6_9 : value p12340 p10234 1 12 1 (.live [3, 6, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_9_3 : value p12340 p10234 1 12 1 (.live [4, 6, 9, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_9_3 : value p12340 p10234 1 12 1 (.live [5, 6, 9, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_8_3 : value p12340 p10234 1 11 2 (.live [5, 8, 3] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 9] 16), (.live [1, 6, 9] 16), (.live [2, 6, 9] 16), (.live [3, 6, 9] 16), (.live [4, 6, 9, 3] 16), (.live [5, 6, 9, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_9 (join5 p12340p10234q1n12d1m16u1_6_9 (join5 p12340p10234q1n12d1m16u2_6_9 (join5 p12340p10234q1n12d1m16u3_6_9 (join5 p12340p10234q1n12d1m16u4_6_9_3 (join5 p12340p10234q1n12d1m16u5_6_9_3 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_7_9 : value p12340 p10234 1 12 1 (.live [3, 7, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_7_9_3 : value p12340 p10234 1 12 1 (.live [4, 7, 9, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_9_3 : value p12340 p10234 1 12 1 (.live [5, 7, 9, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_9_3 : value p12340 p10234 1 12 1 (.live [6, 7, 9, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_8_3 : value p12340 p10234 1 11 2 (.live [6, 8, 3] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 9] 16), (.live [1, 7, 9] 16), (.live [2, 7, 9] 16), (.live [3, 7, 9] 16), (.live [4, 7, 9, 3] 16), (.live [5, 7, 9, 3] 16), (.live [6, 7, 9, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7_9 (join5 p12340p10234q1n12d1m16u1_7_9 (join5 p12340p10234q1n12d1m16u2_7_9 (join5 p12340p10234q1n12d1m16u3_7_9 (join5 p12340p10234q1n12d1m16u4_7_9_3 (join5 p12340p10234q1n12d1m16u5_7_9_3 (join5 p12340p10234q1n12d1m16u6_7_9_3 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_8_9 : value p12340 p10234 1 12 1 (.live [3, 8, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_8_9_3 : value p12340 p10234 1 12 1 (.live [4, 8, 9, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_8_9_3 : value p12340 p10234 1 12 1 (.live [5, 8, 9, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_8_9_3 : value p12340 p10234 1 12 1 (.live [6, 8, 9, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_9_3 : value p12340 p10234 1 12 1 (.live [7, 8, 9, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_8_3 : value p12340 p10234 1 11 2 (.live [7, 8, 3] 24) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 9] 16), (.live [1, 8, 9] 16), (.live [2, 8, 9] 16), (.live [3, 8, 9] 16), (.live [4, 8, 9, 3] 16), (.live [5, 8, 9, 3] 16), (.live [6, 8, 9, 3] 16), (.live [7, 8, 9, 3] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8_9 (join5 p12340p10234q1n12d1m16u1_8_9 (join5 p12340p10234q1n12d1m16u2_8_9 (join5 p12340p10234q1n12d1m16u3_8_9 (join5 p12340p10234q1n12d1m16u4_8_9_3 (join5 p12340p10234q1n12d1m16u5_8_9_3 (join5 p12340p10234q1n12d1m16u6_8_9_3 (join5 p12340p10234q1n12d1m16u7_8_9_3 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u7_3 : value p12340 p10234 1 10 3 (.live [7, 3] 28) = 20 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 24), (.live [1, 8] 24), (.live [2, 8] 24), (.live [3, 8] 24), (.live [4, 8, 3] 24), (.live [5, 8, 3] 24), (.live [6, 8, 3] 24), (.live [7, 8, 3] 24), (.live [8, 7] 24), (.live [9, 7] 24), (.live [10, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_8 (join5 p12340p10234q1n11d2m24u1_8 (join5 p12340p10234q1n11d2m24u2_8 (join5 p12340p10234q1n11d2m24u3_8 (join5 p12340p10234q1n11d2m24u4_8_3 (join5 p12340p10234q1n11d2m24u5_8_3 (join5 p12340p10234q1n11d2m24u6_8_3 (join5 p12340p10234q1n11d2m24u7_8_3 (join5 p12340p10234q1n11d2m24u8_7 (join5 p12340p10234q1n11d2m24u9_7 (join5 p12340p10234q1n11d2m24u10_7 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u3_4_10 : value p12340 p10234 1 12 1 (.live [3, 4, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_9 : value p12340 p10234 1 11 2 (.live [3, 9] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 10] 16), (.live [1, 4, 10] 16), (.live [2, 4, 10] 16), (.live [3, 4, 10] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_10 (join5 p12340p10234q1n12d1m16u1_4_10 (join5 p12340p10234q1n12d1m16u2_4_10 (join5 p12340p10234q1n12d1m16u3_4_10 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_5_10 : value p12340 p10234 1 12 1 (.live [3, 5, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_10_3 : value p12340 p10234 1 12 1 (.live [4, 5, 10, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_9_3 : value p12340 p10234 1 11 2 (.live [4, 9, 3] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 10] 16), (.live [1, 5, 10] 16), (.live [2, 5, 10] 16), (.live [3, 5, 10] 16), (.live [4, 5, 10, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_10 (join5 p12340p10234q1n12d1m16u1_5_10 (join5 p12340p10234q1n12d1m16u2_5_10 (join5 p12340p10234q1n12d1m16u3_5_10 (join5 p12340p10234q1n12d1m16u4_5_10_3 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_6_10 : value p12340 p10234 1 12 1 (.live [3, 6, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_10_3 : value p12340 p10234 1 12 1 (.live [4, 6, 10, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_10_3 : value p12340 p10234 1 12 1 (.live [5, 6, 10, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_9_3 : value p12340 p10234 1 11 2 (.live [5, 9, 3] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 10] 16), (.live [1, 6, 10] 16), (.live [2, 6, 10] 16), (.live [3, 6, 10] 16), (.live [4, 6, 10, 3] 16), (.live [5, 6, 10, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_10 (join5 p12340p10234q1n12d1m16u1_6_10 (join5 p12340p10234q1n12d1m16u2_6_10 (join5 p12340p10234q1n12d1m16u3_6_10 (join5 p12340p10234q1n12d1m16u4_6_10_3 (join5 p12340p10234q1n12d1m16u5_6_10_3 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_7_10 : value p12340 p10234 1 12 1 (.live [3, 7, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_7_10_3 : value p12340 p10234 1 12 1 (.live [4, 7, 10, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_10_3 : value p12340 p10234 1 12 1 (.live [5, 7, 10, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_10_3 : value p12340 p10234 1 12 1 (.live [6, 7, 10, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_9_3 : value p12340 p10234 1 11 2 (.live [6, 9, 3] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 10] 16), (.live [1, 7, 10] 16), (.live [2, 7, 10] 16), (.live [3, 7, 10] 16), (.live [4, 7, 10, 3] 16), (.live [5, 7, 10, 3] 16), (.live [6, 7, 10, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7_10 (join5 p12340p10234q1n12d1m16u1_7_10 (join5 p12340p10234q1n12d1m16u2_7_10 (join5 p12340p10234q1n12d1m16u3_7_10 (join5 p12340p10234q1n12d1m16u4_7_10_3 (join5 p12340p10234q1n12d1m16u5_7_10_3 (join5 p12340p10234q1n12d1m16u6_7_10_3 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_8_10 : value p12340 p10234 1 12 1 (.live [3, 8, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_8_10_3 : value p12340 p10234 1 12 1 (.live [4, 8, 10, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_8_10_3 : value p12340 p10234 1 12 1 (.live [5, 8, 10, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_8_10_3 : value p12340 p10234 1 12 1 (.live [6, 8, 10, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_10_3 : value p12340 p10234 1 12 1 (.live [7, 8, 10, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_9_3 : value p12340 p10234 1 11 2 (.live [7, 9, 3] 24) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 10] 16), (.live [1, 8, 10] 16), (.live [2, 8, 10] 16), (.live [3, 8, 10] 16), (.live [4, 8, 10, 3] 16), (.live [5, 8, 10, 3] 16), (.live [6, 8, 10, 3] 16), (.live [7, 8, 10, 3] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8_10 (join5 p12340p10234q1n12d1m16u1_8_10 (join5 p12340p10234q1n12d1m16u2_8_10 (join5 p12340p10234q1n12d1m16u3_8_10 (join5 p12340p10234q1n12d1m16u4_8_10_3 (join5 p12340p10234q1n12d1m16u5_8_10_3 (join5 p12340p10234q1n12d1m16u6_8_10_3 (join5 p12340p10234q1n12d1m16u7_8_10_3 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_9_10 : value p12340 p10234 1 12 1 (.live [3, 9, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_9_10_3 : value p12340 p10234 1 12 1 (.live [4, 9, 10, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_9_10_3 : value p12340 p10234 1 12 1 (.live [5, 9, 10, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_9_10_3 : value p12340 p10234 1 12 1 (.live [6, 9, 10, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_9_10_3 : value p12340 p10234 1 12 1 (.live [7, 9, 10, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_9_10_3 : value p12340 p10234 1 12 1 (.live [8, 9, 10, 3] 16) = 5 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u8_9_3 : value p12340 p10234 1 11 2 (.live [8, 9, 3] 24) = 15 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 10] 16), (.live [1, 9, 10] 16), (.live [2, 9, 10] 16), (.live [3, 9, 10] 16), (.live [4, 9, 10, 3] 16), (.live [5, 9, 10, 3] 16), (.live [6, 9, 10, 3] 16), (.live [7, 9, 10, 3] 16), (.live [8, 9, 10, 3] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_9_10 (join5 p12340p10234q1n12d1m16u1_9_10 (join5 p12340p10234q1n12d1m16u2_9_10 (join5 p12340p10234q1n12d1m16u3_9_10 (join5 p12340p10234q1n12d1m16u4_9_10_3 (join5 p12340p10234q1n12d1m16u5_9_10_3 (join5 p12340p10234q1n12d1m16u6_9_10_3 (join5 p12340p10234q1n12d1m16u7_9_10_3 (join5 p12340p10234q1n12d1m16u8_9_10_3 (join5 p12340p10234q1n12d1m16u9_8 (join5 p12340p10234q1n12d1m16u10_8 (join5 p12340p10234q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u8_3 : value p12340 p10234 1 10 3 (.live [8, 3] 28) = 35 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 24), (.live [1, 9] 24), (.live [2, 9] 24), (.live [3, 9] 24), (.live [4, 9, 3] 24), (.live [5, 9, 3] 24), (.live [6, 9, 3] 24), (.live [7, 9, 3] 24), (.live [8, 9, 3] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_9 (join5 p12340p10234q1n11d2m24u1_9 (join5 p12340p10234q1n11d2m24u2_9 (join5 p12340p10234q1n11d2m24u3_9 (join5 p12340p10234q1n11d2m24u4_9_3 (join5 p12340p10234q1n11d2m24u5_9_3 (join5 p12340p10234q1n11d2m24u6_9_3 (join5 p12340p10234q1n11d2m24u7_9_3 (join5 p12340p10234q1n11d2m24u8_9_3 (join5 p12340p10234q1n11d2m24u9_8 (join5 p12340p10234q1n11d2m24u10_8 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u3_4_11 : value p12340 p10234 1 12 1 (.live [3, 4, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_10 : value p12340 p10234 1 11 2 (.live [3, 10] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 11] 16), (.live [1, 4, 11] 16), (.live [2, 4, 11] 16), (.live [3, 4, 11] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_11 (join5 p12340p10234q1n12d1m16u1_4_11 (join5 p12340p10234q1n12d1m16u2_4_11 (join5 p12340p10234q1n12d1m16u3_4_11 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_5_11 : value p12340 p10234 1 12 1 (.live [3, 5, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_11_3 : value p12340 p10234 1 12 1 (.live [4, 5, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_10_3 : value p12340 p10234 1 11 2 (.live [4, 10, 3] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 11] 16), (.live [1, 5, 11] 16), (.live [2, 5, 11] 16), (.live [3, 5, 11] 16), (.live [4, 5, 11, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_11 (join5 p12340p10234q1n12d1m16u1_5_11 (join5 p12340p10234q1n12d1m16u2_5_11 (join5 p12340p10234q1n12d1m16u3_5_11 (join5 p12340p10234q1n12d1m16u4_5_11_3 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_6_11 : value p12340 p10234 1 12 1 (.live [3, 6, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_11_3 : value p12340 p10234 1 12 1 (.live [4, 6, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_11_3 : value p12340 p10234 1 12 1 (.live [5, 6, 11, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_10_3 : value p12340 p10234 1 11 2 (.live [5, 10, 3] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 11] 16), (.live [1, 6, 11] 16), (.live [2, 6, 11] 16), (.live [3, 6, 11] 16), (.live [4, 6, 11, 3] 16), (.live [5, 6, 11, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_11 (join5 p12340p10234q1n12d1m16u1_6_11 (join5 p12340p10234q1n12d1m16u2_6_11 (join5 p12340p10234q1n12d1m16u3_6_11 (join5 p12340p10234q1n12d1m16u4_6_11_3 (join5 p12340p10234q1n12d1m16u5_6_11_3 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_7_11 : value p12340 p10234 1 12 1 (.live [3, 7, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_7_11_3 : value p12340 p10234 1 12 1 (.live [4, 7, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_11_3 : value p12340 p10234 1 12 1 (.live [5, 7, 11, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_11_3 : value p12340 p10234 1 12 1 (.live [6, 7, 11, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_10_3 : value p12340 p10234 1 11 2 (.live [6, 10, 3] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 11] 16), (.live [1, 7, 11] 16), (.live [2, 7, 11] 16), (.live [3, 7, 11] 16), (.live [4, 7, 11, 3] 16), (.live [5, 7, 11, 3] 16), (.live [6, 7, 11, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7_11 (join5 p12340p10234q1n12d1m16u1_7_11 (join5 p12340p10234q1n12d1m16u2_7_11 (join5 p12340p10234q1n12d1m16u3_7_11 (join5 p12340p10234q1n12d1m16u4_7_11_3 (join5 p12340p10234q1n12d1m16u5_7_11_3 (join5 p12340p10234q1n12d1m16u6_7_11_3 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_8_11 : value p12340 p10234 1 12 1 (.live [3, 8, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_8_11_3 : value p12340 p10234 1 12 1 (.live [4, 8, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_8_11_3 : value p12340 p10234 1 12 1 (.live [5, 8, 11, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_8_11_3 : value p12340 p10234 1 12 1 (.live [6, 8, 11, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_11_3 : value p12340 p10234 1 12 1 (.live [7, 8, 11, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_10_3 : value p12340 p10234 1 11 2 (.live [7, 10, 3] 24) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 11] 16), (.live [1, 8, 11] 16), (.live [2, 8, 11] 16), (.live [3, 8, 11] 16), (.live [4, 8, 11, 3] 16), (.live [5, 8, 11, 3] 16), (.live [6, 8, 11, 3] 16), (.live [7, 8, 11, 3] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8_11 (join5 p12340p10234q1n12d1m16u1_8_11 (join5 p12340p10234q1n12d1m16u2_8_11 (join5 p12340p10234q1n12d1m16u3_8_11 (join5 p12340p10234q1n12d1m16u4_8_11_3 (join5 p12340p10234q1n12d1m16u5_8_11_3 (join5 p12340p10234q1n12d1m16u6_8_11_3 (join5 p12340p10234q1n12d1m16u7_8_11_3 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_9_11 : value p12340 p10234 1 12 1 (.live [3, 9, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_9_11_3 : value p12340 p10234 1 12 1 (.live [4, 9, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_9_11_3 : value p12340 p10234 1 12 1 (.live [5, 9, 11, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_9_11_3 : value p12340 p10234 1 12 1 (.live [6, 9, 11, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_9_11_3 : value p12340 p10234 1 12 1 (.live [7, 9, 11, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_9_11_3 : value p12340 p10234 1 12 1 (.live [8, 9, 11, 3] 16) = 5 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u8_10_3 : value p12340 p10234 1 11 2 (.live [8, 10, 3] 24) = 15 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 11] 16), (.live [1, 9, 11] 16), (.live [2, 9, 11] 16), (.live [3, 9, 11] 16), (.live [4, 9, 11, 3] 16), (.live [5, 9, 11, 3] 16), (.live [6, 9, 11, 3] 16), (.live [7, 9, 11, 3] 16), (.live [8, 9, 11, 3] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_9_11 (join5 p12340p10234q1n12d1m16u1_9_11 (join5 p12340p10234q1n12d1m16u2_9_11 (join5 p12340p10234q1n12d1m16u3_9_11 (join5 p12340p10234q1n12d1m16u4_9_11_3 (join5 p12340p10234q1n12d1m16u5_9_11_3 (join5 p12340p10234q1n12d1m16u6_9_11_3 (join5 p12340p10234q1n12d1m16u7_9_11_3 (join5 p12340p10234q1n12d1m16u8_9_11_3 (join5 p12340p10234q1n12d1m16u9_8 (join5 p12340p10234q1n12d1m16u10_8 (join5 p12340p10234q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_10_11 : value p12340 p10234 1 12 1 (.live [3, 10, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_10_11_3 : value p12340 p10234 1 12 1 (.live [4, 10, 11, 3] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_10_11_3 : value p12340 p10234 1 12 1 (.live [5, 10, 11, 3] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_10_11_3 : value p12340 p10234 1 12 1 (.live [6, 10, 11, 3] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_10_11_3 : value p12340 p10234 1 12 1 (.live [7, 10, 11, 3] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_10_11_3 : value p12340 p10234 1 12 1 (.live [8, 10, 11, 3] 16) = 5 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_10_11_3 : value p12340 p10234 1 12 1 (.live [9, 10, 11, 3] 16) = 6 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u9_10_3 : value p12340 p10234 1 11 2 (.live [9, 10, 3] 24) = 21 := by
  refine node p12340 p10234 (states := [(.live [0, 10, 11] 16), (.live [1, 10, 11] 16), (.live [2, 10, 11] 16), (.live [3, 10, 11] 16), (.live [4, 10, 11, 3] 16), (.live [5, 10, 11, 3] 16), (.live [6, 10, 11, 3] 16), (.live [7, 10, 11, 3] 16), (.live [8, 10, 11, 3] 16), (.live [9, 10, 11, 3] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_10_11 (join5 p12340p10234q1n12d1m16u1_10_11 (join5 p12340p10234q1n12d1m16u2_10_11 (join5 p12340p10234q1n12d1m16u3_10_11 (join5 p12340p10234q1n12d1m16u4_10_11_3 (join5 p12340p10234q1n12d1m16u5_10_11_3 (join5 p12340p10234q1n12d1m16u6_10_11_3 (join5 p12340p10234q1n12d1m16u7_10_11_3 (join5 p12340p10234q1n12d1m16u8_10_11_3 (join5 p12340p10234q1n12d1m16u9_10_11_3 (join5 p12340p10234q1n12d1m16u10_9 (join5 p12340p10234q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u9_3 : value p12340 p10234 1 10 3 (.live [9, 3] 28) = 56 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 24), (.live [1, 10] 24), (.live [2, 10] 24), (.live [3, 10] 24), (.live [4, 10, 3] 24), (.live [5, 10, 3] 24), (.live [6, 10, 3] 24), (.live [7, 10, 3] 24), (.live [8, 10, 3] 24), (.live [9, 10, 3] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_10 (join5 p12340p10234q1n11d2m24u1_10 (join5 p12340p10234q1n11d2m24u2_10 (join5 p12340p10234q1n11d2m24u3_10 (join5 p12340p10234q1n11d2m24u4_10_3 (join5 p12340p10234q1n11d2m24u5_10_3 (join5 p12340p10234q1n11d2m24u6_10_3 (join5 p12340p10234q1n11d2m24u7_10_3 (join5 p12340p10234q1n11d2m24u8_10_3 (join5 p12340p10234q1n11d2m24u9_10_3 (join5 p12340p10234q1n11d2m24u10_9 doneSum5)))))))))))
theorem p12340p10234q1n9d4m30u3_4_5_6 : value p12340 p10234 1 9 4 (.live [3, 4, 5, 6] 30) = 3696 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5, 6] 28), (.live [1, 4, 5, 6] 28), (.live [2, 4, 5, 6] 28), (.live [3, 4, 5, 6] 28), (.live [4, 3] 29), (.live [5, 3] 28), (.live [6, 3] 28), (.live [7, 3] 28), (.live [8, 3] 28), (.live [9, 3] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n10d3m28u0_4_5_6 (join5 p12340p10234q1n10d3m28u1_4_5_6 (join5 p12340p10234q1n10d3m28u2_4_5_6 (join5 p12340p10234q1n10d3m28u3_4_5_6 (join5 p12340p10234q1n10d3m29u4_3 (join5 p12340p10234q1n10d3m28u5_3 (join5 p12340p10234q1n10d3m28u6_3 (join5 p12340p10234q1n10d3m28u7_3 (join5 p12340p10234q1n10d3m28u8_3 (join5 p12340p10234q1n10d3m28u9_3 doneSum5))))))))))
theorem p12340p10234q1n8d5m15u3_4_5_1 : value p12340 p10234 1 8 5 (.live [3, 4, 5, 1] 15) = 128534 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 4, 5, 6] 30), (.live [3, 4, 5, 6] 30), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 p12340p10234q1n9d4m30u2_4_5_6 (join5 p12340p10234q1n9d4m30u3_4_5_6 (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u3_4_1 : value p12340 p10234 1 7 6 (.live [3, 4, 1] 7) = 1195460 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5] 15), (.live [1, 4, 5] 15), (.live [2, 4, 5, 1] 15), (.live [3, 4, 5, 1] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_4_5 (join5 p12340p10234q1n8d5m15u1_4_5 (join5 p12340p10234q1n8d5m15u2_4_5_1 (join5 p12340p10234q1n8d5m15u3_4_5_1 (join5 p12340p10234q1n8d5m15u4_3 (join5 p12340p10234q1n8d5m15u5_3 (join5 p12340p10234q1n8d5m15u6_3 (join5 p12340p10234q1n8d5m15u7_3 doneSum5))))))))
theorem p12340p10234q1n8d5m15u2_5 : value p12340 p10234 1 8 5 (.live [2, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u3_5 : value p12340 p10234 1 8 5 (.live [3, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u4_5_3 : value p12340 p10234 1 8 5 (.live [4, 5, 3] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u4_3 : value p12340 p10234 1 7 6 (.live [4, 3] 7) = 1235520 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5, 3] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_5 (join5 p12340p10234q1n8d5m15u1_5 (join5 p12340p10234q1n8d5m15u2_5 (join5 p12340p10234q1n8d5m15u3_5 (join5 p12340p10234q1n8d5m15u4_5_3 (join5 p12340p10234q1n8d5m15u5_4 (join5 p12340p10234q1n8d5m15u6_4 (join5 p12340p10234q1n8d5m15u7_4 doneSum5))))))))
theorem p12340p10234q1n8d5m15u2_6 : value p12340 p10234 1 8 5 (.live [2, 6] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u3_6 : value p12340 p10234 1 8 5 (.live [3, 6] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n8d5m15u4_6_3 : value p12340 p10234 1 8 5 (.live [4, 6, 3] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
end Races.Cert
