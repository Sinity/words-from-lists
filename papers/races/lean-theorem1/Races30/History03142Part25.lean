import Races30.History03142Part24
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p30214q1n12d1m16u8_1_10_5 : value p03142 p30214 1 12 1 (.live [8, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_1_10_5 : value p03142 p30214 1 12 1 (.live [9, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_9_5 : value p03142 p30214 1 11 2 (.live [1, 9, 5] 24) = 8 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 10] 16), (.live [3, 1, 10] 16), (.live [4, 1, 10] 16), (.live [5, 1, 10] 16), (.live [6, 1, 10, 5] 16), (.live [7, 1, 10, 5] 16), (.live [8, 1, 10, 5] 16), (.live [9, 1, 10, 5] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_10 (join5 p03142p30214q1n12d1m16u3_1_10 (join5 p03142p30214q1n12d1m16u4_1_10 (join5 p03142p30214q1n12d1m16u5_1_10 (join5 p03142p30214q1n12d1m16u6_1_10_5 (join5 p03142p30214q1n12d1m16u7_1_10_5 (join5 p03142p30214q1n12d1m16u8_1_10_5 (join5 p03142p30214q1n12d1m16u9_1_10_5 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u5_2_10 : value p03142 p30214 1 12 1 (.live [5, 2, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_2_10_5 : value p03142 p30214 1 12 1 (.live [6, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_2_10_5 : value p03142 p30214 1 12 1 (.live [7, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_2_10_5 : value p03142 p30214 1 12 1 (.live [8, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_2_10_5 : value p03142 p30214 1 12 1 (.live [9, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_9_5 : value p03142 p30214 1 11 2 (.live [2, 9, 5] 24) = 12 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 10] 16), (.live [4, 2, 10] 16), (.live [5, 2, 10] 16), (.live [6, 2, 10, 5] 16), (.live [7, 2, 10, 5] 16), (.live [8, 2, 10, 5] 16), (.live [9, 2, 10, 5] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_10 (join5 p03142p30214q1n12d1m16u4_2_10 (join5 p03142p30214q1n12d1m16u5_2_10 (join5 p03142p30214q1n12d1m16u6_2_10_5 (join5 p03142p30214q1n12d1m16u7_2_10_5 (join5 p03142p30214q1n12d1m16u8_2_10_5 (join5 p03142p30214q1n12d1m16u9_2_10_5 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u5_3_10 : value p03142 p30214 1 12 1 (.live [5, 3, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_3_10_5 : value p03142 p30214 1 12 1 (.live [6, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_3_10_5 : value p03142 p30214 1 12 1 (.live [7, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_3_10_5 : value p03142 p30214 1 12 1 (.live [8, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_3_10_5 : value p03142 p30214 1 12 1 (.live [9, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_9_5 : value p03142 p30214 1 11 2 (.live [3, 9, 5] 24) = 16 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 10] 16), (.live [5, 3, 10] 16), (.live [6, 3, 10, 5] 16), (.live [7, 3, 10, 5] 16), (.live [8, 3, 10, 5] 16), (.live [9, 3, 10, 5] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_10 (join5 p03142p30214q1n12d1m16u5_3_10 (join5 p03142p30214q1n12d1m16u6_3_10_5 (join5 p03142p30214q1n12d1m16u7_3_10_5 (join5 p03142p30214q1n12d1m16u8_3_10_5 (join5 p03142p30214q1n12d1m16u9_3_10_5 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_4_10_5 : value p03142 p30214 1 12 1 (.live [6, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_4_10_5 : value p03142 p30214 1 12 1 (.live [7, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_4_10_5 : value p03142 p30214 1 12 1 (.live [8, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_4_10_5 : value p03142 p30214 1 12 1 (.live [9, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_9_5 : value p03142 p30214 1 11 2 (.live [4, 9, 5] 24) = 20 := by
  refine node p03142 p30214 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 10] 16), (.live [6, 4, 10, 5] 16), (.live [7, 4, 10, 5] 16), (.live [8, 4, 10, 5] 16), (.live [9, 4, 10, 5] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5 (join5 p03142p30214q1n12d1m16u1_5 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4_10 (join5 p03142p30214q1n12d1m16u6_4_10_5 (join5 p03142p30214q1n12d1m16u7_4_10_5 (join5 p03142p30214q1n12d1m16u8_4_10_5 (join5 p03142p30214q1n12d1m16u9_4_10_5 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u8_4 : value p03142 p30214 1 10 3 (.live [8, 4] 28) = 60 := by
  refine node p03142 p30214 (states := [(.live [0, 9, 5] 24), (.live [1, 9, 5] 24), (.live [2, 9, 5] 24), (.live [3, 9, 5] 24), (.live [4, 9, 5] 24), (.live [5, 9] 24), (.live [6, 9] 24), (.live [7, 9] 24), (.live [8, 9] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_9_5 (join5 p03142p30214q1n11d2m24u1_9_5 (join5 p03142p30214q1n11d2m24u2_9_5 (join5 p03142p30214q1n11d2m24u3_9_5 (join5 p03142p30214q1n11d2m24u4_9_5 (join5 p03142p30214q1n11d2m24u5_9 (join5 p03142p30214q1n11d2m24u6_9 (join5 p03142p30214q1n11d2m24u7_9 (join5 p03142p30214q1n11d2m24u8_9 (join5 p03142p30214q1n11d2m24u9_8 (join5 p03142p30214q1n11d2m24u10_8 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u5_0_11 : value p03142 p30214 1 12 1 (.live [5, 0, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_0_11_5 : value p03142 p30214 1 12 1 (.live [6, 0, 11, 5] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_0_11_5 : value p03142 p30214 1 12 1 (.live [7, 0, 11, 5] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_0_11_5 : value p03142 p30214 1 12 1 (.live [8, 0, 11, 5] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_0_11_5 : value p03142 p30214 1 12 1 (.live [9, 0, 11, 5] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_0_11_5 : value p03142 p30214 1 12 1 (.live [10, 0, 11, 5] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_10_5 : value p03142 p30214 1 11 2 (.live [0, 10, 5] 24) = 5 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 11] 16), (.live [2, 0, 11] 16), (.live [3, 0, 11] 16), (.live [4, 0, 11] 16), (.live [5, 0, 11] 16), (.live [6, 0, 11, 5] 16), (.live [7, 0, 11, 5] 16), (.live [8, 0, 11, 5] 16), (.live [9, 0, 11, 5] 16), (.live [10, 0, 11, 5] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_11 (join5 p03142p30214q1n12d1m16u2_0_11 (join5 p03142p30214q1n12d1m16u3_0_11 (join5 p03142p30214q1n12d1m16u4_0_11 (join5 p03142p30214q1n12d1m16u5_0_11 (join5 p03142p30214q1n12d1m16u6_0_11_5 (join5 p03142p30214q1n12d1m16u7_0_11_5 (join5 p03142p30214q1n12d1m16u8_0_11_5 (join5 p03142p30214q1n12d1m16u9_0_11_5 (join5 p03142p30214q1n12d1m16u10_0_11_5 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u5_1_11 : value p03142 p30214 1 12 1 (.live [5, 1, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_1_11_5 : value p03142 p30214 1 12 1 (.live [6, 1, 11, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_1_11_5 : value p03142 p30214 1 12 1 (.live [7, 1, 11, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_1_11_5 : value p03142 p30214 1 12 1 (.live [8, 1, 11, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_1_11_5 : value p03142 p30214 1 12 1 (.live [9, 1, 11, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_1_11_5 : value p03142 p30214 1 12 1 (.live [10, 1, 11, 5] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_10_5 : value p03142 p30214 1 11 2 (.live [1, 10, 5] 24) = 10 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 11] 16), (.live [3, 1, 11] 16), (.live [4, 1, 11] 16), (.live [5, 1, 11] 16), (.live [6, 1, 11, 5] 16), (.live [7, 1, 11, 5] 16), (.live [8, 1, 11, 5] 16), (.live [9, 1, 11, 5] 16), (.live [10, 1, 11, 5] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_11 (join5 p03142p30214q1n12d1m16u3_1_11 (join5 p03142p30214q1n12d1m16u4_1_11 (join5 p03142p30214q1n12d1m16u5_1_11 (join5 p03142p30214q1n12d1m16u6_1_11_5 (join5 p03142p30214q1n12d1m16u7_1_11_5 (join5 p03142p30214q1n12d1m16u8_1_11_5 (join5 p03142p30214q1n12d1m16u9_1_11_5 (join5 p03142p30214q1n12d1m16u10_1_11_5 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u5_2_11 : value p03142 p30214 1 12 1 (.live [5, 2, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_2_11_5 : value p03142 p30214 1 12 1 (.live [6, 2, 11, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_2_11_5 : value p03142 p30214 1 12 1 (.live [7, 2, 11, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_2_11_5 : value p03142 p30214 1 12 1 (.live [8, 2, 11, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_2_11_5 : value p03142 p30214 1 12 1 (.live [9, 2, 11, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_2_11_5 : value p03142 p30214 1 12 1 (.live [10, 2, 11, 5] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_10_5 : value p03142 p30214 1 11 2 (.live [2, 10, 5] 24) = 15 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 11] 16), (.live [4, 2, 11] 16), (.live [5, 2, 11] 16), (.live [6, 2, 11, 5] 16), (.live [7, 2, 11, 5] 16), (.live [8, 2, 11, 5] 16), (.live [9, 2, 11, 5] 16), (.live [10, 2, 11, 5] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_11 (join5 p03142p30214q1n12d1m16u4_2_11 (join5 p03142p30214q1n12d1m16u5_2_11 (join5 p03142p30214q1n12d1m16u6_2_11_5 (join5 p03142p30214q1n12d1m16u7_2_11_5 (join5 p03142p30214q1n12d1m16u8_2_11_5 (join5 p03142p30214q1n12d1m16u9_2_11_5 (join5 p03142p30214q1n12d1m16u10_2_11_5 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u5_3_11 : value p03142 p30214 1 12 1 (.live [5, 3, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_3_11_5 : value p03142 p30214 1 12 1 (.live [6, 3, 11, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_3_11_5 : value p03142 p30214 1 12 1 (.live [7, 3, 11, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_3_11_5 : value p03142 p30214 1 12 1 (.live [8, 3, 11, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_3_11_5 : value p03142 p30214 1 12 1 (.live [9, 3, 11, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_3_11_5 : value p03142 p30214 1 12 1 (.live [10, 3, 11, 5] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_10_5 : value p03142 p30214 1 11 2 (.live [3, 10, 5] 24) = 20 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 11] 16), (.live [5, 3, 11] 16), (.live [6, 3, 11, 5] 16), (.live [7, 3, 11, 5] 16), (.live [8, 3, 11, 5] 16), (.live [9, 3, 11, 5] 16), (.live [10, 3, 11, 5] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_11 (join5 p03142p30214q1n12d1m16u5_3_11 (join5 p03142p30214q1n12d1m16u6_3_11_5 (join5 p03142p30214q1n12d1m16u7_3_11_5 (join5 p03142p30214q1n12d1m16u8_3_11_5 (join5 p03142p30214q1n12d1m16u9_3_11_5 (join5 p03142p30214q1n12d1m16u10_3_11_5 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_4_11_5 : value p03142 p30214 1 12 1 (.live [6, 4, 11, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_4_11_5 : value p03142 p30214 1 12 1 (.live [7, 4, 11, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_4_11_5 : value p03142 p30214 1 12 1 (.live [8, 4, 11, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_4_11_5 : value p03142 p30214 1 12 1 (.live [9, 4, 11, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_4_11_5 : value p03142 p30214 1 12 1 (.live [10, 4, 11, 5] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_10_5 : value p03142 p30214 1 11 2 (.live [4, 10, 5] 24) = 25 := by
  refine node p03142 p30214 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 11] 16), (.live [6, 4, 11, 5] 16), (.live [7, 4, 11, 5] 16), (.live [8, 4, 11, 5] 16), (.live [9, 4, 11, 5] 16), (.live [10, 4, 11, 5] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5 (join5 p03142p30214q1n12d1m16u1_5 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4_11 (join5 p03142p30214q1n12d1m16u6_4_11_5 (join5 p03142p30214q1n12d1m16u7_4_11_5 (join5 p03142p30214q1n12d1m16u8_4_11_5 (join5 p03142p30214q1n12d1m16u9_4_11_5 (join5 p03142p30214q1n12d1m16u10_4_11_5 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u9_4 : value p03142 p30214 1 10 3 (.live [9, 4] 28) = 75 := by
  refine node p03142 p30214 (states := [(.live [0, 10, 5] 24), (.live [1, 10, 5] 24), (.live [2, 10, 5] 24), (.live [3, 10, 5] 24), (.live [4, 10, 5] 24), (.live [5, 10] 24), (.live [6, 10] 24), (.live [7, 10] 24), (.live [8, 10] 24), (.live [9, 10] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_10_5 (join5 p03142p30214q1n11d2m24u1_10_5 (join5 p03142p30214q1n11d2m24u2_10_5 (join5 p03142p30214q1n11d2m24u3_10_5 (join5 p03142p30214q1n11d2m24u4_10_5 (join5 p03142p30214q1n11d2m24u5_10 (join5 p03142p30214q1n11d2m24u6_10 (join5 p03142p30214q1n11d2m24u7_10 (join5 p03142p30214q1n11d2m24u8_10 (join5 p03142p30214q1n11d2m24u9_10 (join5 p03142p30214q1n11d2m24u10_9 doneSum5)))))))))))
theorem p03142p30214q1n9d4m30u4_0 : value p03142 p30214 1 9 4 (.live [4, 0] 30) = 337 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1] 28), (.live [1, 5] 28), (.live [2, 5] 28), (.live [3, 5] 28), (.live [4, 5] 28), (.live [5, 4] 28), (.live [6, 4] 28), (.live [7, 4] 28), (.live [8, 4] 28), (.live [9, 4] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n10d3m28u0_5_1 (join5 p03142p30214q1n10d3m28u1_5 (join5 p03142p30214q1n10d3m28u2_5 (join5 p03142p30214q1n10d3m28u3_5 (join5 p03142p30214q1n10d3m28u4_5 (join5 p03142p30214q1n10d3m28u5_4 (join5 p03142p30214q1n10d3m28u6_4 (join5 p03142p30214q1n10d3m28u7_4 (join5 p03142p30214q1n10d3m28u8_4 (join5 p03142p30214q1n10d3m28u9_4 doneSum5))))))))))
theorem p03142p30214q1n12d1m16u0_2_1_8 : value p03142 p30214 1 12 1 (.live [0, 2, 1, 8] 16) = 6 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_0_7 : value p03142 p30214 1 11 2 (.live [1, 0, 7] 24) = 6 := by
  refine node p03142 p30214 (states := [(.live [0, 2, 1, 8] 16), (.live [1, 2] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2_1_8 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1 (join5 p03142p30214q1n12d1m16u3_1 (join5 p03142p30214q1n12d1m16u4_1 (join5 p03142p30214q1n12d1m16u5_1 (join5 p03142p30214q1n12d1m16u6_1 (join5 p03142p30214q1n12d1m16u7_1 (join5 p03142p30214q1n12d1m16u8_1 (join5 p03142p30214q1n12d1m16u9_1 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_3_1_8 : value p03142 p30214 1 12 1 (.live [0, 3, 1, 8] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 3, 1, 8] (by decide +kernel)
theorem p03142p30214q1n11d2m24u2_0_7_1 : value p03142 p30214 1 11 2 (.live [2, 0, 7, 1] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 1, 8] 17), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_3_1_8 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2 (join5 p03142p30214q1n12d1m16u4_2 (join5 p03142p30214q1n12d1m16u5_2 (join5 p03142p30214q1n12d1m16u6_2 (join5 p03142p30214q1n12d1m16u7_2 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_4_1_8 : value p03142 p30214 1 12 1 (.live [0, 4, 1, 8] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 4, 1, 8] (by decide +kernel)
theorem p03142p30214q1n11d2m24u3_0_7_1 : value p03142 p30214 1 11 2 (.live [3, 0, 7, 1] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 1, 8] 17), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_4_1_8 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_5_1_8 : value p03142 p30214 1 12 1 (.live [0, 5, 1, 8] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 5, 1, 8] (by decide +kernel)
theorem p03142p30214q1n11d2m24u4_0_7_1 : value p03142 p30214 1 11 2 (.live [4, 0, 7, 1] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1, 8] 17), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_5_1_8 (join5 p03142p30214q1n12d1m16u1_5 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_6_1_8 : value p03142 p30214 1 12 1 (.live [0, 6, 1, 8] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 6, 1, 8] (by decide +kernel)
theorem p03142p30214q1n11d2m24u5_0_7_1 : value p03142 p30214 1 11 2 (.live [5, 0, 7, 1] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 1, 8] 17), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_6_1_8 (join5 p03142p30214q1n12d1m16u1_6 (join5 p03142p30214q1n12d1m16u2_6 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_7_1_8 : value p03142 p30214 1 12 1 (.live [0, 7, 1, 8] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 7, 1, 8] (by decide +kernel)
theorem p03142p30214q1n11d2m24u6_0_7_1 : value p03142 p30214 1 11 2 (.live [6, 0, 7, 1] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 1, 8] 17), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_7_1_8 (join5 p03142p30214q1n12d1m16u1_7 (join5 p03142p30214q1n12d1m16u2_7 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u0_6_1 : value p03142 p30214 1 10 3 (.live [0, 6, 1] 28) = 71 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 24), (.live [1, 0, 7] 24), (.live [2, 0, 7, 1] 24), (.live [3, 0, 7, 1] 24), (.live [4, 0, 7, 1] 24), (.live [5, 0, 7, 1] 24), (.live [6, 0, 7, 1] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_1 (join5 p03142p30214q1n11d2m24u1_0_7 (join5 p03142p30214q1n11d2m24u2_0_7_1 (join5 p03142p30214q1n11d2m24u3_0_7_1 (join5 p03142p30214q1n11d2m24u4_0_7_1 (join5 p03142p30214q1n11d2m24u5_0_7_1 (join5 p03142p30214q1n11d2m24u6_0_7_1 (join5 p03142p30214q1n11d2m24u7_0 (join5 p03142p30214q1n11d2m24u8_0 (join5 p03142p30214q1n11d2m24u9_0 (join5 p03142p30214q1n11d2m24u10_0 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u0_3_2_8 : value p03142 p30214 1 12 1 (.live [0, 3, 2, 8] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_3_2_8 : value p03142 p30214 1 12 1 (.live [1, 3, 2, 8] 16) = 5 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_1_7 : value p03142 p30214 1 11 2 (.live [2, 1, 7] 24) = 10 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 2, 8] 16), (.live [1, 3, 2, 8] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3_2_8 (join5 p03142p30214q1n12d1m16u1_3_2_8 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2 (join5 p03142p30214q1n12d1m16u4_2 (join5 p03142p30214q1n12d1m16u5_2 (join5 p03142p30214q1n12d1m16u6_2 (join5 p03142p30214q1n12d1m16u7_2 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_4_2_8 : value p03142 p30214 1 12 1 (.live [0, 4, 2, 8] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_4_2_8 : value p03142 p30214 1 12 1 (.live [1, 4, 2, 8] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_1_7 : value p03142 p30214 1 11 2 (.live [3, 1, 7] 24) = 8 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 2, 8] 16), (.live [1, 4, 2, 8] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4_2_8 (join5 p03142p30214q1n12d1m16u1_4_2_8 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_5_2_8 : value p03142 p30214 1 12 1 (.live [0, 5, 2, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_2_8 : value p03142 p30214 1 12 1 (.live [1, 5, 2, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_1_7 : value p03142 p30214 1 11 2 (.live [4, 1, 7] 24) = 6 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 2, 8] 16), (.live [1, 5, 2, 8] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_2_8 (join5 p03142p30214q1n12d1m16u1_5_2_8 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_6_2_8 : value p03142 p30214 1 12 1 (.live [0, 6, 2, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_6_2_8 : value p03142 p30214 1 12 1 (.live [1, 6, 2, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u5_1_7 : value p03142 p30214 1 11 2 (.live [5, 1, 7] 24) = 4 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 2, 8] 16), (.live [1, 6, 2, 8] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_6_2_8 (join5 p03142p30214q1n12d1m16u1_6_2_8 (join5 p03142p30214q1n12d1m16u2_6 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_7_2_8 : value p03142 p30214 1 12 1 (.live [0, 7, 2, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_7_2_8 : value p03142 p30214 1 12 1 (.live [1, 7, 2, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u6_1_7 : value p03142 p30214 1 11 2 (.live [6, 1, 7] 24) = 2 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 2, 8] 16), (.live [1, 7, 2, 8] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_7_2_8 (join5 p03142p30214q1n12d1m16u1_7_2_8 (join5 p03142p30214q1n12d1m16u2_7 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u1_6 : value p03142 p30214 1 10 3 (.live [1, 6] 28) = 30 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 24), (.live [1, 2] 24), (.live [2, 1, 7] 24), (.live [3, 1, 7] 24), (.live [4, 1, 7] 24), (.live [5, 1, 7] 24), (.live [6, 1, 7] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_2 (join5 p03142p30214q1n11d2m24u1_2 (join5 p03142p30214q1n11d2m24u2_1_7 (join5 p03142p30214q1n11d2m24u3_1_7 (join5 p03142p30214q1n11d2m24u4_1_7 (join5 p03142p30214q1n11d2m24u5_1_7 (join5 p03142p30214q1n11d2m24u6_1_7 (join5 p03142p30214q1n11d2m24u7_1 (join5 p03142p30214q1n11d2m24u8_1 (join5 p03142p30214q1n11d2m24u9_1 (join5 p03142p30214q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u0_4_3_8 : value p03142 p30214 1 12 1 (.live [0, 4, 3, 8] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_4_3_8 : value p03142 p30214 1 12 1 (.live [1, 4, 3, 8] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_4_3_8 : value p03142 p30214 1 12 1 (.live [2, 4, 3, 8] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_2_7 : value p03142 p30214 1 11 2 (.live [3, 2, 7] 24) = 12 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 3, 8] 16), (.live [1, 4, 3, 8] 16), (.live [2, 4, 3, 8] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4_3_8 (join5 p03142p30214q1n12d1m16u1_4_3_8 (join5 p03142p30214q1n12d1m16u2_4_3_8 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_5_3_8 : value p03142 p30214 1 12 1 (.live [0, 5, 3, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_3_8 : value p03142 p30214 1 12 1 (.live [1, 5, 3, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_5_3_8 : value p03142 p30214 1 12 1 (.live [2, 5, 3, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_2_7 : value p03142 p30214 1 11 2 (.live [4, 2, 7] 24) = 9 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 3, 8] 16), (.live [1, 5, 3, 8] 16), (.live [2, 5, 3, 8] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_3_8 (join5 p03142p30214q1n12d1m16u1_5_3_8 (join5 p03142p30214q1n12d1m16u2_5_3_8 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_6_3_8 : value p03142 p30214 1 12 1 (.live [0, 6, 3, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_6_3_8 : value p03142 p30214 1 12 1 (.live [1, 6, 3, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_6_3_8 : value p03142 p30214 1 12 1 (.live [2, 6, 3, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u5_2_7 : value p03142 p30214 1 11 2 (.live [5, 2, 7] 24) = 6 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 3, 8] 16), (.live [1, 6, 3, 8] 16), (.live [2, 6, 3, 8] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_6_3_8 (join5 p03142p30214q1n12d1m16u1_6_3_8 (join5 p03142p30214q1n12d1m16u2_6_3_8 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_7_3_8 : value p03142 p30214 1 12 1 (.live [0, 7, 3, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_7_3_8 : value p03142 p30214 1 12 1 (.live [1, 7, 3, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_7_3_8 : value p03142 p30214 1 12 1 (.live [2, 7, 3, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u6_2_7 : value p03142 p30214 1 11 2 (.live [6, 2, 7] 24) = 3 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 3, 8] 16), (.live [1, 7, 3, 8] 16), (.live [2, 7, 3, 8] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_7_3_8 (join5 p03142p30214q1n12d1m16u1_7_3_8 (join5 p03142p30214q1n12d1m16u2_7_3_8 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u2_6 : value p03142 p30214 1 10 3 (.live [2, 6] 28) = 30 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 24), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2, 7] 24), (.live [4, 2, 7] 24), (.live [5, 2, 7] 24), (.live [6, 2, 7] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_3 (join5 p03142p30214q1n11d2m24u1_3 (join5 p03142p30214q1n11d2m24u2_3 (join5 p03142p30214q1n11d2m24u3_2_7 (join5 p03142p30214q1n11d2m24u4_2_7 (join5 p03142p30214q1n11d2m24u5_2_7 (join5 p03142p30214q1n11d2m24u6_2_7 (join5 p03142p30214q1n11d2m24u7_2 (join5 p03142p30214q1n11d2m24u8_2 (join5 p03142p30214q1n11d2m24u9_2 (join5 p03142p30214q1n11d2m24u10_2 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u0_5_4_8 : value p03142 p30214 1 12 1 (.live [0, 5, 4, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_4_8 : value p03142 p30214 1 12 1 (.live [1, 5, 4, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_5_4_8 : value p03142 p30214 1 12 1 (.live [2, 5, 4, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_5_4_8 : value p03142 p30214 1 12 1 (.live [3, 5, 4, 8] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_3_7 : value p03142 p30214 1 11 2 (.live [4, 3, 7] 24) = 12 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 4, 8] 16), (.live [1, 5, 4, 8] 16), (.live [2, 5, 4, 8] 16), (.live [3, 5, 4, 8] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_4_8 (join5 p03142p30214q1n12d1m16u1_5_4_8 (join5 p03142p30214q1n12d1m16u2_5_4_8 (join5 p03142p30214q1n12d1m16u3_5_4_8 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_6_4_8 : value p03142 p30214 1 12 1 (.live [0, 6, 4, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_6_4_8 : value p03142 p30214 1 12 1 (.live [1, 6, 4, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_6_4_8 : value p03142 p30214 1 12 1 (.live [2, 6, 4, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_6_4_8 : value p03142 p30214 1 12 1 (.live [3, 6, 4, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u5_3_7 : value p03142 p30214 1 11 2 (.live [5, 3, 7] 24) = 8 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 4, 8] 16), (.live [1, 6, 4, 8] 16), (.live [2, 6, 4, 8] 16), (.live [3, 6, 4, 8] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_6_4_8 (join5 p03142p30214q1n12d1m16u1_6_4_8 (join5 p03142p30214q1n12d1m16u2_6_4_8 (join5 p03142p30214q1n12d1m16u3_6_4_8 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_7_4_8 : value p03142 p30214 1 12 1 (.live [0, 7, 4, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_7_4_8 : value p03142 p30214 1 12 1 (.live [1, 7, 4, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_7_4_8 : value p03142 p30214 1 12 1 (.live [2, 7, 4, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_7_4_8 : value p03142 p30214 1 12 1 (.live [3, 7, 4, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u6_3_7 : value p03142 p30214 1 11 2 (.live [6, 3, 7] 24) = 4 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 4, 8] 16), (.live [1, 7, 4, 8] 16), (.live [2, 7, 4, 8] 16), (.live [3, 7, 4, 8] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_7_4_8 (join5 p03142p30214q1n12d1m16u1_7_4_8 (join5 p03142p30214q1n12d1m16u2_7_4_8 (join5 p03142p30214q1n12d1m16u3_7_4_8 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u3_6 : value p03142 p30214 1 10 3 (.live [3, 6] 28) = 24 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3, 7] 24), (.live [5, 3, 7] 24), (.live [6, 3, 7] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_4 (join5 p03142p30214q1n11d2m24u1_4 (join5 p03142p30214q1n11d2m24u2_4 (join5 p03142p30214q1n11d2m24u3_4 (join5 p03142p30214q1n11d2m24u4_3_7 (join5 p03142p30214q1n11d2m24u5_3_7 (join5 p03142p30214q1n11d2m24u6_3_7 (join5 p03142p30214q1n11d2m24u7_3 (join5 p03142p30214q1n11d2m24u8_3 (join5 p03142p30214q1n11d2m24u9_3 (join5 p03142p30214q1n11d2m24u10_3 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u0_6_5_8 : value p03142 p30214 1 12 1 (.live [0, 6, 5, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_6_5_8 : value p03142 p30214 1 12 1 (.live [1, 6, 5, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_6_5_8 : value p03142 p30214 1 12 1 (.live [2, 6, 5, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_6_5_8 : value p03142 p30214 1 12 1 (.live [3, 6, 5, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u4_6_5_8 : value p03142 p30214 1 12 1 (.live [4, 6, 5, 8] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u5_4_7 : value p03142 p30214 1 11 2 (.live [5, 4, 7] 24) = 10 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 5, 8] 16), (.live [1, 6, 5, 8] 16), (.live [2, 6, 5, 8] 16), (.live [3, 6, 5, 8] 16), (.live [4, 6, 5, 8] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_6_5_8 (join5 p03142p30214q1n12d1m16u1_6_5_8 (join5 p03142p30214q1n12d1m16u2_6_5_8 (join5 p03142p30214q1n12d1m16u3_6_5_8 (join5 p03142p30214q1n12d1m16u4_6_5_8 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_7_5_8 : value p03142 p30214 1 12 1 (.live [0, 7, 5, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_7_5_8 : value p03142 p30214 1 12 1 (.live [1, 7, 5, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_7_5_8 : value p03142 p30214 1 12 1 (.live [2, 7, 5, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_7_5_8 : value p03142 p30214 1 12 1 (.live [3, 7, 5, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u4_7_5_8 : value p03142 p30214 1 12 1 (.live [4, 7, 5, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u6_4_7 : value p03142 p30214 1 11 2 (.live [6, 4, 7] 24) = 5 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 5, 8] 16), (.live [1, 7, 5, 8] 16), (.live [2, 7, 5, 8] 16), (.live [3, 7, 5, 8] 16), (.live [4, 7, 5, 8] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_7_5_8 (join5 p03142p30214q1n12d1m16u1_7_5_8 (join5 p03142p30214q1n12d1m16u2_7_5_8 (join5 p03142p30214q1n12d1m16u3_7_5_8 (join5 p03142p30214q1n12d1m16u4_7_5_8 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u4_6 : value p03142 p30214 1 10 3 (.live [4, 6] 28) = 15 := by
  refine node p03142 p30214 (states := [(.live [0, 5] 24), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4, 7] 24), (.live [6, 4, 7] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_5 (join5 p03142p30214q1n11d2m24u1_5 (join5 p03142p30214q1n11d2m24u2_5 (join5 p03142p30214q1n11d2m24u3_5 (join5 p03142p30214q1n11d2m24u4_5 (join5 p03142p30214q1n11d2m24u5_4_7 (join5 p03142p30214q1n11d2m24u6_4_7 (join5 p03142p30214q1n11d2m24u7_4 (join5 p03142p30214q1n11d2m24u8_4 (join5 p03142p30214q1n11d2m24u9_4 (join5 p03142p30214q1n11d2m24u10_4 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u6_0_7 : value p03142 p30214 1 12 1 (.live [6, 0, 7] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_6 : value p03142 p30214 1 11 2 (.live [0, 6] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 7] 16), (.live [2, 0, 7] 16), (.live [3, 0, 7] 16), (.live [4, 0, 7] 16), (.live [5, 0, 7] 16), (.live [6, 0, 7] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_7 (join5 p03142p30214q1n12d1m16u2_0_7 (join5 p03142p30214q1n12d1m16u3_0_7 (join5 p03142p30214q1n12d1m16u4_0_7 (join5 p03142p30214q1n12d1m16u5_0_7 (join5 p03142p30214q1n12d1m16u6_0_7 (join5 p03142p30214q1n12d1m16u7_0 (join5 p03142p30214q1n12d1m16u8_0 (join5 p03142p30214q1n12d1m16u9_0 (join5 p03142p30214q1n12d1m16u10_0 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_1_7 : value p03142 p30214 1 12 1 (.live [6, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_6 : value p03142 p30214 1 11 2 (.live [1, 6] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 7] 16), (.live [3, 1, 7] 16), (.live [4, 1, 7] 16), (.live [5, 1, 7] 16), (.live [6, 1, 7] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_7 (join5 p03142p30214q1n12d1m16u3_1_7 (join5 p03142p30214q1n12d1m16u4_1_7 (join5 p03142p30214q1n12d1m16u5_1_7 (join5 p03142p30214q1n12d1m16u6_1_7 (join5 p03142p30214q1n12d1m16u7_1 (join5 p03142p30214q1n12d1m16u8_1 (join5 p03142p30214q1n12d1m16u9_1 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_2_7 : value p03142 p30214 1 12 1 (.live [6, 2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_6 : value p03142 p30214 1 11 2 (.live [2, 6] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 7] 16), (.live [4, 2, 7] 16), (.live [5, 2, 7] 16), (.live [6, 2, 7] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_7 (join5 p03142p30214q1n12d1m16u4_2_7 (join5 p03142p30214q1n12d1m16u5_2_7 (join5 p03142p30214q1n12d1m16u6_2_7 (join5 p03142p30214q1n12d1m16u7_2 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_3_7 : value p03142 p30214 1 12 1 (.live [6, 3, 7] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_6 : value p03142 p30214 1 11 2 (.live [3, 6] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 7] 16), (.live [5, 3, 7] 16), (.live [6, 3, 7] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_7 (join5 p03142p30214q1n12d1m16u5_3_7 (join5 p03142p30214q1n12d1m16u6_3_7 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_7_6_8 : value p03142 p30214 1 12 1 (.live [0, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_7_6_8 : value p03142 p30214 1 12 1 (.live [1, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_7_6_8 : value p03142 p30214 1 12 1 (.live [2, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_7_6_8 : value p03142 p30214 1 12 1 (.live [3, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u4_7_6_8 : value p03142 p30214 1 12 1 (.live [4, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u5_7_6_8 : value p03142 p30214 1 12 1 (.live [5, 7, 6, 8] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u6_5_7 : value p03142 p30214 1 11 2 (.live [6, 5, 7] 24) = 6 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 6, 8] 16), (.live [1, 7, 6, 8] 16), (.live [2, 7, 6, 8] 16), (.live [3, 7, 6, 8] 16), (.live [4, 7, 6, 8] 16), (.live [5, 7, 6, 8] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_7_6_8 (join5 p03142p30214q1n12d1m16u1_7_6_8 (join5 p03142p30214q1n12d1m16u2_7_6_8 (join5 p03142p30214q1n12d1m16u3_7_6_8 (join5 p03142p30214q1n12d1m16u4_7_6_8 (join5 p03142p30214q1n12d1m16u5_7_6_8 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u5_6 : value p03142 p30214 1 10 3 (.live [5, 6] 28) = 6 := by
  refine node p03142 p30214 (states := [(.live [0, 6] 24), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6] 24), (.live [5, 6] 24), (.live [6, 5, 7] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_6 (join5 p03142p30214q1n11d2m24u1_6 (join5 p03142p30214q1n11d2m24u2_6 (join5 p03142p30214q1n11d2m24u3_6 (join5 p03142p30214q1n11d2m24u4_6 (join5 p03142p30214q1n11d2m24u5_6 (join5 p03142p30214q1n11d2m24u6_5_7 (join5 p03142p30214q1n11d2m24u7_5 (join5 p03142p30214q1n11d2m24u8_5 (join5 p03142p30214q1n11d2m24u9_5 (join5 p03142p30214q1n11d2m24u10_5 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u6_0_8 : value p03142 p30214 1 12 1 (.live [6, 0, 8] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_0_8_6 : value p03142 p30214 1 12 1 (.live [7, 0, 8, 6] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_7_6 : value p03142 p30214 1 11 2 (.live [0, 7, 6] 24) = 1 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 8] 16), (.live [2, 0, 8] 16), (.live [3, 0, 8] 16), (.live [4, 0, 8] 16), (.live [5, 0, 8] 16), (.live [6, 0, 8] 16), (.live [7, 0, 8, 6] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_8 (join5 p03142p30214q1n12d1m16u2_0_8 (join5 p03142p30214q1n12d1m16u3_0_8 (join5 p03142p30214q1n12d1m16u4_0_8 (join5 p03142p30214q1n12d1m16u5_0_8 (join5 p03142p30214q1n12d1m16u6_0_8 (join5 p03142p30214q1n12d1m16u7_0_8_6 (join5 p03142p30214q1n12d1m16u8_0 (join5 p03142p30214q1n12d1m16u9_0 (join5 p03142p30214q1n12d1m16u10_0 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_1_8 : value p03142 p30214 1 12 1 (.live [6, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_1_8_6 : value p03142 p30214 1 12 1 (.live [7, 1, 8, 6] 16) = 2 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_7_6 : value p03142 p30214 1 11 2 (.live [1, 7, 6] 24) = 2 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 8] 16), (.live [3, 1, 8] 16), (.live [4, 1, 8] 16), (.live [5, 1, 8] 16), (.live [6, 1, 8] 16), (.live [7, 1, 8, 6] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_8 (join5 p03142p30214q1n12d1m16u3_1_8 (join5 p03142p30214q1n12d1m16u4_1_8 (join5 p03142p30214q1n12d1m16u5_1_8 (join5 p03142p30214q1n12d1m16u6_1_8 (join5 p03142p30214q1n12d1m16u7_1_8_6 (join5 p03142p30214q1n12d1m16u8_1 (join5 p03142p30214q1n12d1m16u9_1 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_2_8 : value p03142 p30214 1 12 1 (.live [6, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_2_8_6 : value p03142 p30214 1 12 1 (.live [7, 2, 8, 6] 16) = 3 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_7_6 : value p03142 p30214 1 11 2 (.live [2, 7, 6] 24) = 3 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 8] 16), (.live [4, 2, 8] 16), (.live [5, 2, 8] 16), (.live [6, 2, 8] 16), (.live [7, 2, 8, 6] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_8 (join5 p03142p30214q1n12d1m16u4_2_8 (join5 p03142p30214q1n12d1m16u5_2_8 (join5 p03142p30214q1n12d1m16u6_2_8 (join5 p03142p30214q1n12d1m16u7_2_8_6 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u6_3_8 : value p03142 p30214 1 12 1 (.live [6, 3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_3_8_6 : value p03142 p30214 1 12 1 (.live [7, 3, 8, 6] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_7_6 : value p03142 p30214 1 11 2 (.live [3, 7, 6] 24) = 4 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 8] 16), (.live [5, 3, 8] 16), (.live [6, 3, 8] 16), (.live [7, 3, 8, 6] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_8 (join5 p03142p30214q1n12d1m16u5_3_8 (join5 p03142p30214q1n12d1m16u6_3_8 (join5 p03142p30214q1n12d1m16u7_3_8_6 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
end Races.Cert
