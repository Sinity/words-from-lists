import Races30.History03142Part51
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p40213q1n12d1m16u1_6_2_7 : value p03142 p40213 1 12 1 (.live [1, 6, 2, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u5_1_6 : value p03142 p40213 1 11 2 (.live [5, 1, 6] 24) = 10 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 2, 7] 16), (.live [1, 6, 2, 7] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_6_2_7 (join5 p03142p40213q1n12d1m16u1_6_2_7 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u1_5 : value p03142 p40213 1 10 3 (.live [1, 5] 28) = 40 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 24), (.live [1, 2] 24), (.live [2, 1, 6] 24), (.live [3, 1, 6] 24), (.live [4, 1, 6] 24), (.live [5, 1, 6] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_2 (join5 p03142p40213q1n11d2m24u1_2 (join5 p03142p40213q1n11d2m24u2_1_6 (join5 p03142p40213q1n11d2m24u3_1_6 (join5 p03142p40213q1n11d2m24u4_1_6 (join5 p03142p40213q1n11d2m24u5_1_6 (join5 p03142p40213q1n11d2m24u6_1 (join5 p03142p40213q1n11d2m24u7_1 (join5 p03142p40213q1n11d2m24u8_1 (join5 p03142p40213q1n11d2m24u9_1 (join5 p03142p40213q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p40213q1n12d1m16u0_4_3_7 : value p03142 p40213 1 12 1 (.live [0, 4, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_4_3_7 : value p03142 p40213 1 12 1 (.live [1, 4, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_4_3_7 : value p03142 p40213 1 12 1 (.live [2, 4, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u3_2_6 : value p03142 p40213 1 11 2 (.live [3, 2, 6] 24) = 15 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 3, 7] 16), (.live [1, 4, 3, 7] 16), (.live [2, 4, 3, 7] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_4_3_7 (join5 p03142p40213q1n12d1m16u1_4_3_7 (join5 p03142p40213q1n12d1m16u2_4_3_7 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3 (join5 p03142p40213q1n12d1m16u5_3 (join5 p03142p40213q1n12d1m16u6_3 (join5 p03142p40213q1n12d1m16u7_3 (join5 p03142p40213q1n12d1m16u8_3 (join5 p03142p40213q1n12d1m16u9_3 (join5 p03142p40213q1n12d1m16u10_3 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u0_5_3_7 : value p03142 p40213 1 12 1 (.live [0, 5, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_5_3_7 : value p03142 p40213 1 12 1 (.live [1, 5, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_5_3_7 : value p03142 p40213 1 12 1 (.live [2, 5, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u4_2_6 : value p03142 p40213 1 11 2 (.live [4, 2, 6] 24) = 15 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 3, 7] 16), (.live [1, 5, 3, 7] 16), (.live [2, 5, 3, 7] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_5_3_7 (join5 p03142p40213q1n12d1m16u1_5_3_7 (join5 p03142p40213q1n12d1m16u2_5_3_7 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u0_6_3_7 : value p03142 p40213 1 12 1 (.live [0, 6, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_6_3_7 : value p03142 p40213 1 12 1 (.live [1, 6, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_6_3_7 : value p03142 p40213 1 12 1 (.live [2, 6, 3, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u5_2_6 : value p03142 p40213 1 11 2 (.live [5, 2, 6] 24) = 15 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 3, 7] 16), (.live [1, 6, 3, 7] 16), (.live [2, 6, 3, 7] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_6_3_7 (join5 p03142p40213q1n12d1m16u1_6_3_7 (join5 p03142p40213q1n12d1m16u2_6_3_7 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u2_5 : value p03142 p40213 1 10 3 (.live [2, 5] 28) = 45 := by
  refine node p03142 p40213 (states := [(.live [0, 3] 24), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2, 6] 24), (.live [4, 2, 6] 24), (.live [5, 2, 6] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_3 (join5 p03142p40213q1n11d2m24u1_3 (join5 p03142p40213q1n11d2m24u2_3 (join5 p03142p40213q1n11d2m24u3_2_6 (join5 p03142p40213q1n11d2m24u4_2_6 (join5 p03142p40213q1n11d2m24u5_2_6 (join5 p03142p40213q1n11d2m24u6_2 (join5 p03142p40213q1n11d2m24u7_2 (join5 p03142p40213q1n11d2m24u8_2 (join5 p03142p40213q1n11d2m24u9_2 (join5 p03142p40213q1n11d2m24u10_2 doneSum5)))))))))))
theorem p03142p40213q1n12d1m16u0_5_4_7 : value p03142 p40213 1 12 1 (.live [0, 5, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_5_4_7 : value p03142 p40213 1 12 1 (.live [1, 5, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_5_4_7 : value p03142 p40213 1 12 1 (.live [2, 5, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u3_5_4_7 : value p03142 p40213 1 12 1 (.live [3, 5, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u4_3_6 : value p03142 p40213 1 11 2 (.live [4, 3, 6] 24) = 20 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 4, 7] 16), (.live [1, 5, 4, 7] 16), (.live [2, 5, 4, 7] 16), (.live [3, 5, 4, 7] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_5_4_7 (join5 p03142p40213q1n12d1m16u1_5_4_7 (join5 p03142p40213q1n12d1m16u2_5_4_7 (join5 p03142p40213q1n12d1m16u3_5_4_7 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u0_6_4_7 : value p03142 p40213 1 12 1 (.live [0, 6, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_6_4_7 : value p03142 p40213 1 12 1 (.live [1, 6, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_6_4_7 : value p03142 p40213 1 12 1 (.live [2, 6, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u3_6_4_7 : value p03142 p40213 1 12 1 (.live [3, 6, 4, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u5_3_6 : value p03142 p40213 1 11 2 (.live [5, 3, 6] 24) = 20 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 4, 7] 16), (.live [1, 6, 4, 7] 16), (.live [2, 6, 4, 7] 16), (.live [3, 6, 4, 7] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_6_4_7 (join5 p03142p40213q1n12d1m16u1_6_4_7 (join5 p03142p40213q1n12d1m16u2_6_4_7 (join5 p03142p40213q1n12d1m16u3_6_4_7 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u3_5 : value p03142 p40213 1 10 3 (.live [3, 5] 28) = 40 := by
  refine node p03142 p40213 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3, 6] 24), (.live [5, 3, 6] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_4 (join5 p03142p40213q1n11d2m24u1_4 (join5 p03142p40213q1n11d2m24u2_4 (join5 p03142p40213q1n11d2m24u3_4 (join5 p03142p40213q1n11d2m24u4_3_6 (join5 p03142p40213q1n11d2m24u5_3_6 (join5 p03142p40213q1n11d2m24u6_3 (join5 p03142p40213q1n11d2m24u7_3 (join5 p03142p40213q1n11d2m24u8_3 (join5 p03142p40213q1n11d2m24u9_3 (join5 p03142p40213q1n11d2m24u10_3 doneSum5)))))))))))
theorem p03142p40213q1n12d1m16u0_6_5_7 : value p03142 p40213 1 12 1 (.live [0, 6, 5, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_6_5_7 : value p03142 p40213 1 12 1 (.live [1, 6, 5, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_6_5_7 : value p03142 p40213 1 12 1 (.live [2, 6, 5, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u3_6_5_7 : value p03142 p40213 1 12 1 (.live [3, 6, 5, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u4_6_5_7 : value p03142 p40213 1 12 1 (.live [4, 6, 5, 7] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u5_4_6 : value p03142 p40213 1 11 2 (.live [5, 4, 6] 24) = 25 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 5, 7] 16), (.live [1, 6, 5, 7] 16), (.live [2, 6, 5, 7] 16), (.live [3, 6, 5, 7] 16), (.live [4, 6, 5, 7] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_6_5_7 (join5 p03142p40213q1n12d1m16u1_6_5_7 (join5 p03142p40213q1n12d1m16u2_6_5_7 (join5 p03142p40213q1n12d1m16u3_6_5_7 (join5 p03142p40213q1n12d1m16u4_6_5_7 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u4_5 : value p03142 p40213 1 10 3 (.live [4, 5] 28) = 25 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 24), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4, 6] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_5 (join5 p03142p40213q1n11d2m24u1_5 (join5 p03142p40213q1n11d2m24u2_5 (join5 p03142p40213q1n11d2m24u3_5 (join5 p03142p40213q1n11d2m24u4_5 (join5 p03142p40213q1n11d2m24u5_4_6 (join5 p03142p40213q1n11d2m24u6_4 (join5 p03142p40213q1n11d2m24u7_4 (join5 p03142p40213q1n11d2m24u8_4 (join5 p03142p40213q1n11d2m24u9_4 (join5 p03142p40213q1n11d2m24u10_4 doneSum5)))))))))))
theorem p03142p40213q1n12d1m16u6_0_7_5 : value p03142 p40213 1 12 1 (.live [6, 0, 7, 5] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u0_6_5_9 : value p03142 p40213 1 11 2 (.live [0, 6, 5, 9] 24) = 27 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 16), (.live [1, 0, 7] 16), (.live [2, 0, 7] 16), (.live [3, 0, 7] 16), (.live [4, 0, 7] 16), (.live [5, 0, 7] 16), (.live [6, 0, 7, 5] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_1 (join5 p03142p40213q1n12d1m16u1_0_7 (join5 p03142p40213q1n12d1m16u2_0_7 (join5 p03142p40213q1n12d1m16u3_0_7 (join5 p03142p40213q1n12d1m16u4_0_7 (join5 p03142p40213q1n12d1m16u5_0_7 (join5 p03142p40213q1n12d1m16u6_0_7_5 (join5 p03142p40213q1n12d1m16u7_0 (join5 p03142p40213q1n12d1m16u8_0 (join5 p03142p40213q1n12d1m16u9_0 (join5 p03142p40213q1n12d1m17u10_0 (join5 p03142p40213q1n12d1m17u11_0 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_1_7_5 : value p03142 p40213 1 12 1 (.live [6, 1, 7, 5] 16) = 2 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u1_6_5_9 : value p03142 p40213 1 11 2 (.live [1, 6, 5, 9] 24) = 28 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 7] 16), (.live [3, 1, 7] 16), (.live [4, 1, 7] 16), (.live [5, 1, 7] 16), (.live [6, 1, 7, 5] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_2 (join5 p03142p40213q1n12d1m16u1_2 (join5 p03142p40213q1n12d1m16u2_1_7 (join5 p03142p40213q1n12d1m16u3_1_7 (join5 p03142p40213q1n12d1m16u4_1_7 (join5 p03142p40213q1n12d1m16u5_1_7 (join5 p03142p40213q1n12d1m16u6_1_7_5 (join5 p03142p40213q1n12d1m16u7_1 (join5 p03142p40213q1n12d1m16u8_1 (join5 p03142p40213q1n12d1m16u9_1 (join5 p03142p40213q1n12d1m17u10_1 (join5 p03142p40213q1n12d1m17u11_1 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_2_7_5 : value p03142 p40213 1 12 1 (.live [6, 2, 7, 5] 16) = 3 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u2_6_5_9 : value p03142 p40213 1 11 2 (.live [2, 6, 5, 9] 24) = 29 := by
  refine node p03142 p40213 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 7] 16), (.live [4, 2, 7] 16), (.live [5, 2, 7] 16), (.live [6, 2, 7, 5] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 17), (.live [11, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_3 (join5 p03142p40213q1n12d1m16u1_3 (join5 p03142p40213q1n12d1m16u2_3 (join5 p03142p40213q1n12d1m16u3_2_7 (join5 p03142p40213q1n12d1m16u4_2_7 (join5 p03142p40213q1n12d1m16u5_2_7 (join5 p03142p40213q1n12d1m16u6_2_7_5 (join5 p03142p40213q1n12d1m16u7_2 (join5 p03142p40213q1n12d1m16u8_2 (join5 p03142p40213q1n12d1m16u9_2 (join5 p03142p40213q1n12d1m17u10_2 (join5 p03142p40213q1n12d1m17u11_2 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_3_7_5 : value p03142 p40213 1 12 1 (.live [6, 3, 7, 5] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u3_6_5_9 : value p03142 p40213 1 11 2 (.live [3, 6, 5, 9] 24) = 30 := by
  refine node p03142 p40213 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 7] 16), (.live [5, 3, 7] 16), (.live [6, 3, 7, 5] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 17), (.live [11, 3] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_4 (join5 p03142p40213q1n12d1m16u1_4 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3_7 (join5 p03142p40213q1n12d1m16u5_3_7 (join5 p03142p40213q1n12d1m16u6_3_7_5 (join5 p03142p40213q1n12d1m16u7_3 (join5 p03142p40213q1n12d1m16u8_3 (join5 p03142p40213q1n12d1m16u9_3 (join5 p03142p40213q1n12d1m17u10_3 (join5 p03142p40213q1n12d1m17u11_3 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_4_7_5 : value p03142 p40213 1 12 1 (.live [6, 4, 7, 5] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m17u10_4 : value p03142 p40213 1 12 1 (.live [10, 4] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [10, 4] (by decide +kernel)
theorem p03142p40213q1n12d1m17u11_4 : value p03142 p40213 1 12 1 (.live [11, 4] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [11, 4] (by decide +kernel)
theorem p03142p40213q1n11d2m24u4_6_5_9 : value p03142 p40213 1 11 2 (.live [4, 6, 5, 9] 24) = 31 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 7] 16), (.live [6, 4, 7, 5] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 17), (.live [11, 4] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_5 (join5 p03142p40213q1n12d1m16u1_5 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4_7 (join5 p03142p40213q1n12d1m16u6_4_7_5 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m17u10_4 (join5 p03142p40213q1n12d1m17u11_4 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u5_4_8 : value p03142 p40213 1 10 3 (.live [5, 4, 8] 28) = 145 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 5, 9] 24), (.live [1, 6, 5, 9] 24), (.live [2, 6, 5, 9] 24), (.live [3, 6, 5, 9] 24), (.live [4, 6, 5, 9] 24), (.live [5, 6] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_6_5_9 (join5 p03142p40213q1n11d2m24u1_6_5_9 (join5 p03142p40213q1n11d2m24u2_6_5_9 (join5 p03142p40213q1n11d2m24u3_6_5_9 (join5 p03142p40213q1n11d2m24u4_6_5_9 (join5 p03142p40213q1n11d2m24u5_6 (join5 p03142p40213q1n11d2m24u6_5 (join5 p03142p40213q1n11d2m24u7_5 (join5 p03142p40213q1n11d2m24u8_5 (join5 p03142p40213q1n11d2m24u9_5 (join5 p03142p40213q1n11d2m24u10_5 doneSum5)))))))))))
theorem p03142p40213q1n11d2m25u0_7_5_9 : value p03142 p40213 1 11 2 (.live [0, 7, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [0, 7, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u1_7_5_9 : value p03142 p40213 1 11 2 (.live [1, 7, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [1, 7, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u2_7_5_9 : value p03142 p40213 1 11 2 (.live [2, 7, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [2, 7, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u3_7_5_9 : value p03142 p40213 1 11 2 (.live [3, 7, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [3, 7, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u4_7_5_9 : value p03142 p40213 1 11 2 (.live [4, 7, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [4, 7, 5, 9] (by decide +kernel)
theorem p03142p40213q1n10d3m28u6_4_8_5 : value p03142 p40213 1 10 3 (.live [6, 4, 8, 5] 28) = 780 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 5, 9] 25), (.live [1, 7, 5, 9] 25), (.live [2, 7, 5, 9] 25), (.live [3, 7, 5, 9] 25), (.live [4, 7, 5, 9] 25), (.live [5, 7] 24), (.live [6, 7] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m25u0_7_5_9 (join5 p03142p40213q1n11d2m25u1_7_5_9 (join5 p03142p40213q1n11d2m25u2_7_5_9 (join5 p03142p40213q1n11d2m25u3_7_5_9 (join5 p03142p40213q1n11d2m25u4_7_5_9 (join5 p03142p40213q1n11d2m24u5_7 (join5 p03142p40213q1n11d2m24u6_7 (join5 p03142p40213q1n11d2m24u7_6 (join5 p03142p40213q1n11d2m24u8_6 (join5 p03142p40213q1n11d2m24u9_6 (join5 p03142p40213q1n11d2m24u10_6 doneSum5)))))))))))
theorem p03142p40213q1n11d2m25u0_8_5_9 : value p03142 p40213 1 11 2 (.live [0, 8, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [0, 8, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u1_8_5_9 : value p03142 p40213 1 11 2 (.live [1, 8, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [1, 8, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u2_8_5_9 : value p03142 p40213 1 11 2 (.live [2, 8, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [2, 8, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u3_8_5_9 : value p03142 p40213 1 11 2 (.live [3, 8, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [3, 8, 5, 9] (by decide +kernel)
theorem p03142p40213q1n11d2m25u4_8_5_9 : value p03142 p40213 1 11 2 (.live [4, 8, 5, 9] 25) = 156 :=
  forced_value p03142 p40213 1 11 2 25 [4, 8, 5, 9] (by decide +kernel)
theorem p03142p40213q1n10d3m28u7_4_8_5 : value p03142 p40213 1 10 3 (.live [7, 4, 8, 5] 28) = 780 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 5, 9] 25), (.live [1, 8, 5, 9] 25), (.live [2, 8, 5, 9] 25), (.live [3, 8, 5, 9] 25), (.live [4, 8, 5, 9] 25), (.live [5, 8] 24), (.live [6, 8] 24), (.live [7, 8] 24), (.live [8, 7] 24), (.live [9, 7] 24), (.live [10, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m25u0_8_5_9 (join5 p03142p40213q1n11d2m25u1_8_5_9 (join5 p03142p40213q1n11d2m25u2_8_5_9 (join5 p03142p40213q1n11d2m25u3_8_5_9 (join5 p03142p40213q1n11d2m25u4_8_5_9 (join5 p03142p40213q1n11d2m24u5_8 (join5 p03142p40213q1n11d2m24u6_8 (join5 p03142p40213q1n11d2m24u7_8 (join5 p03142p40213q1n11d2m24u8_7 (join5 p03142p40213q1n11d2m24u9_7 (join5 p03142p40213q1n11d2m24u10_7 doneSum5)))))))))))
theorem p03142p40213q1n12d1m16u6_0_10_5 : value p03142 p40213 1 12 1 (.live [6, 0, 10, 5] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_0_10_5 : value p03142 p40213 1 12 1 (.live [7, 0, 10, 5] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_0_10_5 : value p03142 p40213 1 12 1 (.live [8, 0, 10, 5] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_0_10_5 : value p03142 p40213 1 12 1 (.live [9, 0, 10, 5] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u0_9_5 : value p03142 p40213 1 11 2 (.live [0, 9, 5] 24) = 4 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 16), (.live [1, 0, 10] 16), (.live [2, 0, 10] 16), (.live [3, 0, 10] 16), (.live [4, 0, 10] 16), (.live [5, 0, 10] 16), (.live [6, 0, 10, 5] 16), (.live [7, 0, 10, 5] 16), (.live [8, 0, 10, 5] 16), (.live [9, 0, 10, 5] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_1 (join5 p03142p40213q1n12d1m16u1_0_10 (join5 p03142p40213q1n12d1m16u2_0_10 (join5 p03142p40213q1n12d1m16u3_0_10 (join5 p03142p40213q1n12d1m16u4_0_10 (join5 p03142p40213q1n12d1m16u5_0_10 (join5 p03142p40213q1n12d1m16u6_0_10_5 (join5 p03142p40213q1n12d1m16u7_0_10_5 (join5 p03142p40213q1n12d1m16u8_0_10_5 (join5 p03142p40213q1n12d1m16u9_0_10_5 (join5 p03142p40213q1n12d1m16u10_0 (join5 p03142p40213q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_1_10_5 : value p03142 p40213 1 12 1 (.live [6, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_1_10_5 : value p03142 p40213 1 12 1 (.live [7, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_1_10_5 : value p03142 p40213 1 12 1 (.live [8, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_1_10_5 : value p03142 p40213 1 12 1 (.live [9, 1, 10, 5] 16) = 2 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u1_9_5 : value p03142 p40213 1 11 2 (.live [1, 9, 5] 24) = 8 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 10] 16), (.live [3, 1, 10] 16), (.live [4, 1, 10] 16), (.live [5, 1, 10] 16), (.live [6, 1, 10, 5] 16), (.live [7, 1, 10, 5] 16), (.live [8, 1, 10, 5] 16), (.live [9, 1, 10, 5] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_2 (join5 p03142p40213q1n12d1m16u1_2 (join5 p03142p40213q1n12d1m16u2_1_10 (join5 p03142p40213q1n12d1m16u3_1_10 (join5 p03142p40213q1n12d1m16u4_1_10 (join5 p03142p40213q1n12d1m16u5_1_10 (join5 p03142p40213q1n12d1m16u6_1_10_5 (join5 p03142p40213q1n12d1m16u7_1_10_5 (join5 p03142p40213q1n12d1m16u8_1_10_5 (join5 p03142p40213q1n12d1m16u9_1_10_5 (join5 p03142p40213q1n12d1m16u10_1 (join5 p03142p40213q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_2_10_5 : value p03142 p40213 1 12 1 (.live [6, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_2_10_5 : value p03142 p40213 1 12 1 (.live [7, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_2_10_5 : value p03142 p40213 1 12 1 (.live [8, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_2_10_5 : value p03142 p40213 1 12 1 (.live [9, 2, 10, 5] 16) = 3 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u2_9_5 : value p03142 p40213 1 11 2 (.live [2, 9, 5] 24) = 12 := by
  refine node p03142 p40213 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 10] 16), (.live [4, 2, 10] 16), (.live [5, 2, 10] 16), (.live [6, 2, 10, 5] 16), (.live [7, 2, 10, 5] 16), (.live [8, 2, 10, 5] 16), (.live [9, 2, 10, 5] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_3 (join5 p03142p40213q1n12d1m16u1_3 (join5 p03142p40213q1n12d1m16u2_3 (join5 p03142p40213q1n12d1m16u3_2_10 (join5 p03142p40213q1n12d1m16u4_2_10 (join5 p03142p40213q1n12d1m16u5_2_10 (join5 p03142p40213q1n12d1m16u6_2_10_5 (join5 p03142p40213q1n12d1m16u7_2_10_5 (join5 p03142p40213q1n12d1m16u8_2_10_5 (join5 p03142p40213q1n12d1m16u9_2_10_5 (join5 p03142p40213q1n12d1m16u10_2 (join5 p03142p40213q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_3_10_5 : value p03142 p40213 1 12 1 (.live [6, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_3_10_5 : value p03142 p40213 1 12 1 (.live [7, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_3_10_5 : value p03142 p40213 1 12 1 (.live [8, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_3_10_5 : value p03142 p40213 1 12 1 (.live [9, 3, 10, 5] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u3_9_5 : value p03142 p40213 1 11 2 (.live [3, 9, 5] 24) = 16 := by
  refine node p03142 p40213 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 10] 16), (.live [5, 3, 10] 16), (.live [6, 3, 10, 5] 16), (.live [7, 3, 10, 5] 16), (.live [8, 3, 10, 5] 16), (.live [9, 3, 10, 5] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_4 (join5 p03142p40213q1n12d1m16u1_4 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3_10 (join5 p03142p40213q1n12d1m16u5_3_10 (join5 p03142p40213q1n12d1m16u6_3_10_5 (join5 p03142p40213q1n12d1m16u7_3_10_5 (join5 p03142p40213q1n12d1m16u8_3_10_5 (join5 p03142p40213q1n12d1m16u9_3_10_5 (join5 p03142p40213q1n12d1m16u10_3 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_4_10_5 : value p03142 p40213 1 12 1 (.live [6, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_4_10_5 : value p03142 p40213 1 12 1 (.live [7, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_4_10_5 : value p03142 p40213 1 12 1 (.live [8, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_4_10_5 : value p03142 p40213 1 12 1 (.live [9, 4, 10, 5] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u4_9_5 : value p03142 p40213 1 11 2 (.live [4, 9, 5] 24) = 20 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 10] 16), (.live [6, 4, 10, 5] 16), (.live [7, 4, 10, 5] 16), (.live [8, 4, 10, 5] 16), (.live [9, 4, 10, 5] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_5 (join5 p03142p40213q1n12d1m16u1_5 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4_10 (join5 p03142p40213q1n12d1m16u6_4_10_5 (join5 p03142p40213q1n12d1m16u7_4_10_5 (join5 p03142p40213q1n12d1m16u8_4_10_5 (join5 p03142p40213q1n12d1m16u9_4_10_5 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u8_4 : value p03142 p40213 1 10 3 (.live [8, 4] 28) = 60 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 5] 24), (.live [1, 9, 5] 24), (.live [2, 9, 5] 24), (.live [3, 9, 5] 24), (.live [4, 9, 5] 24), (.live [5, 9] 24), (.live [6, 9] 24), (.live [7, 9] 24), (.live [8, 9] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_9_5 (join5 p03142p40213q1n11d2m24u1_9_5 (join5 p03142p40213q1n11d2m24u2_9_5 (join5 p03142p40213q1n11d2m24u3_9_5 (join5 p03142p40213q1n11d2m24u4_9_5 (join5 p03142p40213q1n11d2m24u5_9 (join5 p03142p40213q1n11d2m24u6_9 (join5 p03142p40213q1n11d2m24u7_9 (join5 p03142p40213q1n11d2m24u8_9 (join5 p03142p40213q1n11d2m24u9_8 (join5 p03142p40213q1n11d2m24u10_8 doneSum5)))))))))))
theorem p03142p40213q1n10d3m29u9_4 : value p03142 p40213 1 10 3 (.live [9, 4] 29) = 1716 :=
  forced_value p03142 p40213 1 10 3 29 [9, 4] (by decide +kernel)
theorem p03142p40213q1n9d4m30u4_7_5_8 : value p03142 p40213 1 9 4 (.live [4, 7, 5, 8] 30) = 3656 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 28), (.live [1, 5] 28), (.live [2, 5] 28), (.live [3, 5] 28), (.live [4, 5] 28), (.live [5, 4, 8] 28), (.live [6, 4, 8, 5] 28), (.live [7, 4, 8, 5] 28), (.live [8, 4] 28), (.live [9, 4] 29)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m28u0_5 (join5 p03142p40213q1n10d3m28u1_5 (join5 p03142p40213q1n10d3m28u2_5 (join5 p03142p40213q1n10d3m28u3_5 (join5 p03142p40213q1n10d3m28u4_5 (join5 p03142p40213q1n10d3m28u5_4_8 (join5 p03142p40213q1n10d3m28u6_4_8_5 (join5 p03142p40213q1n10d3m28u7_4_8_5 (join5 p03142p40213q1n10d3m28u8_4 (join5 p03142p40213q1n10d3m29u9_4 doneSum5))))))))))
theorem p03142p40213q1n8d5m15u6_4_7_5 : value p03142 p40213 1 8 5 (.live [6, 4, 7, 5] 15) = 83517 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 5, 8] 30), (.live [1, 7, 5, 8] 30), (.live [2, 7, 5, 8] 30), (.live [3, 7, 5, 8] 30), (.live [4, 7, 5, 8] 30), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n9d4m30u0_7_5_8 (join5 p03142p40213q1n9d4m30u1_7_5_8 (join5 p03142p40213q1n9d4m30u2_7_5_8 (join5 p03142p40213q1n9d4m30u3_7_5_8 (join5 p03142p40213q1n9d4m30u4_7_5_8 (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u4_6_5 : value p03142 p40213 1 7 6 (.live [4, 6, 5] 7) = 1164597 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4, 7] 15), (.live [6, 4, 7, 5] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_5 (join5 p03142p40213q1n8d5m15u1_5 (join5 p03142p40213q1n8d5m15u2_5 (join5 p03142p40213q1n8d5m15u3_5 (join5 p03142p40213q1n8d5m15u4_5 (join5 p03142p40213q1n8d5m15u5_4_7 (join5 p03142p40213q1n8d5m15u6_4_7_5 (join5 p03142p40213q1n8d5m15u7_4 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_6 : value p03142 p40213 1 8 5 (.live [0, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_5_7 : value p03142 p40213 1 8 5 (.live [6, 5, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u5_6 : value p03142 p40213 1 7 6 (.live [5, 6] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5, 7] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_6 (join5 p03142p40213q1n8d5m15u1_6 (join5 p03142p40213q1n8d5m15u2_6 (join5 p03142p40213q1n8d5m15u3_6 (join5 p03142p40213q1n8d5m15u4_6 (join5 p03142p40213q1n8d5m15u5_6 (join5 p03142p40213q1n8d5m15u6_5_7 (join5 p03142p40213q1n8d5m15u7_5 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_7_6 : value p03142 p40213 1 8 5 (.live [0, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_7_6 : value p03142 p40213 1 8 5 (.live [1, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_7_6 : value p03142 p40213 1 8 5 (.live [2, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_7_6 : value p03142 p40213 1 8 5 (.live [3, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_7_6 : value p03142 p40213 1 8 5 (.live [4, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_7_6 : value p03142 p40213 1 8 5 (.live [5, 7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u6_5 : value p03142 p40213 1 7 6 (.live [6, 5] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 6] 15), (.live [1, 7, 6] 15), (.live [2, 7, 6] 15), (.live [3, 7, 6] 15), (.live [4, 7, 6] 15), (.live [5, 7, 6] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_7_6 (join5 p03142p40213q1n8d5m15u1_7_6 (join5 p03142p40213q1n8d5m15u2_7_6 (join5 p03142p40213q1n8d5m15u3_7_6 (join5 p03142p40213q1n8d5m15u4_7_6 (join5 p03142p40213q1n8d5m15u5_7_6 (join5 p03142p40213q1n8d5m15u6_7 (join5 p03142p40213q1n8d5m15u7_6 doneSum5))))))))
theorem p03142p40213q1n6d7m3u5_4 : value p03142 p40213 1 6 7 (.live [5, 4] 3) = 8436580 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 5] 7), (.live [1, 6, 5] 7), (.live [2, 6, 5] 7), (.live [3, 6, 5] 7), (.live [4, 6, 5] 7), (.live [5, 6] 7), (.live [6, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n7d6m7u0_6_5 (join5 p03142p40213q1n7d6m7u1_6_5 (join5 p03142p40213q1n7d6m7u2_6_5 (join5 p03142p40213q1n7d6m7u3_6_5 (join5 p03142p40213q1n7d6m7u4_6_5 (join5 p03142p40213q1n7d6m7u5_6 (join5 p03142p40213q1n7d6m7u6_5 doneSum5)))))))
theorem p03142p40213q1n5d8m1u4_0 : value p03142 p40213 1 5 8 (.live [4, 0] 1) = 50573130 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n6d7m3u0_5_1 (join5 p03142p40213q1n6d7m3u1_5 (join5 p03142p40213q1n6d7m3u2_5 (join5 p03142p40213q1n6d7m3u3_5 (join5 p03142p40213q1n6d7m3u4_5 (join5 p03142p40213q1n6d7m3u5_4 doneSum5))))))
theorem p03142p40213p40213q1r8 : (dpRun 5 p03142 p40213 p40213 8).2 = 50573130 := by
  exact high_end p03142 p40213 p40213 8 (u := [4, 0]) (by decide) (by decide +kernel) p03142p40213q1n5d8m1u4_0
theorem p03142p42031q0n8d1m15u0 : value p03142 p42031 0 8 1 (.live [0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u1_0 : value p03142 p42031 0 8 1 (.live [1, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u2_0 : value p03142 p42031 0 8 1 (.live [2, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u3_0 : value p03142 p42031 0 8 1 (.live [3, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u4_0 : value p03142 p42031 0 8 1 (.live [4, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5_0 : value p03142 p42031 0 8 1 (.live [5, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_0 : value p03142 p42031 0 8 1 (.live [6, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_0 : value p03142 p42031 0 8 1 (.live [7, 0] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u0 : value p03142 p42031 0 7 2 (.live [0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0 (join5 p03142p42031q0n8d1m15u1_0 (join5 p03142p42031q0n8d1m15u2_0 (join5 p03142p42031q0n8d1m15u3_0 (join5 p03142p42031q0n8d1m15u4_0 (join5 p03142p42031q0n8d1m15u5_0 (join5 p03142p42031q0n8d1m15u6_0 (join5 p03142p42031q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_2_1 : value p03142 p42031 0 8 1 (.live [0, 2, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u1 : value p03142 p42031 0 8 1 (.live [1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u2_1 : value p03142 p42031 0 8 1 (.live [2, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u3_1 : value p03142 p42031 0 8 1 (.live [3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u4_1 : value p03142 p42031 0 8 1 (.live [4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5_1 : value p03142 p42031 0 8 1 (.live [5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_1 : value p03142 p42031 0 8 1 (.live [6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_1 : value p03142 p42031 0 8 1 (.live [7, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u1_0 : value p03142 p42031 0 7 2 (.live [1, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 2, 1] 15), (.live [1] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_2_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2_1 (join5 p03142p42031q0n8d1m15u3_1 (join5 p03142p42031q0n8d1m15u4_1 (join5 p03142p42031q0n8d1m15u5_1 (join5 p03142p42031q0n8d1m15u6_1 (join5 p03142p42031q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_3_1 : value p03142 p42031 0 8 1 (.live [0, 3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u2 : value p03142 p42031 0 8 1 (.live [2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u3_2 : value p03142 p42031 0 8 1 (.live [3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u4_2 : value p03142 p42031 0 8 1 (.live [4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5_2 : value p03142 p42031 0 8 1 (.live [5, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_2 : value p03142 p42031 0 8 1 (.live [6, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_2 : value p03142 p42031 0 8 1 (.live [7, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u2_0 : value p03142 p42031 0 7 2 (.live [2, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 3, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_3_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3_2 (join5 p03142p42031q0n8d1m15u4_2 (join5 p03142p42031q0n8d1m15u5_2 (join5 p03142p42031q0n8d1m15u6_2 (join5 p03142p42031q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_4_1 : value p03142 p42031 0 8 1 (.live [0, 4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u3 : value p03142 p42031 0 8 1 (.live [3] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u4_3 : value p03142 p42031 0 8 1 (.live [4, 3] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5_3 : value p03142 p42031 0 8 1 (.live [5, 3] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_3 : value p03142 p42031 0 8 1 (.live [6, 3] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_3 : value p03142 p42031 0 8 1 (.live [7, 3] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u3_0 : value p03142 p42031 0 7 2 (.live [3, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 4, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_4_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3 (join5 p03142p42031q0n8d1m15u4_3 (join5 p03142p42031q0n8d1m15u5_3 (join5 p03142p42031q0n8d1m15u6_3 (join5 p03142p42031q0n8d1m15u7_3 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_5_1 : value p03142 p42031 0 8 1 (.live [0, 5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u4 : value p03142 p42031 0 8 1 (.live [4] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5_4 : value p03142 p42031 0 8 1 (.live [5, 4] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_4 : value p03142 p42031 0 8 1 (.live [6, 4] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_4 : value p03142 p42031 0 8 1 (.live [7, 4] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u4_0 : value p03142 p42031 0 7 2 (.live [4, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 5, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_5_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3 (join5 p03142p42031q0n8d1m15u4 (join5 p03142p42031q0n8d1m15u5_4 (join5 p03142p42031q0n8d1m15u6_4 (join5 p03142p42031q0n8d1m15u7_4 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_6_1 : value p03142 p42031 0 8 1 (.live [0, 6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u5 : value p03142 p42031 0 8 1 (.live [5] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6_5 : value p03142 p42031 0 8 1 (.live [6, 5] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_5 : value p03142 p42031 0 8 1 (.live [7, 5] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u5_0 : value p03142 p42031 0 7 2 (.live [5, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 6, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4] 15), (.live [5] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_6_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3 (join5 p03142p42031q0n8d1m15u4 (join5 p03142p42031q0n8d1m15u5 (join5 p03142p42031q0n8d1m15u6_5 (join5 p03142p42031q0n8d1m15u7_5 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_7_1 : value p03142 p42031 0 8 1 (.live [0, 7, 1] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u6 : value p03142 p42031 0 8 1 (.live [6] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u7_6 : value p03142 p42031 0 8 1 (.live [7, 6] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u6_0 : value p03142 p42031 0 7 2 (.live [6, 0] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 7, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4] 15), (.live [5] 15), (.live [6] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_7_1 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3 (join5 p03142p42031q0n8d1m15u4 (join5 p03142p42031q0n8d1m15u5 (join5 p03142p42031q0n8d1m15u6 (join5 p03142p42031q0n8d1m15u7_6 doneSum5))))))))
theorem p03142p42031q0n6d3m3u0 : value p03142 p42031 0 6 3 (.live [0] 3) = 504 := by
  refine node p03142 p42031 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n7d2m7u0 (join5 p03142p42031q0n7d2m7u1_0 (join5 p03142p42031q0n7d2m7u2_0 (join5 p03142p42031q0n7d2m7u3_0 (join5 p03142p42031q0n7d2m7u4_0 (join5 p03142p42031q0n7d2m7u5_0 (join5 p03142p42031q0n7d2m7u6_0 doneSum5)))))))
theorem p03142p42031q0n8d1m15u2_0_3_1 : value p03142 p42031 0 8 1 (.live [2, 0, 3, 1] 15) = 3 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u0_2_1 : value p03142 p42031 0 7 2 (.live [0, 2, 1] 7) = 66 := by
  refine node p03142 p42031 (states := [(.live [0] 15), (.live [1, 0] 15), (.live [2, 0, 3, 1] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0 (join5 p03142p42031q0n8d1m15u1_0 (join5 p03142p42031q0n8d1m15u2_0_3_1 (join5 p03142p42031q0n8d1m15u3_0 (join5 p03142p42031q0n8d1m15u4_0 (join5 p03142p42031q0n8d1m15u5_0 (join5 p03142p42031q0n8d1m15u6_0 (join5 p03142p42031q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p42031q0n7d2m7u1 : value p03142 p42031 0 7 2 (.live [1] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0] 15), (.live [1] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0 (join5 p03142p42031q0n8d1m15u1 (join5 p03142p42031q0n8d1m15u2_1 (join5 p03142p42031q0n8d1m15u3_1 (join5 p03142p42031q0n8d1m15u4_1 (join5 p03142p42031q0n8d1m15u5_1 (join5 p03142p42031q0n8d1m15u6_1 (join5 p03142p42031q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_3_2 : value p03142 p42031 0 8 1 (.live [0, 3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u1_3_2 : value p03142 p42031 0 8 1 (.live [1, 3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u2_1 : value p03142 p42031 0 7 2 (.live [2, 1] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 3, 2] 15), (.live [1, 3, 2] 15), (.live [2] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_3_2 (join5 p03142p42031q0n8d1m15u1_3_2 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3_2 (join5 p03142p42031q0n8d1m15u4_2 (join5 p03142p42031q0n8d1m15u5_2 (join5 p03142p42031q0n8d1m15u6_2 (join5 p03142p42031q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p42031q0n8d1m15u0_4_2 : value p03142 p42031 0 8 1 (.live [0, 4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n8d1m15u1_4_2 : value p03142 p42031 0 8 1 (.live [1, 4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p42031q0n7d2m7u3_1 : value p03142 p42031 0 7 2 (.live [3, 1] 7) = 72 := by
  refine node p03142 p42031 (states := [(.live [0, 4, 2] 15), (.live [1, 4, 2] 15), (.live [2] 15), (.live [3] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p42031q0n8d1m15u0_4_2 (join5 p03142p42031q0n8d1m15u1_4_2 (join5 p03142p42031q0n8d1m15u2 (join5 p03142p42031q0n8d1m15u3 (join5 p03142p42031q0n8d1m15u4_3 (join5 p03142p42031q0n8d1m15u5_3 (join5 p03142p42031q0n8d1m15u6_3 (join5 p03142p42031q0n8d1m15u7_3 doneSum5))))))))
end Races.Cert
