import Races30.History12340Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q1n12d1m16u9_10_3 : value p12340 p10234 1 12 1 (.live [9, 10, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u9_3 : value p12340 p10234 1 11 2 (.live [9, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10, 3] 16), (.live [5, 10, 3] 16), (.live [6, 10, 3] 16), (.live [7, 10, 3] 16), (.live [8, 10, 3] 16), (.live [9, 10, 3] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_10 (join5 p12340p10234q1n12d1m16u1_10 (join5 p12340p10234q1n12d1m16u2_10 (join5 p12340p10234q1n12d1m16u3_10 (join5 p12340p10234q1n12d1m16u4_10_3 (join5 p12340p10234q1n12d1m16u5_10_3 (join5 p12340p10234q1n12d1m16u6_10_3 (join5 p12340p10234q1n12d1m16u7_10_3 (join5 p12340p10234q1n12d1m16u8_10_3 (join5 p12340p10234q1n12d1m16u9_10_3 (join5 p12340p10234q1n12d1m16u10_9 (join5 p12340p10234q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u3_11 : value p12340 p10234 1 12 1 (.live [3, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_11_3 : value p12340 p10234 1 12 1 (.live [4, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_11_3 : value p12340 p10234 1 12 1 (.live [5, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_11_3 : value p12340 p10234 1 12 1 (.live [6, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_11_3 : value p12340 p10234 1 12 1 (.live [7, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_11_3 : value p12340 p10234 1 12 1 (.live [8, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_11_3 : value p12340 p10234 1 12 1 (.live [9, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u10_11_3 : value p12340 p10234 1 12 1 (.live [10, 11, 3] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u10_3 : value p12340 p10234 1 11 2 (.live [10, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11, 3] 16), (.live [5, 11, 3] 16), (.live [6, 11, 3] 16), (.live [7, 11, 3] 16), (.live [8, 11, 3] 16), (.live [9, 11, 3] 16), (.live [10, 11, 3] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_11 (join5 p12340p10234q1n12d1m16u1_11 (join5 p12340p10234q1n12d1m16u2_11 (join5 p12340p10234q1n12d1m16u3_11 (join5 p12340p10234q1n12d1m16u4_11_3 (join5 p12340p10234q1n12d1m16u5_11_3 (join5 p12340p10234q1n12d1m16u6_11_3 (join5 p12340p10234q1n12d1m16u7_11_3 (join5 p12340p10234q1n12d1m16u8_11_3 (join5 p12340p10234q1n12d1m16u9_11_3 (join5 p12340p10234q1n12d1m16u10_11_3 (join5 p12340p10234q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u3_1 : value p12340 p10234 1 10 3 (.live [3, 1] 28) = 4 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4, 1] 24), (.live [3, 4, 1] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_4 (join5 p12340p10234q1n11d2m24u1_4 (join5 p12340p10234q1n11d2m24u2_4_1 (join5 p12340p10234q1n11d2m24u3_4_1 (join5 p12340p10234q1n11d2m24u4_3 (join5 p12340p10234q1n11d2m24u5_3 (join5 p12340p10234q1n11d2m24u6_3 (join5 p12340p10234q1n11d2m24u7_3 (join5 p12340p10234q1n11d2m24u8_3 (join5 p12340p10234q1n11d2m24u9_3 (join5 p12340p10234q1n11d2m24u10_3 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_6 : value p12340 p10234 1 12 1 (.live [0, 1, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_5 : value p12340 p10234 1 11 2 (.live [0, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 6] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_6 (join5 p12340p10234q1n12d1m16u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_6 : value p12340 p10234 1 12 1 (.live [0, 2, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_6 : value p12340 p10234 1 12 1 (.live [1, 2, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u1_5 : value p12340 p10234 1 11 2 (.live [1, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 6] 16), (.live [1, 2, 6] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_6 (join5 p12340p10234q1n12d1m16u1_2_6 (join5 p12340p10234q1n12d1m16u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_3_6 : value p12340 p10234 1 12 1 (.live [0, 3, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_3_6 : value p12340 p10234 1 12 1 (.live [1, 3, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_3_6_1 : value p12340 p10234 1 12 1 (.live [2, 3, 6, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u2_5_1 : value p12340 p10234 1 11 2 (.live [2, 5, 1] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 6] 16), (.live [1, 3, 6] 16), (.live [2, 3, 6, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_6 (join5 p12340p10234q1n12d1m16u1_3_6 (join5 p12340p10234q1n12d1m16u2_3_6_1 (join5 p12340p10234q1n12d1m16u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_4_6 : value p12340 p10234 1 12 1 (.live [0, 4, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_4_6 : value p12340 p10234 1 12 1 (.live [1, 4, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_4_6_1 : value p12340 p10234 1 12 1 (.live [2, 4, 6, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_4_6_1 : value p12340 p10234 1 12 1 (.live [3, 4, 6, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_5_1 : value p12340 p10234 1 11 2 (.live [3, 5, 1] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6] 16), (.live [1, 4, 6] 16), (.live [2, 4, 6, 1] 16), (.live [3, 4, 6, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_6 (join5 p12340p10234q1n12d1m16u1_4_6 (join5 p12340p10234q1n12d1m16u2_4_6_1 (join5 p12340p10234q1n12d1m16u3_4_6_1 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_5_6 : value p12340 p10234 1 12 1 (.live [0, 5, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_5_6 : value p12340 p10234 1 12 1 (.live [1, 5, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_5_6_1 : value p12340 p10234 1 12 1 (.live [2, 5, 6, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_5_6_1 : value p12340 p10234 1 12 1 (.live [3, 5, 6, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_6_1 : value p12340 p10234 1 12 1 (.live [4, 5, 6, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_5_1 : value p12340 p10234 1 11 2 (.live [4, 5, 1] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6] 16), (.live [1, 5, 6] 16), (.live [2, 5, 6, 1] 16), (.live [3, 5, 6, 1] 16), (.live [4, 5, 6, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_6 (join5 p12340p10234q1n12d1m16u1_5_6 (join5 p12340p10234q1n12d1m16u2_5_6_1 (join5 p12340p10234q1n12d1m16u3_5_6_1 (join5 p12340p10234q1n12d1m16u4_5_6_1 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_6 : value p12340 p10234 1 12 1 (.live [4, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_4 : value p12340 p10234 1 12 1 (.live [5, 6, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_4 : value p12340 p10234 1 11 2 (.live [5, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6, 4] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6 (join5 p12340p10234q1n12d1m16u1_6 (join5 p12340p10234q1n12d1m16u2_6 (join5 p12340p10234q1n12d1m16u3_6 (join5 p12340p10234q1n12d1m16u4_6 (join5 p12340p10234q1n12d1m16u5_6_4 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_7 : value p12340 p10234 1 12 1 (.live [4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_4 : value p12340 p10234 1 12 1 (.live [5, 7, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_4 : value p12340 p10234 1 12 1 (.live [6, 7, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_4 : value p12340 p10234 1 11 2 (.live [6, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7, 4] 16), (.live [6, 7, 4] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7 (join5 p12340p10234q1n12d1m16u1_7 (join5 p12340p10234q1n12d1m16u2_7 (join5 p12340p10234q1n12d1m16u3_7 (join5 p12340p10234q1n12d1m16u4_7 (join5 p12340p10234q1n12d1m16u5_7_4 (join5 p12340p10234q1n12d1m16u6_7_4 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_8 : value p12340 p10234 1 12 1 (.live [4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_8_4 : value p12340 p10234 1 12 1 (.live [5, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_8_4 : value p12340 p10234 1 12 1 (.live [6, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_4 : value p12340 p10234 1 12 1 (.live [7, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_4 : value p12340 p10234 1 11 2 (.live [7, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8, 4] 16), (.live [6, 8, 4] 16), (.live [7, 8, 4] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8 (join5 p12340p10234q1n12d1m16u1_8 (join5 p12340p10234q1n12d1m16u2_8 (join5 p12340p10234q1n12d1m16u3_8 (join5 p12340p10234q1n12d1m16u4_8 (join5 p12340p10234q1n12d1m16u5_8_4 (join5 p12340p10234q1n12d1m16u6_8_4 (join5 p12340p10234q1n12d1m16u7_8_4 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_9 : value p12340 p10234 1 12 1 (.live [4, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_9_4 : value p12340 p10234 1 12 1 (.live [5, 9, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_9_4 : value p12340 p10234 1 12 1 (.live [6, 9, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_9_4 : value p12340 p10234 1 12 1 (.live [7, 9, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_9_4 : value p12340 p10234 1 12 1 (.live [8, 9, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u8_4 : value p12340 p10234 1 11 2 (.live [8, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9, 4] 16), (.live [6, 9, 4] 16), (.live [7, 9, 4] 16), (.live [8, 9, 4] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_9 (join5 p12340p10234q1n12d1m16u1_9 (join5 p12340p10234q1n12d1m16u2_9 (join5 p12340p10234q1n12d1m16u3_9 (join5 p12340p10234q1n12d1m16u4_9 (join5 p12340p10234q1n12d1m16u5_9_4 (join5 p12340p10234q1n12d1m16u6_9_4 (join5 p12340p10234q1n12d1m16u7_9_4 (join5 p12340p10234q1n12d1m16u8_9_4 (join5 p12340p10234q1n12d1m16u9_8 (join5 p12340p10234q1n12d1m16u10_8 (join5 p12340p10234q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_10 : value p12340 p10234 1 12 1 (.live [4, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_10_4 : value p12340 p10234 1 12 1 (.live [5, 10, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_10_4 : value p12340 p10234 1 12 1 (.live [6, 10, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_10_4 : value p12340 p10234 1 12 1 (.live [7, 10, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_10_4 : value p12340 p10234 1 12 1 (.live [8, 10, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_10_4 : value p12340 p10234 1 12 1 (.live [9, 10, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u9_4 : value p12340 p10234 1 11 2 (.live [9, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10, 4] 16), (.live [6, 10, 4] 16), (.live [7, 10, 4] 16), (.live [8, 10, 4] 16), (.live [9, 10, 4] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_10 (join5 p12340p10234q1n12d1m16u1_10 (join5 p12340p10234q1n12d1m16u2_10 (join5 p12340p10234q1n12d1m16u3_10 (join5 p12340p10234q1n12d1m16u4_10 (join5 p12340p10234q1n12d1m16u5_10_4 (join5 p12340p10234q1n12d1m16u6_10_4 (join5 p12340p10234q1n12d1m16u7_10_4 (join5 p12340p10234q1n12d1m16u8_10_4 (join5 p12340p10234q1n12d1m16u9_10_4 (join5 p12340p10234q1n12d1m16u10_9 (join5 p12340p10234q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u4_11 : value p12340 p10234 1 12 1 (.live [4, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_11_4 : value p12340 p10234 1 12 1 (.live [5, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_11_4 : value p12340 p10234 1 12 1 (.live [6, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_11_4 : value p12340 p10234 1 12 1 (.live [7, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_11_4 : value p12340 p10234 1 12 1 (.live [8, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_11_4 : value p12340 p10234 1 12 1 (.live [9, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u10_11_4 : value p12340 p10234 1 12 1 (.live [10, 11, 4] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u10_4 : value p12340 p10234 1 11 2 (.live [10, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11] 16), (.live [5, 11, 4] 16), (.live [6, 11, 4] 16), (.live [7, 11, 4] 16), (.live [8, 11, 4] 16), (.live [9, 11, 4] 16), (.live [10, 11, 4] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_11 (join5 p12340p10234q1n12d1m16u1_11 (join5 p12340p10234q1n12d1m16u2_11 (join5 p12340p10234q1n12d1m16u3_11 (join5 p12340p10234q1n12d1m16u4_11 (join5 p12340p10234q1n12d1m16u5_11_4 (join5 p12340p10234q1n12d1m16u6_11_4 (join5 p12340p10234q1n12d1m16u7_11_4 (join5 p12340p10234q1n12d1m16u8_11_4 (join5 p12340p10234q1n12d1m16u9_11_4 (join5 p12340p10234q1n12d1m16u10_11_4 (join5 p12340p10234q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u4_1 : value p12340 p10234 1 10 3 (.live [4, 1] 28) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 24), (.live [1, 5] 24), (.live [2, 5, 1] 24), (.live [3, 5, 1] 24), (.live [4, 5, 1] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_5 (join5 p12340p10234q1n11d2m24u1_5 (join5 p12340p10234q1n11d2m24u2_5_1 (join5 p12340p10234q1n11d2m24u3_5_1 (join5 p12340p10234q1n11d2m24u4_5_1 (join5 p12340p10234q1n11d2m24u5_4 (join5 p12340p10234q1n11d2m24u6_4 (join5 p12340p10234q1n11d2m24u7_4 (join5 p12340p10234q1n11d2m24u8_4 (join5 p12340p10234q1n11d2m24u9_4 (join5 p12340p10234q1n11d2m24u10_4 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_7 : value p12340 p10234 1 12 1 (.live [0, 1, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_6 : value p12340 p10234 1 11 2 (.live [0, 6] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 7] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_7 (join5 p12340p10234q1n12d1m16u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_7 : value p12340 p10234 1 12 1 (.live [0, 2, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_7 : value p12340 p10234 1 12 1 (.live [1, 2, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u1_6 : value p12340 p10234 1 11 2 (.live [1, 6] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 7] 16), (.live [1, 2, 7] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_7 (join5 p12340p10234q1n12d1m16u1_2_7 (join5 p12340p10234q1n12d1m16u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_3_7 : value p12340 p10234 1 12 1 (.live [0, 3, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_3_7 : value p12340 p10234 1 12 1 (.live [1, 3, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_3_7_1 : value p12340 p10234 1 12 1 (.live [2, 3, 7, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u2_6_1 : value p12340 p10234 1 11 2 (.live [2, 6, 1] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 7] 16), (.live [1, 3, 7] 16), (.live [2, 3, 7, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_7 (join5 p12340p10234q1n12d1m16u1_3_7 (join5 p12340p10234q1n12d1m16u2_3_7_1 (join5 p12340p10234q1n12d1m16u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_4_7 : value p12340 p10234 1 12 1 (.live [0, 4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_4_7 : value p12340 p10234 1 12 1 (.live [1, 4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_4_7_1 : value p12340 p10234 1 12 1 (.live [2, 4, 7, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_4_7_1 : value p12340 p10234 1 12 1 (.live [3, 4, 7, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_6_1 : value p12340 p10234 1 11 2 (.live [3, 6, 1] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 7] 16), (.live [1, 4, 7] 16), (.live [2, 4, 7, 1] 16), (.live [3, 4, 7, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_7 (join5 p12340p10234q1n12d1m16u1_4_7 (join5 p12340p10234q1n12d1m16u2_4_7_1 (join5 p12340p10234q1n12d1m16u3_4_7_1 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_5_7 : value p12340 p10234 1 12 1 (.live [0, 5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_5_7 : value p12340 p10234 1 12 1 (.live [1, 5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_5_7_1 : value p12340 p10234 1 12 1 (.live [2, 5, 7, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_5_7_1 : value p12340 p10234 1 12 1 (.live [3, 5, 7, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_7_1 : value p12340 p10234 1 12 1 (.live [4, 5, 7, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_6_1 : value p12340 p10234 1 11 2 (.live [4, 6, 1] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 7] 16), (.live [1, 5, 7] 16), (.live [2, 5, 7, 1] 16), (.live [3, 5, 7, 1] 16), (.live [4, 5, 7, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_7 (join5 p12340p10234q1n12d1m16u1_5_7 (join5 p12340p10234q1n12d1m16u2_5_7_1 (join5 p12340p10234q1n12d1m16u3_5_7_1 (join5 p12340p10234q1n12d1m16u4_5_7_1 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_6_7 : value p12340 p10234 1 12 1 (.live [0, 6, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_6_7 : value p12340 p10234 1 12 1 (.live [1, 6, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_6_7_1 : value p12340 p10234 1 12 1 (.live [2, 6, 7, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_6_7_1 : value p12340 p10234 1 12 1 (.live [3, 6, 7, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_7_1 : value p12340 p10234 1 12 1 (.live [4, 6, 7, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_7_1 : value p12340 p10234 1 12 1 (.live [5, 6, 7, 1] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_6_1 : value p12340 p10234 1 11 2 (.live [5, 6, 1] 24) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 7] 16), (.live [1, 6, 7] 16), (.live [2, 6, 7, 1] 16), (.live [3, 6, 7, 1] 16), (.live [4, 6, 7, 1] 16), (.live [5, 6, 7, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_7 (join5 p12340p10234q1n12d1m16u1_6_7 (join5 p12340p10234q1n12d1m16u2_6_7_1 (join5 p12340p10234q1n12d1m16u3_6_7_1 (join5 p12340p10234q1n12d1m16u4_6_7_1 (join5 p12340p10234q1n12d1m16u5_6_7_1 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u5_7 : value p12340 p10234 1 12 1 (.live [5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_5 : value p12340 p10234 1 12 1 (.live [6, 7, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_5 : value p12340 p10234 1 11 2 (.live [6, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7, 5] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7 (join5 p12340p10234q1n12d1m16u1_7 (join5 p12340p10234q1n12d1m16u2_7 (join5 p12340p10234q1n12d1m16u3_7 (join5 p12340p10234q1n12d1m16u4_7 (join5 p12340p10234q1n12d1m16u5_7 (join5 p12340p10234q1n12d1m16u6_7_5 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u5_8 : value p12340 p10234 1 12 1 (.live [5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_8_5 : value p12340 p10234 1 12 1 (.live [6, 8, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_5 : value p12340 p10234 1 12 1 (.live [7, 8, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_5 : value p12340 p10234 1 11 2 (.live [7, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8, 5] 16), (.live [7, 8, 5] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8 (join5 p12340p10234q1n12d1m16u1_8 (join5 p12340p10234q1n12d1m16u2_8 (join5 p12340p10234q1n12d1m16u3_8 (join5 p12340p10234q1n12d1m16u4_8 (join5 p12340p10234q1n12d1m16u5_8 (join5 p12340p10234q1n12d1m16u6_8_5 (join5 p12340p10234q1n12d1m16u7_8_5 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u5_9 : value p12340 p10234 1 12 1 (.live [5, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_9_5 : value p12340 p10234 1 12 1 (.live [6, 9, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_9_5 : value p12340 p10234 1 12 1 (.live [7, 9, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_9_5 : value p12340 p10234 1 12 1 (.live [8, 9, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u8_5 : value p12340 p10234 1 11 2 (.live [8, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9, 5] 16), (.live [7, 9, 5] 16), (.live [8, 9, 5] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_9 (join5 p12340p10234q1n12d1m16u1_9 (join5 p12340p10234q1n12d1m16u2_9 (join5 p12340p10234q1n12d1m16u3_9 (join5 p12340p10234q1n12d1m16u4_9 (join5 p12340p10234q1n12d1m16u5_9 (join5 p12340p10234q1n12d1m16u6_9_5 (join5 p12340p10234q1n12d1m16u7_9_5 (join5 p12340p10234q1n12d1m16u8_9_5 (join5 p12340p10234q1n12d1m16u9_8 (join5 p12340p10234q1n12d1m16u10_8 (join5 p12340p10234q1n12d1m16u11_8 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u5_10 : value p12340 p10234 1 12 1 (.live [5, 10] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_10_5 : value p12340 p10234 1 12 1 (.live [6, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_10_5 : value p12340 p10234 1 12 1 (.live [7, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_10_5 : value p12340 p10234 1 12 1 (.live [8, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_10_5 : value p12340 p10234 1 12 1 (.live [9, 10, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u9_5 : value p12340 p10234 1 11 2 (.live [9, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10, 5] 16), (.live [7, 10, 5] 16), (.live [8, 10, 5] 16), (.live [9, 10, 5] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_10 (join5 p12340p10234q1n12d1m16u1_10 (join5 p12340p10234q1n12d1m16u2_10 (join5 p12340p10234q1n12d1m16u3_10 (join5 p12340p10234q1n12d1m16u4_10 (join5 p12340p10234q1n12d1m16u5_10 (join5 p12340p10234q1n12d1m16u6_10_5 (join5 p12340p10234q1n12d1m16u7_10_5 (join5 p12340p10234q1n12d1m16u8_10_5 (join5 p12340p10234q1n12d1m16u9_10_5 (join5 p12340p10234q1n12d1m16u10_9 (join5 p12340p10234q1n12d1m16u11_9 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u5_11 : value p12340 p10234 1 12 1 (.live [5, 11] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_11_5 : value p12340 p10234 1 12 1 (.live [6, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_11_5 : value p12340 p10234 1 12 1 (.live [7, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_11_5 : value p12340 p10234 1 12 1 (.live [8, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u9_11_5 : value p12340 p10234 1 12 1 (.live [9, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u10_11_5 : value p12340 p10234 1 12 1 (.live [10, 11, 5] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u10_5 : value p12340 p10234 1 11 2 (.live [10, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 16), (.live [1, 11] 16), (.live [2, 11] 16), (.live [3, 11] 16), (.live [4, 11] 16), (.live [5, 11] 16), (.live [6, 11, 5] 16), (.live [7, 11, 5] 16), (.live [8, 11, 5] 16), (.live [9, 11, 5] 16), (.live [10, 11, 5] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_11 (join5 p12340p10234q1n12d1m16u1_11 (join5 p12340p10234q1n12d1m16u2_11 (join5 p12340p10234q1n12d1m16u3_11 (join5 p12340p10234q1n12d1m16u4_11 (join5 p12340p10234q1n12d1m16u5_11 (join5 p12340p10234q1n12d1m16u6_11_5 (join5 p12340p10234q1n12d1m16u7_11_5 (join5 p12340p10234q1n12d1m16u8_11_5 (join5 p12340p10234q1n12d1m16u9_11_5 (join5 p12340p10234q1n12d1m16u10_11_5 (join5 p12340p10234q1n12d1m16u11_10 doneSum5))))))))))))
theorem p12340p10234q1n10d3m28u5_1 : value p12340 p10234 1 10 3 (.live [5, 1] 28) = 20 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 24), (.live [1, 6] 24), (.live [2, 6, 1] 24), (.live [3, 6, 1] 24), (.live [4, 6, 1] 24), (.live [5, 6, 1] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n11d2m24u0_6 (join5 p12340p10234q1n11d2m24u1_6 (join5 p12340p10234q1n11d2m24u2_6_1 (join5 p12340p10234q1n11d2m24u3_6_1 (join5 p12340p10234q1n11d2m24u4_6_1 (join5 p12340p10234q1n11d2m24u5_6_1 (join5 p12340p10234q1n11d2m24u6_5 (join5 p12340p10234q1n11d2m24u7_5 (join5 p12340p10234q1n11d2m24u8_5 (join5 p12340p10234q1n11d2m24u9_5 (join5 p12340p10234q1n11d2m24u10_5 doneSum5)))))))))))
theorem p12340p10234q1n12d1m16u0_1_8 : value p12340 p10234 1 12 1 (.live [0, 1, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u0_7 : value p12340 p10234 1 11 2 (.live [0, 7] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_1_8 (join5 p12340p10234q1n12d1m16u1_0 (join5 p12340p10234q1n12d1m16u2_0 (join5 p12340p10234q1n12d1m16u3_0 (join5 p12340p10234q1n12d1m16u4_0 (join5 p12340p10234q1n12d1m16u5_0 (join5 p12340p10234q1n12d1m16u6_0 (join5 p12340p10234q1n12d1m16u7_0 (join5 p12340p10234q1n12d1m16u8_0 (join5 p12340p10234q1n12d1m16u9_0 (join5 p12340p10234q1n12d1m16u10_0 (join5 p12340p10234q1n12d1m16u11_0 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_2_8 : value p12340 p10234 1 12 1 (.live [0, 2, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_2_8 : value p12340 p10234 1 12 1 (.live [1, 2, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u1_7 : value p12340 p10234 1 11 2 (.live [1, 7] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 8] 16), (.live [1, 2, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_2_8 (join5 p12340p10234q1n12d1m16u1_2_8 (join5 p12340p10234q1n12d1m16u2_1 (join5 p12340p10234q1n12d1m16u3_1 (join5 p12340p10234q1n12d1m16u4_1 (join5 p12340p10234q1n12d1m16u5_1 (join5 p12340p10234q1n12d1m16u6_1 (join5 p12340p10234q1n12d1m16u7_1 (join5 p12340p10234q1n12d1m16u8_1 (join5 p12340p10234q1n12d1m16u9_1 (join5 p12340p10234q1n12d1m16u10_1 (join5 p12340p10234q1n12d1m16u11_1 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_3_8 : value p12340 p10234 1 12 1 (.live [0, 3, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_3_8 : value p12340 p10234 1 12 1 (.live [1, 3, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_3_8_1 : value p12340 p10234 1 12 1 (.live [2, 3, 8, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u2_7_1 : value p12340 p10234 1 11 2 (.live [2, 7, 1] 24) = 1 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 8] 16), (.live [1, 3, 8] 16), (.live [2, 3, 8, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_3_8 (join5 p12340p10234q1n12d1m16u1_3_8 (join5 p12340p10234q1n12d1m16u2_3_8_1 (join5 p12340p10234q1n12d1m16u3_2 (join5 p12340p10234q1n12d1m16u4_2 (join5 p12340p10234q1n12d1m16u5_2 (join5 p12340p10234q1n12d1m16u6_2 (join5 p12340p10234q1n12d1m16u7_2 (join5 p12340p10234q1n12d1m16u8_2 (join5 p12340p10234q1n12d1m16u9_2 (join5 p12340p10234q1n12d1m16u10_2 (join5 p12340p10234q1n12d1m16u11_2 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_4_8 : value p12340 p10234 1 12 1 (.live [0, 4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_4_8 : value p12340 p10234 1 12 1 (.live [1, 4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_4_8_1 : value p12340 p10234 1 12 1 (.live [2, 4, 8, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_4_8_1 : value p12340 p10234 1 12 1 (.live [3, 4, 8, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u3_7_1 : value p12340 p10234 1 11 2 (.live [3, 7, 1] 24) = 3 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 8] 16), (.live [1, 4, 8] 16), (.live [2, 4, 8, 1] 16), (.live [3, 4, 8, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_4_8 (join5 p12340p10234q1n12d1m16u1_4_8 (join5 p12340p10234q1n12d1m16u2_4_8_1 (join5 p12340p10234q1n12d1m16u3_4_8_1 (join5 p12340p10234q1n12d1m16u4_3 (join5 p12340p10234q1n12d1m16u5_3 (join5 p12340p10234q1n12d1m16u6_3 (join5 p12340p10234q1n12d1m16u7_3 (join5 p12340p10234q1n12d1m16u8_3 (join5 p12340p10234q1n12d1m16u9_3 (join5 p12340p10234q1n12d1m16u10_3 (join5 p12340p10234q1n12d1m16u11_3 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_5_8 : value p12340 p10234 1 12 1 (.live [0, 5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_5_8 : value p12340 p10234 1 12 1 (.live [1, 5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_5_8_1 : value p12340 p10234 1 12 1 (.live [2, 5, 8, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_5_8_1 : value p12340 p10234 1 12 1 (.live [3, 5, 8, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_5_8_1 : value p12340 p10234 1 12 1 (.live [4, 5, 8, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u4_7_1 : value p12340 p10234 1 11 2 (.live [4, 7, 1] 24) = 6 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 8] 16), (.live [1, 5, 8] 16), (.live [2, 5, 8, 1] 16), (.live [3, 5, 8, 1] 16), (.live [4, 5, 8, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_5_8 (join5 p12340p10234q1n12d1m16u1_5_8 (join5 p12340p10234q1n12d1m16u2_5_8_1 (join5 p12340p10234q1n12d1m16u3_5_8_1 (join5 p12340p10234q1n12d1m16u4_5_8_1 (join5 p12340p10234q1n12d1m16u5_4 (join5 p12340p10234q1n12d1m16u6_4 (join5 p12340p10234q1n12d1m16u7_4 (join5 p12340p10234q1n12d1m16u8_4 (join5 p12340p10234q1n12d1m16u9_4 (join5 p12340p10234q1n12d1m16u10_4 (join5 p12340p10234q1n12d1m16u11_4 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_6_8 : value p12340 p10234 1 12 1 (.live [0, 6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_6_8 : value p12340 p10234 1 12 1 (.live [1, 6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_6_8_1 : value p12340 p10234 1 12 1 (.live [2, 6, 8, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_6_8_1 : value p12340 p10234 1 12 1 (.live [3, 6, 8, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_6_8_1 : value p12340 p10234 1 12 1 (.live [4, 6, 8, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_6_8_1 : value p12340 p10234 1 12 1 (.live [5, 6, 8, 1] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u5_7_1 : value p12340 p10234 1 11 2 (.live [5, 7, 1] 24) = 10 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 8] 16), (.live [1, 6, 8] 16), (.live [2, 6, 8, 1] 16), (.live [3, 6, 8, 1] 16), (.live [4, 6, 8, 1] 16), (.live [5, 6, 8, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_6_8 (join5 p12340p10234q1n12d1m16u1_6_8 (join5 p12340p10234q1n12d1m16u2_6_8_1 (join5 p12340p10234q1n12d1m16u3_6_8_1 (join5 p12340p10234q1n12d1m16u4_6_8_1 (join5 p12340p10234q1n12d1m16u5_6_8_1 (join5 p12340p10234q1n12d1m16u6_5 (join5 p12340p10234q1n12d1m16u7_5 (join5 p12340p10234q1n12d1m16u8_5 (join5 p12340p10234q1n12d1m16u9_5 (join5 p12340p10234q1n12d1m16u10_5 (join5 p12340p10234q1n12d1m16u11_5 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u0_7_8 : value p12340 p10234 1 12 1 (.live [0, 7, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u1_7_8 : value p12340 p10234 1 12 1 (.live [1, 7, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u2_7_8_1 : value p12340 p10234 1 12 1 (.live [2, 7, 8, 1] 16) = 1 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u3_7_8_1 : value p12340 p10234 1 12 1 (.live [3, 7, 8, 1] 16) = 2 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u4_7_8_1 : value p12340 p10234 1 12 1 (.live [4, 7, 8, 1] 16) = 3 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u5_7_8_1 : value p12340 p10234 1 12 1 (.live [5, 7, 8, 1] 16) = 4 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u6_7_8_1 : value p12340 p10234 1 12 1 (.live [6, 7, 8, 1] 16) = 5 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u6_7_1 : value p12340 p10234 1 11 2 (.live [6, 7, 1] 24) = 15 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 8] 16), (.live [1, 7, 8] 16), (.live [2, 7, 8, 1] 16), (.live [3, 7, 8, 1] 16), (.live [4, 7, 8, 1] 16), (.live [5, 7, 8, 1] 16), (.live [6, 7, 8, 1] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_7_8 (join5 p12340p10234q1n12d1m16u1_7_8 (join5 p12340p10234q1n12d1m16u2_7_8_1 (join5 p12340p10234q1n12d1m16u3_7_8_1 (join5 p12340p10234q1n12d1m16u4_7_8_1 (join5 p12340p10234q1n12d1m16u5_7_8_1 (join5 p12340p10234q1n12d1m16u6_7_8_1 (join5 p12340p10234q1n12d1m16u7_6 (join5 p12340p10234q1n12d1m16u8_6 (join5 p12340p10234q1n12d1m16u9_6 (join5 p12340p10234q1n12d1m16u10_6 (join5 p12340p10234q1n12d1m16u11_6 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u6_8 : value p12340 p10234 1 12 1 (.live [6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_8_6 : value p12340 p10234 1 12 1 (.live [7, 8, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n11d2m24u7_6 : value p12340 p10234 1 11 2 (.live [7, 6] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8, 6] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n12d1m16u0_8 (join5 p12340p10234q1n12d1m16u1_8 (join5 p12340p10234q1n12d1m16u2_8 (join5 p12340p10234q1n12d1m16u3_8 (join5 p12340p10234q1n12d1m16u4_8 (join5 p12340p10234q1n12d1m16u5_8 (join5 p12340p10234q1n12d1m16u6_8 (join5 p12340p10234q1n12d1m16u7_8_6 (join5 p12340p10234q1n12d1m16u8_7 (join5 p12340p10234q1n12d1m16u9_7 (join5 p12340p10234q1n12d1m16u10_7 (join5 p12340p10234q1n12d1m16u11_7 doneSum5))))))))))))
theorem p12340p10234q1n12d1m16u6_9 : value p12340 p10234 1 12 1 (.live [6, 9] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u7_9_6 : value p12340 p10234 1 12 1 (.live [7, 9, 6] 16) = 0 := by
  decide +kernel
theorem p12340p10234q1n12d1m16u8_9_6 : value p12340 p10234 1 12 1 (.live [8, 9, 6] 16) = 0 := by
  decide +kernel
end Races.Cert
