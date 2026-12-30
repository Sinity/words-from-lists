import Races30.History03142Part41
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p40213q1n12d1m16u10_3_11_9 : value p03142 p40213 1 12 1 (.live [10, 3, 11, 9] 16) = 4 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u3_10_9 : value p03142 p40213 1 11 2 (.live [3, 10, 9] 24) = 4 := by
  refine node p03142 p40213 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 11] 16), (.live [5, 3, 11] 16), (.live [6, 3, 11] 16), (.live [7, 3, 11] 16), (.live [8, 3, 11] 16), (.live [9, 3, 11] 16), (.live [10, 3, 11, 9] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_4 (join5 p03142p40213q1n12d1m16u1_4 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3_11 (join5 p03142p40213q1n12d1m16u5_3_11 (join5 p03142p40213q1n12d1m16u6_3_11 (join5 p03142p40213q1n12d1m16u7_3_11 (join5 p03142p40213q1n12d1m16u8_3_11 (join5 p03142p40213q1n12d1m16u9_3_11 (join5 p03142p40213q1n12d1m16u10_3_11_9 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u5_4_11 : value p03142 p40213 1 12 1 (.live [5, 4, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u6_4_11 : value p03142 p40213 1 12 1 (.live [6, 4, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_4_11 : value p03142 p40213 1 12 1 (.live [7, 4, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_4_11 : value p03142 p40213 1 12 1 (.live [8, 4, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_4_11 : value p03142 p40213 1 12 1 (.live [9, 4, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_4_11_9 : value p03142 p40213 1 12 1 (.live [10, 4, 11, 9] 16) = 5 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u4_10_9 : value p03142 p40213 1 11 2 (.live [4, 10, 9] 24) = 5 := by
  refine node p03142 p40213 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 11] 16), (.live [6, 4, 11] 16), (.live [7, 4, 11] 16), (.live [8, 4, 11] 16), (.live [9, 4, 11] 16), (.live [10, 4, 11, 9] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_5 (join5 p03142p40213q1n12d1m16u1_5 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4_11 (join5 p03142p40213q1n12d1m16u6_4_11 (join5 p03142p40213q1n12d1m16u7_4_11 (join5 p03142p40213q1n12d1m16u8_4_11 (join5 p03142p40213q1n12d1m16u9_4_11 (join5 p03142p40213q1n12d1m16u10_4_11_9 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u6_5_11 : value p03142 p40213 1 12 1 (.live [6, 5, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_5_11 : value p03142 p40213 1 12 1 (.live [7, 5, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_5_11 : value p03142 p40213 1 12 1 (.live [8, 5, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_5_11 : value p03142 p40213 1 12 1 (.live [9, 5, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_5_11_9 : value p03142 p40213 1 12 1 (.live [10, 5, 11, 9] 16) = 6 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u5_10_9 : value p03142 p40213 1 11 2 (.live [5, 10, 9] 24) = 6 := by
  refine node p03142 p40213 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5, 11] 16), (.live [7, 5, 11] 16), (.live [8, 5, 11] 16), (.live [9, 5, 11] 16), (.live [10, 5, 11, 9] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_6 (join5 p03142p40213q1n12d1m16u1_6 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5_11 (join5 p03142p40213q1n12d1m16u7_5_11 (join5 p03142p40213q1n12d1m16u8_5_11 (join5 p03142p40213q1n12d1m16u9_5_11 (join5 p03142p40213q1n12d1m16u10_5_11_9 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u7_6_11 : value p03142 p40213 1 12 1 (.live [7, 6, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_6_11 : value p03142 p40213 1 12 1 (.live [8, 6, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_6_11 : value p03142 p40213 1 12 1 (.live [9, 6, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_6_11_9 : value p03142 p40213 1 12 1 (.live [10, 6, 11, 9] 16) = 7 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u6_10_9 : value p03142 p40213 1 11 2 (.live [6, 10, 9] 24) = 7 := by
  refine node p03142 p40213 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6, 11] 16), (.live [8, 6, 11] 16), (.live [9, 6, 11] 16), (.live [10, 6, 11, 9] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_7 (join5 p03142p40213q1n12d1m16u1_7 (join5 p03142p40213q1n12d1m16u2_7 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6_11 (join5 p03142p40213q1n12d1m16u8_6_11 (join5 p03142p40213q1n12d1m16u9_6_11 (join5 p03142p40213q1n12d1m16u10_6_11_9 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u8_7_11 : value p03142 p40213 1 12 1 (.live [8, 7, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_7_11 : value p03142 p40213 1 12 1 (.live [9, 7, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_7_11_9 : value p03142 p40213 1 12 1 (.live [10, 7, 11, 9] 16) = 8 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u7_10_9 : value p03142 p40213 1 11 2 (.live [7, 10, 9] 24) = 8 := by
  refine node p03142 p40213 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7, 11] 16), (.live [9, 7, 11] 16), (.live [10, 7, 11, 9] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_8 (join5 p03142p40213q1n12d1m16u1_8 (join5 p03142p40213q1n12d1m16u2_8 (join5 p03142p40213q1n12d1m16u3_8 (join5 p03142p40213q1n12d1m16u4_8 (join5 p03142p40213q1n12d1m16u5_8 (join5 p03142p40213q1n12d1m16u6_8 (join5 p03142p40213q1n12d1m16u7_8 (join5 p03142p40213q1n12d1m16u8_7_11 (join5 p03142p40213q1n12d1m16u9_7_11 (join5 p03142p40213q1n12d1m16u10_7_11_9 (join5 p03142p40213q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u9_8_11 : value p03142 p40213 1 12 1 (.live [9, 8, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_8_11_9 : value p03142 p40213 1 12 1 (.live [10, 8, 11, 9] 16) = 9 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u8_10_9 : value p03142 p40213 1 11 2 (.live [8, 10, 9] 24) = 9 := by
  refine node p03142 p40213 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8, 11] 16), (.live [10, 8, 11, 9] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_9 (join5 p03142p40213q1n12d1m16u1_9 (join5 p03142p40213q1n12d1m16u2_9 (join5 p03142p40213q1n12d1m16u3_9 (join5 p03142p40213q1n12d1m16u4_9 (join5 p03142p40213q1n12d1m16u5_9 (join5 p03142p40213q1n12d1m16u6_9 (join5 p03142p40213q1n12d1m16u7_9 (join5 p03142p40213q1n12d1m16u8_9 (join5 p03142p40213q1n12d1m16u9_8_11 (join5 p03142p40213q1n12d1m16u10_8_11_9 (join5 p03142p40213q1n12d1m16u11_8 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u0_10 : value p03142 p40213 1 12 1 (.live [0, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u10_9_11 : value p03142 p40213 1 12 1 (.live [10, 9, 11] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u9_10 : value p03142 p40213 1 11 2 (.live [9, 10] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9, 11] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_10 (join5 p03142p40213q1n12d1m16u1_10 (join5 p03142p40213q1n12d1m16u2_10 (join5 p03142p40213q1n12d1m16u3_10 (join5 p03142p40213q1n12d1m16u4_10 (join5 p03142p40213q1n12d1m16u5_10 (join5 p03142p40213q1n12d1m16u6_10 (join5 p03142p40213q1n12d1m16u7_10 (join5 p03142p40213q1n12d1m16u8_10 (join5 p03142p40213q1n12d1m16u9_10 (join5 p03142p40213q1n12d1m16u10_9_11 (join5 p03142p40213q1n12d1m16u11_9 doneSum5))))))))))))
theorem p03142p40213q1n12d1m16u0_11_10 : value p03142 p40213 1 12 1 (.live [0, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u1_11_10 : value p03142 p40213 1 12 1 (.live [1, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u2_11_10 : value p03142 p40213 1 12 1 (.live [2, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u3_11_10 : value p03142 p40213 1 12 1 (.live [3, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u4_11_10 : value p03142 p40213 1 12 1 (.live [4, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u5_11_10 : value p03142 p40213 1 12 1 (.live [5, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u6_11_10 : value p03142 p40213 1 12 1 (.live [6, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u7_11_10 : value p03142 p40213 1 12 1 (.live [7, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u8_11_10 : value p03142 p40213 1 12 1 (.live [8, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n12d1m16u9_11_10 : value p03142 p40213 1 12 1 (.live [9, 11, 10] 16) = 0 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u10_9 : value p03142 p40213 1 11 2 (.live [10, 9] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 11, 10] 16), (.live [1, 11, 10] 16), (.live [2, 11, 10] 16), (.live [3, 11, 10] 16), (.live [4, 11, 10] 16), (.live [5, 11, 10] 16), (.live [6, 11, 10] 16), (.live [7, 11, 10] 16), (.live [8, 11, 10] 16), (.live [9, 11, 10] 16), (.live [10, 11] 16), (.live [11, 10] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_11_10 (join5 p03142p40213q1n12d1m16u1_11_10 (join5 p03142p40213q1n12d1m16u2_11_10 (join5 p03142p40213q1n12d1m16u3_11_10 (join5 p03142p40213q1n12d1m16u4_11_10 (join5 p03142p40213q1n12d1m16u5_11_10 (join5 p03142p40213q1n12d1m16u6_11_10 (join5 p03142p40213q1n12d1m16u7_11_10 (join5 p03142p40213q1n12d1m16u8_11_10 (join5 p03142p40213q1n12d1m16u9_11_10 (join5 p03142p40213q1n12d1m16u10_11 (join5 p03142p40213q1n12d1m16u11_10 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u9_8 : value p03142 p40213 1 10 3 (.live [9, 8] 28) = 45 := by
  refine node p03142 p40213 (states := [(.live [0, 10, 9] 24), (.live [1, 10, 9] 24), (.live [2, 10, 9] 24), (.live [3, 10, 9] 24), (.live [4, 10, 9] 24), (.live [5, 10, 9] 24), (.live [6, 10, 9] 24), (.live [7, 10, 9] 24), (.live [8, 10, 9] 24), (.live [9, 10] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_10_9 (join5 p03142p40213q1n11d2m24u1_10_9 (join5 p03142p40213q1n11d2m24u2_10_9 (join5 p03142p40213q1n11d2m24u3_10_9 (join5 p03142p40213q1n11d2m24u4_10_9 (join5 p03142p40213q1n11d2m24u5_10_9 (join5 p03142p40213q1n11d2m24u6_10_9 (join5 p03142p40213q1n11d2m24u7_10_9 (join5 p03142p40213q1n11d2m24u8_10_9 (join5 p03142p40213q1n11d2m24u9_10 (join5 p03142p40213q1n11d2m24u10_9 doneSum5)))))))))))
theorem p03142p40213q1n9d4m30u8_0 : value p03142 p40213 1 9 4 (.live [8, 0] 30) = 306 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 1] 28), (.live [1, 9] 28), (.live [2, 9] 28), (.live [3, 9] 28), (.live [4, 9] 28), (.live [5, 9] 28), (.live [6, 9] 28), (.live [7, 9] 28), (.live [8, 9] 28), (.live [9, 8] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m28u0_9_1 (join5 p03142p40213q1n10d3m28u1_9 (join5 p03142p40213q1n10d3m28u2_9 (join5 p03142p40213q1n10d3m28u3_9 (join5 p03142p40213q1n10d3m28u4_9 (join5 p03142p40213q1n10d3m28u5_9 (join5 p03142p40213q1n10d3m28u6_9 (join5 p03142p40213q1n10d3m28u7_9 (join5 p03142p40213q1n10d3m28u8_9 (join5 p03142p40213q1n10d3m28u9_8 doneSum5))))))))))
theorem p03142p40213q1n8d5m15u0_2_1_7 : value p03142 p40213 1 8 5 (.live [0, 2, 1, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_2 : value p03142 p40213 1 8 5 (.live [1, 2] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_1 : value p03142 p40213 1 8 5 (.live [2, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_1 : value p03142 p40213 1 8 5 (.live [3, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_1 : value p03142 p40213 1 8 5 (.live [4, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_1 : value p03142 p40213 1 8 5 (.live [5, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_1 : value p03142 p40213 1 8 5 (.live [6, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u7_1 : value p03142 p40213 1 8 5 (.live [7, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u1_0_6 : value p03142 p40213 1 7 6 (.live [1, 0, 6] 7) = 1218666 := by
  refine node p03142 p40213 (states := [(.live [0, 2, 1, 7] 15), (.live [1, 2] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_2_1_7 (join5 p03142p40213q1n8d5m15u1_2 (join5 p03142p40213q1n8d5m15u2_1 (join5 p03142p40213q1n8d5m15u3_1 (join5 p03142p40213q1n8d5m15u4_1 (join5 p03142p40213q1n8d5m15u5_1 (join5 p03142p40213q1n8d5m15u6_1 (join5 p03142p40213q1n8d5m15u7_1 doneSum5))))))))
theorem p03142p40213q1n11d2m16u0_1 : value p03142 p40213 1 11 2 (.live [0, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_0_2 : value p03142 p40213 1 11 2 (.live [1, 0, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_0 : value p03142 p40213 1 11 2 (.live [2, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_0 : value p03142 p40213 1 11 2 (.live [3, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_0 : value p03142 p40213 1 11 2 (.live [4, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_0 : value p03142 p40213 1 11 2 (.live [5, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_0 : value p03142 p40213 1 11 2 (.live [6, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_0 : value p03142 p40213 1 11 2 (.live [7, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_0 : value p03142 p40213 1 11 2 (.live [8, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_0 : value p03142 p40213 1 11 2 (.live [9, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_0 : value p03142 p40213 1 11 2 (.live [10, 0] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u0_1 : value p03142 p40213 1 10 3 (.live [0, 1] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 16), (.live [1, 0, 2] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_1 (join5 p03142p40213q1n11d2m16u1_0_2 (join5 p03142p40213q1n11d2m16u2_0 (join5 p03142p40213q1n11d2m16u3_0 (join5 p03142p40213q1n11d2m16u4_0 (join5 p03142p40213q1n11d2m16u5_0 (join5 p03142p40213q1n11d2m16u6_0 (join5 p03142p40213q1n11d2m16u7_0 (join5 p03142p40213q1n11d2m16u8_0 (join5 p03142p40213q1n11d2m16u9_0 (join5 p03142p40213q1n11d2m16u10_0 doneSum5)))))))))))
theorem p03142p40213q1n12d1m1u4_0 : value p03142 p40213 1 12 1 (.live [4, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [4, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u5_0 : value p03142 p40213 1 12 1 (.live [5, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [5, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u6_0 : value p03142 p40213 1 12 1 (.live [6, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [6, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u7_0 : value p03142 p40213 1 12 1 (.live [7, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [7, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u8_0 : value p03142 p40213 1 12 1 (.live [8, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [8, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u9_0 : value p03142 p40213 1 12 1 (.live [9, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [9, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u10_0 : value p03142 p40213 1 12 1 (.live [10, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [10, 0] (by decide +kernel)
theorem p03142p40213q1n12d1m1u11_0 : value p03142 p40213 1 12 1 (.live [11, 0] 1) = 13 :=
  forced_value p03142 p40213 1 12 1 1 [11, 0] (by decide +kernel)
theorem p03142p40213q1n11d2m16u0_2_1_3 : value p03142 p40213 1 11 2 (.live [0, 2, 1, 3] 16) = 104 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1), (.live [9, 0] 1), (.live [10, 0] 1), (.live [11, 0] 1)]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 p03142p40213q1n12d1m1u4_0 (join5 p03142p40213q1n12d1m1u5_0 (join5 p03142p40213q1n12d1m1u6_0 (join5 p03142p40213q1n12d1m1u7_0 (join5 p03142p40213q1n12d1m1u8_0 (join5 p03142p40213q1n12d1m1u9_0 (join5 p03142p40213q1n12d1m1u10_0 (join5 p03142p40213q1n12d1m1u11_0 doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_2 : value p03142 p40213 1 11 2 (.live [1, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_1 : value p03142 p40213 1 11 2 (.live [2, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_1 : value p03142 p40213 1 11 2 (.live [3, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_1 : value p03142 p40213 1 11 2 (.live [4, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_1 : value p03142 p40213 1 11 2 (.live [5, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_1 : value p03142 p40213 1 11 2 (.live [6, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_1 : value p03142 p40213 1 11 2 (.live [7, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_1 : value p03142 p40213 1 11 2 (.live [8, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_1 : value p03142 p40213 1 11 2 (.live [9, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_1 : value p03142 p40213 1 11 2 (.live [10, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u1_0_2 : value p03142 p40213 1 10 3 (.live [1, 0, 2] 24) = 104 := by
  refine node p03142 p40213 (states := [(.live [0, 2, 1, 3] 16), (.live [1, 2] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_2_1_3 (join5 p03142p40213q1n11d2m16u1_2 (join5 p03142p40213q1n11d2m16u2_1 (join5 p03142p40213q1n11d2m16u3_1 (join5 p03142p40213q1n11d2m16u4_1 (join5 p03142p40213q1n11d2m16u5_1 (join5 p03142p40213q1n11d2m16u6_1 (join5 p03142p40213q1n11d2m16u7_1 (join5 p03142p40213q1n11d2m16u8_1 (join5 p03142p40213q1n11d2m16u9_1 (join5 p03142p40213q1n11d2m16u10_1 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_3_1 : value p03142 p40213 1 11 2 (.live [0, 3, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_3 : value p03142 p40213 1 11 2 (.live [1, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_3 : value p03142 p40213 1 11 2 (.live [2, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_2 : value p03142 p40213 1 11 2 (.live [3, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_2 : value p03142 p40213 1 11 2 (.live [4, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_2 : value p03142 p40213 1 11 2 (.live [5, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_2 : value p03142 p40213 1 11 2 (.live [6, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_2 : value p03142 p40213 1 11 2 (.live [7, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_2 : value p03142 p40213 1 11 2 (.live [8, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_2 : value p03142 p40213 1 11 2 (.live [9, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_2 : value p03142 p40213 1 11 2 (.live [10, 2] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u2_0 : value p03142 p40213 1 10 3 (.live [2, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 3, 1] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_3_1 (join5 p03142p40213q1n11d2m16u1_3 (join5 p03142p40213q1n11d2m16u2_3 (join5 p03142p40213q1n11d2m16u3_2 (join5 p03142p40213q1n11d2m16u4_2 (join5 p03142p40213q1n11d2m16u5_2 (join5 p03142p40213q1n11d2m16u6_2 (join5 p03142p40213q1n11d2m16u7_2 (join5 p03142p40213q1n11d2m16u8_2 (join5 p03142p40213q1n11d2m16u9_2 (join5 p03142p40213q1n11d2m16u10_2 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_4_1 : value p03142 p40213 1 11 2 (.live [0, 4, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_4 : value p03142 p40213 1 11 2 (.live [1, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_4 : value p03142 p40213 1 11 2 (.live [2, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_4 : value p03142 p40213 1 11 2 (.live [3, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_3 : value p03142 p40213 1 11 2 (.live [4, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_3 : value p03142 p40213 1 11 2 (.live [5, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_3 : value p03142 p40213 1 11 2 (.live [6, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_3 : value p03142 p40213 1 11 2 (.live [7, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_3 : value p03142 p40213 1 11 2 (.live [8, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_3 : value p03142 p40213 1 11 2 (.live [9, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_3 : value p03142 p40213 1 11 2 (.live [10, 3] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u3_0 : value p03142 p40213 1 10 3 (.live [3, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_4_1 (join5 p03142p40213q1n11d2m16u1_4 (join5 p03142p40213q1n11d2m16u2_4 (join5 p03142p40213q1n11d2m16u3_4 (join5 p03142p40213q1n11d2m16u4_3 (join5 p03142p40213q1n11d2m16u5_3 (join5 p03142p40213q1n11d2m16u6_3 (join5 p03142p40213q1n11d2m16u7_3 (join5 p03142p40213q1n11d2m16u8_3 (join5 p03142p40213q1n11d2m16u9_3 (join5 p03142p40213q1n11d2m16u10_3 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_5_1 : value p03142 p40213 1 11 2 (.live [0, 5, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_5 : value p03142 p40213 1 11 2 (.live [1, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_5 : value p03142 p40213 1 11 2 (.live [2, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_5 : value p03142 p40213 1 11 2 (.live [3, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_5 : value p03142 p40213 1 11 2 (.live [4, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_4 : value p03142 p40213 1 11 2 (.live [5, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_4 : value p03142 p40213 1 11 2 (.live [6, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_4 : value p03142 p40213 1 11 2 (.live [7, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_4 : value p03142 p40213 1 11 2 (.live [8, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_4 : value p03142 p40213 1 11 2 (.live [9, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_4 : value p03142 p40213 1 11 2 (.live [10, 4] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u4_0 : value p03142 p40213 1 10 3 (.live [4, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_5_1 (join5 p03142p40213q1n11d2m16u1_5 (join5 p03142p40213q1n11d2m16u2_5 (join5 p03142p40213q1n11d2m16u3_5 (join5 p03142p40213q1n11d2m16u4_5 (join5 p03142p40213q1n11d2m16u5_4 (join5 p03142p40213q1n11d2m16u6_4 (join5 p03142p40213q1n11d2m16u7_4 (join5 p03142p40213q1n11d2m16u8_4 (join5 p03142p40213q1n11d2m16u9_4 (join5 p03142p40213q1n11d2m16u10_4 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_6_1 : value p03142 p40213 1 11 2 (.live [0, 6, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_6 : value p03142 p40213 1 11 2 (.live [1, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_6 : value p03142 p40213 1 11 2 (.live [2, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_6 : value p03142 p40213 1 11 2 (.live [3, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_6 : value p03142 p40213 1 11 2 (.live [4, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_6 : value p03142 p40213 1 11 2 (.live [5, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_5 : value p03142 p40213 1 11 2 (.live [6, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_5 : value p03142 p40213 1 11 2 (.live [7, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_5 : value p03142 p40213 1 11 2 (.live [8, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_5 : value p03142 p40213 1 11 2 (.live [9, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_5 : value p03142 p40213 1 11 2 (.live [10, 5] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u5_0 : value p03142 p40213 1 10 3 (.live [5, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_6_1 (join5 p03142p40213q1n11d2m16u1_6 (join5 p03142p40213q1n11d2m16u2_6 (join5 p03142p40213q1n11d2m16u3_6 (join5 p03142p40213q1n11d2m16u4_6 (join5 p03142p40213q1n11d2m16u5_6 (join5 p03142p40213q1n11d2m16u6_5 (join5 p03142p40213q1n11d2m16u7_5 (join5 p03142p40213q1n11d2m16u8_5 (join5 p03142p40213q1n11d2m16u9_5 (join5 p03142p40213q1n11d2m16u10_5 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_7_1 : value p03142 p40213 1 11 2 (.live [0, 7, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_7 : value p03142 p40213 1 11 2 (.live [1, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_7 : value p03142 p40213 1 11 2 (.live [2, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_7 : value p03142 p40213 1 11 2 (.live [3, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_7 : value p03142 p40213 1 11 2 (.live [4, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_7 : value p03142 p40213 1 11 2 (.live [5, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_7 : value p03142 p40213 1 11 2 (.live [6, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_6 : value p03142 p40213 1 11 2 (.live [7, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_6 : value p03142 p40213 1 11 2 (.live [8, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_6 : value p03142 p40213 1 11 2 (.live [9, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_6 : value p03142 p40213 1 11 2 (.live [10, 6] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u6_0 : value p03142 p40213 1 10 3 (.live [6, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 1] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_7_1 (join5 p03142p40213q1n11d2m16u1_7 (join5 p03142p40213q1n11d2m16u2_7 (join5 p03142p40213q1n11d2m16u3_7 (join5 p03142p40213q1n11d2m16u4_7 (join5 p03142p40213q1n11d2m16u5_7 (join5 p03142p40213q1n11d2m16u6_7 (join5 p03142p40213q1n11d2m16u7_6 (join5 p03142p40213q1n11d2m16u8_6 (join5 p03142p40213q1n11d2m16u9_6 (join5 p03142p40213q1n11d2m16u10_6 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_8_1 : value p03142 p40213 1 11 2 (.live [0, 8, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_8 : value p03142 p40213 1 11 2 (.live [1, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_8 : value p03142 p40213 1 11 2 (.live [2, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_8 : value p03142 p40213 1 11 2 (.live [3, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u4_8 : value p03142 p40213 1 11 2 (.live [4, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u5_8 : value p03142 p40213 1 11 2 (.live [5, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u6_8 : value p03142 p40213 1 11 2 (.live [6, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u7_8 : value p03142 p40213 1 11 2 (.live [7, 8] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u8_7 : value p03142 p40213 1 11 2 (.live [8, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u9_7 : value p03142 p40213 1 11 2 (.live [9, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u10_7 : value p03142 p40213 1 11 2 (.live [10, 7] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n10d3m24u7_0 : value p03142 p40213 1 10 3 (.live [7, 0] 24) = 0 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 1] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_8_1 (join5 p03142p40213q1n11d2m16u1_8 (join5 p03142p40213q1n11d2m16u2_8 (join5 p03142p40213q1n11d2m16u3_8 (join5 p03142p40213q1n11d2m16u4_8 (join5 p03142p40213q1n11d2m16u5_8 (join5 p03142p40213q1n11d2m16u6_8 (join5 p03142p40213q1n11d2m16u7_8 (join5 p03142p40213q1n11d2m16u8_7 (join5 p03142p40213q1n11d2m16u9_7 (join5 p03142p40213q1n11d2m16u10_7 doneSum5)))))))))))
theorem p03142p40213q1n11d2m16u0_9_1 : value p03142 p40213 1 11 2 (.live [0, 9, 1] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u1_9 : value p03142 p40213 1 11 2 (.live [1, 9] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u2_9 : value p03142 p40213 1 11 2 (.live [2, 9] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
theorem p03142p40213q1n11d2m16u3_9 : value p03142 p40213 1 11 2 (.live [3, 9] 16) = 0 := by
  refine node p03142 p40213 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) (join5 (dead p03142 p40213 1 12 1) doneSum5))))))))))))
end Races.Cert
