import Races30.History03142Part32
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p30214q1n8d5m15u0_5_4_6 : value p03142 p30214 1 8 5 (.live [0, 5, 4, 6] 15) = 137715 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 30), .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 p03142p30214q1n9d4m30u6_0 (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u1_5_4_6 : value p03142 p30214 1 8 5 (.live [1, 5, 4, 6] 15) = 137808 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 30), .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 p03142p30214q1n9d4m30u6_1 (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u2_5_4_6 : value p03142 p30214 1 8 5 (.live [2, 5, 4, 6] 15) = 137910 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 30), .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 p03142p30214q1n9d4m30u6_2 (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n12d1m16u0_5_1_9 : value p03142 p30214 1 12 1 (.live [0, 5, 1, 9] 16) = 4 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_0_8 : value p03142 p30214 1 11 2 (.live [4, 0, 8] 24) = 4 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1, 9] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_1_9 (join5 p03142p30214q1n12d1m16u1_5 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u5_0_8_4 : value p03142 p30214 1 11 2 (.live [5, 0, 8, 4] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 1, 9] 17), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_6_1_9 (join5 p03142p30214q1n12d1m16u1_6 (join5 p03142p30214q1n12d1m16u2_6 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u6_0_8_4 : value p03142 p30214 1 11 2 (.live [6, 0, 8, 4] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 1, 9] 17), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_7_1_9 (join5 p03142p30214q1n12d1m16u1_7 (join5 p03142p30214q1n12d1m16u2_7 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u7_0_8_4 : value p03142 p30214 1 11 2 (.live [7, 0, 8, 4] 24) = 13 := by
  refine node p03142 p30214 (states := [(.live [0, 8, 1, 9] 17), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_8_1_9 (join5 p03142p30214q1n12d1m16u1_8 (join5 p03142p30214q1n12d1m16u2_8 (join5 p03142p30214q1n12d1m16u3_8 (join5 p03142p30214q1n12d1m16u4_8 (join5 p03142p30214q1n12d1m16u5_8 (join5 p03142p30214q1n12d1m16u6_8 (join5 p03142p30214q1n12d1m16u7_8 (join5 p03142p30214q1n12d1m16u8_7 (join5 p03142p30214q1n12d1m16u9_7 (join5 p03142p30214q1n12d1m16u10_7 (join5 p03142p30214q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u0_7_4 : value p03142 p30214 1 10 3 (.live [0, 7, 4] 28) = 61 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 24), (.live [1, 0, 8] 24), (.live [2, 0, 8] 24), (.live [3, 0, 8] 24), (.live [4, 0, 8] 24), (.live [5, 0, 8, 4] 24), (.live [6, 0, 8, 4] 24), (.live [7, 0, 8, 4] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_1 (join5 p03142p30214q1n11d2m24u1_0_8 (join5 p03142p30214q1n11d2m24u2_0_8 (join5 p03142p30214q1n11d2m24u3_0_8 (join5 p03142p30214q1n11d2m24u4_0_8 (join5 p03142p30214q1n11d2m24u5_0_8_4 (join5 p03142p30214q1n11d2m24u6_0_8_4 (join5 p03142p30214q1n11d2m24u7_0_8_4 (join5 p03142p30214q1n11d2m24u8_0 (join5 p03142p30214q1n11d2m24u9_0 (join5 p03142p30214q1n11d2m24u10_0 doneSum5)))))))))))
theorem p03142p30214q1n11d2m24u5_1_8_4 : value p03142 p30214 1 11 2 (.live [5, 1, 8, 4] 24) = 26 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 2, 9] 17), (.live [1, 6, 2, 9] 17), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_6_2_9 (join5 p03142p30214q1n12d1m17u1_6_2_9 (join5 p03142p30214q1n12d1m16u2_6 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u6_1_8_4 : value p03142 p30214 1 11 2 (.live [6, 1, 8, 4] 24) = 26 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 2, 9] 17), (.live [1, 7, 2, 9] 17), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_7_2_9 (join5 p03142p30214q1n12d1m17u1_7_2_9 (join5 p03142p30214q1n12d1m16u2_7 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u7_1_8_4 : value p03142 p30214 1 11 2 (.live [7, 1, 8, 4] 24) = 26 := by
  refine node p03142 p30214 (states := [(.live [0, 8, 2, 9] 17), (.live [1, 8, 2, 9] 17), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_8_2_9 (join5 p03142p30214q1n12d1m17u1_8_2_9 (join5 p03142p30214q1n12d1m16u2_8 (join5 p03142p30214q1n12d1m16u3_8 (join5 p03142p30214q1n12d1m16u4_8 (join5 p03142p30214q1n12d1m16u5_8 (join5 p03142p30214q1n12d1m16u6_8 (join5 p03142p30214q1n12d1m16u7_8 (join5 p03142p30214q1n12d1m16u8_7 (join5 p03142p30214q1n12d1m16u9_7 (join5 p03142p30214q1n12d1m16u10_7 (join5 p03142p30214q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u1_7_4 : value p03142 p30214 1 10 3 (.live [1, 7, 4] 28) = 108 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 24), (.live [1, 2] 24), (.live [2, 1, 8] 24), (.live [3, 1, 8] 24), (.live [4, 1, 8] 24), (.live [5, 1, 8, 4] 24), (.live [6, 1, 8, 4] 24), (.live [7, 1, 8, 4] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_2 (join5 p03142p30214q1n11d2m24u1_2 (join5 p03142p30214q1n11d2m24u2_1_8 (join5 p03142p30214q1n11d2m24u3_1_8 (join5 p03142p30214q1n11d2m24u4_1_8 (join5 p03142p30214q1n11d2m24u5_1_8_4 (join5 p03142p30214q1n11d2m24u6_1_8_4 (join5 p03142p30214q1n11d2m24u7_1_8_4 (join5 p03142p30214q1n11d2m24u8_1 (join5 p03142p30214q1n11d2m24u9_1 (join5 p03142p30214q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p30214q1n11d2m24u5_2_8_4 : value p03142 p30214 1 11 2 (.live [5, 2, 8, 4] 24) = 39 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 3, 9] 17), (.live [1, 6, 3, 9] 17), (.live [2, 6, 3, 9] 17), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_6_3_9 (join5 p03142p30214q1n12d1m17u1_6_3_9 (join5 p03142p30214q1n12d1m17u2_6_3_9 (join5 p03142p30214q1n12d1m16u3_6 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u6_2_8_4 : value p03142 p30214 1 11 2 (.live [6, 2, 8, 4] 24) = 39 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 3, 9] 17), (.live [1, 7, 3, 9] 17), (.live [2, 7, 3, 9] 17), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_7_3_9 (join5 p03142p30214q1n12d1m17u1_7_3_9 (join5 p03142p30214q1n12d1m17u2_7_3_9 (join5 p03142p30214q1n12d1m16u3_7 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n11d2m24u7_2_8_4 : value p03142 p30214 1 11 2 (.live [7, 2, 8, 4] 24) = 39 := by
  refine node p03142 p30214 (states := [(.live [0, 8, 3, 9] 17), (.live [1, 8, 3, 9] 17), (.live [2, 8, 3, 9] 17), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_8_3_9 (join5 p03142p30214q1n12d1m17u1_8_3_9 (join5 p03142p30214q1n12d1m17u2_8_3_9 (join5 p03142p30214q1n12d1m16u3_8 (join5 p03142p30214q1n12d1m16u4_8 (join5 p03142p30214q1n12d1m16u5_8 (join5 p03142p30214q1n12d1m16u6_8 (join5 p03142p30214q1n12d1m16u7_8 (join5 p03142p30214q1n12d1m16u8_7 (join5 p03142p30214q1n12d1m16u9_7 (join5 p03142p30214q1n12d1m16u10_7 (join5 p03142p30214q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u2_7_4 : value p03142 p30214 1 10 3 (.live [2, 7, 4] 28) = 144 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 24), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2, 8] 24), (.live [4, 2, 8] 24), (.live [5, 2, 8, 4] 24), (.live [6, 2, 8, 4] 24), (.live [7, 2, 8, 4] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_3 (join5 p03142p30214q1n11d2m24u1_3 (join5 p03142p30214q1n11d2m24u2_3 (join5 p03142p30214q1n11d2m24u3_2_8 (join5 p03142p30214q1n11d2m24u4_2_8 (join5 p03142p30214q1n11d2m24u5_2_8_4 (join5 p03142p30214q1n11d2m24u6_2_8_4 (join5 p03142p30214q1n11d2m24u7_2_8_4 (join5 p03142p30214q1n11d2m24u8_2 (join5 p03142p30214q1n11d2m24u9_2 (join5 p03142p30214q1n11d2m24u10_2 doneSum5)))))))))))
theorem p03142p30214q1n12d1m17u0_6_4_9 : value p03142 p30214 1 12 1 (.live [0, 6, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 6, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u1_6_4_9 : value p03142 p30214 1 12 1 (.live [1, 6, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [1, 6, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u2_6_4_9 : value p03142 p30214 1 12 1 (.live [2, 6, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [2, 6, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u3_6_4_9 : value p03142 p30214 1 12 1 (.live [3, 6, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [3, 6, 4, 9] (by decide +kernel)
theorem p03142p30214q1n11d2m24u5_3_8_4 : value p03142 p30214 1 11 2 (.live [5, 3, 8, 4] 24) = 52 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 4, 9] 17), (.live [1, 6, 4, 9] 17), (.live [2, 6, 4, 9] 17), (.live [3, 6, 4, 9] 17), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_6_4_9 (join5 p03142p30214q1n12d1m17u1_6_4_9 (join5 p03142p30214q1n12d1m17u2_6_4_9 (join5 p03142p30214q1n12d1m17u3_6_4_9 (join5 p03142p30214q1n12d1m16u4_6 (join5 p03142p30214q1n12d1m16u5_6 (join5 p03142p30214q1n12d1m16u6_5 (join5 p03142p30214q1n12d1m16u7_5 (join5 p03142p30214q1n12d1m16u8_5 (join5 p03142p30214q1n12d1m16u9_5 (join5 p03142p30214q1n12d1m16u10_5 (join5 p03142p30214q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_7_4_9 : value p03142 p30214 1 12 1 (.live [0, 7, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 7, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u1_7_4_9 : value p03142 p30214 1 12 1 (.live [1, 7, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [1, 7, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u2_7_4_9 : value p03142 p30214 1 12 1 (.live [2, 7, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [2, 7, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u3_7_4_9 : value p03142 p30214 1 12 1 (.live [3, 7, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [3, 7, 4, 9] (by decide +kernel)
theorem p03142p30214q1n11d2m24u6_3_8_4 : value p03142 p30214 1 11 2 (.live [6, 3, 8, 4] 24) = 52 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 4, 9] 17), (.live [1, 7, 4, 9] 17), (.live [2, 7, 4, 9] 17), (.live [3, 7, 4, 9] 17), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_7_4_9 (join5 p03142p30214q1n12d1m17u1_7_4_9 (join5 p03142p30214q1n12d1m17u2_7_4_9 (join5 p03142p30214q1n12d1m17u3_7_4_9 (join5 p03142p30214q1n12d1m16u4_7 (join5 p03142p30214q1n12d1m16u5_7 (join5 p03142p30214q1n12d1m16u6_7 (join5 p03142p30214q1n12d1m16u7_6 (join5 p03142p30214q1n12d1m16u8_6 (join5 p03142p30214q1n12d1m16u9_6 (join5 p03142p30214q1n12d1m16u10_6 (join5 p03142p30214q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p30214q1n12d1m17u0_8_4_9 : value p03142 p30214 1 12 1 (.live [0, 8, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [0, 8, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u1_8_4_9 : value p03142 p30214 1 12 1 (.live [1, 8, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [1, 8, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u2_8_4_9 : value p03142 p30214 1 12 1 (.live [2, 8, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [2, 8, 4, 9] (by decide +kernel)
theorem p03142p30214q1n12d1m17u3_8_4_9 : value p03142 p30214 1 12 1 (.live [3, 8, 4, 9] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [3, 8, 4, 9] (by decide +kernel)
theorem p03142p30214q1n11d2m24u7_3_8_4 : value p03142 p30214 1 11 2 (.live [7, 3, 8, 4] 24) = 52 := by
  refine node p03142 p30214 (states := [(.live [0, 8, 4, 9] 17), (.live [1, 8, 4, 9] 17), (.live [2, 8, 4, 9] 17), (.live [3, 8, 4, 9] 17), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m17u0_8_4_9 (join5 p03142p30214q1n12d1m17u1_8_4_9 (join5 p03142p30214q1n12d1m17u2_8_4_9 (join5 p03142p30214q1n12d1m17u3_8_4_9 (join5 p03142p30214q1n12d1m16u4_8 (join5 p03142p30214q1n12d1m16u5_8 (join5 p03142p30214q1n12d1m16u6_8 (join5 p03142p30214q1n12d1m16u7_8 (join5 p03142p30214q1n12d1m16u8_7 (join5 p03142p30214q1n12d1m16u9_7 (join5 p03142p30214q1n12d1m16u10_7 (join5 p03142p30214q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u3_7_4 : value p03142 p30214 1 10 3 (.live [3, 7, 4] 28) = 172 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3, 8] 24), (.live [5, 3, 8, 4] 24), (.live [6, 3, 8, 4] 24), (.live [7, 3, 8, 4] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_4 (join5 p03142p30214q1n11d2m24u1_4 (join5 p03142p30214q1n11d2m24u2_4 (join5 p03142p30214q1n11d2m24u3_4 (join5 p03142p30214q1n11d2m24u4_3_8 (join5 p03142p30214q1n11d2m24u5_3_8_4 (join5 p03142p30214q1n11d2m24u6_3_8_4 (join5 p03142p30214q1n11d2m24u7_3_8_4 (join5 p03142p30214q1n11d2m24u8_3 (join5 p03142p30214q1n11d2m24u9_3 (join5 p03142p30214q1n11d2m24u10_3 doneSum5)))))))))))
theorem p03142p30214q1n9d4m30u6_3 : value p03142 p30214 1 9 4 (.live [6, 3] 30) = 708 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 4] 28), (.live [1, 7, 4] 28), (.live [2, 7, 4] 28), (.live [3, 7, 4] 28), (.live [4, 7] 28), (.live [5, 7] 28), (.live [6, 7] 28), (.live [7, 6] 28), (.live [8, 6] 28), (.live [9, 6] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n10d3m28u0_7_4 (join5 p03142p30214q1n10d3m28u1_7_4 (join5 p03142p30214q1n10d3m28u2_7_4 (join5 p03142p30214q1n10d3m28u3_7_4 (join5 p03142p30214q1n10d3m28u4_7 (join5 p03142p30214q1n10d3m28u5_7 (join5 p03142p30214q1n10d3m28u6_7 (join5 p03142p30214q1n10d3m28u7_6 (join5 p03142p30214q1n10d3m28u8_6 (join5 p03142p30214q1n10d3m28u9_6 doneSum5))))))))))
theorem p03142p30214q1n8d5m15u3_5_4_6 : value p03142 p30214 1 8 5 (.live [3, 5, 4, 6] 15) = 137988 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 3] 30), .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 p03142p30214q1n9d4m30u6_3 (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n7d6m7u4_3_5 : value p03142 p30214 1 7 6 (.live [4, 3, 5] 7) = 1169181 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 4, 6] 15), (.live [1, 5, 4, 6] 15), (.live [2, 5, 4, 6] 15), (.live [3, 5, 4, 6] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n8d5m15u0_5_4_6 (join5 p03142p30214q1n8d5m15u1_5_4_6 (join5 p03142p30214q1n8d5m15u2_5_4_6 (join5 p03142p30214q1n8d5m15u3_5_4_6 (join5 p03142p30214q1n8d5m15u4_5 (join5 p03142p30214q1n8d5m15u5_4 (join5 p03142p30214q1n8d5m15u6_4 (join5 p03142p30214q1n8d5m15u7_4 doneSum5))))))))
theorem p03142p30214q1n8d5m15u0_6_4 : value p03142 p30214 1 8 5 (.live [0, 6, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u1_6_4 : value p03142 p30214 1 8 5 (.live [1, 6, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u2_6_4 : value p03142 p30214 1 8 5 (.live [2, 6, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u3_6_4 : value p03142 p30214 1 8 5 (.live [3, 6, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n7d6m7u5_3 : value p03142 p30214 1 7 6 (.live [5, 3] 7) = 1235520 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 4] 15), (.live [1, 6, 4] 15), (.live [2, 6, 4] 15), (.live [3, 6, 4] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n8d5m15u0_6_4 (join5 p03142p30214q1n8d5m15u1_6_4 (join5 p03142p30214q1n8d5m15u2_6_4 (join5 p03142p30214q1n8d5m15u3_6_4 (join5 p03142p30214q1n8d5m15u4_6 (join5 p03142p30214q1n8d5m15u5_6 (join5 p03142p30214q1n8d5m15u6_5 (join5 p03142p30214q1n8d5m15u7_5 doneSum5))))))))
theorem p03142p30214q1n8d5m15u0_7_4 : value p03142 p30214 1 8 5 (.live [0, 7, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u1_7_4 : value p03142 p30214 1 8 5 (.live [1, 7, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u2_7_4 : value p03142 p30214 1 8 5 (.live [2, 7, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u3_7_4 : value p03142 p30214 1 8 5 (.live [3, 7, 4] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n7d6m7u6_3 : value p03142 p30214 1 7 6 (.live [6, 3] 7) = 1235520 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 4] 15), (.live [1, 7, 4] 15), (.live [2, 7, 4] 15), (.live [3, 7, 4] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n8d5m15u0_7_4 (join5 p03142p30214q1n8d5m15u1_7_4 (join5 p03142p30214q1n8d5m15u2_7_4 (join5 p03142p30214q1n8d5m15u3_7_4 (join5 p03142p30214q1n8d5m15u4_7 (join5 p03142p30214q1n8d5m15u5_7 (join5 p03142p30214q1n8d5m15u6_7 (join5 p03142p30214q1n8d5m15u7_6 doneSum5))))))))
theorem p03142p30214q1n6d7m3u3_4 : value p03142 p30214 1 6 7 (.live [3, 4] 3) = 8582301 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 5] 7), (.live [5, 3] 7), (.live [6, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n7d6m7u0_4 (join5 p03142p30214q1n7d6m7u1_4 (join5 p03142p30214q1n7d6m7u2_4 (join5 p03142p30214q1n7d6m7u3_4 (join5 p03142p30214q1n7d6m7u4_3_5 (join5 p03142p30214q1n7d6m7u5_3 (join5 p03142p30214q1n7d6m7u6_3 doneSum5)))))))
theorem p03142p30214q1n8d5m15u1_0_6 : value p03142 p30214 1 8 5 (.live [1, 0, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u2_0_6 : value p03142 p30214 1 8 5 (.live [2, 0, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u3_0_6 : value p03142 p30214 1 8 5 (.live [3, 0, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u4_0_6 : value p03142 p30214 1 8 5 (.live [4, 0, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n12d1m16u0_2_1_3 : value p03142 p30214 1 12 1 (.live [0, 2, 1, 3] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_0_2 : value p03142 p30214 1 11 2 (.live [1, 0, 2] 24) = 1 := by
  refine node p03142 p30214 (states := [(.live [0, 2, 1, 3] 16), (.live [1, 2] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2_1_3 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1 (join5 p03142p30214q1n12d1m16u3_1 (join5 p03142p30214q1n12d1m16u4_1 (join5 p03142p30214q1n12d1m16u5_1 (join5 p03142p30214q1n12d1m16u6_1 (join5 p03142p30214q1n12d1m16u7_1 (join5 p03142p30214q1n12d1m16u8_1 (join5 p03142p30214q1n12d1m16u9_1 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_3_1 : value p03142 p30214 1 12 1 (.live [0, 3, 1] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_0 : value p03142 p30214 1 11 2 (.live [2, 0] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 1] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3_1 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2 (join5 p03142p30214q1n12d1m16u4_2 (join5 p03142p30214q1n12d1m16u5_2 (join5 p03142p30214q1n12d1m16u6_2 (join5 p03142p30214q1n12d1m16u7_2 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_4_1 : value p03142 p30214 1 12 1 (.live [0, 4, 1] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_0 : value p03142 p30214 1 11 2 (.live [3, 0] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 1] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4_1 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_5_1 : value p03142 p30214 1 12 1 (.live [0, 5, 1] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_0 : value p03142 p30214 1 11 2 (.live [4, 0] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_1 (join5 p03142p30214q1n12d1m16u1_5 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u0_1 : value p03142 p30214 1 10 3 (.live [0, 1] 28) = 1 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 24), (.live [1, 0, 2] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_1 (join5 p03142p30214q1n11d2m24u1_0_2 (join5 p03142p30214q1n11d2m24u2_0 (join5 p03142p30214q1n11d2m24u3_0 (join5 p03142p30214q1n11d2m24u4_0 (join5 p03142p30214q1n11d2m24u5_0 (join5 p03142p30214q1n11d2m24u6_0 (join5 p03142p30214q1n11d2m24u7_0 (join5 p03142p30214q1n11d2m24u8_0 (join5 p03142p30214q1n11d2m24u9_0 (join5 p03142p30214q1n11d2m24u10_0 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u2_0_3_1 : value p03142 p30214 1 12 1 (.live [2, 0, 3, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m17u3_0 : value p03142 p30214 1 12 1 (.live [3, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [3, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m17u4_0 : value p03142 p30214 1 12 1 (.live [4, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [4, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m17u5_0 : value p03142 p30214 1 12 1 (.live [5, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [5, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m17u6_0 : value p03142 p30214 1 12 1 (.live [6, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [6, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m17u7_0 : value p03142 p30214 1 12 1 (.live [7, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [7, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m17u8_0 : value p03142 p30214 1 12 1 (.live [8, 0] 17) = 13 :=
  forced_value p03142 p30214 1 12 1 17 [8, 0] (by decide +kernel)
theorem p03142p30214q1n11d2m24u0_2_1_8 : value p03142 p30214 1 11 2 (.live [0, 2, 1, 8] 24) = 79 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 3] 16), (.live [2, 0, 3, 1] 16), (.live [3, 0] 17), (.live [4, 0] 17), (.live [5, 0] 17), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_3 (join5 p03142p30214q1n12d1m16u2_0_3_1 (join5 p03142p30214q1n12d1m17u3_0 (join5 p03142p30214q1n12d1m17u4_0 (join5 p03142p30214q1n12d1m17u5_0 (join5 p03142p30214q1n12d1m17u6_0 (join5 p03142p30214q1n12d1m17u7_0 (join5 p03142p30214q1n12d1m17u8_0 (join5 p03142p30214q1n12d1m16u9_0 (join5 p03142p30214q1n12d1m16u10_0 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_3_2 : value p03142 p30214 1 12 1 (.live [0, 3, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_3_2 : value p03142 p30214 1 12 1 (.live [1, 3, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_1 : value p03142 p30214 1 11 2 (.live [2, 1] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 2] 16), (.live [1, 3, 2] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3_2 (join5 p03142p30214q1n12d1m16u1_3_2 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2 (join5 p03142p30214q1n12d1m16u4_2 (join5 p03142p30214q1n12d1m16u5_2 (join5 p03142p30214q1n12d1m16u6_2 (join5 p03142p30214q1n12d1m16u7_2 (join5 p03142p30214q1n12d1m16u8_2 (join5 p03142p30214q1n12d1m16u9_2 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_4_2 : value p03142 p30214 1 12 1 (.live [0, 4, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_4_2 : value p03142 p30214 1 12 1 (.live [1, 4, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_1 : value p03142 p30214 1 11 2 (.live [3, 1] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 2] 16), (.live [1, 4, 2] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4_2 (join5 p03142p30214q1n12d1m16u1_4_2 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_5_2 : value p03142 p30214 1 12 1 (.live [0, 5, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_2 : value p03142 p30214 1 12 1 (.live [1, 5, 2] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_1 : value p03142 p30214 1 11 2 (.live [4, 1] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 2] 16), (.live [1, 5, 2] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_2 (join5 p03142p30214q1n12d1m16u1_5_2 (join5 p03142p30214q1n12d1m16u2_5 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u1_0_7 : value p03142 p30214 1 10 3 (.live [1, 0, 7] 28) = 79 := by
  refine node p03142 p30214 (states := [(.live [0, 2, 1, 8] 24), (.live [1, 2] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_2_1_8 (join5 p03142p30214q1n11d2m24u1_2 (join5 p03142p30214q1n11d2m24u2_1 (join5 p03142p30214q1n11d2m24u3_1 (join5 p03142p30214q1n11d2m24u4_1 (join5 p03142p30214q1n11d2m24u5_1 (join5 p03142p30214q1n11d2m24u6_1 (join5 p03142p30214q1n11d2m24u7_1 (join5 p03142p30214q1n11d2m24u8_1 (join5 p03142p30214q1n11d2m24u9_1 (join5 p03142p30214q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p30214q1n11d2m25u0_3_1_8 : value p03142 p30214 1 11 2 (.live [0, 3, 1, 8] 25) = 156 :=
  forced_value p03142 p30214 1 11 2 25 [0, 3, 1, 8] (by decide +kernel)
theorem p03142p30214q1n12d1m16u0_4_3 : value p03142 p30214 1 12 1 (.live [0, 4, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_4_3 : value p03142 p30214 1 12 1 (.live [1, 4, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_4_3 : value p03142 p30214 1 12 1 (.live [2, 4, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_2 : value p03142 p30214 1 11 2 (.live [3, 2] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 3] 16), (.live [1, 4, 3] 16), (.live [2, 4, 3] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4_3 (join5 p03142p30214q1n12d1m16u1_4_3 (join5 p03142p30214q1n12d1m16u2_4_3 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3 (join5 p03142p30214q1n12d1m16u5_3 (join5 p03142p30214q1n12d1m16u6_3 (join5 p03142p30214q1n12d1m16u7_3 (join5 p03142p30214q1n12d1m16u8_3 (join5 p03142p30214q1n12d1m16u9_3 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u0_5_3 : value p03142 p30214 1 12 1 (.live [0, 5, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_3 : value p03142 p30214 1 12 1 (.live [1, 5, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_5_3 : value p03142 p30214 1 12 1 (.live [2, 5, 3] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_2 : value p03142 p30214 1 11 2 (.live [4, 2] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 3] 16), (.live [1, 5, 3] 16), (.live [2, 5, 3] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_3 (join5 p03142p30214q1n12d1m16u1_5_3 (join5 p03142p30214q1n12d1m16u2_5_3 (join5 p03142p30214q1n12d1m16u3_5 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u2_0_7_1 : value p03142 p30214 1 10 3 (.live [2, 0, 7, 1] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 1, 8] 25), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_3_1_8 (join5 p03142p30214q1n11d2m24u1_3 (join5 p03142p30214q1n11d2m24u2_3 (join5 p03142p30214q1n11d2m24u3_2 (join5 p03142p30214q1n11d2m24u4_2 (join5 p03142p30214q1n11d2m24u5_2 (join5 p03142p30214q1n11d2m24u6_2 (join5 p03142p30214q1n11d2m24u7_2 (join5 p03142p30214q1n11d2m24u8_2 (join5 p03142p30214q1n11d2m24u9_2 (join5 p03142p30214q1n11d2m24u10_2 doneSum5)))))))))))
theorem p03142p30214q1n11d2m25u0_4_1_8 : value p03142 p30214 1 11 2 (.live [0, 4, 1, 8] 25) = 156 :=
  forced_value p03142 p30214 1 11 2 25 [0, 4, 1, 8] (by decide +kernel)
theorem p03142p30214q1n12d1m16u0_5_4 : value p03142 p30214 1 12 1 (.live [0, 5, 4] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u1_5_4 : value p03142 p30214 1 12 1 (.live [1, 5, 4] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u2_5_4 : value p03142 p30214 1 12 1 (.live [2, 5, 4] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_5_4 : value p03142 p30214 1 12 1 (.live [3, 5, 4] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u4_3 : value p03142 p30214 1 11 2 (.live [4, 3] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 4] 16), (.live [1, 5, 4] 16), (.live [2, 5, 4] 16), (.live [3, 5, 4] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_5_4 (join5 p03142p30214q1n12d1m16u1_5_4 (join5 p03142p30214q1n12d1m16u2_5_4 (join5 p03142p30214q1n12d1m16u3_5_4 (join5 p03142p30214q1n12d1m16u4_5 (join5 p03142p30214q1n12d1m16u5_4 (join5 p03142p30214q1n12d1m16u6_4 (join5 p03142p30214q1n12d1m16u7_4 (join5 p03142p30214q1n12d1m16u8_4 (join5 p03142p30214q1n12d1m16u9_4 (join5 p03142p30214q1n12d1m16u10_4 (join5 p03142p30214q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u3_0_7_1 : value p03142 p30214 1 10 3 (.live [3, 0, 7, 1] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 1, 8] 25), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_4_1_8 (join5 p03142p30214q1n11d2m24u1_4 (join5 p03142p30214q1n11d2m24u2_4 (join5 p03142p30214q1n11d2m24u3_4 (join5 p03142p30214q1n11d2m24u4_3 (join5 p03142p30214q1n11d2m24u5_3 (join5 p03142p30214q1n11d2m24u6_3 (join5 p03142p30214q1n11d2m24u7_3 (join5 p03142p30214q1n11d2m24u8_3 (join5 p03142p30214q1n11d2m24u9_3 (join5 p03142p30214q1n11d2m24u10_3 doneSum5)))))))))))
theorem p03142p30214q1n11d2m25u0_5_1_8 : value p03142 p30214 1 11 2 (.live [0, 5, 1, 8] 25) = 156 :=
  forced_value p03142 p30214 1 11 2 25 [0, 5, 1, 8] (by decide +kernel)
theorem p03142p30214q1n10d3m28u4_0_7_1 : value p03142 p30214 1 10 3 (.live [4, 0, 7, 1] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1, 8] 25), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_5_1_8 (join5 p03142p30214q1n11d2m24u1_5 (join5 p03142p30214q1n11d2m24u2_5 (join5 p03142p30214q1n11d2m24u3_5 (join5 p03142p30214q1n11d2m24u4_5 (join5 p03142p30214q1n11d2m24u5_4 (join5 p03142p30214q1n11d2m24u6_4 (join5 p03142p30214q1n11d2m24u7_4 (join5 p03142p30214q1n11d2m24u8_4 (join5 p03142p30214q1n11d2m24u9_4 (join5 p03142p30214q1n11d2m24u10_4 doneSum5)))))))))))
theorem p03142p30214q1n11d2m25u0_6_1_8 : value p03142 p30214 1 11 2 (.live [0, 6, 1, 8] 25) = 156 :=
  forced_value p03142 p30214 1 11 2 25 [0, 6, 1, 8] (by decide +kernel)
theorem p03142p30214q1n10d3m28u5_0_7_1 : value p03142 p30214 1 10 3 (.live [5, 0, 7, 1] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 1, 8] 25), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6] 24), (.live [5, 6] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_6_1_8 (join5 p03142p30214q1n11d2m24u1_6 (join5 p03142p30214q1n11d2m24u2_6 (join5 p03142p30214q1n11d2m24u3_6 (join5 p03142p30214q1n11d2m24u4_6 (join5 p03142p30214q1n11d2m24u5_6 (join5 p03142p30214q1n11d2m24u6_5 (join5 p03142p30214q1n11d2m24u7_5 (join5 p03142p30214q1n11d2m24u8_5 (join5 p03142p30214q1n11d2m24u9_5 (join5 p03142p30214q1n11d2m24u10_5 doneSum5)))))))))))
theorem p03142p30214q1n11d2m25u0_7_1_8 : value p03142 p30214 1 11 2 (.live [0, 7, 1, 8] 25) = 156 :=
  forced_value p03142 p30214 1 11 2 25 [0, 7, 1, 8] (by decide +kernel)
theorem p03142p30214q1n10d3m28u6_0_7_1 : value p03142 p30214 1 10 3 (.live [6, 0, 7, 1] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 1, 8] 25), (.live [1, 7] 24), (.live [2, 7] 24), (.live [3, 7] 24), (.live [4, 7] 24), (.live [5, 7] 24), (.live [6, 7] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_7_1_8 (join5 p03142p30214q1n11d2m24u1_7 (join5 p03142p30214q1n11d2m24u2_7 (join5 p03142p30214q1n11d2m24u3_7 (join5 p03142p30214q1n11d2m24u4_7 (join5 p03142p30214q1n11d2m24u5_7 (join5 p03142p30214q1n11d2m24u6_7 (join5 p03142p30214q1n11d2m24u7_6 (join5 p03142p30214q1n11d2m24u8_6 (join5 p03142p30214q1n11d2m24u9_6 (join5 p03142p30214q1n11d2m24u10_6 doneSum5)))))))))))
theorem p03142p30214q1n10d3m29u7_0 : value p03142 p30214 1 10 3 (.live [7, 0] 29) = 1716 :=
  forced_value p03142 p30214 1 10 3 29 [7, 0] (by decide +kernel)
theorem p03142p30214q1n12d1m16u2_0_10_1 : value p03142 p30214 1 12 1 (.live [2, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_0_10_1 : value p03142 p30214 1 12 1 (.live [3, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u4_0_10_1 : value p03142 p30214 1 12 1 (.live [4, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u5_0_10_1 : value p03142 p30214 1 12 1 (.live [5, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_0_10_1 : value p03142 p30214 1 12 1 (.live [6, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_0_10_1 : value p03142 p30214 1 12 1 (.live [7, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_0_10_1 : value p03142 p30214 1 12 1 (.live [8, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_0_10_1 : value p03142 p30214 1 12 1 (.live [9, 0, 10, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_9_1 : value p03142 p30214 1 11 2 (.live [0, 9, 1] 24) = 8 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 10] 16), (.live [2, 0, 10, 1] 16), (.live [3, 0, 10, 1] 16), (.live [4, 0, 10, 1] 16), (.live [5, 0, 10, 1] 16), (.live [6, 0, 10, 1] 16), (.live [7, 0, 10, 1] 16), (.live [8, 0, 10, 1] 16), (.live [9, 0, 10, 1] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_10 (join5 p03142p30214q1n12d1m16u2_0_10_1 (join5 p03142p30214q1n12d1m16u3_0_10_1 (join5 p03142p30214q1n12d1m16u4_0_10_1 (join5 p03142p30214q1n12d1m16u5_0_10_1 (join5 p03142p30214q1n12d1m16u6_0_10_1 (join5 p03142p30214q1n12d1m16u7_0_10_1 (join5 p03142p30214q1n12d1m16u8_0_10_1 (join5 p03142p30214q1n12d1m16u9_0_10_1 (join5 p03142p30214q1n12d1m16u10_0 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_1_10 : value p03142 p30214 1 12 1 (.live [8, 1, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_1_10 : value p03142 p30214 1 12 1 (.live [9, 1, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_9 : value p03142 p30214 1 11 2 (.live [1, 9] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 10] 16), (.live [3, 1, 10] 16), (.live [4, 1, 10] 16), (.live [5, 1, 10] 16), (.live [6, 1, 10] 16), (.live [7, 1, 10] 16), (.live [8, 1, 10] 16), (.live [9, 1, 10] 16), (.live [10, 1] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_10 (join5 p03142p30214q1n12d1m16u3_1_10 (join5 p03142p30214q1n12d1m16u4_1_10 (join5 p03142p30214q1n12d1m16u5_1_10 (join5 p03142p30214q1n12d1m16u6_1_10 (join5 p03142p30214q1n12d1m16u7_1_10 (join5 p03142p30214q1n12d1m16u8_1_10 (join5 p03142p30214q1n12d1m16u9_1_10 (join5 p03142p30214q1n12d1m16u10_1 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_2_10 : value p03142 p30214 1 12 1 (.live [8, 2, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_2_10 : value p03142 p30214 1 12 1 (.live [9, 2, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_9 : value p03142 p30214 1 11 2 (.live [2, 9] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 10] 16), (.live [4, 2, 10] 16), (.live [5, 2, 10] 16), (.live [6, 2, 10] 16), (.live [7, 2, 10] 16), (.live [8, 2, 10] 16), (.live [9, 2, 10] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_10 (join5 p03142p30214q1n12d1m16u4_2_10 (join5 p03142p30214q1n12d1m16u5_2_10 (join5 p03142p30214q1n12d1m16u6_2_10 (join5 p03142p30214q1n12d1m16u7_2_10 (join5 p03142p30214q1n12d1m16u8_2_10 (join5 p03142p30214q1n12d1m16u9_2_10 (join5 p03142p30214q1n12d1m16u10_2 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_3_10 : value p03142 p30214 1 12 1 (.live [8, 3, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_3_10 : value p03142 p30214 1 12 1 (.live [9, 3, 10] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_9 : value p03142 p30214 1 11 2 (.live [3, 9] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 10] 16), (.live [5, 3, 10] 16), (.live [6, 3, 10] 16), (.live [7, 3, 10] 16), (.live [8, 3, 10] 16), (.live [9, 3, 10] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_10 (join5 p03142p30214q1n12d1m16u5_3_10 (join5 p03142p30214q1n12d1m16u6_3_10 (join5 p03142p30214q1n12d1m16u7_3_10 (join5 p03142p30214q1n12d1m16u8_3_10 (join5 p03142p30214q1n12d1m16u9_3_10 (join5 p03142p30214q1n12d1m16u10_3 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u8_0 : value p03142 p30214 1 10 3 (.live [8, 0] 28) = 8 := by
  refine node p03142 p30214 (states := [(.live [0, 9, 1] 24), (.live [1, 9] 24), (.live [2, 9] 24), (.live [3, 9] 24), (.live [4, 9] 24), (.live [5, 9] 24), (.live [6, 9] 24), (.live [7, 9] 24), (.live [8, 9] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_9_1 (join5 p03142p30214q1n11d2m24u1_9 (join5 p03142p30214q1n11d2m24u2_9 (join5 p03142p30214q1n11d2m24u3_9 (join5 p03142p30214q1n11d2m24u4_9 (join5 p03142p30214q1n11d2m24u5_9 (join5 p03142p30214q1n11d2m24u6_9 (join5 p03142p30214q1n11d2m24u7_9 (join5 p03142p30214q1n11d2m24u8_9 (join5 p03142p30214q1n11d2m24u9_8 (join5 p03142p30214q1n11d2m24u10_8 doneSum5)))))))))))
theorem p03142p30214q1n12d1m16u2_0_11_1 : value p03142 p30214 1 12 1 (.live [2, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_0_11_1 : value p03142 p30214 1 12 1 (.live [3, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u4_0_11_1 : value p03142 p30214 1 12 1 (.live [4, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u5_0_11_1 : value p03142 p30214 1 12 1 (.live [5, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u6_0_11_1 : value p03142 p30214 1 12 1 (.live [6, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u7_0_11_1 : value p03142 p30214 1 12 1 (.live [7, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u8_0_11_1 : value p03142 p30214 1 12 1 (.live [8, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_0_11_1 : value p03142 p30214 1 12 1 (.live [9, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_0_11_1 : value p03142 p30214 1 12 1 (.live [10, 0, 11, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_10_1 : value p03142 p30214 1 11 2 (.live [0, 10, 1] 24) = 9 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 11] 16), (.live [2, 0, 11, 1] 16), (.live [3, 0, 11, 1] 16), (.live [4, 0, 11, 1] 16), (.live [5, 0, 11, 1] 16), (.live [6, 0, 11, 1] 16), (.live [7, 0, 11, 1] 16), (.live [8, 0, 11, 1] 16), (.live [9, 0, 11, 1] 16), (.live [10, 0, 11, 1] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_11 (join5 p03142p30214q1n12d1m16u2_0_11_1 (join5 p03142p30214q1n12d1m16u3_0_11_1 (join5 p03142p30214q1n12d1m16u4_0_11_1 (join5 p03142p30214q1n12d1m16u5_0_11_1 (join5 p03142p30214q1n12d1m16u6_0_11_1 (join5 p03142p30214q1n12d1m16u7_0_11_1 (join5 p03142p30214q1n12d1m16u8_0_11_1 (join5 p03142p30214q1n12d1m16u9_0_11_1 (join5 p03142p30214q1n12d1m16u10_0_11_1 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_1_11 : value p03142 p30214 1 12 1 (.live [8, 1, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_1_11 : value p03142 p30214 1 12 1 (.live [9, 1, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_1_11 : value p03142 p30214 1 12 1 (.live [10, 1, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u1_10 : value p03142 p30214 1 11 2 (.live [1, 10] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 11] 16), (.live [3, 1, 11] 16), (.live [4, 1, 11] 16), (.live [5, 1, 11] 16), (.live [6, 1, 11] 16), (.live [7, 1, 11] 16), (.live [8, 1, 11] 16), (.live [9, 1, 11] 16), (.live [10, 1, 11] 16), (.live [11, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_2 (join5 p03142p30214q1n12d1m16u1_2 (join5 p03142p30214q1n12d1m16u2_1_11 (join5 p03142p30214q1n12d1m16u3_1_11 (join5 p03142p30214q1n12d1m16u4_1_11 (join5 p03142p30214q1n12d1m16u5_1_11 (join5 p03142p30214q1n12d1m16u6_1_11 (join5 p03142p30214q1n12d1m16u7_1_11 (join5 p03142p30214q1n12d1m16u8_1_11 (join5 p03142p30214q1n12d1m16u9_1_11 (join5 p03142p30214q1n12d1m16u10_1_11 (join5 p03142p30214q1n12d1m16u11_1 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_2_11 : value p03142 p30214 1 12 1 (.live [8, 2, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_2_11 : value p03142 p30214 1 12 1 (.live [9, 2, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_2_11 : value p03142 p30214 1 12 1 (.live [10, 2, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u2_10 : value p03142 p30214 1 11 2 (.live [2, 10] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 11] 16), (.live [4, 2, 11] 16), (.live [5, 2, 11] 16), (.live [6, 2, 11] 16), (.live [7, 2, 11] 16), (.live [8, 2, 11] 16), (.live [9, 2, 11] 16), (.live [10, 2, 11] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_3 (join5 p03142p30214q1n12d1m16u1_3 (join5 p03142p30214q1n12d1m16u2_3 (join5 p03142p30214q1n12d1m16u3_2_11 (join5 p03142p30214q1n12d1m16u4_2_11 (join5 p03142p30214q1n12d1m16u5_2_11 (join5 p03142p30214q1n12d1m16u6_2_11 (join5 p03142p30214q1n12d1m16u7_2_11 (join5 p03142p30214q1n12d1m16u8_2_11 (join5 p03142p30214q1n12d1m16u9_2_11 (join5 p03142p30214q1n12d1m16u10_2_11 (join5 p03142p30214q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p30214q1n12d1m16u8_3_11 : value p03142 p30214 1 12 1 (.live [8, 3, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u9_3_11 : value p03142 p30214 1 12 1 (.live [9, 3, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u10_3_11 : value p03142 p30214 1 12 1 (.live [10, 3, 11] 16) = 0 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u3_10 : value p03142 p30214 1 11 2 (.live [3, 10] 24) = 0 := by
  refine node p03142 p30214 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 11] 16), (.live [5, 3, 11] 16), (.live [6, 3, 11] 16), (.live [7, 3, 11] 16), (.live [8, 3, 11] 16), (.live [9, 3, 11] 16), (.live [10, 3, 11] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_4 (join5 p03142p30214q1n12d1m16u1_4 (join5 p03142p30214q1n12d1m16u2_4 (join5 p03142p30214q1n12d1m16u3_4 (join5 p03142p30214q1n12d1m16u4_3_11 (join5 p03142p30214q1n12d1m16u5_3_11 (join5 p03142p30214q1n12d1m16u6_3_11 (join5 p03142p30214q1n12d1m16u7_3_11 (join5 p03142p30214q1n12d1m16u8_3_11 (join5 p03142p30214q1n12d1m16u9_3_11 (join5 p03142p30214q1n12d1m16u10_3_11 (join5 p03142p30214q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u9_0 : value p03142 p30214 1 10 3 (.live [9, 0] 28) = 9 := by
  refine node p03142 p30214 (states := [(.live [0, 10, 1] 24), (.live [1, 10] 24), (.live [2, 10] 24), (.live [3, 10] 24), (.live [4, 10] 24), (.live [5, 10] 24), (.live [6, 10] 24), (.live [7, 10] 24), (.live [8, 10] 24), (.live [9, 10] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_10_1 (join5 p03142p30214q1n11d2m24u1_10 (join5 p03142p30214q1n11d2m24u2_10 (join5 p03142p30214q1n11d2m24u3_10 (join5 p03142p30214q1n11d2m24u4_10 (join5 p03142p30214q1n11d2m24u5_10 (join5 p03142p30214q1n11d2m24u6_10 (join5 p03142p30214q1n11d2m24u7_10 (join5 p03142p30214q1n11d2m24u8_10 (join5 p03142p30214q1n11d2m24u9_10 (join5 p03142p30214q1n11d2m24u10_9 doneSum5)))))))))))
theorem p03142p30214q1n9d4m30u0_6_1_7 : value p03142 p30214 1 9 4 (.live [0, 6, 1, 7] 30) = 2593 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 28), (.live [1, 0, 7] 28), (.live [2, 0, 7, 1] 28), (.live [3, 0, 7, 1] 28), (.live [4, 0, 7, 1] 28), (.live [5, 0, 7, 1] 28), (.live [6, 0, 7, 1] 28), (.live [7, 0] 29), (.live [8, 0] 28), (.live [9, 0] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n10d3m28u0_1 (join5 p03142p30214q1n10d3m28u1_0_7 (join5 p03142p30214q1n10d3m28u2_0_7_1 (join5 p03142p30214q1n10d3m28u3_0_7_1 (join5 p03142p30214q1n10d3m28u4_0_7_1 (join5 p03142p30214q1n10d3m28u5_0_7_1 (join5 p03142p30214q1n10d3m28u6_0_7_1 (join5 p03142p30214q1n10d3m29u7_0 (join5 p03142p30214q1n10d3m28u8_0 (join5 p03142p30214q1n10d3m28u9_0 doneSum5))))))))))
theorem p03142p30214q1n8d5m15u5_0_6_4 : value p03142 p30214 1 8 5 (.live [5, 0, 6, 4] 15) = 139873 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 1, 7] 30), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n9d4m30u0_6_1_7 (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n7d6m7u0_5_4 : value p03142 p30214 1 7 6 (.live [0, 5, 4] 7) = 1220953 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 15), (.live [1, 0, 6] 15), (.live [2, 0, 6] 15), (.live [3, 0, 6] 15), (.live [4, 0, 6] 15), (.live [5, 0, 6, 4] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n8d5m15u0_1 (join5 p03142p30214q1n8d5m15u1_0_6 (join5 p03142p30214q1n8d5m15u2_0_6 (join5 p03142p30214q1n8d5m15u3_0_6 (join5 p03142p30214q1n8d5m15u4_0_6 (join5 p03142p30214q1n8d5m15u5_0_6_4 (join5 p03142p30214q1n8d5m15u6_0 (join5 p03142p30214q1n8d5m15u7_0 doneSum5))))))))
theorem p03142p30214q1n8d5m15u2_1_6 : value p03142 p30214 1 8 5 (.live [2, 1, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u3_1_6 : value p03142 p30214 1 8 5 (.live [3, 1, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n8d5m15u4_1_6 : value p03142 p30214 1 8 5 (.live [4, 1, 6] 15) = 154440 := by
  refine node p03142 p30214 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) (join5 (full p03142 p30214 1 9 4) doneSum5)))))))))
theorem p03142p30214q1n12d1m16u2_0_4_1 : value p03142 p30214 1 12 1 (.live [2, 0, 4, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n12d1m16u3_0_4_1 : value p03142 p30214 1 12 1 (.live [3, 0, 4, 1] 16) = 1 := by
  decide +kernel
theorem p03142p30214q1n11d2m24u0_3_1_8 : value p03142 p30214 1 11 2 (.live [0, 3, 1, 8] 24) = 67 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 16), (.live [1, 0, 4] 16), (.live [2, 0, 4, 1] 16), (.live [3, 0, 4, 1] 16), (.live [4, 0] 17), (.live [5, 0] 17), (.live [6, 0] 17), (.live [7, 0] 17), (.live [8, 0] 17), (.live [9, 0] 16), (.live [10, 0] 16), (.live [11, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n12d1m16u0_1 (join5 p03142p30214q1n12d1m16u1_0_4 (join5 p03142p30214q1n12d1m16u2_0_4_1 (join5 p03142p30214q1n12d1m16u3_0_4_1 (join5 p03142p30214q1n12d1m17u4_0 (join5 p03142p30214q1n12d1m17u5_0 (join5 p03142p30214q1n12d1m17u6_0 (join5 p03142p30214q1n12d1m17u7_0 (join5 p03142p30214q1n12d1m17u8_0 (join5 p03142p30214q1n12d1m16u9_0 (join5 p03142p30214q1n12d1m16u10_0 (join5 p03142p30214q1n12d1m16u11_0 doneSum5))))))))))))
theorem p03142p30214q1n10d3m28u2_0_7 : value p03142 p30214 1 10 3 (.live [2, 0, 7] 28) = 67 := by
  refine node p03142 p30214 (states := [(.live [0, 3, 1, 8] 24), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m24u0_3_1_8 (join5 p03142p30214q1n11d2m24u1_3 (join5 p03142p30214q1n11d2m24u2_3 (join5 p03142p30214q1n11d2m24u3_2 (join5 p03142p30214q1n11d2m24u4_2 (join5 p03142p30214q1n11d2m24u5_2 (join5 p03142p30214q1n11d2m24u6_2 (join5 p03142p30214q1n11d2m24u7_2 (join5 p03142p30214q1n11d2m24u8_2 (join5 p03142p30214q1n11d2m24u9_2 (join5 p03142p30214q1n11d2m24u10_2 doneSum5)))))))))))
theorem p03142p30214q1n10d3m28u3_0_7_2 : value p03142 p30214 1 10 3 (.live [3, 0, 7, 2] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 4, 1, 8] 25), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_4_1_8 (join5 p03142p30214q1n11d2m24u1_4 (join5 p03142p30214q1n11d2m24u2_4 (join5 p03142p30214q1n11d2m24u3_4 (join5 p03142p30214q1n11d2m24u4_3 (join5 p03142p30214q1n11d2m24u5_3 (join5 p03142p30214q1n11d2m24u6_3 (join5 p03142p30214q1n11d2m24u7_3 (join5 p03142p30214q1n11d2m24u8_3 (join5 p03142p30214q1n11d2m24u9_3 (join5 p03142p30214q1n11d2m24u10_3 doneSum5)))))))))))
theorem p03142p30214q1n10d3m28u4_0_7_2 : value p03142 p30214 1 10 3 (.live [4, 0, 7, 2] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 5, 1, 8] 25), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_5_1_8 (join5 p03142p30214q1n11d2m24u1_5 (join5 p03142p30214q1n11d2m24u2_5 (join5 p03142p30214q1n11d2m24u3_5 (join5 p03142p30214q1n11d2m24u4_5 (join5 p03142p30214q1n11d2m24u5_4 (join5 p03142p30214q1n11d2m24u6_4 (join5 p03142p30214q1n11d2m24u7_4 (join5 p03142p30214q1n11d2m24u8_4 (join5 p03142p30214q1n11d2m24u9_4 (join5 p03142p30214q1n11d2m24u10_4 doneSum5)))))))))))
theorem p03142p30214q1n10d3m28u5_0_7_2 : value p03142 p30214 1 10 3 (.live [5, 0, 7, 2] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 6, 1, 8] 25), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6] 24), (.live [5, 6] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_6_1_8 (join5 p03142p30214q1n11d2m24u1_6 (join5 p03142p30214q1n11d2m24u2_6 (join5 p03142p30214q1n11d2m24u3_6 (join5 p03142p30214q1n11d2m24u4_6 (join5 p03142p30214q1n11d2m24u5_6 (join5 p03142p30214q1n11d2m24u6_5 (join5 p03142p30214q1n11d2m24u7_5 (join5 p03142p30214q1n11d2m24u8_5 (join5 p03142p30214q1n11d2m24u9_5 (join5 p03142p30214q1n11d2m24u10_5 doneSum5)))))))))))
theorem p03142p30214q1n10d3m28u6_0_7_2 : value p03142 p30214 1 10 3 (.live [6, 0, 7, 2] 28) = 156 := by
  refine node p03142 p30214 (states := [(.live [0, 7, 1, 8] 25), (.live [1, 7] 24), (.live [2, 7] 24), (.live [3, 7] 24), (.live [4, 7] 24), (.live [5, 7] 24), (.live [6, 7] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n11d2m25u0_7_1_8 (join5 p03142p30214q1n11d2m24u1_7 (join5 p03142p30214q1n11d2m24u2_7 (join5 p03142p30214q1n11d2m24u3_7 (join5 p03142p30214q1n11d2m24u4_7 (join5 p03142p30214q1n11d2m24u5_7 (join5 p03142p30214q1n11d2m24u6_7 (join5 p03142p30214q1n11d2m24u7_6 (join5 p03142p30214q1n11d2m24u8_6 (join5 p03142p30214q1n11d2m24u9_6 (join5 p03142p30214q1n11d2m24u10_6 doneSum5)))))))))))
theorem p03142p30214q1n9d4m30u0_6_2_7 : value p03142 p30214 1 9 4 (.live [0, 6, 2, 7] 30) = 2504 := by
  refine node p03142 p30214 (states := [(.live [0, 1] 28), (.live [1, 0, 7] 28), (.live [2, 0, 7] 28), (.live [3, 0, 7, 2] 28), (.live [4, 0, 7, 2] 28), (.live [5, 0, 7, 2] 28), (.live [6, 0, 7, 2] 28), (.live [7, 0] 29), (.live [8, 0] 28), (.live [9, 0] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p30214q1n10d3m28u0_1 (join5 p03142p30214q1n10d3m28u1_0_7 (join5 p03142p30214q1n10d3m28u2_0_7 (join5 p03142p30214q1n10d3m28u3_0_7_2 (join5 p03142p30214q1n10d3m28u4_0_7_2 (join5 p03142p30214q1n10d3m28u5_0_7_2 (join5 p03142p30214q1n10d3m28u6_0_7_2 (join5 p03142p30214q1n10d3m29u7_0 (join5 p03142p30214q1n10d3m28u8_0 (join5 p03142p30214q1n10d3m28u9_0 doneSum5))))))))))
theorem p03142p30214q1n12d1m16u0_2_1_4 : value p03142 p30214 1 12 1 (.live [0, 2, 1, 4] 16) = 2 := by
  decide +kernel
end Races.Cert
