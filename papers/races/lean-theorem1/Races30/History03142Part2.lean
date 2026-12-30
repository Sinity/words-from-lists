import Races30.History03142Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p01324q1n9d3m16u6_8_7 : value p03142 p01324 1 9 3 (.live [6, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) (join5 (dead p03142 p01324 1 10 2) doneSum5))))))))))
theorem p03142p01324q1n8d4m8u7_6 : value p03142 p01324 1 8 4 (.live [7, 6] 8) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 7] 16), (.live [1, 8, 7] 16), (.live [2, 8, 7] 16), (.live [3, 8, 7] 16), (.live [4, 8, 7] 16), (.live [5, 8, 7] 16), (.live [6, 8, 7] 16), (.live [7, 8] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m16u0_8_7 (join5 p03142p01324q1n9d3m16u1_8_7 (join5 p03142p01324q1n9d3m16u2_8_7 (join5 p03142p01324q1n9d3m16u3_8_7 (join5 p03142p01324q1n9d3m16u4_8_7 (join5 p03142p01324q1n9d3m16u5_8_7 (join5 p03142p01324q1n9d3m16u6_8_7 (join5 p03142p01324q1n9d3m16u7_8 (join5 p03142p01324q1n9d3m16u8_7 doneSum5)))))))))
theorem p03142p01324q1n7d5m4u6_0 : value p03142 p01324 1 7 5 (.live [6, 0] 4) = 792 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 1] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m8u0_7_1 (join5 p03142p01324q1n8d4m8u1_7 (join5 p03142p01324q1n8d4m8u2_7 (join5 p03142p01324q1n8d4m8u3_7 (join5 p03142p01324q1n8d4m8u4_7 (join5 p03142p01324q1n8d4m8u5_7 (join5 p03142p01324q1n8d4m8u6_7 (join5 p03142p01324q1n8d4m8u7_6 doneSum5))))))))
theorem p03142p01324q1n6d6m2u0_1 : value p03142 p01324 1 6 6 (.live [0, 1] 2) = 2904 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 4), (.live [1, 0, 2] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n7d5m4u0_1 (join5 p03142p01324q1n7d5m4u1_0_2 (join5 p03142p01324q1n7d5m4u2_0 (join5 p03142p01324q1n7d5m4u3_0 (join5 p03142p01324q1n7d5m4u4_0 (join5 p03142p01324q1n7d5m4u5_0 (join5 p03142p01324q1n7d5m4u6_0 doneSum5)))))))
theorem p03142p01324q1n11d1m16u0_1 : value p03142 p01324 1 11 1 (.live [0, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_0_2 : value p03142 p01324 1 11 1 (.live [1, 0, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_0 : value p03142 p01324 1 11 1 (.live [2, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_0 : value p03142 p01324 1 11 1 (.live [3, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_0 : value p03142 p01324 1 11 1 (.live [4, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_0 : value p03142 p01324 1 11 1 (.live [5, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_0 : value p03142 p01324 1 11 1 (.live [6, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_0 : value p03142 p01324 1 11 1 (.live [7, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_0 : value p03142 p01324 1 11 1 (.live [8, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_0 : value p03142 p01324 1 11 1 (.live [9, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_0 : value p03142 p01324 1 11 1 (.live [10, 0] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u0_1 : value p03142 p01324 1 10 2 (.live [0, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 16), (.live [1, 0, 2] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_1 (join5 p03142p01324q1n11d1m16u1_0_2 (join5 p03142p01324q1n11d1m16u2_0 (join5 p03142p01324q1n11d1m16u3_0 (join5 p03142p01324q1n11d1m16u4_0 (join5 p03142p01324q1n11d1m16u5_0 (join5 p03142p01324q1n11d1m16u6_0 (join5 p03142p01324q1n11d1m16u7_0 (join5 p03142p01324q1n11d1m16u8_0 (join5 p03142p01324q1n11d1m16u9_0 (join5 p03142p01324q1n11d1m16u10_0 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_2_1_3 : value p03142 p01324 1 11 1 (.live [0, 2, 1, 3] 16) = 1 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_2 : value p03142 p01324 1 11 1 (.live [1, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_1 : value p03142 p01324 1 11 1 (.live [2, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_1 : value p03142 p01324 1 11 1 (.live [3, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_1 : value p03142 p01324 1 11 1 (.live [4, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_1 : value p03142 p01324 1 11 1 (.live [5, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_1 : value p03142 p01324 1 11 1 (.live [6, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_1 : value p03142 p01324 1 11 1 (.live [7, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_1 : value p03142 p01324 1 11 1 (.live [8, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_1 : value p03142 p01324 1 11 1 (.live [9, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_1 : value p03142 p01324 1 11 1 (.live [10, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u1_0_2 : value p03142 p01324 1 10 2 (.live [1, 0, 2] 24) = 1 := by
  refine node p03142 p01324 (states := [(.live [0, 2, 1, 3] 16), (.live [1, 2] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_2_1_3 (join5 p03142p01324q1n11d1m16u1_2 (join5 p03142p01324q1n11d1m16u2_1 (join5 p03142p01324q1n11d1m16u3_1 (join5 p03142p01324q1n11d1m16u4_1 (join5 p03142p01324q1n11d1m16u5_1 (join5 p03142p01324q1n11d1m16u6_1 (join5 p03142p01324q1n11d1m16u7_1 (join5 p03142p01324q1n11d1m16u8_1 (join5 p03142p01324q1n11d1m16u9_1 (join5 p03142p01324q1n11d1m16u10_1 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_3_1 : value p03142 p01324 1 11 1 (.live [0, 3, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_3 : value p03142 p01324 1 11 1 (.live [1, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_3 : value p03142 p01324 1 11 1 (.live [2, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_2 : value p03142 p01324 1 11 1 (.live [3, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_2 : value p03142 p01324 1 11 1 (.live [4, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_2 : value p03142 p01324 1 11 1 (.live [5, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_2 : value p03142 p01324 1 11 1 (.live [6, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_2 : value p03142 p01324 1 11 1 (.live [7, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_2 : value p03142 p01324 1 11 1 (.live [8, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_2 : value p03142 p01324 1 11 1 (.live [9, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_2 : value p03142 p01324 1 11 1 (.live [10, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u2_0 : value p03142 p01324 1 10 2 (.live [2, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 1] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_3_1 (join5 p03142p01324q1n11d1m16u1_3 (join5 p03142p01324q1n11d1m16u2_3 (join5 p03142p01324q1n11d1m16u3_2 (join5 p03142p01324q1n11d1m16u4_2 (join5 p03142p01324q1n11d1m16u5_2 (join5 p03142p01324q1n11d1m16u6_2 (join5 p03142p01324q1n11d1m16u7_2 (join5 p03142p01324q1n11d1m16u8_2 (join5 p03142p01324q1n11d1m16u9_2 (join5 p03142p01324q1n11d1m16u10_2 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_4_1 : value p03142 p01324 1 11 1 (.live [0, 4, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_4 : value p03142 p01324 1 11 1 (.live [1, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_4 : value p03142 p01324 1 11 1 (.live [2, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_4 : value p03142 p01324 1 11 1 (.live [3, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_3 : value p03142 p01324 1 11 1 (.live [4, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_3 : value p03142 p01324 1 11 1 (.live [5, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_3 : value p03142 p01324 1 11 1 (.live [6, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_3 : value p03142 p01324 1 11 1 (.live [7, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_3 : value p03142 p01324 1 11 1 (.live [8, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_3 : value p03142 p01324 1 11 1 (.live [9, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_3 : value p03142 p01324 1 11 1 (.live [10, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u3_0 : value p03142 p01324 1 10 2 (.live [3, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 1] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_4_1 (join5 p03142p01324q1n11d1m16u1_4 (join5 p03142p01324q1n11d1m16u2_4 (join5 p03142p01324q1n11d1m16u3_4 (join5 p03142p01324q1n11d1m16u4_3 (join5 p03142p01324q1n11d1m16u5_3 (join5 p03142p01324q1n11d1m16u6_3 (join5 p03142p01324q1n11d1m16u7_3 (join5 p03142p01324q1n11d1m16u8_3 (join5 p03142p01324q1n11d1m16u9_3 (join5 p03142p01324q1n11d1m16u10_3 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_5_1 : value p03142 p01324 1 11 1 (.live [0, 5, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_5 : value p03142 p01324 1 11 1 (.live [1, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_5 : value p03142 p01324 1 11 1 (.live [2, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_5 : value p03142 p01324 1 11 1 (.live [3, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_5 : value p03142 p01324 1 11 1 (.live [4, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_4 : value p03142 p01324 1 11 1 (.live [5, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_4 : value p03142 p01324 1 11 1 (.live [6, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_4 : value p03142 p01324 1 11 1 (.live [7, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_4 : value p03142 p01324 1 11 1 (.live [8, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_4 : value p03142 p01324 1 11 1 (.live [9, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_4 : value p03142 p01324 1 11 1 (.live [10, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u4_0 : value p03142 p01324 1 10 2 (.live [4, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 1] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_5_1 (join5 p03142p01324q1n11d1m16u1_5 (join5 p03142p01324q1n11d1m16u2_5 (join5 p03142p01324q1n11d1m16u3_5 (join5 p03142p01324q1n11d1m16u4_5 (join5 p03142p01324q1n11d1m16u5_4 (join5 p03142p01324q1n11d1m16u6_4 (join5 p03142p01324q1n11d1m16u7_4 (join5 p03142p01324q1n11d1m16u8_4 (join5 p03142p01324q1n11d1m16u9_4 (join5 p03142p01324q1n11d1m16u10_4 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_6_1 : value p03142 p01324 1 11 1 (.live [0, 6, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_6 : value p03142 p01324 1 11 1 (.live [1, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_6 : value p03142 p01324 1 11 1 (.live [2, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_6 : value p03142 p01324 1 11 1 (.live [3, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_6 : value p03142 p01324 1 11 1 (.live [4, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_6 : value p03142 p01324 1 11 1 (.live [5, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_5 : value p03142 p01324 1 11 1 (.live [6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_5 : value p03142 p01324 1 11 1 (.live [7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_5 : value p03142 p01324 1 11 1 (.live [8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_5 : value p03142 p01324 1 11 1 (.live [9, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_5 : value p03142 p01324 1 11 1 (.live [10, 5] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u5_0 : value p03142 p01324 1 10 2 (.live [5, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 1] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_6_1 (join5 p03142p01324q1n11d1m16u1_6 (join5 p03142p01324q1n11d1m16u2_6 (join5 p03142p01324q1n11d1m16u3_6 (join5 p03142p01324q1n11d1m16u4_6 (join5 p03142p01324q1n11d1m16u5_6 (join5 p03142p01324q1n11d1m16u6_5 (join5 p03142p01324q1n11d1m16u7_5 (join5 p03142p01324q1n11d1m16u8_5 (join5 p03142p01324q1n11d1m16u9_5 (join5 p03142p01324q1n11d1m16u10_5 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_7_1 : value p03142 p01324 1 11 1 (.live [0, 7, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_7 : value p03142 p01324 1 11 1 (.live [1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_7 : value p03142 p01324 1 11 1 (.live [2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_7 : value p03142 p01324 1 11 1 (.live [3, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_7 : value p03142 p01324 1 11 1 (.live [4, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_7 : value p03142 p01324 1 11 1 (.live [5, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_7 : value p03142 p01324 1 11 1 (.live [6, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_6 : value p03142 p01324 1 11 1 (.live [7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_6 : value p03142 p01324 1 11 1 (.live [8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_6 : value p03142 p01324 1 11 1 (.live [9, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_6 : value p03142 p01324 1 11 1 (.live [10, 6] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u6_0 : value p03142 p01324 1 10 2 (.live [6, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 1] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_7_1 (join5 p03142p01324q1n11d1m16u1_7 (join5 p03142p01324q1n11d1m16u2_7 (join5 p03142p01324q1n11d1m16u3_7 (join5 p03142p01324q1n11d1m16u4_7 (join5 p03142p01324q1n11d1m16u5_7 (join5 p03142p01324q1n11d1m16u6_7 (join5 p03142p01324q1n11d1m16u7_6 (join5 p03142p01324q1n11d1m16u8_6 (join5 p03142p01324q1n11d1m16u9_6 (join5 p03142p01324q1n11d1m16u10_6 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_8_1 : value p03142 p01324 1 11 1 (.live [0, 8, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_8 : value p03142 p01324 1 11 1 (.live [1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_8 : value p03142 p01324 1 11 1 (.live [2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_8 : value p03142 p01324 1 11 1 (.live [3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_8 : value p03142 p01324 1 11 1 (.live [4, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_8 : value p03142 p01324 1 11 1 (.live [5, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_8 : value p03142 p01324 1 11 1 (.live [6, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_8 : value p03142 p01324 1 11 1 (.live [7, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_7 : value p03142 p01324 1 11 1 (.live [8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_7 : value p03142 p01324 1 11 1 (.live [9, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_7 : value p03142 p01324 1 11 1 (.live [10, 7] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u7_0 : value p03142 p01324 1 10 2 (.live [7, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 1] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_8_1 (join5 p03142p01324q1n11d1m16u1_8 (join5 p03142p01324q1n11d1m16u2_8 (join5 p03142p01324q1n11d1m16u3_8 (join5 p03142p01324q1n11d1m16u4_8 (join5 p03142p01324q1n11d1m16u5_8 (join5 p03142p01324q1n11d1m16u6_8 (join5 p03142p01324q1n11d1m16u7_8 (join5 p03142p01324q1n11d1m16u8_7 (join5 p03142p01324q1n11d1m16u9_7 (join5 p03142p01324q1n11d1m16u10_7 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_9_1 : value p03142 p01324 1 11 1 (.live [0, 9, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_9 : value p03142 p01324 1 11 1 (.live [1, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_9 : value p03142 p01324 1 11 1 (.live [2, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_9 : value p03142 p01324 1 11 1 (.live [3, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_9 : value p03142 p01324 1 11 1 (.live [4, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_9 : value p03142 p01324 1 11 1 (.live [5, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_9 : value p03142 p01324 1 11 1 (.live [6, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_9 : value p03142 p01324 1 11 1 (.live [7, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_9 : value p03142 p01324 1 11 1 (.live [8, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_8 : value p03142 p01324 1 11 1 (.live [9, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_8 : value p03142 p01324 1 11 1 (.live [10, 8] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u8_0 : value p03142 p01324 1 10 2 (.live [8, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 9, 1] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_9_1 (join5 p03142p01324q1n11d1m16u1_9 (join5 p03142p01324q1n11d1m16u2_9 (join5 p03142p01324q1n11d1m16u3_9 (join5 p03142p01324q1n11d1m16u4_9 (join5 p03142p01324q1n11d1m16u5_9 (join5 p03142p01324q1n11d1m16u6_9 (join5 p03142p01324q1n11d1m16u7_9 (join5 p03142p01324q1n11d1m16u8_9 (join5 p03142p01324q1n11d1m16u9_8 (join5 p03142p01324q1n11d1m16u10_8 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_10_1 : value p03142 p01324 1 11 1 (.live [0, 10, 1] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_10 : value p03142 p01324 1 11 1 (.live [1, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_10 : value p03142 p01324 1 11 1 (.live [2, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_10 : value p03142 p01324 1 11 1 (.live [3, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u4_10 : value p03142 p01324 1 11 1 (.live [4, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u5_10 : value p03142 p01324 1 11 1 (.live [5, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u6_10 : value p03142 p01324 1 11 1 (.live [6, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u7_10 : value p03142 p01324 1 11 1 (.live [7, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u8_10 : value p03142 p01324 1 11 1 (.live [8, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u9_10 : value p03142 p01324 1 11 1 (.live [9, 10] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u10_9 : value p03142 p01324 1 11 1 (.live [10, 9] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u9_0 : value p03142 p01324 1 10 2 (.live [9, 0] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 10, 1] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_10_1 (join5 p03142p01324q1n11d1m16u1_10 (join5 p03142p01324q1n11d1m16u2_10 (join5 p03142p01324q1n11d1m16u3_10 (join5 p03142p01324q1n11d1m16u4_10 (join5 p03142p01324q1n11d1m16u5_10 (join5 p03142p01324q1n11d1m16u6_10 (join5 p03142p01324q1n11d1m16u7_10 (join5 p03142p01324q1n11d1m16u8_10 (join5 p03142p01324q1n11d1m16u9_10 (join5 p03142p01324q1n11d1m16u10_9 doneSum5)))))))))))
theorem p03142p01324q1n9d3m28u0_1 : value p03142 p01324 1 9 3 (.live [0, 1] 28) = 1 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 24), (.live [1, 0, 2] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m24u0_1 (join5 p03142p01324q1n10d2m24u1_0_2 (join5 p03142p01324q1n10d2m24u2_0 (join5 p03142p01324q1n10d2m24u3_0 (join5 p03142p01324q1n10d2m24u4_0 (join5 p03142p01324q1n10d2m24u5_0 (join5 p03142p01324q1n10d2m24u6_0 (join5 p03142p01324q1n10d2m24u7_0 (join5 p03142p01324q1n10d2m24u8_0 (join5 p03142p01324q1n10d2m24u9_0 doneSum5))))))))))
theorem p03142p01324q1n11d1m17u0_1 : value p03142 p01324 1 11 1 (.live [0, 1] 17) = 12 :=
  forced_value p03142 p01324 1 11 1 17 [0, 1] (by decide +kernel)
theorem p03142p01324q1n11d1m16u1_0_3 : value p03142 p01324 1 11 1 (.live [1, 0, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_0_3_1 : value p03142 p01324 1 11 1 (.live [2, 0, 3, 1] 16) = 1 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u0_2_1_3 : value p03142 p01324 1 10 2 (.live [0, 2, 1, 3] 24) = 13 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 17), (.live [1, 0, 3] 16), (.live [2, 0, 3, 1] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m17u0_1 (join5 p03142p01324q1n11d1m16u1_0_3 (join5 p03142p01324q1n11d1m16u2_0_3_1 (join5 p03142p01324q1n11d1m16u3_0 (join5 p03142p01324q1n11d1m16u4_0 (join5 p03142p01324q1n11d1m16u5_0 (join5 p03142p01324q1n11d1m16u6_0 (join5 p03142p01324q1n11d1m16u7_0 (join5 p03142p01324q1n11d1m16u8_0 (join5 p03142p01324q1n11d1m16u9_0 (join5 p03142p01324q1n11d1m16u10_0 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_2 : value p03142 p01324 1 11 1 (.live [0, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_1_3 : value p03142 p01324 1 11 1 (.live [2, 1, 3] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u1_2 : value p03142 p01324 1 10 2 (.live [1, 2] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 3] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_2 (join5 p03142p01324q1n11d1m16u1_2 (join5 p03142p01324q1n11d1m16u2_1_3 (join5 p03142p01324q1n11d1m16u3_1 (join5 p03142p01324q1n11d1m16u4_1 (join5 p03142p01324q1n11d1m16u5_1 (join5 p03142p01324q1n11d1m16u6_1 (join5 p03142p01324q1n11d1m16u7_1 (join5 p03142p01324q1n11d1m16u8_1 (join5 p03142p01324q1n11d1m16u9_1 (join5 p03142p01324q1n11d1m16u10_1 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_3_2 : value p03142 p01324 1 11 1 (.live [0, 3, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_3_2 : value p03142 p01324 1 11 1 (.live [1, 3, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u2_1 : value p03142 p01324 1 10 2 (.live [2, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 2] 16), (.live [1, 3, 2] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_3_2 (join5 p03142p01324q1n11d1m16u1_3_2 (join5 p03142p01324q1n11d1m16u2_3 (join5 p03142p01324q1n11d1m16u3_2 (join5 p03142p01324q1n11d1m16u4_2 (join5 p03142p01324q1n11d1m16u5_2 (join5 p03142p01324q1n11d1m16u6_2 (join5 p03142p01324q1n11d1m16u7_2 (join5 p03142p01324q1n11d1m16u8_2 (join5 p03142p01324q1n11d1m16u9_2 (join5 p03142p01324q1n11d1m16u10_2 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_4_2 : value p03142 p01324 1 11 1 (.live [0, 4, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_4_2 : value p03142 p01324 1 11 1 (.live [1, 4, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u3_1 : value p03142 p01324 1 10 2 (.live [3, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 2] 16), (.live [1, 4, 2] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_4_2 (join5 p03142p01324q1n11d1m16u1_4_2 (join5 p03142p01324q1n11d1m16u2_4 (join5 p03142p01324q1n11d1m16u3_4 (join5 p03142p01324q1n11d1m16u4_3 (join5 p03142p01324q1n11d1m16u5_3 (join5 p03142p01324q1n11d1m16u6_3 (join5 p03142p01324q1n11d1m16u7_3 (join5 p03142p01324q1n11d1m16u8_3 (join5 p03142p01324q1n11d1m16u9_3 (join5 p03142p01324q1n11d1m16u10_3 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_5_2 : value p03142 p01324 1 11 1 (.live [0, 5, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_5_2 : value p03142 p01324 1 11 1 (.live [1, 5, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u4_1 : value p03142 p01324 1 10 2 (.live [4, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 2] 16), (.live [1, 5, 2] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_5_2 (join5 p03142p01324q1n11d1m16u1_5_2 (join5 p03142p01324q1n11d1m16u2_5 (join5 p03142p01324q1n11d1m16u3_5 (join5 p03142p01324q1n11d1m16u4_5 (join5 p03142p01324q1n11d1m16u5_4 (join5 p03142p01324q1n11d1m16u6_4 (join5 p03142p01324q1n11d1m16u7_4 (join5 p03142p01324q1n11d1m16u8_4 (join5 p03142p01324q1n11d1m16u9_4 (join5 p03142p01324q1n11d1m16u10_4 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_6_2 : value p03142 p01324 1 11 1 (.live [0, 6, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_6_2 : value p03142 p01324 1 11 1 (.live [1, 6, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u5_1 : value p03142 p01324 1 10 2 (.live [5, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 2] 16), (.live [1, 6, 2] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_6_2 (join5 p03142p01324q1n11d1m16u1_6_2 (join5 p03142p01324q1n11d1m16u2_6 (join5 p03142p01324q1n11d1m16u3_6 (join5 p03142p01324q1n11d1m16u4_6 (join5 p03142p01324q1n11d1m16u5_6 (join5 p03142p01324q1n11d1m16u6_5 (join5 p03142p01324q1n11d1m16u7_5 (join5 p03142p01324q1n11d1m16u8_5 (join5 p03142p01324q1n11d1m16u9_5 (join5 p03142p01324q1n11d1m16u10_5 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_7_2 : value p03142 p01324 1 11 1 (.live [0, 7, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_7_2 : value p03142 p01324 1 11 1 (.live [1, 7, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u6_1 : value p03142 p01324 1 10 2 (.live [6, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 2] 16), (.live [1, 7, 2] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_7_2 (join5 p03142p01324q1n11d1m16u1_7_2 (join5 p03142p01324q1n11d1m16u2_7 (join5 p03142p01324q1n11d1m16u3_7 (join5 p03142p01324q1n11d1m16u4_7 (join5 p03142p01324q1n11d1m16u5_7 (join5 p03142p01324q1n11d1m16u6_7 (join5 p03142p01324q1n11d1m16u7_6 (join5 p03142p01324q1n11d1m16u8_6 (join5 p03142p01324q1n11d1m16u9_6 (join5 p03142p01324q1n11d1m16u10_6 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_8_2 : value p03142 p01324 1 11 1 (.live [0, 8, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_8_2 : value p03142 p01324 1 11 1 (.live [1, 8, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u7_1 : value p03142 p01324 1 10 2 (.live [7, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 2] 16), (.live [1, 8, 2] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_8_2 (join5 p03142p01324q1n11d1m16u1_8_2 (join5 p03142p01324q1n11d1m16u2_8 (join5 p03142p01324q1n11d1m16u3_8 (join5 p03142p01324q1n11d1m16u4_8 (join5 p03142p01324q1n11d1m16u5_8 (join5 p03142p01324q1n11d1m16u6_8 (join5 p03142p01324q1n11d1m16u7_8 (join5 p03142p01324q1n11d1m16u8_7 (join5 p03142p01324q1n11d1m16u9_7 (join5 p03142p01324q1n11d1m16u10_7 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_9_2 : value p03142 p01324 1 11 1 (.live [0, 9, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_9_2 : value p03142 p01324 1 11 1 (.live [1, 9, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u8_1 : value p03142 p01324 1 10 2 (.live [8, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 9, 2] 16), (.live [1, 9, 2] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_9_2 (join5 p03142p01324q1n11d1m16u1_9_2 (join5 p03142p01324q1n11d1m16u2_9 (join5 p03142p01324q1n11d1m16u3_9 (join5 p03142p01324q1n11d1m16u4_9 (join5 p03142p01324q1n11d1m16u5_9 (join5 p03142p01324q1n11d1m16u6_9 (join5 p03142p01324q1n11d1m16u7_9 (join5 p03142p01324q1n11d1m16u8_9 (join5 p03142p01324q1n11d1m16u9_8 (join5 p03142p01324q1n11d1m16u10_8 doneSum5)))))))))))
theorem p03142p01324q1n11d1m16u0_10_2 : value p03142 p01324 1 11 1 (.live [0, 10, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u1_10_2 : value p03142 p01324 1 11 1 (.live [1, 10, 2] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n10d2m24u9_1 : value p03142 p01324 1 10 2 (.live [9, 1] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 10, 2] 16), (.live [1, 10, 2] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m16u0_10_2 (join5 p03142p01324q1n11d1m16u1_10_2 (join5 p03142p01324q1n11d1m16u2_10 (join5 p03142p01324q1n11d1m16u3_10 (join5 p03142p01324q1n11d1m16u4_10 (join5 p03142p01324q1n11d1m16u5_10 (join5 p03142p01324q1n11d1m16u6_10 (join5 p03142p01324q1n11d1m16u7_10 (join5 p03142p01324q1n11d1m16u8_10 (join5 p03142p01324q1n11d1m16u9_10 (join5 p03142p01324q1n11d1m16u10_9 doneSum5)))))))))))
theorem p03142p01324q1n9d3m28u1_0_2 : value p03142 p01324 1 9 3 (.live [1, 0, 2] 28) = 13 := by
  refine node p03142 p01324 (states := [(.live [0, 2, 1, 3] 24), (.live [1, 2] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m24u0_2_1_3 (join5 p03142p01324q1n10d2m24u1_2 (join5 p03142p01324q1n10d2m24u2_1 (join5 p03142p01324q1n10d2m24u3_1 (join5 p03142p01324q1n10d2m24u4_1 (join5 p03142p01324q1n10d2m24u5_1 (join5 p03142p01324q1n10d2m24u6_1 (join5 p03142p01324q1n10d2m24u7_1 (join5 p03142p01324q1n10d2m24u8_1 (join5 p03142p01324q1n10d2m24u9_1 doneSum5))))))))))
theorem p03142p01324q1n11d1m16u1_0_4 : value p03142 p01324 1 11 1 (.live [1, 0, 4] 16) = 0 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u2_0_4_1 : value p03142 p01324 1 11 1 (.live [2, 0, 4, 1] 16) = 1 := by
  decide +kernel
theorem p03142p01324q1n11d1m16u3_0_4_1 : value p03142 p01324 1 11 1 (.live [3, 0, 4, 1] 16) = 1 := by
  decide +kernel
end Races.Cert
