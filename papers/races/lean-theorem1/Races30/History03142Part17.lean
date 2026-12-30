import Races30.History03142Part16
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p20314q1n9d1m16u0_6_5 : value p03142 p20314 1 9 1 (.live [0, 6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_6_5 : value p03142 p20314 1 9 1 (.live [1, 6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_6_5 : value p03142 p20314 1 9 1 (.live [2, 6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_6_5 : value p03142 p20314 1 9 1 (.live [3, 6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_6_5 : value p03142 p20314 1 9 1 (.live [4, 6, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u5_4 : value p03142 p20314 1 8 2 (.live [5, 4] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 6, 5] 16), (.live [1, 6, 5] 16), (.live [2, 6, 5] 16), (.live [3, 6, 5] 16), (.live [4, 6, 5] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_6_5 (join5 p03142p20314q1n9d1m16u1_6_5 (join5 p03142p20314q1n9d1m16u2_6_5 (join5 p03142p20314q1n9d1m16u3_6_5 (join5 p03142p20314q1n9d1m16u4_6_5 (join5 p03142p20314q1n9d1m16u5_6 (join5 p03142p20314q1n9d1m16u6_5 (join5 p03142p20314q1n9d1m16u7_5 (join5 p03142p20314q1n9d1m16u8_5 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_7_5 : value p03142 p20314 1 9 1 (.live [0, 7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_7_5 : value p03142 p20314 1 9 1 (.live [1, 7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_7_5 : value p03142 p20314 1 9 1 (.live [2, 7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_7_5 : value p03142 p20314 1 9 1 (.live [3, 7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_7_5 : value p03142 p20314 1 9 1 (.live [4, 7, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u6_4 : value p03142 p20314 1 8 2 (.live [6, 4] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 7, 5] 16), (.live [1, 7, 5] 16), (.live [2, 7, 5] 16), (.live [3, 7, 5] 16), (.live [4, 7, 5] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_7_5 (join5 p03142p20314q1n9d1m16u1_7_5 (join5 p03142p20314q1n9d1m16u2_7_5 (join5 p03142p20314q1n9d1m16u3_7_5 (join5 p03142p20314q1n9d1m16u4_7_5 (join5 p03142p20314q1n9d1m16u5_7 (join5 p03142p20314q1n9d1m16u6_7 (join5 p03142p20314q1n9d1m16u7_6 (join5 p03142p20314q1n9d1m16u8_6 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_8_5 : value p03142 p20314 1 9 1 (.live [0, 8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_8_5 : value p03142 p20314 1 9 1 (.live [1, 8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_8_5 : value p03142 p20314 1 9 1 (.live [2, 8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_8_5 : value p03142 p20314 1 9 1 (.live [3, 8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_8_5 : value p03142 p20314 1 9 1 (.live [4, 8, 5] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u7_4 : value p03142 p20314 1 8 2 (.live [7, 4] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 8, 5] 16), (.live [1, 8, 5] 16), (.live [2, 8, 5] 16), (.live [3, 8, 5] 16), (.live [4, 8, 5] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_8_5 (join5 p03142p20314q1n9d1m16u1_8_5 (join5 p03142p20314q1n9d1m16u2_8_5 (join5 p03142p20314q1n9d1m16u3_8_5 (join5 p03142p20314q1n9d1m16u4_8_5 (join5 p03142p20314q1n9d1m16u5_8 (join5 p03142p20314q1n9d1m16u6_8 (join5 p03142p20314q1n9d1m16u7_8 (join5 p03142p20314q1n9d1m16u8_7 doneSum5)))))))))
theorem p03142p20314q1n7d3m4u4_0 : value p03142 p20314 1 7 3 (.live [4, 0] 4) = 4 := by
  refine node p03142 p20314 (states := [(.live [0, 5, 1] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n8d2m8u0_5_1 (join5 p03142p20314q1n8d2m8u1_5 (join5 p03142p20314q1n8d2m8u2_5 (join5 p03142p20314q1n8d2m8u3_5 (join5 p03142p20314q1n8d2m8u4_5 (join5 p03142p20314q1n8d2m8u5_4 (join5 p03142p20314q1n8d2m8u6_4 (join5 p03142p20314q1n8d2m8u7_4 doneSum5))))))))
theorem p03142p20314q1n9d1m16u1_0_7 : value p03142 p20314 1 9 1 (.live [1, 0, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_0_7_1 : value p03142 p20314 1 9 1 (.live [2, 0, 7, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_0_7_1 : value p03142 p20314 1 9 1 (.live [3, 0, 7, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_0_7_1 : value p03142 p20314 1 9 1 (.live [4, 0, 7, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_0_7_1 : value p03142 p20314 1 9 1 (.live [5, 0, 7, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_0_7_1 : value p03142 p20314 1 9 1 (.live [6, 0, 7, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u0_6_1 : value p03142 p20314 1 8 2 (.live [0, 6, 1] 8) = 5 := by
  refine node p03142 p20314 (states := [(.live [0, 1] 16), (.live [1, 0, 7] 16), (.live [2, 0, 7, 1] 16), (.live [3, 0, 7, 1] 16), (.live [4, 0, 7, 1] 16), (.live [5, 0, 7, 1] 16), (.live [6, 0, 7, 1] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_1 (join5 p03142p20314q1n9d1m16u1_0_7 (join5 p03142p20314q1n9d1m16u2_0_7_1 (join5 p03142p20314q1n9d1m16u3_0_7_1 (join5 p03142p20314q1n9d1m16u4_0_7_1 (join5 p03142p20314q1n9d1m16u5_0_7_1 (join5 p03142p20314q1n9d1m16u6_0_7_1 (join5 p03142p20314q1n9d1m16u7_0 (join5 p03142p20314q1n9d1m16u8_0 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u2_1_7 : value p03142 p20314 1 9 1 (.live [2, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_1_7 : value p03142 p20314 1 9 1 (.live [3, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_1_7 : value p03142 p20314 1 9 1 (.live [4, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_1_7 : value p03142 p20314 1 9 1 (.live [5, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_1_7 : value p03142 p20314 1 9 1 (.live [6, 1, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u1_6 : value p03142 p20314 1 8 2 (.live [1, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 7] 16), (.live [3, 1, 7] 16), (.live [4, 1, 7] 16), (.live [5, 1, 7] 16), (.live [6, 1, 7] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_2 (join5 p03142p20314q1n9d1m16u1_2 (join5 p03142p20314q1n9d1m16u2_1_7 (join5 p03142p20314q1n9d1m16u3_1_7 (join5 p03142p20314q1n9d1m16u4_1_7 (join5 p03142p20314q1n9d1m16u5_1_7 (join5 p03142p20314q1n9d1m16u6_1_7 (join5 p03142p20314q1n9d1m16u7_1 (join5 p03142p20314q1n9d1m16u8_1 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u3_2_7 : value p03142 p20314 1 9 1 (.live [3, 2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_2_7 : value p03142 p20314 1 9 1 (.live [4, 2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_2_7 : value p03142 p20314 1 9 1 (.live [5, 2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_2_7 : value p03142 p20314 1 9 1 (.live [6, 2, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u2_6 : value p03142 p20314 1 8 2 (.live [2, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 7] 16), (.live [4, 2, 7] 16), (.live [5, 2, 7] 16), (.live [6, 2, 7] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_3 (join5 p03142p20314q1n9d1m16u1_3 (join5 p03142p20314q1n9d1m16u2_3 (join5 p03142p20314q1n9d1m16u3_2_7 (join5 p03142p20314q1n9d1m16u4_2_7 (join5 p03142p20314q1n9d1m16u5_2_7 (join5 p03142p20314q1n9d1m16u6_2_7 (join5 p03142p20314q1n9d1m16u7_2 (join5 p03142p20314q1n9d1m16u8_2 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u4_3_7 : value p03142 p20314 1 9 1 (.live [4, 3, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_3_7 : value p03142 p20314 1 9 1 (.live [5, 3, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_3_7 : value p03142 p20314 1 9 1 (.live [6, 3, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u3_6 : value p03142 p20314 1 8 2 (.live [3, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 7] 16), (.live [5, 3, 7] 16), (.live [6, 3, 7] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_4 (join5 p03142p20314q1n9d1m16u1_4 (join5 p03142p20314q1n9d1m16u2_4 (join5 p03142p20314q1n9d1m16u3_4 (join5 p03142p20314q1n9d1m16u4_3_7 (join5 p03142p20314q1n9d1m16u5_3_7 (join5 p03142p20314q1n9d1m16u6_3_7 (join5 p03142p20314q1n9d1m16u7_3 (join5 p03142p20314q1n9d1m16u8_3 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u5_4_7 : value p03142 p20314 1 9 1 (.live [5, 4, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_4_7 : value p03142 p20314 1 9 1 (.live [6, 4, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u4_6 : value p03142 p20314 1 8 2 (.live [4, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 7] 16), (.live [6, 4, 7] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_5 (join5 p03142p20314q1n9d1m16u1_5 (join5 p03142p20314q1n9d1m16u2_5 (join5 p03142p20314q1n9d1m16u3_5 (join5 p03142p20314q1n9d1m16u4_5 (join5 p03142p20314q1n9d1m16u5_4_7 (join5 p03142p20314q1n9d1m16u6_4_7 (join5 p03142p20314q1n9d1m16u7_4 (join5 p03142p20314q1n9d1m16u8_4 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_6 : value p03142 p20314 1 9 1 (.live [0, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_5_7 : value p03142 p20314 1 9 1 (.live [6, 5, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u5_6 : value p03142 p20314 1 8 2 (.live [5, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5, 7] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_6 (join5 p03142p20314q1n9d1m16u1_6 (join5 p03142p20314q1n9d1m16u2_6 (join5 p03142p20314q1n9d1m16u3_6 (join5 p03142p20314q1n9d1m16u4_6 (join5 p03142p20314q1n9d1m16u5_6 (join5 p03142p20314q1n9d1m16u6_5_7 (join5 p03142p20314q1n9d1m16u7_5 (join5 p03142p20314q1n9d1m16u8_5 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_7_6 : value p03142 p20314 1 9 1 (.live [0, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_7_6 : value p03142 p20314 1 9 1 (.live [1, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_7_6 : value p03142 p20314 1 9 1 (.live [2, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_7_6 : value p03142 p20314 1 9 1 (.live [3, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_7_6 : value p03142 p20314 1 9 1 (.live [4, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_7_6 : value p03142 p20314 1 9 1 (.live [5, 7, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u6_5 : value p03142 p20314 1 8 2 (.live [6, 5] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 7, 6] 16), (.live [1, 7, 6] 16), (.live [2, 7, 6] 16), (.live [3, 7, 6] 16), (.live [4, 7, 6] 16), (.live [5, 7, 6] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_7_6 (join5 p03142p20314q1n9d1m16u1_7_6 (join5 p03142p20314q1n9d1m16u2_7_6 (join5 p03142p20314q1n9d1m16u3_7_6 (join5 p03142p20314q1n9d1m16u4_7_6 (join5 p03142p20314q1n9d1m16u5_7_6 (join5 p03142p20314q1n9d1m16u6_7 (join5 p03142p20314q1n9d1m16u7_6 (join5 p03142p20314q1n9d1m16u8_6 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_8_6 : value p03142 p20314 1 9 1 (.live [0, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_8_6 : value p03142 p20314 1 9 1 (.live [1, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_8_6 : value p03142 p20314 1 9 1 (.live [2, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_8_6 : value p03142 p20314 1 9 1 (.live [3, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_8_6 : value p03142 p20314 1 9 1 (.live [4, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_8_6 : value p03142 p20314 1 9 1 (.live [5, 8, 6] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u7_5 : value p03142 p20314 1 8 2 (.live [7, 5] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 8, 6] 16), (.live [1, 8, 6] 16), (.live [2, 8, 6] 16), (.live [3, 8, 6] 16), (.live [4, 8, 6] 16), (.live [5, 8, 6] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_8_6 (join5 p03142p20314q1n9d1m16u1_8_6 (join5 p03142p20314q1n9d1m16u2_8_6 (join5 p03142p20314q1n9d1m16u3_8_6 (join5 p03142p20314q1n9d1m16u4_8_6 (join5 p03142p20314q1n9d1m16u5_8_6 (join5 p03142p20314q1n9d1m16u6_8 (join5 p03142p20314q1n9d1m16u7_8 (join5 p03142p20314q1n9d1m16u8_7 doneSum5)))))))))
theorem p03142p20314q1n7d3m4u5_0 : value p03142 p20314 1 7 3 (.live [5, 0] 4) = 5 := by
  refine node p03142 p20314 (states := [(.live [0, 6, 1] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n8d2m8u0_6_1 (join5 p03142p20314q1n8d2m8u1_6 (join5 p03142p20314q1n8d2m8u2_6 (join5 p03142p20314q1n8d2m8u3_6 (join5 p03142p20314q1n8d2m8u4_6 (join5 p03142p20314q1n8d2m8u5_6 (join5 p03142p20314q1n8d2m8u6_5 (join5 p03142p20314q1n8d2m8u7_5 doneSum5))))))))
theorem p03142p20314q1n9d1m16u1_0_8 : value p03142 p20314 1 9 1 (.live [1, 0, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_0_8_1 : value p03142 p20314 1 9 1 (.live [2, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_0_8_1 : value p03142 p20314 1 9 1 (.live [3, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_0_8_1 : value p03142 p20314 1 9 1 (.live [4, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_0_8_1 : value p03142 p20314 1 9 1 (.live [5, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_0_8_1 : value p03142 p20314 1 9 1 (.live [6, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_0_8_1 : value p03142 p20314 1 9 1 (.live [7, 0, 8, 1] 16) = 1 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u0_7_1 : value p03142 p20314 1 8 2 (.live [0, 7, 1] 8) = 6 := by
  refine node p03142 p20314 (states := [(.live [0, 1] 16), (.live [1, 0, 8] 16), (.live [2, 0, 8, 1] 16), (.live [3, 0, 8, 1] 16), (.live [4, 0, 8, 1] 16), (.live [5, 0, 8, 1] 16), (.live [6, 0, 8, 1] 16), (.live [7, 0, 8, 1] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_1 (join5 p03142p20314q1n9d1m16u1_0_8 (join5 p03142p20314q1n9d1m16u2_0_8_1 (join5 p03142p20314q1n9d1m16u3_0_8_1 (join5 p03142p20314q1n9d1m16u4_0_8_1 (join5 p03142p20314q1n9d1m16u5_0_8_1 (join5 p03142p20314q1n9d1m16u6_0_8_1 (join5 p03142p20314q1n9d1m16u7_0_8_1 (join5 p03142p20314q1n9d1m16u8_0 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u2_1_8 : value p03142 p20314 1 9 1 (.live [2, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_1_8 : value p03142 p20314 1 9 1 (.live [3, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_1_8 : value p03142 p20314 1 9 1 (.live [4, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_1_8 : value p03142 p20314 1 9 1 (.live [5, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_1_8 : value p03142 p20314 1 9 1 (.live [6, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_1_8 : value p03142 p20314 1 9 1 (.live [7, 1, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u1_7 : value p03142 p20314 1 8 2 (.live [1, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 8] 16), (.live [3, 1, 8] 16), (.live [4, 1, 8] 16), (.live [5, 1, 8] 16), (.live [6, 1, 8] 16), (.live [7, 1, 8] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_2 (join5 p03142p20314q1n9d1m16u1_2 (join5 p03142p20314q1n9d1m16u2_1_8 (join5 p03142p20314q1n9d1m16u3_1_8 (join5 p03142p20314q1n9d1m16u4_1_8 (join5 p03142p20314q1n9d1m16u5_1_8 (join5 p03142p20314q1n9d1m16u6_1_8 (join5 p03142p20314q1n9d1m16u7_1_8 (join5 p03142p20314q1n9d1m16u8_1 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u3_2_8 : value p03142 p20314 1 9 1 (.live [3, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_2_8 : value p03142 p20314 1 9 1 (.live [4, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_2_8 : value p03142 p20314 1 9 1 (.live [5, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_2_8 : value p03142 p20314 1 9 1 (.live [6, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_2_8 : value p03142 p20314 1 9 1 (.live [7, 2, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u2_7 : value p03142 p20314 1 8 2 (.live [2, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 8] 16), (.live [4, 2, 8] 16), (.live [5, 2, 8] 16), (.live [6, 2, 8] 16), (.live [7, 2, 8] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_3 (join5 p03142p20314q1n9d1m16u1_3 (join5 p03142p20314q1n9d1m16u2_3 (join5 p03142p20314q1n9d1m16u3_2_8 (join5 p03142p20314q1n9d1m16u4_2_8 (join5 p03142p20314q1n9d1m16u5_2_8 (join5 p03142p20314q1n9d1m16u6_2_8 (join5 p03142p20314q1n9d1m16u7_2_8 (join5 p03142p20314q1n9d1m16u8_2 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u4_3_8 : value p03142 p20314 1 9 1 (.live [4, 3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_3_8 : value p03142 p20314 1 9 1 (.live [5, 3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_3_8 : value p03142 p20314 1 9 1 (.live [6, 3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_3_8 : value p03142 p20314 1 9 1 (.live [7, 3, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u3_7 : value p03142 p20314 1 8 2 (.live [3, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 8] 16), (.live [5, 3, 8] 16), (.live [6, 3, 8] 16), (.live [7, 3, 8] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_4 (join5 p03142p20314q1n9d1m16u1_4 (join5 p03142p20314q1n9d1m16u2_4 (join5 p03142p20314q1n9d1m16u3_4 (join5 p03142p20314q1n9d1m16u4_3_8 (join5 p03142p20314q1n9d1m16u5_3_8 (join5 p03142p20314q1n9d1m16u6_3_8 (join5 p03142p20314q1n9d1m16u7_3_8 (join5 p03142p20314q1n9d1m16u8_3 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u5_4_8 : value p03142 p20314 1 9 1 (.live [5, 4, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_4_8 : value p03142 p20314 1 9 1 (.live [6, 4, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_4_8 : value p03142 p20314 1 9 1 (.live [7, 4, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u4_7 : value p03142 p20314 1 8 2 (.live [4, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 8] 16), (.live [6, 4, 8] 16), (.live [7, 4, 8] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_5 (join5 p03142p20314q1n9d1m16u1_5 (join5 p03142p20314q1n9d1m16u2_5 (join5 p03142p20314q1n9d1m16u3_5 (join5 p03142p20314q1n9d1m16u4_5 (join5 p03142p20314q1n9d1m16u5_4_8 (join5 p03142p20314q1n9d1m16u6_4_8 (join5 p03142p20314q1n9d1m16u7_4_8 (join5 p03142p20314q1n9d1m16u8_4 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u6_5_8 : value p03142 p20314 1 9 1 (.live [6, 5, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_5_8 : value p03142 p20314 1 9 1 (.live [7, 5, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u5_7 : value p03142 p20314 1 8 2 (.live [5, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5, 8] 16), (.live [7, 5, 8] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_6 (join5 p03142p20314q1n9d1m16u1_6 (join5 p03142p20314q1n9d1m16u2_6 (join5 p03142p20314q1n9d1m16u3_6 (join5 p03142p20314q1n9d1m16u4_6 (join5 p03142p20314q1n9d1m16u5_6 (join5 p03142p20314q1n9d1m16u6_5_8 (join5 p03142p20314q1n9d1m16u7_5_8 (join5 p03142p20314q1n9d1m16u8_5 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_7 : value p03142 p20314 1 9 1 (.live [0, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u7_6_8 : value p03142 p20314 1 9 1 (.live [7, 6, 8] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u6_7 : value p03142 p20314 1 8 2 (.live [6, 7] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6, 8] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_7 (join5 p03142p20314q1n9d1m16u1_7 (join5 p03142p20314q1n9d1m16u2_7 (join5 p03142p20314q1n9d1m16u3_7 (join5 p03142p20314q1n9d1m16u4_7 (join5 p03142p20314q1n9d1m16u5_7 (join5 p03142p20314q1n9d1m16u6_7 (join5 p03142p20314q1n9d1m16u7_6_8 (join5 p03142p20314q1n9d1m16u8_6 doneSum5)))))))))
theorem p03142p20314q1n9d1m16u0_8_7 : value p03142 p20314 1 9 1 (.live [0, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u1_8_7 : value p03142 p20314 1 9 1 (.live [1, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u2_8_7 : value p03142 p20314 1 9 1 (.live [2, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u3_8_7 : value p03142 p20314 1 9 1 (.live [3, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u4_8_7 : value p03142 p20314 1 9 1 (.live [4, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u5_8_7 : value p03142 p20314 1 9 1 (.live [5, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n9d1m16u6_8_7 : value p03142 p20314 1 9 1 (.live [6, 8, 7] 16) = 0 := by
  decide +kernel
theorem p03142p20314q1n8d2m8u7_6 : value p03142 p20314 1 8 2 (.live [7, 6] 8) = 0 := by
  refine node p03142 p20314 (states := [(.live [0, 8, 7] 16), (.live [1, 8, 7] 16), (.live [2, 8, 7] 16), (.live [3, 8, 7] 16), (.live [4, 8, 7] 16), (.live [5, 8, 7] 16), (.live [6, 8, 7] 16), (.live [7, 8] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n9d1m16u0_8_7 (join5 p03142p20314q1n9d1m16u1_8_7 (join5 p03142p20314q1n9d1m16u2_8_7 (join5 p03142p20314q1n9d1m16u3_8_7 (join5 p03142p20314q1n9d1m16u4_8_7 (join5 p03142p20314q1n9d1m16u5_8_7 (join5 p03142p20314q1n9d1m16u6_8_7 (join5 p03142p20314q1n9d1m16u7_8 (join5 p03142p20314q1n9d1m16u8_7 doneSum5)))))))))
theorem p03142p20314q1n7d3m4u6_0 : value p03142 p20314 1 7 3 (.live [6, 0] 4) = 6 := by
  refine node p03142 p20314 (states := [(.live [0, 7, 1] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n8d2m8u0_7_1 (join5 p03142p20314q1n8d2m8u1_7 (join5 p03142p20314q1n8d2m8u2_7 (join5 p03142p20314q1n8d2m8u3_7 (join5 p03142p20314q1n8d2m8u4_7 (join5 p03142p20314q1n8d2m8u5_7 (join5 p03142p20314q1n8d2m8u6_7 (join5 p03142p20314q1n8d2m8u7_6 doneSum5))))))))
theorem p03142p20314q1n6d4m2u0_3_1_4 : value p03142 p20314 1 6 4 (.live [0, 3, 1, 4] 2) = 22 := by
  refine node p03142 p20314 (states := [(.live [0, 1] 4), (.live [1, 0, 4] 4), (.live [2, 0, 4, 1] 4), (.live [3, 0, 4, 1] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n7d3m4u0_1 (join5 p03142p20314q1n7d3m4u1_0_4 (join5 p03142p20314q1n7d3m4u2_0_4_1 (join5 p03142p20314q1n7d3m4u3_0_4_1 (join5 p03142p20314q1n7d3m4u4_0 (join5 p03142p20314q1n7d3m4u5_0 (join5 p03142p20314q1n7d3m4u6_0 doneSum5)))))))
theorem p03142p20314q1n6d4m3u1_3 : value p03142 p20314 1 6 4 (.live [1, 3] 3) = 5040 :=
  forced_value p03142 p20314 1 6 4 3 [1, 3] (by decide +kernel)
theorem p03142p20314q1n6d4m3u2_3 : value p03142 p20314 1 6 4 (.live [2, 3] 3) = 5040 :=
  forced_value p03142 p20314 1 6 4 3 [2, 3] (by decide +kernel)
theorem p03142p20314q1n6d4m3u3_2 : value p03142 p20314 1 6 4 (.live [3, 2] 3) = 5040 :=
  forced_value p03142 p20314 1 6 4 3 [3, 2] (by decide +kernel)
theorem p03142p20314q1n6d4m3u4_2 : value p03142 p20314 1 6 4 (.live [4, 2] 3) = 5040 :=
  forced_value p03142 p20314 1 6 4 3 [4, 2] (by decide +kernel)
theorem p03142p20314q1n6d4m3u5_2 : value p03142 p20314 1 6 4 (.live [5, 2] 3) = 5040 :=
  forced_value p03142 p20314 1 6 4 3 [5, 2] (by decide +kernel)
theorem p03142p20314q1n5d5m1u2_0_3_1 : value p03142 p20314 1 5 5 (.live [2, 0, 3, 1] 1) = 25222 := by
  refine node p03142 p20314 (states := [(.live [0, 3, 1, 4] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3)]) (by decide +kernel) ?_
  exact (join5 p03142p20314q1n6d4m2u0_3_1_4 (join5 p03142p20314q1n6d4m3u1_3 (join5 p03142p20314q1n6d4m3u2_3 (join5 p03142p20314q1n6d4m3u3_2 (join5 p03142p20314q1n6d4m3u4_2 (join5 p03142p20314q1n6d4m3u5_2 doneSum5))))))
theorem p03142p20314p20314q1r5 : (dpRun 5 p03142 p20314 p20314 5).2 = 25222 := by
  exact high_end p03142 p20314 p20314 5 (u := [2, 0, 3, 1]) (by decide) (by decide +kernel) p03142p20314q1n5d5m1u2_0_3_1
theorem p03142p24031q0n8d1m15u0 : value p03142 p24031 0 8 1 (.live [0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u1_0 : value p03142 p24031 0 8 1 (.live [1, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u2_0 : value p03142 p24031 0 8 1 (.live [2, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u3_0 : value p03142 p24031 0 8 1 (.live [3, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u4_0 : value p03142 p24031 0 8 1 (.live [4, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5_0 : value p03142 p24031 0 8 1 (.live [5, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_0 : value p03142 p24031 0 8 1 (.live [6, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_0 : value p03142 p24031 0 8 1 (.live [7, 0] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u0 : value p03142 p24031 0 7 2 (.live [0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0 (join5 p03142p24031q0n8d1m15u1_0 (join5 p03142p24031q0n8d1m15u2_0 (join5 p03142p24031q0n8d1m15u3_0 (join5 p03142p24031q0n8d1m15u4_0 (join5 p03142p24031q0n8d1m15u5_0 (join5 p03142p24031q0n8d1m15u6_0 (join5 p03142p24031q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_2_1 : value p03142 p24031 0 8 1 (.live [0, 2, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u1 : value p03142 p24031 0 8 1 (.live [1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u2_1 : value p03142 p24031 0 8 1 (.live [2, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u3_1 : value p03142 p24031 0 8 1 (.live [3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u4_1 : value p03142 p24031 0 8 1 (.live [4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5_1 : value p03142 p24031 0 8 1 (.live [5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_1 : value p03142 p24031 0 8 1 (.live [6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_1 : value p03142 p24031 0 8 1 (.live [7, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u1_0 : value p03142 p24031 0 7 2 (.live [1, 0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0, 2, 1] 15), (.live [1] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0_2_1 (join5 p03142p24031q0n8d1m15u1 (join5 p03142p24031q0n8d1m15u2_1 (join5 p03142p24031q0n8d1m15u3_1 (join5 p03142p24031q0n8d1m15u4_1 (join5 p03142p24031q0n8d1m15u5_1 (join5 p03142p24031q0n8d1m15u6_1 (join5 p03142p24031q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_3_1 : value p03142 p24031 0 8 1 (.live [0, 3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u2 : value p03142 p24031 0 8 1 (.live [2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u3_2 : value p03142 p24031 0 8 1 (.live [3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u4_2 : value p03142 p24031 0 8 1 (.live [4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5_2 : value p03142 p24031 0 8 1 (.live [5, 2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_2 : value p03142 p24031 0 8 1 (.live [6, 2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_2 : value p03142 p24031 0 8 1 (.live [7, 2] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u2_0 : value p03142 p24031 0 7 2 (.live [2, 0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0, 3, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0_3_1 (join5 p03142p24031q0n8d1m15u1 (join5 p03142p24031q0n8d1m15u2 (join5 p03142p24031q0n8d1m15u3_2 (join5 p03142p24031q0n8d1m15u4_2 (join5 p03142p24031q0n8d1m15u5_2 (join5 p03142p24031q0n8d1m15u6_2 (join5 p03142p24031q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_4_1 : value p03142 p24031 0 8 1 (.live [0, 4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u3 : value p03142 p24031 0 8 1 (.live [3] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u4_3 : value p03142 p24031 0 8 1 (.live [4, 3] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5_3 : value p03142 p24031 0 8 1 (.live [5, 3] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_3 : value p03142 p24031 0 8 1 (.live [6, 3] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_3 : value p03142 p24031 0 8 1 (.live [7, 3] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u3_0 : value p03142 p24031 0 7 2 (.live [3, 0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0, 4, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0_4_1 (join5 p03142p24031q0n8d1m15u1 (join5 p03142p24031q0n8d1m15u2 (join5 p03142p24031q0n8d1m15u3 (join5 p03142p24031q0n8d1m15u4_3 (join5 p03142p24031q0n8d1m15u5_3 (join5 p03142p24031q0n8d1m15u6_3 (join5 p03142p24031q0n8d1m15u7_3 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_5_1 : value p03142 p24031 0 8 1 (.live [0, 5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u4 : value p03142 p24031 0 8 1 (.live [4] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5_4 : value p03142 p24031 0 8 1 (.live [5, 4] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_4 : value p03142 p24031 0 8 1 (.live [6, 4] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_4 : value p03142 p24031 0 8 1 (.live [7, 4] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u4_0 : value p03142 p24031 0 7 2 (.live [4, 0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0, 5, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0_5_1 (join5 p03142p24031q0n8d1m15u1 (join5 p03142p24031q0n8d1m15u2 (join5 p03142p24031q0n8d1m15u3 (join5 p03142p24031q0n8d1m15u4 (join5 p03142p24031q0n8d1m15u5_4 (join5 p03142p24031q0n8d1m15u6_4 (join5 p03142p24031q0n8d1m15u7_4 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_6_1 : value p03142 p24031 0 8 1 (.live [0, 6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u5 : value p03142 p24031 0 8 1 (.live [5] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u6_5 : value p03142 p24031 0 8 1 (.live [6, 5] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n8d1m15u7_5 : value p03142 p24031 0 8 1 (.live [7, 5] 15) = 9 := by
  decide +kernel
theorem p03142p24031q0n7d2m7u5_0 : value p03142 p24031 0 7 2 (.live [5, 0] 7) = 72 := by
  refine node p03142 p24031 (states := [(.live [0, 6, 1] 15), (.live [1] 15), (.live [2] 15), (.live [3] 15), (.live [4] 15), (.live [5] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p24031q0n8d1m15u0_6_1 (join5 p03142p24031q0n8d1m15u1 (join5 p03142p24031q0n8d1m15u2 (join5 p03142p24031q0n8d1m15u3 (join5 p03142p24031q0n8d1m15u4 (join5 p03142p24031q0n8d1m15u5 (join5 p03142p24031q0n8d1m15u6_5 (join5 p03142p24031q0n8d1m15u7_5 doneSum5))))))))
theorem p03142p24031q0n8d1m15u0_7_1 : value p03142 p24031 0 8 1 (.live [0, 7, 1] 15) = 9 := by
  decide +kernel
end Races.Cert
