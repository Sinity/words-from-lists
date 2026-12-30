import Races30.History12340Part62
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p01234q1n9d1m16u5_6_3 : value p12340 p01234 1 9 1 (.live [5, 6, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u5_3 : value p12340 p01234 1 8 2 (.live [5, 3] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6, 3] 16), (.live [5, 6, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_6 (join5 p12340p01234q1n9d1m16u1_6 (join5 p12340p01234q1n9d1m16u2_6 (join5 p12340p01234q1n9d1m16u3_6 (join5 p12340p01234q1n9d1m16u4_6_3 (join5 p12340p01234q1n9d1m16u5_6_3 (join5 p12340p01234q1n9d1m16u6_5 (join5 p12340p01234q1n9d1m16u7_5 (join5 p12340p01234q1n9d1m16u8_5 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u3_7 : value p12340 p01234 1 9 1 (.live [3, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_7_3 : value p12340 p01234 1 9 1 (.live [4, 7, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_7_3 : value p12340 p01234 1 9 1 (.live [5, 7, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_7_3 : value p12340 p01234 1 9 1 (.live [6, 7, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u6_3 : value p12340 p01234 1 8 2 (.live [6, 3] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7, 3] 16), (.live [5, 7, 3] 16), (.live [6, 7, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_7 (join5 p12340p01234q1n9d1m16u1_7 (join5 p12340p01234q1n9d1m16u2_7 (join5 p12340p01234q1n9d1m16u3_7 (join5 p12340p01234q1n9d1m16u4_7_3 (join5 p12340p01234q1n9d1m16u5_7_3 (join5 p12340p01234q1n9d1m16u6_7_3 (join5 p12340p01234q1n9d1m16u7_6 (join5 p12340p01234q1n9d1m16u8_6 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u3_8 : value p12340 p01234 1 9 1 (.live [3, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_8_3 : value p12340 p01234 1 9 1 (.live [4, 8, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_8_3 : value p12340 p01234 1 9 1 (.live [5, 8, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_8_3 : value p12340 p01234 1 9 1 (.live [6, 8, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u7_8_3 : value p12340 p01234 1 9 1 (.live [7, 8, 3] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u7_3 : value p12340 p01234 1 8 2 (.live [7, 3] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8, 3] 16), (.live [5, 8, 3] 16), (.live [6, 8, 3] 16), (.live [7, 8, 3] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_8 (join5 p12340p01234q1n9d1m16u1_8 (join5 p12340p01234q1n9d1m16u2_8 (join5 p12340p01234q1n9d1m16u3_8 (join5 p12340p01234q1n9d1m16u4_8_3 (join5 p12340p01234q1n9d1m16u5_8_3 (join5 p12340p01234q1n9d1m16u6_8_3 (join5 p12340p01234q1n9d1m16u7_8_3 (join5 p12340p01234q1n9d1m16u8_7 doneSum5)))))))))
theorem p12340p01234q1n7d3m4u3_0 : value p12340 p01234 1 7 3 (.live [3, 0] 4) = 10 := by
  refine node p12340 p01234 (states := [(.live [0, 4] 8), (.live [1, 4, 0] 8), (.live [2, 4, 0] 8), (.live [3, 4, 0] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n8d2m8u0_4 (join5 p12340p01234q1n8d2m8u1_4_0 (join5 p12340p01234q1n8d2m8u2_4_0 (join5 p12340p01234q1n8d2m8u3_4_0 (join5 p12340p01234q1n8d2m8u4_3 (join5 p12340p01234q1n8d2m8u5_3 (join5 p12340p01234q1n8d2m8u6_3 (join5 p12340p01234q1n8d2m8u7_3 doneSum5))))))))
theorem p12340p01234q1n9d1m16u0_1_6 : value p12340 p01234 1 9 1 (.live [0, 1, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u0_5 : value p12340 p01234 1 8 2 (.live [0, 5] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 1, 6] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_1_6 (join5 p12340p01234q1n9d1m16u1_0 (join5 p12340p01234q1n9d1m16u2_0 (join5 p12340p01234q1n9d1m16u3_0 (join5 p12340p01234q1n9d1m16u4_0 (join5 p12340p01234q1n9d1m16u5_0 (join5 p12340p01234q1n9d1m16u6_0 (join5 p12340p01234q1n9d1m16u7_0 (join5 p12340p01234q1n9d1m16u8_0 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_2_6 : value p12340 p01234 1 9 1 (.live [0, 2, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_2_6_0 : value p12340 p01234 1 9 1 (.live [1, 2, 6, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u1_5_0 : value p12340 p01234 1 8 2 (.live [1, 5, 0] 8) = 1 := by
  refine node p12340 p01234 (states := [(.live [0, 2, 6] 16), (.live [1, 2, 6, 0] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_2_6 (join5 p12340p01234q1n9d1m16u1_2_6_0 (join5 p12340p01234q1n9d1m16u2_1 (join5 p12340p01234q1n9d1m16u3_1 (join5 p12340p01234q1n9d1m16u4_1 (join5 p12340p01234q1n9d1m16u5_1 (join5 p12340p01234q1n9d1m16u6_1 (join5 p12340p01234q1n9d1m16u7_1 (join5 p12340p01234q1n9d1m16u8_1 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_3_6 : value p12340 p01234 1 9 1 (.live [0, 3, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_3_6_0 : value p12340 p01234 1 9 1 (.live [1, 3, 6, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_3_6_0 : value p12340 p01234 1 9 1 (.live [2, 3, 6, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u2_5_0 : value p12340 p01234 1 8 2 (.live [2, 5, 0] 8) = 3 := by
  refine node p12340 p01234 (states := [(.live [0, 3, 6] 16), (.live [1, 3, 6, 0] 16), (.live [2, 3, 6, 0] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_3_6 (join5 p12340p01234q1n9d1m16u1_3_6_0 (join5 p12340p01234q1n9d1m16u2_3_6_0 (join5 p12340p01234q1n9d1m16u3_2 (join5 p12340p01234q1n9d1m16u4_2 (join5 p12340p01234q1n9d1m16u5_2 (join5 p12340p01234q1n9d1m16u6_2 (join5 p12340p01234q1n9d1m16u7_2 (join5 p12340p01234q1n9d1m16u8_2 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_4_6 : value p12340 p01234 1 9 1 (.live [0, 4, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_4_6_0 : value p12340 p01234 1 9 1 (.live [1, 4, 6, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_4_6_0 : value p12340 p01234 1 9 1 (.live [2, 4, 6, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_4_6_0 : value p12340 p01234 1 9 1 (.live [3, 4, 6, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u3_5_0 : value p12340 p01234 1 8 2 (.live [3, 5, 0] 8) = 6 := by
  refine node p12340 p01234 (states := [(.live [0, 4, 6] 16), (.live [1, 4, 6, 0] 16), (.live [2, 4, 6, 0] 16), (.live [3, 4, 6, 0] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_4_6 (join5 p12340p01234q1n9d1m16u1_4_6_0 (join5 p12340p01234q1n9d1m16u2_4_6_0 (join5 p12340p01234q1n9d1m16u3_4_6_0 (join5 p12340p01234q1n9d1m16u4_3 (join5 p12340p01234q1n9d1m16u5_3 (join5 p12340p01234q1n9d1m16u6_3 (join5 p12340p01234q1n9d1m16u7_3 (join5 p12340p01234q1n9d1m16u8_3 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_5_6 : value p12340 p01234 1 9 1 (.live [0, 5, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_5_6_0 : value p12340 p01234 1 9 1 (.live [1, 5, 6, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_5_6_0 : value p12340 p01234 1 9 1 (.live [2, 5, 6, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_5_6_0 : value p12340 p01234 1 9 1 (.live [3, 5, 6, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_5_6_0 : value p12340 p01234 1 9 1 (.live [4, 5, 6, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u4_5_0 : value p12340 p01234 1 8 2 (.live [4, 5, 0] 8) = 10 := by
  refine node p12340 p01234 (states := [(.live [0, 5, 6] 16), (.live [1, 5, 6, 0] 16), (.live [2, 5, 6, 0] 16), (.live [3, 5, 6, 0] 16), (.live [4, 5, 6, 0] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_5_6 (join5 p12340p01234q1n9d1m16u1_5_6_0 (join5 p12340p01234q1n9d1m16u2_5_6_0 (join5 p12340p01234q1n9d1m16u3_5_6_0 (join5 p12340p01234q1n9d1m16u4_5_6_0 (join5 p12340p01234q1n9d1m16u5_4 (join5 p12340p01234q1n9d1m16u6_4 (join5 p12340p01234q1n9d1m16u7_4 (join5 p12340p01234q1n9d1m16u8_4 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u4_6 : value p12340 p01234 1 9 1 (.live [4, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_6_4 : value p12340 p01234 1 9 1 (.live [5, 6, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u5_4 : value p12340 p01234 1 8 2 (.live [5, 4] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6, 4] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_6 (join5 p12340p01234q1n9d1m16u1_6 (join5 p12340p01234q1n9d1m16u2_6 (join5 p12340p01234q1n9d1m16u3_6 (join5 p12340p01234q1n9d1m16u4_6 (join5 p12340p01234q1n9d1m16u5_6_4 (join5 p12340p01234q1n9d1m16u6_5 (join5 p12340p01234q1n9d1m16u7_5 (join5 p12340p01234q1n9d1m16u8_5 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u4_7 : value p12340 p01234 1 9 1 (.live [4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_7_4 : value p12340 p01234 1 9 1 (.live [5, 7, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_7_4 : value p12340 p01234 1 9 1 (.live [6, 7, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u6_4 : value p12340 p01234 1 8 2 (.live [6, 4] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7, 4] 16), (.live [6, 7, 4] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_7 (join5 p12340p01234q1n9d1m16u1_7 (join5 p12340p01234q1n9d1m16u2_7 (join5 p12340p01234q1n9d1m16u3_7 (join5 p12340p01234q1n9d1m16u4_7 (join5 p12340p01234q1n9d1m16u5_7_4 (join5 p12340p01234q1n9d1m16u6_7_4 (join5 p12340p01234q1n9d1m16u7_6 (join5 p12340p01234q1n9d1m16u8_6 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u4_8 : value p12340 p01234 1 9 1 (.live [4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_8_4 : value p12340 p01234 1 9 1 (.live [5, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_8_4 : value p12340 p01234 1 9 1 (.live [6, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u7_8_4 : value p12340 p01234 1 9 1 (.live [7, 8, 4] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u7_4 : value p12340 p01234 1 8 2 (.live [7, 4] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8, 4] 16), (.live [6, 8, 4] 16), (.live [7, 8, 4] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_8 (join5 p12340p01234q1n9d1m16u1_8 (join5 p12340p01234q1n9d1m16u2_8 (join5 p12340p01234q1n9d1m16u3_8 (join5 p12340p01234q1n9d1m16u4_8 (join5 p12340p01234q1n9d1m16u5_8_4 (join5 p12340p01234q1n9d1m16u6_8_4 (join5 p12340p01234q1n9d1m16u7_8_4 (join5 p12340p01234q1n9d1m16u8_7 doneSum5)))))))))
theorem p12340p01234q1n7d3m4u4_0 : value p12340 p01234 1 7 3 (.live [4, 0] 4) = 20 := by
  refine node p12340 p01234 (states := [(.live [0, 5] 8), (.live [1, 5, 0] 8), (.live [2, 5, 0] 8), (.live [3, 5, 0] 8), (.live [4, 5, 0] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n8d2m8u0_5 (join5 p12340p01234q1n8d2m8u1_5_0 (join5 p12340p01234q1n8d2m8u2_5_0 (join5 p12340p01234q1n8d2m8u3_5_0 (join5 p12340p01234q1n8d2m8u4_5_0 (join5 p12340p01234q1n8d2m8u5_4 (join5 p12340p01234q1n8d2m8u6_4 (join5 p12340p01234q1n8d2m8u7_4 doneSum5))))))))
theorem p12340p01234q1n9d1m16u0_1_7 : value p12340 p01234 1 9 1 (.live [0, 1, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u0_6 : value p12340 p01234 1 8 2 (.live [0, 6] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 1, 7] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_1_7 (join5 p12340p01234q1n9d1m16u1_0 (join5 p12340p01234q1n9d1m16u2_0 (join5 p12340p01234q1n9d1m16u3_0 (join5 p12340p01234q1n9d1m16u4_0 (join5 p12340p01234q1n9d1m16u5_0 (join5 p12340p01234q1n9d1m16u6_0 (join5 p12340p01234q1n9d1m16u7_0 (join5 p12340p01234q1n9d1m16u8_0 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_2_7 : value p12340 p01234 1 9 1 (.live [0, 2, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_2_7_0 : value p12340 p01234 1 9 1 (.live [1, 2, 7, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u1_6_0 : value p12340 p01234 1 8 2 (.live [1, 6, 0] 8) = 1 := by
  refine node p12340 p01234 (states := [(.live [0, 2, 7] 16), (.live [1, 2, 7, 0] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_2_7 (join5 p12340p01234q1n9d1m16u1_2_7_0 (join5 p12340p01234q1n9d1m16u2_1 (join5 p12340p01234q1n9d1m16u3_1 (join5 p12340p01234q1n9d1m16u4_1 (join5 p12340p01234q1n9d1m16u5_1 (join5 p12340p01234q1n9d1m16u6_1 (join5 p12340p01234q1n9d1m16u7_1 (join5 p12340p01234q1n9d1m16u8_1 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_3_7 : value p12340 p01234 1 9 1 (.live [0, 3, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_3_7_0 : value p12340 p01234 1 9 1 (.live [1, 3, 7, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_3_7_0 : value p12340 p01234 1 9 1 (.live [2, 3, 7, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u2_6_0 : value p12340 p01234 1 8 2 (.live [2, 6, 0] 8) = 3 := by
  refine node p12340 p01234 (states := [(.live [0, 3, 7] 16), (.live [1, 3, 7, 0] 16), (.live [2, 3, 7, 0] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_3_7 (join5 p12340p01234q1n9d1m16u1_3_7_0 (join5 p12340p01234q1n9d1m16u2_3_7_0 (join5 p12340p01234q1n9d1m16u3_2 (join5 p12340p01234q1n9d1m16u4_2 (join5 p12340p01234q1n9d1m16u5_2 (join5 p12340p01234q1n9d1m16u6_2 (join5 p12340p01234q1n9d1m16u7_2 (join5 p12340p01234q1n9d1m16u8_2 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_4_7 : value p12340 p01234 1 9 1 (.live [0, 4, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_4_7_0 : value p12340 p01234 1 9 1 (.live [1, 4, 7, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_4_7_0 : value p12340 p01234 1 9 1 (.live [2, 4, 7, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_4_7_0 : value p12340 p01234 1 9 1 (.live [3, 4, 7, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u3_6_0 : value p12340 p01234 1 8 2 (.live [3, 6, 0] 8) = 6 := by
  refine node p12340 p01234 (states := [(.live [0, 4, 7] 16), (.live [1, 4, 7, 0] 16), (.live [2, 4, 7, 0] 16), (.live [3, 4, 7, 0] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_4_7 (join5 p12340p01234q1n9d1m16u1_4_7_0 (join5 p12340p01234q1n9d1m16u2_4_7_0 (join5 p12340p01234q1n9d1m16u3_4_7_0 (join5 p12340p01234q1n9d1m16u4_3 (join5 p12340p01234q1n9d1m16u5_3 (join5 p12340p01234q1n9d1m16u6_3 (join5 p12340p01234q1n9d1m16u7_3 (join5 p12340p01234q1n9d1m16u8_3 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_5_7 : value p12340 p01234 1 9 1 (.live [0, 5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_5_7_0 : value p12340 p01234 1 9 1 (.live [1, 5, 7, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_5_7_0 : value p12340 p01234 1 9 1 (.live [2, 5, 7, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_5_7_0 : value p12340 p01234 1 9 1 (.live [3, 5, 7, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_5_7_0 : value p12340 p01234 1 9 1 (.live [4, 5, 7, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u4_6_0 : value p12340 p01234 1 8 2 (.live [4, 6, 0] 8) = 10 := by
  refine node p12340 p01234 (states := [(.live [0, 5, 7] 16), (.live [1, 5, 7, 0] 16), (.live [2, 5, 7, 0] 16), (.live [3, 5, 7, 0] 16), (.live [4, 5, 7, 0] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_5_7 (join5 p12340p01234q1n9d1m16u1_5_7_0 (join5 p12340p01234q1n9d1m16u2_5_7_0 (join5 p12340p01234q1n9d1m16u3_5_7_0 (join5 p12340p01234q1n9d1m16u4_5_7_0 (join5 p12340p01234q1n9d1m16u5_4 (join5 p12340p01234q1n9d1m16u6_4 (join5 p12340p01234q1n9d1m16u7_4 (join5 p12340p01234q1n9d1m16u8_4 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_6_7 : value p12340 p01234 1 9 1 (.live [0, 6, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_6_7_0 : value p12340 p01234 1 9 1 (.live [1, 6, 7, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_6_7_0 : value p12340 p01234 1 9 1 (.live [2, 6, 7, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_6_7_0 : value p12340 p01234 1 9 1 (.live [3, 6, 7, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_6_7_0 : value p12340 p01234 1 9 1 (.live [4, 6, 7, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_6_7_0 : value p12340 p01234 1 9 1 (.live [5, 6, 7, 0] 16) = 5 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u5_6_0 : value p12340 p01234 1 8 2 (.live [5, 6, 0] 8) = 15 := by
  refine node p12340 p01234 (states := [(.live [0, 6, 7] 16), (.live [1, 6, 7, 0] 16), (.live [2, 6, 7, 0] 16), (.live [3, 6, 7, 0] 16), (.live [4, 6, 7, 0] 16), (.live [5, 6, 7, 0] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_6_7 (join5 p12340p01234q1n9d1m16u1_6_7_0 (join5 p12340p01234q1n9d1m16u2_6_7_0 (join5 p12340p01234q1n9d1m16u3_6_7_0 (join5 p12340p01234q1n9d1m16u4_6_7_0 (join5 p12340p01234q1n9d1m16u5_6_7_0 (join5 p12340p01234q1n9d1m16u6_5 (join5 p12340p01234q1n9d1m16u7_5 (join5 p12340p01234q1n9d1m16u8_5 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u5_7 : value p12340 p01234 1 9 1 (.live [5, 7] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_7_5 : value p12340 p01234 1 9 1 (.live [6, 7, 5] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u6_5 : value p12340 p01234 1 8 2 (.live [6, 5] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7, 5] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_7 (join5 p12340p01234q1n9d1m16u1_7 (join5 p12340p01234q1n9d1m16u2_7 (join5 p12340p01234q1n9d1m16u3_7 (join5 p12340p01234q1n9d1m16u4_7 (join5 p12340p01234q1n9d1m16u5_7 (join5 p12340p01234q1n9d1m16u6_7_5 (join5 p12340p01234q1n9d1m16u7_6 (join5 p12340p01234q1n9d1m16u8_6 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u5_8 : value p12340 p01234 1 9 1 (.live [5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_8_5 : value p12340 p01234 1 9 1 (.live [6, 8, 5] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u7_8_5 : value p12340 p01234 1 9 1 (.live [7, 8, 5] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u7_5 : value p12340 p01234 1 8 2 (.live [7, 5] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8, 5] 16), (.live [7, 8, 5] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_8 (join5 p12340p01234q1n9d1m16u1_8 (join5 p12340p01234q1n9d1m16u2_8 (join5 p12340p01234q1n9d1m16u3_8 (join5 p12340p01234q1n9d1m16u4_8 (join5 p12340p01234q1n9d1m16u5_8 (join5 p12340p01234q1n9d1m16u6_8_5 (join5 p12340p01234q1n9d1m16u7_8_5 (join5 p12340p01234q1n9d1m16u8_7 doneSum5)))))))))
theorem p12340p01234q1n7d3m4u5_0 : value p12340 p01234 1 7 3 (.live [5, 0] 4) = 35 := by
  refine node p12340 p01234 (states := [(.live [0, 6] 8), (.live [1, 6, 0] 8), (.live [2, 6, 0] 8), (.live [3, 6, 0] 8), (.live [4, 6, 0] 8), (.live [5, 6, 0] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n8d2m8u0_6 (join5 p12340p01234q1n8d2m8u1_6_0 (join5 p12340p01234q1n8d2m8u2_6_0 (join5 p12340p01234q1n8d2m8u3_6_0 (join5 p12340p01234q1n8d2m8u4_6_0 (join5 p12340p01234q1n8d2m8u5_6_0 (join5 p12340p01234q1n8d2m8u6_5 (join5 p12340p01234q1n8d2m8u7_5 doneSum5))))))))
theorem p12340p01234q1n9d1m16u0_1_8 : value p12340 p01234 1 9 1 (.live [0, 1, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u0_7 : value p12340 p01234 1 8 2 (.live [0, 7] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 1, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_1_8 (join5 p12340p01234q1n9d1m16u1_0 (join5 p12340p01234q1n9d1m16u2_0 (join5 p12340p01234q1n9d1m16u3_0 (join5 p12340p01234q1n9d1m16u4_0 (join5 p12340p01234q1n9d1m16u5_0 (join5 p12340p01234q1n9d1m16u6_0 (join5 p12340p01234q1n9d1m16u7_0 (join5 p12340p01234q1n9d1m16u8_0 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_2_8 : value p12340 p01234 1 9 1 (.live [0, 2, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_2_8_0 : value p12340 p01234 1 9 1 (.live [1, 2, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u1_7_0 : value p12340 p01234 1 8 2 (.live [1, 7, 0] 8) = 1 := by
  refine node p12340 p01234 (states := [(.live [0, 2, 8] 16), (.live [1, 2, 8, 0] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_2_8 (join5 p12340p01234q1n9d1m16u1_2_8_0 (join5 p12340p01234q1n9d1m16u2_1 (join5 p12340p01234q1n9d1m16u3_1 (join5 p12340p01234q1n9d1m16u4_1 (join5 p12340p01234q1n9d1m16u5_1 (join5 p12340p01234q1n9d1m16u6_1 (join5 p12340p01234q1n9d1m16u7_1 (join5 p12340p01234q1n9d1m16u8_1 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_3_8 : value p12340 p01234 1 9 1 (.live [0, 3, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_3_8_0 : value p12340 p01234 1 9 1 (.live [1, 3, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_3_8_0 : value p12340 p01234 1 9 1 (.live [2, 3, 8, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u2_7_0 : value p12340 p01234 1 8 2 (.live [2, 7, 0] 8) = 3 := by
  refine node p12340 p01234 (states := [(.live [0, 3, 8] 16), (.live [1, 3, 8, 0] 16), (.live [2, 3, 8, 0] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_3_8 (join5 p12340p01234q1n9d1m16u1_3_8_0 (join5 p12340p01234q1n9d1m16u2_3_8_0 (join5 p12340p01234q1n9d1m16u3_2 (join5 p12340p01234q1n9d1m16u4_2 (join5 p12340p01234q1n9d1m16u5_2 (join5 p12340p01234q1n9d1m16u6_2 (join5 p12340p01234q1n9d1m16u7_2 (join5 p12340p01234q1n9d1m16u8_2 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_4_8 : value p12340 p01234 1 9 1 (.live [0, 4, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_4_8_0 : value p12340 p01234 1 9 1 (.live [1, 4, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_4_8_0 : value p12340 p01234 1 9 1 (.live [2, 4, 8, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_4_8_0 : value p12340 p01234 1 9 1 (.live [3, 4, 8, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u3_7_0 : value p12340 p01234 1 8 2 (.live [3, 7, 0] 8) = 6 := by
  refine node p12340 p01234 (states := [(.live [0, 4, 8] 16), (.live [1, 4, 8, 0] 16), (.live [2, 4, 8, 0] 16), (.live [3, 4, 8, 0] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_4_8 (join5 p12340p01234q1n9d1m16u1_4_8_0 (join5 p12340p01234q1n9d1m16u2_4_8_0 (join5 p12340p01234q1n9d1m16u3_4_8_0 (join5 p12340p01234q1n9d1m16u4_3 (join5 p12340p01234q1n9d1m16u5_3 (join5 p12340p01234q1n9d1m16u6_3 (join5 p12340p01234q1n9d1m16u7_3 (join5 p12340p01234q1n9d1m16u8_3 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_5_8 : value p12340 p01234 1 9 1 (.live [0, 5, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_5_8_0 : value p12340 p01234 1 9 1 (.live [1, 5, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_5_8_0 : value p12340 p01234 1 9 1 (.live [2, 5, 8, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_5_8_0 : value p12340 p01234 1 9 1 (.live [3, 5, 8, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_5_8_0 : value p12340 p01234 1 9 1 (.live [4, 5, 8, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u4_7_0 : value p12340 p01234 1 8 2 (.live [4, 7, 0] 8) = 10 := by
  refine node p12340 p01234 (states := [(.live [0, 5, 8] 16), (.live [1, 5, 8, 0] 16), (.live [2, 5, 8, 0] 16), (.live [3, 5, 8, 0] 16), (.live [4, 5, 8, 0] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_5_8 (join5 p12340p01234q1n9d1m16u1_5_8_0 (join5 p12340p01234q1n9d1m16u2_5_8_0 (join5 p12340p01234q1n9d1m16u3_5_8_0 (join5 p12340p01234q1n9d1m16u4_5_8_0 (join5 p12340p01234q1n9d1m16u5_4 (join5 p12340p01234q1n9d1m16u6_4 (join5 p12340p01234q1n9d1m16u7_4 (join5 p12340p01234q1n9d1m16u8_4 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_6_8 : value p12340 p01234 1 9 1 (.live [0, 6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_6_8_0 : value p12340 p01234 1 9 1 (.live [1, 6, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_6_8_0 : value p12340 p01234 1 9 1 (.live [2, 6, 8, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_6_8_0 : value p12340 p01234 1 9 1 (.live [3, 6, 8, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_6_8_0 : value p12340 p01234 1 9 1 (.live [4, 6, 8, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_6_8_0 : value p12340 p01234 1 9 1 (.live [5, 6, 8, 0] 16) = 5 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u5_7_0 : value p12340 p01234 1 8 2 (.live [5, 7, 0] 8) = 15 := by
  refine node p12340 p01234 (states := [(.live [0, 6, 8] 16), (.live [1, 6, 8, 0] 16), (.live [2, 6, 8, 0] 16), (.live [3, 6, 8, 0] 16), (.live [4, 6, 8, 0] 16), (.live [5, 6, 8, 0] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_6_8 (join5 p12340p01234q1n9d1m16u1_6_8_0 (join5 p12340p01234q1n9d1m16u2_6_8_0 (join5 p12340p01234q1n9d1m16u3_6_8_0 (join5 p12340p01234q1n9d1m16u4_6_8_0 (join5 p12340p01234q1n9d1m16u5_6_8_0 (join5 p12340p01234q1n9d1m16u6_5 (join5 p12340p01234q1n9d1m16u7_5 (join5 p12340p01234q1n9d1m16u8_5 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u0_7_8 : value p12340 p01234 1 9 1 (.live [0, 7, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u1_7_8_0 : value p12340 p01234 1 9 1 (.live [1, 7, 8, 0] 16) = 1 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u2_7_8_0 : value p12340 p01234 1 9 1 (.live [2, 7, 8, 0] 16) = 2 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u3_7_8_0 : value p12340 p01234 1 9 1 (.live [3, 7, 8, 0] 16) = 3 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u4_7_8_0 : value p12340 p01234 1 9 1 (.live [4, 7, 8, 0] 16) = 4 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u5_7_8_0 : value p12340 p01234 1 9 1 (.live [5, 7, 8, 0] 16) = 5 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u6_7_8_0 : value p12340 p01234 1 9 1 (.live [6, 7, 8, 0] 16) = 6 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u6_7_0 : value p12340 p01234 1 8 2 (.live [6, 7, 0] 8) = 21 := by
  refine node p12340 p01234 (states := [(.live [0, 7, 8] 16), (.live [1, 7, 8, 0] 16), (.live [2, 7, 8, 0] 16), (.live [3, 7, 8, 0] 16), (.live [4, 7, 8, 0] 16), (.live [5, 7, 8, 0] 16), (.live [6, 7, 8, 0] 16), (.live [7, 6] 16), (.live [8, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_7_8 (join5 p12340p01234q1n9d1m16u1_7_8_0 (join5 p12340p01234q1n9d1m16u2_7_8_0 (join5 p12340p01234q1n9d1m16u3_7_8_0 (join5 p12340p01234q1n9d1m16u4_7_8_0 (join5 p12340p01234q1n9d1m16u5_7_8_0 (join5 p12340p01234q1n9d1m16u6_7_8_0 (join5 p12340p01234q1n9d1m16u7_6 (join5 p12340p01234q1n9d1m16u8_6 doneSum5)))))))))
theorem p12340p01234q1n9d1m16u6_8 : value p12340 p01234 1 9 1 (.live [6, 8] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n9d1m16u7_8_6 : value p12340 p01234 1 9 1 (.live [7, 8, 6] 16) = 0 := by
  decide +kernel
theorem p12340p01234q1n8d2m8u7_6 : value p12340 p01234 1 8 2 (.live [7, 6] 8) = 0 := by
  refine node p12340 p01234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8, 6] 16), (.live [8, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n9d1m16u0_8 (join5 p12340p01234q1n9d1m16u1_8 (join5 p12340p01234q1n9d1m16u2_8 (join5 p12340p01234q1n9d1m16u3_8 (join5 p12340p01234q1n9d1m16u4_8 (join5 p12340p01234q1n9d1m16u5_8 (join5 p12340p01234q1n9d1m16u6_8 (join5 p12340p01234q1n9d1m16u7_8_6 (join5 p12340p01234q1n9d1m16u8_7 doneSum5)))))))))
theorem p12340p01234q1n7d3m4u6_0 : value p12340 p01234 1 7 3 (.live [6, 0] 4) = 56 := by
  refine node p12340 p01234 (states := [(.live [0, 7] 8), (.live [1, 7, 0] 8), (.live [2, 7, 0] 8), (.live [3, 7, 0] 8), (.live [4, 7, 0] 8), (.live [5, 7, 0] 8), (.live [6, 7, 0] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n8d2m8u0_7 (join5 p12340p01234q1n8d2m8u1_7_0 (join5 p12340p01234q1n8d2m8u2_7_0 (join5 p12340p01234q1n8d2m8u3_7_0 (join5 p12340p01234q1n8d2m8u4_7_0 (join5 p12340p01234q1n8d2m8u5_7_0 (join5 p12340p01234q1n8d2m8u6_7_0 (join5 p12340p01234q1n8d2m8u7_6 doneSum5))))))))
theorem p12340p01234q1n6d4m2u0_1_2_3 : value p12340 p01234 1 6 4 (.live [0, 1, 2, 3] 2) = 127 := by
  refine node p12340 p01234 (states := [(.live [0, 1, 2, 3] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n7d3m4u0_1_2_3 (join5 p12340p01234q1n7d3m4u1_0 (join5 p12340p01234q1n7d3m4u2_0 (join5 p12340p01234q1n7d3m4u3_0 (join5 p12340p01234q1n7d3m4u4_0 (join5 p12340p01234q1n7d3m4u5_0 (join5 p12340p01234q1n7d3m4u6_0 doneSum5)))))))
theorem p12340p01234q1n6d4m3u1_0 : value p12340 p01234 1 6 4 (.live [1, 0] 3) = 5040 :=
  forced_value p12340 p01234 1 6 4 3 [1, 0] (by decide +kernel)
theorem p12340p01234q1n6d4m3u2_0 : value p12340 p01234 1 6 4 (.live [2, 0] 3) = 5040 :=
  forced_value p12340 p01234 1 6 4 3 [2, 0] (by decide +kernel)
theorem p12340p01234q1n6d4m3u3_0 : value p12340 p01234 1 6 4 (.live [3, 0] 3) = 5040 :=
  forced_value p12340 p01234 1 6 4 3 [3, 0] (by decide +kernel)
theorem p12340p01234q1n6d4m3u4_0 : value p12340 p01234 1 6 4 (.live [4, 0] 3) = 5040 :=
  forced_value p12340 p01234 1 6 4 3 [4, 0] (by decide +kernel)
theorem p12340p01234q1n6d4m3u5_0 : value p12340 p01234 1 6 4 (.live [5, 0] 3) = 5040 :=
  forced_value p12340 p01234 1 6 4 3 [5, 0] (by decide +kernel)
theorem p12340p01234q1n5d5m1u0_1_2_3 : value p12340 p01234 1 5 5 (.live [0, 1, 2, 3] 1) = 25327 := by
  refine node p12340 p01234 (states := [(.live [0, 1, 2, 3] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3)]) (by decide +kernel) ?_
  exact (join5 p12340p01234q1n6d4m2u0_1_2_3 (join5 p12340p01234q1n6d4m3u1_0 (join5 p12340p01234q1n6d4m3u2_0 (join5 p12340p01234q1n6d4m3u3_0 (join5 p12340p01234q1n6d4m3u4_0 (join5 p12340p01234q1n6d4m3u5_0 doneSum5))))))
theorem p12340p01234p01234q1r5 : (dpRun 5 p12340 p01234 p01234 5).2 = 25327 := by
  exact high_end p12340 p01234 p01234 5 (u := [0, 1, 2, 3]) (by decide) (by decide +kernel) p12340p01234q1n5d5m1u0_1_2_3
theorem p12340p04123q0n8d1m15u0_1_2 : value p12340 p04123 0 8 1 (.live [0, 1, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_0 : value p12340 p04123 0 8 1 (.live [1, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_0 : value p12340 p04123 0 8 1 (.live [2, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_0 : value p12340 p04123 0 8 1 (.live [3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u4_0_1_3 : value p12340 p04123 0 8 1 (.live [4, 0, 1, 3] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u5_0_1_3 : value p12340 p04123 0 8 1 (.live [5, 0, 1, 3] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u6_0_1_3 : value p12340 p04123 0 8 1 (.live [6, 0, 1, 3] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u7_0_1_3 : value p12340 p04123 0 8 1 (.live [7, 0, 1, 3] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u0_1_3 : value p12340 p04123 0 7 2 (.live [0, 1, 3] 7) = 68 := by
  refine node p12340 p04123 (states := [(.live [0, 1, 2] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0, 1, 3] 15), (.live [5, 0, 1, 3] 15), (.live [6, 0, 1, 3] 15), (.live [7, 0, 1, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_1_2 (join5 p12340p04123q0n8d1m15u1_0 (join5 p12340p04123q0n8d1m15u2_0 (join5 p12340p04123q0n8d1m15u3_0 (join5 p12340p04123q0n8d1m15u4_0_1_3 (join5 p12340p04123q0n8d1m15u5_0_1_3 (join5 p12340p04123q0n8d1m15u6_0_1_3 (join5 p12340p04123q0n8d1m15u7_0_1_3 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_2 : value p12340 p04123 0 8 1 (.live [0, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_2_0 : value p12340 p04123 0 8 1 (.live [1, 2, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_1 : value p12340 p04123 0 8 1 (.live [2, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_1 : value p12340 p04123 0 8 1 (.live [3, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u4_1 : value p12340 p04123 0 8 1 (.live [4, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u5_1 : value p12340 p04123 0 8 1 (.live [5, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u6_1 : value p12340 p04123 0 8 1 (.live [6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u7_1 : value p12340 p04123 0 8 1 (.live [7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u1_0 : value p12340 p04123 0 7 2 (.live [1, 0] 7) = 72 := by
  refine node p12340 p04123 (states := [(.live [0, 2] 15), (.live [1, 2, 0] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_2 (join5 p12340p04123q0n8d1m15u1_2_0 (join5 p12340p04123q0n8d1m15u2_1 (join5 p12340p04123q0n8d1m15u3_1 (join5 p12340p04123q0n8d1m15u4_1 (join5 p12340p04123q0n8d1m15u5_1 (join5 p12340p04123q0n8d1m15u6_1 (join5 p12340p04123q0n8d1m15u7_1 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_3 : value p12340 p04123 0 8 1 (.live [0, 3] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_3_0 : value p12340 p04123 0 8 1 (.live [1, 3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_3_0 : value p12340 p04123 0 8 1 (.live [2, 3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_2 : value p12340 p04123 0 8 1 (.live [3, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u4_2 : value p12340 p04123 0 8 1 (.live [4, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u5_2 : value p12340 p04123 0 8 1 (.live [5, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u6_2 : value p12340 p04123 0 8 1 (.live [6, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u7_2 : value p12340 p04123 0 8 1 (.live [7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u2_0 : value p12340 p04123 0 7 2 (.live [2, 0] 7) = 72 := by
  refine node p12340 p04123 (states := [(.live [0, 3] 15), (.live [1, 3, 0] 15), (.live [2, 3, 0] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_3 (join5 p12340p04123q0n8d1m15u1_3_0 (join5 p12340p04123q0n8d1m15u2_3_0 (join5 p12340p04123q0n8d1m15u3_2 (join5 p12340p04123q0n8d1m15u4_2 (join5 p12340p04123q0n8d1m15u5_2 (join5 p12340p04123q0n8d1m15u6_2 (join5 p12340p04123q0n8d1m15u7_2 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_4 : value p12340 p04123 0 8 1 (.live [0, 4] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_4_0 : value p12340 p04123 0 8 1 (.live [1, 4, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_4_0 : value p12340 p04123 0 8 1 (.live [2, 4, 0] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_4_0 : value p12340 p04123 0 8 1 (.live [3, 4, 0] 15) = 9 := by
  decide +kernel
end Races.Cert
