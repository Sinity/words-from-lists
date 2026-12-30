import Races30.History1032Part7
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2310q1n9d1m8u7_2 : value p1032 p2310 1 9 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_2 : value p1032 p2310 1 9 1 (.live [8, 2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u2 : value p1032 p2310 1 8 2 (.live [2] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2 (join4 p1032p2310q1n9d1m8u3_2 (join4 p1032p2310q1n9d1m8u4_2 (join4 p1032p2310q1n9d1m8u5_2 (join4 p1032p2310q1n9d1m8u6_2 (join4 p1032p2310q1n9d1m8u7_2 (join4 p1032p2310q1n9d1m8u8_2 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_4_3 : value p1032 p2310 1 9 1 (.live [0, 4, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_4_3 : value p1032 p2310 1 9 1 (.live [1, 4, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_4_3 : value p1032 p2310 1 9 1 (.live [2, 4, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_3_2 : value p1032 p2310 1 9 1 (.live [4, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_3_2 : value p1032 p2310 1 9 1 (.live [5, 3, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_3_2 : value p1032 p2310 1 9 1 (.live [6, 3, 2] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_3_2 : value p1032 p2310 1 9 1 (.live [7, 3, 2] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_3_2 : value p1032 p2310 1 9 1 (.live [8, 3, 2] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u3_2_0 : value p1032 p2310 1 8 2 (.live [3, 2, 0] 12) = 31 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 9), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8), (.live [8, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_4_3 (join4 p1032p2310q1n9d1m8u1_4_3 (join4 p1032p2310q1n9d1m8u2_4_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m8u4_3_2 (join4 p1032p2310q1n9d1m8u5_3_2 (join4 p1032p2310q1n9d1m8u6_3_2 (join4 p1032p2310q1n9d1m8u7_3_2 (join4 p1032p2310q1n9d1m8u8_3_2 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_5_3 : value p1032 p2310 1 9 1 (.live [0, 5, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_5_3 : value p1032 p2310 1 9 1 (.live [1, 5, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_5_3 : value p1032 p2310 1 9 1 (.live [2, 5, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_4_2 : value p1032 p2310 1 9 1 (.live [5, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_4_2 : value p1032 p2310 1 9 1 (.live [6, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_4_2 : value p1032 p2310 1 9 1 (.live [7, 4, 2] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_4_2 : value p1032 p2310 1 9 1 (.live [8, 4, 2] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u4_2_0 : value p1032 p2310 1 8 2 (.live [4, 2, 0] 12) = 36 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8), (.live [8, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_3 (join4 p1032p2310q1n9d1m8u1_5_3 (join4 p1032p2310q1n9d1m8u2_5_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_2 (join4 p1032p2310q1n9d1m8u6_4_2 (join4 p1032p2310q1n9d1m8u7_4_2 (join4 p1032p2310q1n9d1m8u8_4_2 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_6_3 : value p1032 p2310 1 9 1 (.live [0, 6, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_6_3 : value p1032 p2310 1 9 1 (.live [1, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_6_3 : value p1032 p2310 1 9 1 (.live [2, 6, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_5_2 : value p1032 p2310 1 9 1 (.live [6, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_5_2 : value p1032 p2310 1 9 1 (.live [7, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_5_2 : value p1032 p2310 1 9 1 (.live [8, 5, 2] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u5_2_0 : value p1032 p2310 1 8 2 (.live [5, 2, 0] 12) = 42 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8), (.live [8, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_3 (join4 p1032p2310q1n9d1m8u1_6_3 (join4 p1032p2310q1n9d1m8u2_6_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_2 (join4 p1032p2310q1n9d1m8u7_5_2 (join4 p1032p2310q1n9d1m8u8_5_2 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_7_3 : value p1032 p2310 1 9 1 (.live [0, 7, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_7_3 : value p1032 p2310 1 9 1 (.live [1, 7, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_7_3 : value p1032 p2310 1 9 1 (.live [2, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_6_2 : value p1032 p2310 1 9 1 (.live [7, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_6_2 : value p1032 p2310 1 9 1 (.live [8, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u6_2_0 : value p1032 p2310 1 8 2 (.live [6, 2, 0] 12) = 49 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 2] 8), (.live [8, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_3 (join4 p1032p2310q1n9d1m8u1_7_3 (join4 p1032p2310q1n9d1m8u2_7_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_2 (join4 p1032p2310q1n9d1m8u8_6_2 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_8_3 : value p1032 p2310 1 9 1 (.live [0, 8, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_8_3 : value p1032 p2310 1 9 1 (.live [1, 8, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_8_3 : value p1032 p2310 1 9 1 (.live [2, 8, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_7_2 : value p1032 p2310 1 9 1 (.live [8, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u7_2_0 : value p1032 p2310 1 8 2 (.live [7, 2, 0] 12) = 57 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 3] 8), (.live [1, 8, 3] 8), (.live [2, 8, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_3 (join4 p1032p2310q1n9d1m8u1_8_3 (join4 p1032p2310q1n9d1m8u2_8_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_2 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u2_0 : value p1032 p2310 1 7 3 (.live [2, 0] 14) = 225 := by
  refine node p1032 p2310 (states := [(.live [0, 3, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3, 2, 0] 12), (.live [4, 2, 0] 12), (.live [5, 2, 0] 12), (.live [6, 2, 0] 12), (.live [7, 2, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_3_1 (join4 p1032p2310q1n8d2m12u1 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3_2_0 (join4 p1032p2310q1n8d2m12u4_2_0 (join4 p1032p2310q1n8d2m12u5_2_0 (join4 p1032p2310q1n8d2m12u6_2_0 (join4 p1032p2310q1n8d2m12u7_2_0 doneSum4))))))))
theorem p1032p2310q1n8d2m12u0_4_1 : value p1032 p2310 1 8 2 (.live [0, 4, 1] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m8u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u3 : value p1032 p2310 1 9 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_3 : value p1032 p2310 1 9 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_3 : value p1032 p2310 1 9 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_3 : value p1032 p2310 1 9 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_3 : value p1032 p2310 1 9 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_3 : value p1032 p2310 1 9 1 (.live [8, 3] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u3 : value p1032 p2310 1 8 2 (.live [3] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2 (join4 p1032p2310q1n9d1m8u3 (join4 p1032p2310q1n9d1m8u4_3 (join4 p1032p2310q1n9d1m8u5_3 (join4 p1032p2310q1n9d1m8u6_3 (join4 p1032p2310q1n9d1m8u7_3 (join4 p1032p2310q1n9d1m8u8_3 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_5_4 : value p1032 p2310 1 9 1 (.live [0, 5, 4] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_5_4 : value p1032 p2310 1 9 1 (.live [1, 5, 4] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_5_4 : value p1032 p2310 1 9 1 (.live [2, 5, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_5_4 : value p1032 p2310 1 9 1 (.live [3, 5, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_4_3 : value p1032 p2310 1 9 1 (.live [5, 4, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_4_3 : value p1032 p2310 1 9 1 (.live [6, 4, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_4_3 : value p1032 p2310 1 9 1 (.live [7, 4, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_4_3 : value p1032 p2310 1 9 1 (.live [8, 4, 3] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u4_3_0 : value p1032 p2310 1 8 2 (.live [4, 3, 0] 12) = 30 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 9), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8), (.live [8, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_4 (join4 p1032p2310q1n9d1m8u1_5_4 (join4 p1032p2310q1n9d1m8u2_5_4 (join4 p1032p2310q1n9d1m8u3_5_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_3 (join4 p1032p2310q1n9d1m8u6_4_3 (join4 p1032p2310q1n9d1m8u7_4_3 (join4 p1032p2310q1n9d1m8u8_4_3 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_6_4 : value p1032 p2310 1 9 1 (.live [0, 6, 4] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_6_4 : value p1032 p2310 1 9 1 (.live [1, 6, 4] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_6_4 : value p1032 p2310 1 9 1 (.live [2, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_6_4 : value p1032 p2310 1 9 1 (.live [3, 6, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_5_3 : value p1032 p2310 1 9 1 (.live [6, 5, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_5_3 : value p1032 p2310 1 9 1 (.live [7, 5, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_5_3 : value p1032 p2310 1 9 1 (.live [8, 5, 3] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u5_3_0 : value p1032 p2310 1 8 2 (.live [5, 3, 0] 12) = 36 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8), (.live [8, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_4 (join4 p1032p2310q1n9d1m8u1_6_4 (join4 p1032p2310q1n9d1m8u2_6_4 (join4 p1032p2310q1n9d1m8u3_6_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_3 (join4 p1032p2310q1n9d1m8u7_5_3 (join4 p1032p2310q1n9d1m8u8_5_3 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_7_4 : value p1032 p2310 1 9 1 (.live [0, 7, 4] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_7_4 : value p1032 p2310 1 9 1 (.live [1, 7, 4] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_7_4 : value p1032 p2310 1 9 1 (.live [2, 7, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_7_4 : value p1032 p2310 1 9 1 (.live [3, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_6_3 : value p1032 p2310 1 9 1 (.live [7, 6, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_6_3 : value p1032 p2310 1 9 1 (.live [8, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u6_3_0 : value p1032 p2310 1 8 2 (.live [6, 3, 0] 12) = 43 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 3] 8), (.live [8, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_4 (join4 p1032p2310q1n9d1m8u1_7_4 (join4 p1032p2310q1n9d1m8u2_7_4 (join4 p1032p2310q1n9d1m8u3_7_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_3 (join4 p1032p2310q1n9d1m8u8_6_3 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_8_4 : value p1032 p2310 1 9 1 (.live [0, 8, 4] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_8_4 : value p1032 p2310 1 9 1 (.live [1, 8, 4] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_8_4 : value p1032 p2310 1 9 1 (.live [2, 8, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_8_4 : value p1032 p2310 1 9 1 (.live [3, 8, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_7_3 : value p1032 p2310 1 9 1 (.live [8, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u7_3_0 : value p1032 p2310 1 8 2 (.live [7, 3, 0] 12) = 51 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 4] 8), (.live [1, 8, 4] 8), (.live [2, 8, 4] 8), (.live [3, 8, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_4 (join4 p1032p2310q1n9d1m8u1_8_4 (join4 p1032p2310q1n9d1m8u2_8_4 (join4 p1032p2310q1n9d1m8u3_8_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_3 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u3_0 : value p1032 p2310 1 7 3 (.live [3, 0] 14) = 170 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4, 3, 0] 12), (.live [5, 3, 0] 12), (.live [6, 3, 0] 12), (.live [7, 3, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_4_1 (join4 p1032p2310q1n8d2m12u1 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3 (join4 p1032p2310q1n8d2m12u4_3_0 (join4 p1032p2310q1n8d2m12u5_3_0 (join4 p1032p2310q1n8d2m12u6_3_0 (join4 p1032p2310q1n8d2m12u7_3_0 doneSum4))))))))
theorem p1032p2310q1n6d4m7u0_4_3 : value p1032 p2310 1 6 4 (.live [0, 4, 3] 7) = 3569 := by
  refine node p1032 p2310 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), (.live [3, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u1_0 (join4 p1032p2310q1n7d3m14u2_0 (join4 p1032p2310q1n7d3m14u3_0 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n9d1m9u2_0 : value p1032 p2310 1 9 1 (.live [2, 0] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [2, 0] (by decide +kernel)
theorem p1032p2310q1n8d2m12u0_3_2 : value p1032 p2310 1 8 2 (.live [0, 3, 2] 12) = 20 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m9u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m9u2_1 : value p1032 p2310 1 9 1 (.live [2, 1] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [2, 1] (by decide +kernel)
theorem p1032p2310q1n8d2m12u1_3_2 : value p1032 p2310 1 8 2 (.live [1, 3, 2] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 9), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m9u2_1 (join4 p1032p2310q1n9d1m8u3_1 (join4 p1032p2310q1n9d1m8u4_1 (join4 p1032p2310q1n9d1m8u5_1 (join4 p1032p2310q1n9d1m8u6_1 (join4 p1032p2310q1n9d1m8u7_1 (join4 p1032p2310q1n9d1m8u8_1 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u3_2_1 : value p1032 p2310 1 8 2 (.live [3, 2, 1] 12) = 31 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 9), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8), (.live [8, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_4_3 (join4 p1032p2310q1n9d1m8u1_4_3 (join4 p1032p2310q1n9d1m8u2_4_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m8u4_3_2 (join4 p1032p2310q1n9d1m8u5_3_2 (join4 p1032p2310q1n9d1m8u6_3_2 (join4 p1032p2310q1n9d1m8u7_3_2 (join4 p1032p2310q1n9d1m8u8_3_2 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u4_2_1 : value p1032 p2310 1 8 2 (.live [4, 2, 1] 12) = 36 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8), (.live [8, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_3 (join4 p1032p2310q1n9d1m8u1_5_3 (join4 p1032p2310q1n9d1m8u2_5_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_2 (join4 p1032p2310q1n9d1m8u6_4_2 (join4 p1032p2310q1n9d1m8u7_4_2 (join4 p1032p2310q1n9d1m8u8_4_2 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u5_2_1 : value p1032 p2310 1 8 2 (.live [5, 2, 1] 12) = 42 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8), (.live [8, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_3 (join4 p1032p2310q1n9d1m8u1_6_3 (join4 p1032p2310q1n9d1m8u2_6_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_2 (join4 p1032p2310q1n9d1m8u7_5_2 (join4 p1032p2310q1n9d1m8u8_5_2 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u6_2_1 : value p1032 p2310 1 8 2 (.live [6, 2, 1] 12) = 49 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 2] 8), (.live [8, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_3 (join4 p1032p2310q1n9d1m8u1_7_3 (join4 p1032p2310q1n9d1m8u2_7_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_2 (join4 p1032p2310q1n9d1m8u8_6_2 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u7_2_1 : value p1032 p2310 1 8 2 (.live [7, 2, 1] 12) = 57 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 3] 8), (.live [1, 8, 3] 8), (.live [2, 8, 3] 8), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_3 (join4 p1032p2310q1n9d1m8u1_8_3 (join4 p1032p2310q1n9d1m8u2_8_3 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_2 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u2_1 : value p1032 p2310 1 7 3 (.live [2, 1] 14) = 245 := by
  refine node p1032 p2310 (states := [(.live [0, 3, 2] 12), (.live [1, 3, 2] 12), (.live [2] 12), (.live [3, 2, 1] 12), (.live [4, 2, 1] 12), (.live [5, 2, 1] 12), (.live [6, 2, 1] 12), (.live [7, 2, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_3_2 (join4 p1032p2310q1n8d2m12u1_3_2 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3_2_1 (join4 p1032p2310q1n8d2m12u4_2_1 (join4 p1032p2310q1n8d2m12u5_2_1 (join4 p1032p2310q1n8d2m12u6_2_1 (join4 p1032p2310q1n8d2m12u7_2_1 doneSum4))))))))
theorem p1032p2310q1n8d2m12u0_4_2 : value p1032 p2310 1 8 2 (.live [0, 4, 2] 12) = 20 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m9u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u1_4_2 : value p1032 p2310 1 8 2 (.live [1, 4, 2] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 9), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m9u2_1 (join4 p1032p2310q1n9d1m8u3_1 (join4 p1032p2310q1n9d1m8u4_1 (join4 p1032p2310q1n9d1m8u5_1 (join4 p1032p2310q1n9d1m8u6_1 (join4 p1032p2310q1n9d1m8u7_1 (join4 p1032p2310q1n9d1m8u8_1 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u4_3_1 : value p1032 p2310 1 8 2 (.live [4, 3, 1] 12) = 30 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 9), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8), (.live [8, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_4 (join4 p1032p2310q1n9d1m8u1_5_4 (join4 p1032p2310q1n9d1m8u2_5_4 (join4 p1032p2310q1n9d1m8u3_5_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_3 (join4 p1032p2310q1n9d1m8u6_4_3 (join4 p1032p2310q1n9d1m8u7_4_3 (join4 p1032p2310q1n9d1m8u8_4_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u5_3_1 : value p1032 p2310 1 8 2 (.live [5, 3, 1] 12) = 36 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8), (.live [8, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_4 (join4 p1032p2310q1n9d1m8u1_6_4 (join4 p1032p2310q1n9d1m8u2_6_4 (join4 p1032p2310q1n9d1m8u3_6_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_3 (join4 p1032p2310q1n9d1m8u7_5_3 (join4 p1032p2310q1n9d1m8u8_5_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u6_3_1 : value p1032 p2310 1 8 2 (.live [6, 3, 1] 12) = 43 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 3] 8), (.live [8, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_4 (join4 p1032p2310q1n9d1m8u1_7_4 (join4 p1032p2310q1n9d1m8u2_7_4 (join4 p1032p2310q1n9d1m8u3_7_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_3 (join4 p1032p2310q1n9d1m8u8_6_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u7_3_1 : value p1032 p2310 1 8 2 (.live [7, 3, 1] 12) = 51 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 4] 8), (.live [1, 8, 4] 8), (.live [2, 8, 4] 8), (.live [3, 8, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_4 (join4 p1032p2310q1n9d1m8u1_8_4 (join4 p1032p2310q1n9d1m8u2_8_4 (join4 p1032p2310q1n9d1m8u3_8_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_3 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u3_1 : value p1032 p2310 1 7 3 (.live [3, 1] 14) = 190 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 2] 12), (.live [1, 4, 2] 12), (.live [2] 12), (.live [3] 12), (.live [4, 3, 1] 12), (.live [5, 3, 1] 12), (.live [6, 3, 1] 12), (.live [7, 3, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_4_2 (join4 p1032p2310q1n8d2m12u1_4_2 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3 (join4 p1032p2310q1n8d2m12u4_3_1 (join4 p1032p2310q1n8d2m12u5_3_1 (join4 p1032p2310q1n8d2m12u6_3_1 (join4 p1032p2310q1n8d2m12u7_3_1 doneSum4))))))))
theorem p1032p2310q1n6d4m7u1_4_3 : value p1032 p2310 1 6 4 (.live [1, 4, 3] 7) = 4035 := by
  refine node p1032 p2310 (states := [.full, .full, (.live [2, 1] 14), (.live [3, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u2_1 (join4 p1032p2310q1n7d3m14u3_1 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n9d1m9u3_0 : value p1032 p2310 1 9 1 (.live [3, 0] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [3, 0] (by decide +kernel)
theorem p1032p2310q1n8d2m12u0_4_3 : value p1032 p2310 1 8 2 (.live [0, 4, 3] 12) = 30 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m9u2_0 (join4 p1032p2310q1n9d1m9u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m9u3_1 : value p1032 p2310 1 9 1 (.live [3, 1] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [3, 1] (by decide +kernel)
theorem p1032p2310q1n8d2m12u1_4_3 : value p1032 p2310 1 8 2 (.live [1, 4, 3] 12) = 20 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 9), (.live [3, 1] 9), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m9u2_1 (join4 p1032p2310q1n9d1m9u3_1 (join4 p1032p2310q1n9d1m8u4_1 (join4 p1032p2310q1n9d1m8u5_1 (join4 p1032p2310q1n9d1m8u6_1 (join4 p1032p2310q1n9d1m8u7_1 (join4 p1032p2310q1n9d1m8u8_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m9u3_2 : value p1032 p2310 1 9 1 (.live [3, 2] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [3, 2] (by decide +kernel)
theorem p1032p2310q1n8d2m12u2_4_3 : value p1032 p2310 1 8 2 (.live [2, 4, 3] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 9), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2 (join4 p1032p2310q1n9d1m9u3_2 (join4 p1032p2310q1n9d1m8u4_2 (join4 p1032p2310q1n9d1m8u5_2 (join4 p1032p2310q1n9d1m8u6_2 (join4 p1032p2310q1n9d1m8u7_2 (join4 p1032p2310q1n9d1m8u8_2 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u4_3_2 : value p1032 p2310 1 8 2 (.live [4, 3, 2] 12) = 30 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 9), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8), (.live [8, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_4 (join4 p1032p2310q1n9d1m8u1_5_4 (join4 p1032p2310q1n9d1m8u2_5_4 (join4 p1032p2310q1n9d1m8u3_5_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_3 (join4 p1032p2310q1n9d1m8u6_4_3 (join4 p1032p2310q1n9d1m8u7_4_3 (join4 p1032p2310q1n9d1m8u8_4_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u5_3_2 : value p1032 p2310 1 8 2 (.live [5, 3, 2] 12) = 36 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8), (.live [8, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_4 (join4 p1032p2310q1n9d1m8u1_6_4 (join4 p1032p2310q1n9d1m8u2_6_4 (join4 p1032p2310q1n9d1m8u3_6_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_3 (join4 p1032p2310q1n9d1m8u7_5_3 (join4 p1032p2310q1n9d1m8u8_5_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u6_3_2 : value p1032 p2310 1 8 2 (.live [6, 3, 2] 12) = 43 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 3] 8), (.live [8, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_4 (join4 p1032p2310q1n9d1m8u1_7_4 (join4 p1032p2310q1n9d1m8u2_7_4 (join4 p1032p2310q1n9d1m8u3_7_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_3 (join4 p1032p2310q1n9d1m8u8_6_3 doneSum4)))))))))
theorem p1032p2310q1n8d2m12u7_3_2 : value p1032 p2310 1 8 2 (.live [7, 3, 2] 12) = 51 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 4] 8), (.live [1, 8, 4] 8), (.live [2, 8, 4] 8), (.live [3, 8, 4] 8), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_4 (join4 p1032p2310q1n9d1m8u1_8_4 (join4 p1032p2310q1n9d1m8u2_8_4 (join4 p1032p2310q1n9d1m8u3_8_4 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_3 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u3_2 : value p1032 p2310 1 7 3 (.live [3, 2] 14) = 220 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 3] 12), (.live [1, 4, 3] 12), (.live [2, 4, 3] 12), (.live [3] 12), (.live [4, 3, 2] 12), (.live [5, 3, 2] 12), (.live [6, 3, 2] 12), (.live [7, 3, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_4_3 (join4 p1032p2310q1n8d2m12u1_4_3 (join4 p1032p2310q1n8d2m12u2_4_3 (join4 p1032p2310q1n8d2m12u3 (join4 p1032p2310q1n8d2m12u4_3_2 (join4 p1032p2310q1n8d2m12u5_3_2 (join4 p1032p2310q1n8d2m12u6_3_2 (join4 p1032p2310q1n8d2m12u7_3_2 doneSum4))))))))
theorem p1032p2310q1n6d4m7u2_4_3 : value p1032 p2310 1 6 4 (.live [2, 4, 3] 7) = 4540 := by
  refine node p1032 p2310 (states := [.full, .full, .full, (.live [3, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u3_2 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u3 : value p1032 p2310 1 6 4 (.live [3] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n9d1m8u1_0 : value p1032 p2310 1 9 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u0 : value p1032 p2310 1 8 2 (.live [0] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1_0 (join4 p1032p2310q1n9d1m8u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u4 : value p1032 p2310 1 9 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_4 : value p1032 p2310 1 9 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_4 : value p1032 p2310 1 9 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_4 : value p1032 p2310 1 9 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_4 : value p1032 p2310 1 9 1 (.live [8, 4] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u4 : value p1032 p2310 1 8 2 (.live [4] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2 (join4 p1032p2310q1n9d1m8u3 (join4 p1032p2310q1n9d1m8u4 (join4 p1032p2310q1n9d1m8u5_4 (join4 p1032p2310q1n9d1m8u6_4 (join4 p1032p2310q1n9d1m8u7_4 (join4 p1032p2310q1n9d1m8u8_4 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_6_5 : value p1032 p2310 1 9 1 (.live [0, 6, 5] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_6_5 : value p1032 p2310 1 9 1 (.live [1, 6, 5] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_6_5 : value p1032 p2310 1 9 1 (.live [2, 6, 5] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_6_5 : value p1032 p2310 1 9 1 (.live [3, 6, 5] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_6_5 : value p1032 p2310 1 9 1 (.live [4, 6, 5] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5 : value p1032 p2310 1 9 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_5_4 : value p1032 p2310 1 9 1 (.live [6, 5, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_5_4 : value p1032 p2310 1 9 1 (.live [7, 5, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_5_4 : value p1032 p2310 1 9 1 (.live [8, 5, 4] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u5_4 : value p1032 p2310 1 8 2 (.live [5, 4] 12) = 21 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 5] 8), (.live [1, 6, 5] 8), (.live [2, 6, 5] 8), (.live [3, 6, 5] 8), (.live [4, 6, 5] 8), (.live [5] 8), (.live [6, 5, 4] 8), (.live [7, 5, 4] 8), (.live [8, 5, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_5 (join4 p1032p2310q1n9d1m8u1_6_5 (join4 p1032p2310q1n9d1m8u2_6_5 (join4 p1032p2310q1n9d1m8u3_6_5 (join4 p1032p2310q1n9d1m8u4_6_5 (join4 p1032p2310q1n9d1m8u5 (join4 p1032p2310q1n9d1m8u6_5_4 (join4 p1032p2310q1n9d1m8u7_5_4 (join4 p1032p2310q1n9d1m8u8_5_4 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_7_5 : value p1032 p2310 1 9 1 (.live [0, 7, 5] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_7_5 : value p1032 p2310 1 9 1 (.live [1, 7, 5] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_7_5 : value p1032 p2310 1 9 1 (.live [2, 7, 5] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_7_5 : value p1032 p2310 1 9 1 (.live [3, 7, 5] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_7_5 : value p1032 p2310 1 9 1 (.live [4, 7, 5] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6 : value p1032 p2310 1 9 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_6_4 : value p1032 p2310 1 9 1 (.live [7, 6, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_6_4 : value p1032 p2310 1 9 1 (.live [8, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u6_4 : value p1032 p2310 1 8 2 (.live [6, 4] 12) = 18 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 5] 8), (.live [1, 7, 5] 8), (.live [2, 7, 5] 8), (.live [3, 7, 5] 8), (.live [4, 7, 5] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 4] 8), (.live [8, 6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_5 (join4 p1032p2310q1n9d1m8u1_7_5 (join4 p1032p2310q1n9d1m8u2_7_5 (join4 p1032p2310q1n9d1m8u3_7_5 (join4 p1032p2310q1n9d1m8u4_7_5 (join4 p1032p2310q1n9d1m8u5 (join4 p1032p2310q1n9d1m8u6 (join4 p1032p2310q1n9d1m8u7_6_4 (join4 p1032p2310q1n9d1m8u8_6_4 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_8_5 : value p1032 p2310 1 9 1 (.live [0, 8, 5] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_8_5 : value p1032 p2310 1 9 1 (.live [1, 8, 5] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_8_5 : value p1032 p2310 1 9 1 (.live [2, 8, 5] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_8_5 : value p1032 p2310 1 9 1 (.live [3, 8, 5] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_8_5 : value p1032 p2310 1 9 1 (.live [4, 8, 5] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7 : value p1032 p2310 1 9 1 (.live [7] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_7_4 : value p1032 p2310 1 9 1 (.live [8, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u7_4 : value p1032 p2310 1 8 2 (.live [7, 4] 12) = 16 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 5] 8), (.live [1, 8, 5] 8), (.live [2, 8, 5] 8), (.live [3, 8, 5] 8), (.live [4, 8, 5] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8, 7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_5 (join4 p1032p2310q1n9d1m8u1_8_5 (join4 p1032p2310q1n9d1m8u2_8_5 (join4 p1032p2310q1n9d1m8u3_8_5 (join4 p1032p2310q1n9d1m8u4_8_5 (join4 p1032p2310q1n9d1m8u5 (join4 p1032p2310q1n9d1m8u6 (join4 p1032p2310q1n9d1m8u7 (join4 p1032p2310q1n9d1m8u8_7_4 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u4 : value p1032 p2310 1 7 3 (.live [4] 14) = 55 := by
  refine node p1032 p2310 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4] 12), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0 (join4 p1032p2310q1n8d2m12u1 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3 (join4 p1032p2310q1n8d2m12u4 (join4 p1032p2310q1n8d2m12u5_4 (join4 p1032p2310q1n8d2m12u6_4 (join4 p1032p2310q1n8d2m12u7_4 doneSum4))))))))
theorem p1032p2310q1n6d4m7u4_3_2 : value p1032 p2310 1 6 4 (.live [4, 3, 2] 7) = 4375 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, (.live [4] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u4 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n9d1m8u6_5 : value p1032 p2310 1 9 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_5 : value p1032 p2310 1 9 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_5 : value p1032 p2310 1 9 1 (.live [8, 5] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u5 : value p1032 p2310 1 8 2 (.live [5] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2 (join4 p1032p2310q1n9d1m8u3 (join4 p1032p2310q1n9d1m8u4 (join4 p1032p2310q1n9d1m8u5 (join4 p1032p2310q1n9d1m8u6_5 (join4 p1032p2310q1n9d1m8u7_5 (join4 p1032p2310q1n9d1m8u8_5 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_7_6 : value p1032 p2310 1 9 1 (.live [0, 7, 6] 8) = 6 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_7_6 : value p1032 p2310 1 9 1 (.live [1, 7, 6] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_7_6 : value p1032 p2310 1 9 1 (.live [2, 7, 6] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_7_6 : value p1032 p2310 1 9 1 (.live [3, 7, 6] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_7_6 : value p1032 p2310 1 9 1 (.live [4, 7, 6] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_7_6 : value p1032 p2310 1 9 1 (.live [5, 7, 6] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_6_5 : value p1032 p2310 1 9 1 (.live [7, 6, 5] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_6_5 : value p1032 p2310 1 9 1 (.live [8, 6, 5] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u6_5 : value p1032 p2310 1 8 2 (.live [6, 5] 12) = 24 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 6] 8), (.live [1, 7, 6] 8), (.live [2, 7, 6] 8), (.live [3, 7, 6] 8), (.live [4, 7, 6] 8), (.live [5, 7, 6] 8), (.live [6] 8), (.live [7, 6, 5] 8), (.live [8, 6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_6 (join4 p1032p2310q1n9d1m8u1_7_6 (join4 p1032p2310q1n9d1m8u2_7_6 (join4 p1032p2310q1n9d1m8u3_7_6 (join4 p1032p2310q1n9d1m8u4_7_6 (join4 p1032p2310q1n9d1m8u5_7_6 (join4 p1032p2310q1n9d1m8u6 (join4 p1032p2310q1n9d1m8u7_6_5 (join4 p1032p2310q1n9d1m8u8_6_5 doneSum4)))))))))
end Races.Cert
