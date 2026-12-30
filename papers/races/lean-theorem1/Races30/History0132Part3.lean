import Races30.History0132Part2
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0132p3012q1n9d1m8u0_7_2 : value p0132 p3012 1 9 1 (.live [0, 7, 2] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_7_2 : value p0132 p3012 1 9 1 (.live [1, 7, 2] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u6_1 : value p0132 p3012 1 8 2 (.live [6, 1] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_7_2 (join4 p0132p3012q1n9d1m8u1_7_2 (join4 p0132p3012q1n9d1m8u2_7 (join4 p0132p3012q1n9d1m8u3_7 (join4 p0132p3012q1n9d1m8u4_7 (join4 p0132p3012q1n9d1m8u5_7 (join4 p0132p3012q1n9d1m8u6_7 (join4 p0132p3012q1n9d1m8u7_6 (join4 p0132p3012q1n9d1m8u8_6 doneSum4)))))))))
theorem p0132p3012q1n8d2m13u7_1 : value p0132 p3012 1 8 2 (.live [7, 1] 13) = 90 :=
  forced_value p0132 p3012 1 8 2 13 [7, 1] (by decide +kernel)
theorem p0132p3012q1n7d3m14u1_2_6 : value p0132 p3012 1 7 3 (.live [1, 2, 6] 14) = 223 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 3] 12), (.live [1, 2, 3] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_2_3 (join4 p0132p3012q1n8d2m12u1_2_3 (join4 p0132p3012q1n8d2m12u2_1 (join4 p0132p3012q1n8d2m12u3_1 (join4 p0132p3012q1n8d2m12u4_1 (join4 p0132p3012q1n8d2m12u5_1 (join4 p0132p3012q1n8d2m12u6_1 (join4 p0132p3012q1n8d2m13u7_1 doneSum4))))))))
theorem p0132p3012q1n6d4m7u1_5_4 : value p0132 p3012 1 6 4 (.live [1, 5, 4] 7) = 3976 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 6] 14), (.live [1, 2, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n7d3m14u0_2_6 (join4 p0132p3012q1n7d3m14u1_2_6 (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_1_4 : value p0132 p3012 1 8 2 (.live [0, 1, 4] 12) = 47 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_2 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u0_3_6 : value p0132 p3012 1 7 3 (.live [0, 3, 6] 14) = 143 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 4] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_1_4 (join4 p0132p3012q1n8d2m12u1_0 (join4 p0132p3012q1n8d2m12u2_0 (join4 p0132p3012q1n8d2m12u3_0 (join4 p0132p3012q1n8d2m12u4_0 (join4 p0132p3012q1n8d2m12u5_0 (join4 p0132p3012q1n8d2m12u6_0 (join4 p0132p3012q1n8d2m13u7_0 doneSum4))))))))
theorem p0132p3012q1n8d2m12u0_2_4 : value p0132 p3012 1 8 2 (.live [0, 2, 4] 12) = 46 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_3 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u1_2_4 : value p0132 p3012 1 8 2 (.live [1, 2, 4] 12) = 52 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_3 (join4 p0132p3012q1n9d1m8u1_2_3 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m9u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u1_3_6 : value p0132 p3012 1 7 3 (.live [1, 3, 6] 14) = 203 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 4] 12), (.live [1, 2, 4] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_2_4 (join4 p0132p3012q1n8d2m12u1_2_4 (join4 p0132p3012q1n8d2m12u2_1 (join4 p0132p3012q1n8d2m12u3_1 (join4 p0132p3012q1n8d2m12u4_1 (join4 p0132p3012q1n8d2m12u5_1 (join4 p0132p3012q1n8d2m12u6_1 (join4 p0132p3012q1n8d2m13u7_1 doneSum4))))))))
theorem p0132p3012q1n9d1m8u0_1_4 : value p0132 p3012 1 9 1 (.live [0, 1, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u0_3_4 : value p0132 p3012 1 8 2 (.live [0, 3, 4] 12) = 45 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_4 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_2_4 : value p0132 p3012 1 9 1 (.live [0, 2, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_2_4 : value p0132 p3012 1 9 1 (.live [1, 2, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u1_3_4 : value p0132 p3012 1 8 2 (.live [1, 3, 4] 12) = 50 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_4 (join4 p0132p3012q1n9d1m8u1_2_4 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m9u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_3_4 : value p0132 p3012 1 9 1 (.live [0, 3, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_3_4 : value p0132 p3012 1 9 1 (.live [1, 3, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_3_4 : value p0132 p3012 1 9 1 (.live [2, 3, 4] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n9d1m9u5_2 : value p0132 p3012 1 9 1 (.live [5, 2] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [5, 2] (by decide +kernel)
theorem p0132p3012q1n9d1m9u6_2 : value p0132 p3012 1 9 1 (.live [6, 2] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [6, 2] (by decide +kernel)
theorem p0132p3012q1n9d1m9u7_2 : value p0132 p3012 1 9 1 (.live [7, 2] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [7, 2] (by decide +kernel)
theorem p0132p3012q1n9d1m9u8_2 : value p0132 p3012 1 9 1 (.live [8, 2] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [8, 2] (by decide +kernel)
theorem p0132p3012q1n8d2m12u2_3_4 : value p0132 p3012 1 8 2 (.live [2, 3, 4] 12) = 55 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 9), (.live [6, 2] 9), (.live [7, 2] 9), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_4 (join4 p0132p3012q1n9d1m8u1_3_4 (join4 p0132p3012q1n9d1m8u2_3_4 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m9u5_2 (join4 p0132p3012q1n9d1m9u6_2 (join4 p0132p3012q1n9d1m9u7_2 (join4 p0132p3012q1n9d1m9u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_4_3 : value p0132 p3012 1 9 1 (.live [0, 4, 3] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_4_3 : value p0132 p3012 1 9 1 (.live [1, 4, 3] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_4_3 : value p0132 p3012 1 9 1 (.live [2, 4, 3] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u3_2 : value p0132 p3012 1 8 2 (.live [3, 2] 12) = 6 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_4_3 (join4 p0132p3012q1n9d1m8u1_4_3 (join4 p0132p3012q1n9d1m8u2_4_3 (join4 p0132p3012q1n9d1m8u3_4 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m8u6_3 (join4 p0132p3012q1n9d1m8u7_3 (join4 p0132p3012q1n9d1m8u8_3 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_5_3 : value p0132 p3012 1 9 1 (.live [0, 5, 3] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_5_3 : value p0132 p3012 1 9 1 (.live [1, 5, 3] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_5_3 : value p0132 p3012 1 9 1 (.live [2, 5, 3] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u4_2 : value p0132 p3012 1 8 2 (.live [4, 2] 12) = 6 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_5_3 (join4 p0132p3012q1n9d1m8u1_5_3 (join4 p0132p3012q1n9d1m8u2_5_3 (join4 p0132p3012q1n9d1m8u3_5 (join4 p0132p3012q1n9d1m8u4_5 (join4 p0132p3012q1n9d1m8u5_4 (join4 p0132p3012q1n9d1m8u6_4 (join4 p0132p3012q1n9d1m8u7_4 (join4 p0132p3012q1n9d1m8u8_4 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_6_3 : value p0132 p3012 1 9 1 (.live [0, 6, 3] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_6_3 : value p0132 p3012 1 9 1 (.live [1, 6, 3] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_6_3 : value p0132 p3012 1 9 1 (.live [2, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u5_2 : value p0132 p3012 1 8 2 (.live [5, 2] 12) = 6 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_6_3 (join4 p0132p3012q1n9d1m8u1_6_3 (join4 p0132p3012q1n9d1m8u2_6_3 (join4 p0132p3012q1n9d1m8u3_6 (join4 p0132p3012q1n9d1m8u4_6 (join4 p0132p3012q1n9d1m8u5_6 (join4 p0132p3012q1n9d1m8u6_5 (join4 p0132p3012q1n9d1m8u7_5 (join4 p0132p3012q1n9d1m8u8_5 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_7_3 : value p0132 p3012 1 9 1 (.live [0, 7, 3] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_7_3 : value p0132 p3012 1 9 1 (.live [1, 7, 3] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_7_3 : value p0132 p3012 1 9 1 (.live [2, 7, 3] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u6_2 : value p0132 p3012 1 8 2 (.live [6, 2] 12) = 6 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_7_3 (join4 p0132p3012q1n9d1m8u1_7_3 (join4 p0132p3012q1n9d1m8u2_7_3 (join4 p0132p3012q1n9d1m8u3_7 (join4 p0132p3012q1n9d1m8u4_7 (join4 p0132p3012q1n9d1m8u5_7 (join4 p0132p3012q1n9d1m8u6_7 (join4 p0132p3012q1n9d1m8u7_6 (join4 p0132p3012q1n9d1m8u8_6 doneSum4)))))))))
theorem p0132p3012q1n8d2m13u7_2 : value p0132 p3012 1 8 2 (.live [7, 2] 13) = 90 :=
  forced_value p0132 p3012 1 8 2 13 [7, 2] (by decide +kernel)
theorem p0132p3012q1n7d3m14u2_3_6 : value p0132 p3012 1 7 3 (.live [2, 3, 6] 14) = 264 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_3_4 (join4 p0132p3012q1n8d2m12u1_3_4 (join4 p0132p3012q1n8d2m12u2_3_4 (join4 p0132p3012q1n8d2m12u3_2 (join4 p0132p3012q1n8d2m12u4_2 (join4 p0132p3012q1n8d2m12u5_2 (join4 p0132p3012q1n8d2m12u6_2 (join4 p0132p3012q1n8d2m13u7_2 doneSum4))))))))
theorem p0132p3012q1n6d4m7u2_5_4 : value p0132 p3012 1 6 4 (.live [2, 5, 4] 7) = 3490 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 6] 14), (.live [1, 3, 6] 14), (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n7d3m14u0_3_6 (join4 p0132p3012q1n7d3m14u1_3_6 (join4 p0132p3012q1n7d3m14u2_3_6 (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_1_5 : value p0132 p3012 1 8 2 (.live [0, 1, 5] 12) = 37 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_2 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u0_4_6 : value p0132 p3012 1 7 3 (.live [0, 4, 6] 14) = 133 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 5] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_1_5 (join4 p0132p3012q1n8d2m12u1_0 (join4 p0132p3012q1n8d2m12u2_0 (join4 p0132p3012q1n8d2m12u3_0 (join4 p0132p3012q1n8d2m12u4_0 (join4 p0132p3012q1n8d2m12u5_0 (join4 p0132p3012q1n8d2m12u6_0 (join4 p0132p3012q1n8d2m13u7_0 doneSum4))))))))
theorem p0132p3012q1n8d2m12u0_2_5 : value p0132 p3012 1 8 2 (.live [0, 2, 5] 12) = 36 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_3 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u1_2_5 : value p0132 p3012 1 8 2 (.live [1, 2, 5] 12) = 42 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_3 (join4 p0132p3012q1n9d1m8u1_2_3 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u1_4_6 : value p0132 p3012 1 7 3 (.live [1, 4, 6] 14) = 183 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 5] 12), (.live [1, 2, 5] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_2_5 (join4 p0132p3012q1n8d2m12u1_2_5 (join4 p0132p3012q1n8d2m12u2_1 (join4 p0132p3012q1n8d2m12u3_1 (join4 p0132p3012q1n8d2m12u4_1 (join4 p0132p3012q1n8d2m12u5_1 (join4 p0132p3012q1n8d2m12u6_1 (join4 p0132p3012q1n8d2m13u7_1 doneSum4))))))))
theorem p0132p3012q1n8d2m12u0_3_5 : value p0132 p3012 1 8 2 (.live [0, 3, 5] 12) = 35 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_4 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u1_3_5 : value p0132 p3012 1 8 2 (.live [1, 3, 5] 12) = 40 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_4 (join4 p0132p3012q1n9d1m8u1_2_4 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u2_3_5 : value p0132 p3012 1 8 2 (.live [2, 3, 5] 12) = 45 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 9), (.live [7, 2] 9), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_4 (join4 p0132p3012q1n9d1m8u1_3_4 (join4 p0132p3012q1n9d1m8u2_3_4 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m9u6_2 (join4 p0132p3012q1n9d1m9u7_2 (join4 p0132p3012q1n9d1m9u8_2 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u2_4_6 : value p0132 p3012 1 7 3 (.live [2, 4, 6] 14) = 234 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 5] 12), (.live [1, 3, 5] 12), (.live [2, 3, 5] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_3_5 (join4 p0132p3012q1n8d2m12u1_3_5 (join4 p0132p3012q1n8d2m12u2_3_5 (join4 p0132p3012q1n8d2m12u3_2 (join4 p0132p3012q1n8d2m12u4_2 (join4 p0132p3012q1n8d2m12u5_2 (join4 p0132p3012q1n8d2m12u6_2 (join4 p0132p3012q1n8d2m13u7_2 doneSum4))))))))
theorem p0132p3012q1n9d1m8u0_1_5 : value p0132 p3012 1 9 1 (.live [0, 1, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u0_4_5 : value p0132 p3012 1 8 2 (.live [0, 4, 5] 12) = 34 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_5 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_2_5 : value p0132 p3012 1 9 1 (.live [0, 2, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_2_5 : value p0132 p3012 1 9 1 (.live [1, 2, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u1_4_5 : value p0132 p3012 1 8 2 (.live [1, 4, 5] 12) = 38 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_5 (join4 p0132p3012q1n9d1m8u1_2_5 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_3_5 : value p0132 p3012 1 9 1 (.live [0, 3, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_3_5 : value p0132 p3012 1 9 1 (.live [1, 3, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_3_5 : value p0132 p3012 1 9 1 (.live [2, 3, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u2_4_5 : value p0132 p3012 1 8 2 (.live [2, 4, 5] 12) = 42 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 9), (.live [7, 2] 9), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_5 (join4 p0132p3012q1n9d1m8u1_3_5 (join4 p0132p3012q1n9d1m8u2_3_5 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m9u6_2 (join4 p0132p3012q1n9d1m9u7_2 (join4 p0132p3012q1n9d1m9u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_4_5 : value p0132 p3012 1 9 1 (.live [0, 4, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_4_5 : value p0132 p3012 1 9 1 (.live [1, 4, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_4_5 : value p0132 p3012 1 9 1 (.live [2, 4, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_4_5 : value p0132 p3012 1 9 1 (.live [3, 4, 5] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m9u6_3 : value p0132 p3012 1 9 1 (.live [6, 3] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [6, 3] (by decide +kernel)
theorem p0132p3012q1n9d1m9u7_3 : value p0132 p3012 1 9 1 (.live [7, 3] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [7, 3] (by decide +kernel)
theorem p0132p3012q1n9d1m9u8_3 : value p0132 p3012 1 9 1 (.live [8, 3] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [8, 3] (by decide +kernel)
theorem p0132p3012q1n8d2m12u3_4_5 : value p0132 p3012 1 8 2 (.live [3, 4, 5] 12) = 46 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 9), (.live [7, 3] 9), (.live [8, 3] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_4_5 (join4 p0132p3012q1n9d1m8u1_4_5 (join4 p0132p3012q1n9d1m8u2_4_5 (join4 p0132p3012q1n9d1m8u3_4_5 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m9u6_3 (join4 p0132p3012q1n9d1m9u7_3 (join4 p0132p3012q1n9d1m9u8_3 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_5_4 : value p0132 p3012 1 9 1 (.live [0, 5, 4] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_5_4 : value p0132 p3012 1 9 1 (.live [1, 5, 4] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_5_4 : value p0132 p3012 1 9 1 (.live [2, 5, 4] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_5_4 : value p0132 p3012 1 9 1 (.live [3, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u4_3 : value p0132 p3012 1 8 2 (.live [4, 3] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_5_4 (join4 p0132p3012q1n9d1m8u1_5_4 (join4 p0132p3012q1n9d1m8u2_5_4 (join4 p0132p3012q1n9d1m8u3_5_4 (join4 p0132p3012q1n9d1m8u4_5 (join4 p0132p3012q1n9d1m8u5_4 (join4 p0132p3012q1n9d1m8u6_4 (join4 p0132p3012q1n9d1m8u7_4 (join4 p0132p3012q1n9d1m8u8_4 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_6_4 : value p0132 p3012 1 9 1 (.live [0, 6, 4] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_6_4 : value p0132 p3012 1 9 1 (.live [1, 6, 4] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_6_4 : value p0132 p3012 1 9 1 (.live [2, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_6_4 : value p0132 p3012 1 9 1 (.live [3, 6, 4] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u5_3 : value p0132 p3012 1 8 2 (.live [5, 3] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_6_4 (join4 p0132p3012q1n9d1m8u1_6_4 (join4 p0132p3012q1n9d1m8u2_6_4 (join4 p0132p3012q1n9d1m8u3_6_4 (join4 p0132p3012q1n9d1m8u4_6 (join4 p0132p3012q1n9d1m8u5_6 (join4 p0132p3012q1n9d1m8u6_5 (join4 p0132p3012q1n9d1m8u7_5 (join4 p0132p3012q1n9d1m8u8_5 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_7_4 : value p0132 p3012 1 9 1 (.live [0, 7, 4] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_7_4 : value p0132 p3012 1 9 1 (.live [1, 7, 4] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_7_4 : value p0132 p3012 1 9 1 (.live [2, 7, 4] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_7_4 : value p0132 p3012 1 9 1 (.live [3, 7, 4] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u6_3 : value p0132 p3012 1 8 2 (.live [6, 3] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_7_4 (join4 p0132p3012q1n9d1m8u1_7_4 (join4 p0132p3012q1n9d1m8u2_7_4 (join4 p0132p3012q1n9d1m8u3_7_4 (join4 p0132p3012q1n9d1m8u4_7 (join4 p0132p3012q1n9d1m8u5_7 (join4 p0132p3012q1n9d1m8u6_7 (join4 p0132p3012q1n9d1m8u7_6 (join4 p0132p3012q1n9d1m8u8_6 doneSum4)))))))))
theorem p0132p3012q1n8d2m13u7_3 : value p0132 p3012 1 8 2 (.live [7, 3] 13) = 90 :=
  forced_value p0132 p3012 1 8 2 13 [7, 3] (by decide +kernel)
theorem p0132p3012q1n7d3m14u3_4_6 : value p0132 p3012 1 7 3 (.live [3, 4, 6] 14) = 280 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_4_5 (join4 p0132p3012q1n8d2m12u1_4_5 (join4 p0132p3012q1n8d2m12u2_4_5 (join4 p0132p3012q1n8d2m12u3_4_5 (join4 p0132p3012q1n8d2m12u4_3 (join4 p0132p3012q1n8d2m12u5_3 (join4 p0132p3012q1n8d2m12u6_3 (join4 p0132p3012q1n8d2m13u7_3 doneSum4))))))))
theorem p0132p3012q1n6d4m7u3_5_4 : value p0132 p3012 1 6 4 (.live [3, 5, 4] 7) = 2990 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 6] 14), (.live [1, 4, 6] 14), (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n7d3m14u0_4_6 (join4 p0132p3012q1n7d3m14u1_4_6 (join4 p0132p3012q1n7d3m14u2_4_6 (join4 p0132p3012q1n7d3m14u3_4_6 (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u4_5 : value p0132 p3012 1 6 4 (.live [4, 5] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u5_4 : value p0132 p3012 1 6 4 (.live [5, 4] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n5d5m3u4_3 : value p0132 p3012 1 5 5 (.live [4, 3] 3) = 25019 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 4] 7), (.live [1, 5, 4] 7), (.live [2, 5, 4] 7), (.live [3, 5, 4] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n6d4m7u0_5_4 (join4 p0132p3012q1n6d4m7u1_5_4 (join4 p0132p3012q1n6d4m7u2_5_4 (join4 p0132p3012q1n6d4m7u3_5_4 (join4 p0132p3012q1n6d4m7u4_5 (join4 p0132p3012q1n6d4m7u5_4 doneSum4))))))
theorem p0132p3012q1n4d6m1u3_0 : value p0132 p3012 1 4 6 (.live [3, 0] 1) = 135839 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 1] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n5d5m3u0_4_1 (join4 p0132p3012q1n5d5m3u1_4 (join4 p0132p3012q1n5d5m3u2_4 (join4 p0132p3012q1n5d5m3u3_4 (join4 p0132p3012q1n5d5m3u4_3 doneSum4)))))
theorem p0132p3012p3012q1r6 : (dpRun 4 p0132 p3012 p3012 6).2 = 135839 := by
  exact high_end p0132 p3012 p3012 6 (u := [3, 0]) (by decide) (by decide +kernel) p0132p3012q1n4d6m1u3_0
theorem p0132p3012q0n7d3m14u3_0 : value p0132 p3012 0 7 3 (.live [3, 0] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [3, 0] (by decide +kernel)
theorem p0132p3012q0n7d3m14u4_0 : value p0132 p3012 0 7 3 (.live [4, 0] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [4, 0] (by decide +kernel)
theorem p0132p3012q0n7d3m14u5_0 : value p0132 p3012 0 7 3 (.live [5, 0] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [5, 0] (by decide +kernel)
theorem p0132p3012q0n7d3m14u6_0 : value p0132 p3012 0 7 3 (.live [6, 0] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [6, 0] (by decide +kernel)
theorem p0132p3012q0n6d4m7u0_1_2 : value p0132 p3012 0 6 4 (.live [0, 1, 2] 7) = 2160 := by
  refine node p0132 p3012 (states := [.full, .full, .full, (.live [3, 0] 14), (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 p0132p3012q0n7d3m14u3_0 (join4 p0132p3012q0n7d3m14u4_0 (join4 p0132p3012q0n7d3m14u5_0 (join4 p0132p3012q0n7d3m14u6_0 doneSum4)))))))
theorem p0132p3012q0n6d4m7u1_0 : value p0132 p3012 0 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u2_0 : value p0132 p3012 0 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m6u3_0 : value p0132 p3012 0 6 4 (.live [3, 0] 6) = 0 :=
  forced_value p0132 p3012 0 6 4 6 [3, 0] (by decide +kernel)
theorem p0132p3012q0n6d4m6u4_0 : value p0132 p3012 0 6 4 (.live [4, 0] 6) = 0 :=
  forced_value p0132 p3012 0 6 4 6 [4, 0] (by decide +kernel)
theorem p0132p3012q0n6d4m6u5_0 : value p0132 p3012 0 6 4 (.live [5, 0] 6) = 0 :=
  forced_value p0132 p3012 0 6 4 6 [5, 0] (by decide +kernel)
theorem p0132p3012q0n5d5m3u0_1_2 : value p0132 p3012 0 5 5 (.live [0, 1, 2] 3) = 12240 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n6d4m7u0_1_2 (join4 p0132p3012q0n6d4m7u1_0 (join4 p0132p3012q0n6d4m7u2_0 (join4 p0132p3012q0n6d4m6u3_0 (join4 p0132p3012q0n6d4m6u4_0 (join4 p0132p3012q0n6d4m6u5_0 doneSum4))))))
theorem p0132p3012q0n7d3m14u0_1_3 : value p0132 p3012 0 7 3 (.live [0, 1, 3] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [0, 1, 3] (by decide +kernel)
theorem p0132p3012q0n6d4m7u0_2_1 : value p0132 p3012 0 6 4 (.live [0, 2, 1] 7) = 4320 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n7d3m14u0_1_3 (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u1_2 : value p0132 p3012 0 6 4 (.live [1, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u2_1 : value p0132 p3012 0 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u3_1 : value p0132 p3012 0 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u4_1 : value p0132 p3012 0 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u5_1 : value p0132 p3012 0 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n5d5m3u1_0 : value p0132 p3012 0 5 5 (.live [1, 0] 3) = 29520 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 1] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n6d4m7u0_2_1 (join4 p0132p3012q0n6d4m7u1_2 (join4 p0132p3012q0n6d4m7u2_1 (join4 p0132p3012q0n6d4m7u3_1 (join4 p0132p3012q0n6d4m7u4_1 (join4 p0132p3012q0n6d4m7u5_1 doneSum4))))))
theorem p0132p3012q0n7d3m14u0_1_4 : value p0132 p3012 0 7 3 (.live [0, 1, 4] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [0, 1, 4] (by decide +kernel)
theorem p0132p3012q0n6d4m7u0_3_1 : value p0132 p3012 0 6 4 (.live [0, 3, 1] 7) = 4320 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n7d3m14u0_1_4 (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u1_3 : value p0132 p3012 0 6 4 (.live [1, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u2_3 : value p0132 p3012 0 6 4 (.live [2, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u3_2 : value p0132 p3012 0 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u4_2 : value p0132 p3012 0 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u5_2 : value p0132 p3012 0 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n5d5m3u2_0 : value p0132 p3012 0 5 5 (.live [2, 0] 3) = 29520 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 1] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n6d4m7u0_3_1 (join4 p0132p3012q0n6d4m7u1_3 (join4 p0132p3012q0n6d4m7u2_3 (join4 p0132p3012q0n6d4m7u3_2 (join4 p0132p3012q0n6d4m7u4_2 (join4 p0132p3012q0n6d4m7u5_2 doneSum4))))))
theorem p0132p3012q0n7d3m14u0_1_5 : value p0132 p3012 0 7 3 (.live [0, 1, 5] 14) = 0 :=
  forced_value p0132 p3012 0 7 3 14 [0, 1, 5] (by decide +kernel)
theorem p0132p3012q0n6d4m7u0_4_1 : value p0132 p3012 0 6 4 (.live [0, 4, 1] 7) = 4320 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n7d3m14u0_1_5 (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u1_4 : value p0132 p3012 0 6 4 (.live [1, 4] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u2_4 : value p0132 p3012 0 6 4 (.live [2, 4] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u3_4 : value p0132 p3012 0 6 4 (.live [3, 4] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u4_3 : value p0132 p3012 0 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n6d4m7u5_3 : value p0132 p3012 0 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) (join4 (full p0132 p3012 0 7 3) doneSum4)))))))
theorem p0132p3012q0n5d5m3u3_0 : value p0132 p3012 0 5 5 (.live [3, 0] 3) = 29520 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n6d4m7u0_4_1 (join4 p0132p3012q0n6d4m7u1_4 (join4 p0132p3012q0n6d4m7u2_4 (join4 p0132p3012q0n6d4m7u3_4 (join4 p0132p3012q0n6d4m7u4_3 (join4 p0132p3012q0n6d4m7u5_3 doneSum4))))))
theorem p0132p3012q0n5d5m2u4_0 : value p0132 p3012 0 5 5 (.live [4, 0] 2) = 0 :=
  forced_value p0132 p3012 0 5 5 2 [4, 0] (by decide +kernel)
theorem p0132p3012q0n4d6m1u0_1_3 : value p0132 p3012 0 4 6 (.live [0, 1, 3] 1) = 100800 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 2)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q0n5d5m3u0_1_2 (join4 p0132p3012q0n5d5m3u1_0 (join4 p0132p3012q0n5d5m3u2_0 (join4 p0132p3012q0n5d5m3u3_0 (join4 p0132p3012q0n5d5m2u4_0 doneSum4)))))
theorem p0132p3012p0132q0r6 : (dpRun 4 p0132 p3012 p0132 6).1 = 100800 := by
  exact low_end p0132 p3012 p0132 6 (u := [0, 1, 3]) (by decide) (by decide +kernel) p0132p3012q0n4d6m1u0_1_3
theorem beatp0132p3012 :
    (dpRun 4 p0132 p2013 p0132 4).2 * (dpRun 4 p0132 p3012 p3012 6).2 <
    (dpRun 4 p0132 p2013 p2013 4).1 * (dpRun 4 p0132 p3012 p0132 6).1 := by
  exact strict p0132p2013p0132q1r4 p0132p3012p3012q1r6 p0132p2013p2013q0r4 p0132p3012p0132q0r6 (by decide)
theorem p0132p3201q1n4d3m1u3_2 : value p0132 p3201 1 4 3 (.live [3, 2] 1) = 210 :=
  forced_value p0132 p3201 1 4 3 1 [3, 2] (by decide +kernel)
theorem p0132p3201p3201q1r3 : (dpRun 4 p0132 p3201 p3201 3).2 = 210 := by
  exact high_end p0132 p3201 p3201 3 (u := [3, 2]) (by decide) (by decide +kernel) p0132p3201q1n4d3m1u3_2
theorem p0132p3201q0n6d1m7u0_1 : value p0132 p3201 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u1_0 : value p0132 p3201 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u2_0_1 : value p0132 p3201 0 6 1 (.live [2, 0, 1] 7) = 3 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u3_0_1 : value p0132 p3201 0 6 1 (.live [3, 0, 1] 7) = 4 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u4_0_1 : value p0132 p3201 0 6 1 (.live [4, 0, 1] 7) = 5 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u5_0_1 : value p0132 p3201 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0132p3201q0n5d2m3u0_1 : value p0132 p3201 0 5 2 (.live [0, 1] 3) = 32 := by
  refine node p0132 p3201 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n6d1m7u0_1 (join4 p0132p3201q0n6d1m7u1_0 (join4 p0132p3201q0n6d1m7u2_0_1 (join4 p0132p3201q0n6d1m7u3_0_1 (join4 p0132p3201q0n6d1m7u4_0_1 (join4 p0132p3201q0n6d1m7u5_0_1 doneSum4))))))
theorem p0132p3201q0n6d1m7u0_2_1 : value p0132 p3201 0 6 1 (.live [0, 2, 1] 7) = 6 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u1_2 : value p0132 p3201 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u2_1 : value p0132 p3201 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u3_1 : value p0132 p3201 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u4_1 : value p0132 p3201 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u5_1 : value p0132 p3201 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n5d2m3u1_0 : value p0132 p3201 0 5 2 (.live [1, 0] 3) = 41 := by
  refine node p0132 p3201 (states := [(.live [0, 2, 1] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n6d1m7u0_2_1 (join4 p0132p3201q0n6d1m7u1_2 (join4 p0132p3201q0n6d1m7u2_1 (join4 p0132p3201q0n6d1m7u3_1 (join4 p0132p3201q0n6d1m7u4_1 (join4 p0132p3201q0n6d1m7u5_1 doneSum4))))))
theorem p0132p3201q0n6d1m7u0_3_1 : value p0132 p3201 0 6 1 (.live [0, 3, 1] 7) = 6 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u1_3 : value p0132 p3201 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u2_3 : value p0132 p3201 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m6u3_2 : value p0132 p3201 0 6 1 (.live [3, 2] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [3, 2] (by decide +kernel)
theorem p0132p3201q0n6d1m6u4_2 : value p0132 p3201 0 6 1 (.live [4, 2] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [4, 2] (by decide +kernel)
theorem p0132p3201q0n6d1m6u5_2 : value p0132 p3201 0 6 1 (.live [5, 2] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [5, 2] (by decide +kernel)
theorem p0132p3201q0n5d2m3u2_0_1 : value p0132 p3201 0 5 2 (.live [2, 0, 1] 3) = 20 := by
  refine node p0132 p3201 (states := [(.live [0, 3, 1] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n6d1m7u0_3_1 (join4 p0132p3201q0n6d1m7u1_3 (join4 p0132p3201q0n6d1m7u2_3 (join4 p0132p3201q0n6d1m6u3_2 (join4 p0132p3201q0n6d1m6u4_2 (join4 p0132p3201q0n6d1m6u5_2 doneSum4))))))
theorem p0132p3201q0n6d1m7u0_4_1 : value p0132 p3201 0 6 1 (.live [0, 4, 1] 7) = 6 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u1_4 : value p0132 p3201 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u2_4 : value p0132 p3201 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u3_4 : value p0132 p3201 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m6u4_3 : value p0132 p3201 0 6 1 (.live [4, 3] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [4, 3] (by decide +kernel)
theorem p0132p3201q0n6d1m6u5_3 : value p0132 p3201 0 6 1 (.live [5, 3] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [5, 3] (by decide +kernel)
end Races.Cert
