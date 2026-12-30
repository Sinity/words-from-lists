import Races30.History1302Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1302p2130q1n8d1m8u3_5_2 : value p1302 p2130 1 8 1 (.live [3, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_5_2 : value p1302 p2130 1 8 1 (.live [4, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_4 : value p1302 p2130 1 8 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_4 : value p1302 p2130 1 8 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_4 : value p1302 p2130 1 8 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u4_2 : value p1302 p2130 1 7 2 (.live [4, 2] 12) = 3 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_5 (join4 p1302p2130q1n8d1m8u1_5 (join4 p1302p2130q1n8d1m8u2_5 (join4 p1302p2130q1n8d1m8u3_5_2 (join4 p1302p2130q1n8d1m8u4_5_2 (join4 p1302p2130q1n8d1m8u5_4 (join4 p1302p2130q1n8d1m8u6_4 (join4 p1302p2130q1n8d1m8u7_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_6 : value p1302 p2130 1 8 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_6 : value p1302 p2130 1 8 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_6 : value p1302 p2130 1 8 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u3_6_2 : value p1302 p2130 1 8 1 (.live [3, 6, 2] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_6_2 : value p1302 p2130 1 8 1 (.live [4, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_6_2 : value p1302 p2130 1 8 1 (.live [5, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_5 : value p1302 p2130 1 8 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_5 : value p1302 p2130 1 8 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u5_2 : value p1302 p2130 1 7 2 (.live [5, 2] 12) = 6 := by
  refine node p1302 p2130 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_6 (join4 p1302p2130q1n8d1m8u1_6 (join4 p1302p2130q1n8d1m8u2_6 (join4 p1302p2130q1n8d1m8u3_6_2 (join4 p1302p2130q1n8d1m8u4_6_2 (join4 p1302p2130q1n8d1m8u5_6_2 (join4 p1302p2130q1n8d1m8u6_5 (join4 p1302p2130q1n8d1m8u7_5 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_7 : value p1302 p2130 1 8 1 (.live [0, 7] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_7 : value p1302 p2130 1 8 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_7 : value p1302 p2130 1 8 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m9u3_7_2 : value p1302 p2130 1 8 1 (.live [3, 7, 2] 9) = 9 :=
  forced_value p1302 p2130 1 8 1 9 [3, 7, 2] (by decide +kernel)
theorem p1302p2130q1n8d1m9u4_7_2 : value p1302 p2130 1 8 1 (.live [4, 7, 2] 9) = 9 :=
  forced_value p1302 p2130 1 8 1 9 [4, 7, 2] (by decide +kernel)
theorem p1302p2130q1n8d1m9u5_7_2 : value p1302 p2130 1 8 1 (.live [5, 7, 2] 9) = 9 :=
  forced_value p1302 p2130 1 8 1 9 [5, 7, 2] (by decide +kernel)
theorem p1302p2130q1n8d1m8u6_7_2 : value p1302 p2130 1 8 1 (.live [6, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_6 : value p1302 p2130 1 8 1 (.live [7, 6] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u6_2_5 : value p1302 p2130 1 7 2 (.live [6, 2, 5] 12) = 28 := by
  refine node p1302 p2130 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 9), (.live [4, 7, 2] 9), (.live [5, 7, 2] 9), (.live [6, 7, 2] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_7 (join4 p1302p2130q1n8d1m8u1_7 (join4 p1302p2130q1n8d1m8u2_7 (join4 p1302p2130q1n8d1m9u3_7_2 (join4 p1302p2130q1n8d1m9u4_7_2 (join4 p1302p2130q1n8d1m9u5_7_2 (join4 p1302p2130q1n8d1m8u6_7_2 (join4 p1302p2130q1n8d1m8u7_6 doneSum4))))))))
theorem p1302p2130q1n6d3m6u2_5_1 : value p1302 p2130 1 6 3 (.live [2, 5, 1] 6) = 62 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 12), (.live [1, 3] 12), (.live [2, 3] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m12u0_3 (join4 p1302p2130q1n7d2m12u1_3 (join4 p1302p2130q1n7d2m12u2_3 (join4 p1302p2130q1n7d2m12u3_2 (join4 p1302p2130q1n7d2m12u4_2 (join4 p1302p2130q1n7d2m12u5_2 (join4 p1302p2130q1n7d2m12u6_2_5 doneSum4)))))))
theorem p1302p2130q1n8d1m8u4_0 : value p1302 p2130 1 8 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_0_4 : value p1302 p2130 1 8 1 (.live [5, 0, 4] 8) = 4 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_0_4 : value p1302 p2130 1 8 1 (.live [6, 0, 4] 8) = 4 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_0_4 : value p1302 p2130 1 8 1 (.live [7, 0, 4] 8) = 4 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u0_4 : value p1302 p2130 1 7 2 (.live [0, 4] 12) = 12 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0, 4] 8), (.live [6, 0, 4] 8), (.live [7, 0, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_1 (join4 p1302p2130q1n8d1m8u1_0 (join4 p1302p2130q1n8d1m8u2_0 (join4 p1302p2130q1n8d1m8u3_0 (join4 p1302p2130q1n8d1m8u4_0 (join4 p1302p2130q1n8d1m8u5_0_4 (join4 p1302p2130q1n8d1m8u6_0_4 (join4 p1302p2130q1n8d1m8u7_0_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u4_1 : value p1302 p2130 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_1_4 : value p1302 p2130 1 8 1 (.live [5, 1, 4] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_1_4 : value p1302 p2130 1 8 1 (.live [6, 1, 4] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_1_4 : value p1302 p2130 1 8 1 (.live [7, 1, 4] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u1_4 : value p1302 p2130 1 7 2 (.live [1, 4] 12) = 9 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1, 4] 8), (.live [6, 1, 4] 8), (.live [7, 1, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_2 (join4 p1302p2130q1n8d1m8u1_2 (join4 p1302p2130q1n8d1m8u2_1 (join4 p1302p2130q1n8d1m8u3_1 (join4 p1302p2130q1n8d1m8u4_1 (join4 p1302p2130q1n8d1m8u5_1_4 (join4 p1302p2130q1n8d1m8u6_1_4 (join4 p1302p2130q1n8d1m8u7_1_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u4_2 : value p1302 p2130 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_2_4 : value p1302 p2130 1 8 1 (.live [5, 2, 4] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_2_4 : value p1302 p2130 1 8 1 (.live [6, 2, 4] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_2_4 : value p1302 p2130 1 8 1 (.live [7, 2, 4] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u2_4 : value p1302 p2130 1 7 2 (.live [2, 4] 12) = 6 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2, 4] 8), (.live [6, 2, 4] 8), (.live [7, 2, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_3 (join4 p1302p2130q1n8d1m8u1_3 (join4 p1302p2130q1n8d1m8u2_3 (join4 p1302p2130q1n8d1m8u3_2 (join4 p1302p2130q1n8d1m8u4_2 (join4 p1302p2130q1n8d1m8u5_2_4 (join4 p1302p2130q1n8d1m8u6_2_4 (join4 p1302p2130q1n8d1m8u7_2_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u3_4 : value p1302 p2130 1 8 1 (.live [3, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_3_4 : value p1302 p2130 1 8 1 (.live [5, 3, 4] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_3_4 : value p1302 p2130 1 8 1 (.live [6, 3, 4] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_3_4 : value p1302 p2130 1 8 1 (.live [7, 3, 4] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u3_4 : value p1302 p2130 1 7 2 (.live [3, 4] 12) = 3 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3, 4] 8), (.live [6, 3, 4] 8), (.live [7, 3, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_4 (join4 p1302p2130q1n8d1m8u1_4 (join4 p1302p2130q1n8d1m8u2_4 (join4 p1302p2130q1n8d1m8u3_4 (join4 p1302p2130q1n8d1m8u4_3 (join4 p1302p2130q1n8d1m8u5_3_4 (join4 p1302p2130q1n8d1m8u6_3_4 (join4 p1302p2130q1n8d1m8u7_3_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u3_5 : value p1302 p2130 1 8 1 (.live [3, 5] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_5_3 : value p1302 p2130 1 8 1 (.live [4, 5, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u4_3 : value p1302 p2130 1 7 2 (.live [4, 3] 12) = 1 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5, 3] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_5 (join4 p1302p2130q1n8d1m8u1_5 (join4 p1302p2130q1n8d1m8u2_5 (join4 p1302p2130q1n8d1m8u3_5 (join4 p1302p2130q1n8d1m8u4_5_3 (join4 p1302p2130q1n8d1m8u5_4 (join4 p1302p2130q1n8d1m8u6_4 (join4 p1302p2130q1n8d1m8u7_4 doneSum4))))))))
theorem p1302p2130q1n8d1m8u3_6 : value p1302 p2130 1 8 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_6_3 : value p1302 p2130 1 8 1 (.live [4, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_6_3 : value p1302 p2130 1 8 1 (.live [5, 6, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u5_3 : value p1302 p2130 1 7 2 (.live [5, 3] 12) = 3 := by
  refine node p1302 p2130 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6, 3] 8), (.live [5, 6, 3] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_6 (join4 p1302p2130q1n8d1m8u1_6 (join4 p1302p2130q1n8d1m8u2_6 (join4 p1302p2130q1n8d1m8u3_6 (join4 p1302p2130q1n8d1m8u4_6_3 (join4 p1302p2130q1n8d1m8u5_6_3 (join4 p1302p2130q1n8d1m8u6_5 (join4 p1302p2130q1n8d1m8u7_5 doneSum4))))))))
theorem p1302p2130q1n8d1m8u3_7 : value p1302 p2130 1 8 1 (.live [3, 7] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m9u4_7_3 : value p1302 p2130 1 8 1 (.live [4, 7, 3] 9) = 9 :=
  forced_value p1302 p2130 1 8 1 9 [4, 7, 3] (by decide +kernel)
theorem p1302p2130q1n8d1m9u5_7_3 : value p1302 p2130 1 8 1 (.live [5, 7, 3] 9) = 9 :=
  forced_value p1302 p2130 1 8 1 9 [5, 7, 3] (by decide +kernel)
theorem p1302p2130q1n8d1m8u6_7_3 : value p1302 p2130 1 8 1 (.live [6, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u6_3_5 : value p1302 p2130 1 7 2 (.live [6, 3, 5] 12) = 19 := by
  refine node p1302 p2130 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7, 3] 9), (.live [5, 7, 3] 9), (.live [6, 7, 3] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_7 (join4 p1302p2130q1n8d1m8u1_7 (join4 p1302p2130q1n8d1m8u2_7 (join4 p1302p2130q1n8d1m8u3_7 (join4 p1302p2130q1n8d1m9u4_7_3 (join4 p1302p2130q1n8d1m9u5_7_3 (join4 p1302p2130q1n8d1m8u6_7_3 (join4 p1302p2130q1n8d1m8u7_6 doneSum4))))))))
theorem p1302p2130q1n6d3m6u3_5_1 : value p1302 p2130 1 6 3 (.live [3, 5, 1] 6) = 53 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 12), (.live [1, 4] 12), (.live [2, 4] 12), (.live [3, 4] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m12u0_4 (join4 p1302p2130q1n7d2m12u1_4 (join4 p1302p2130q1n7d2m12u2_4 (join4 p1302p2130q1n7d2m12u3_4 (join4 p1302p2130q1n7d2m12u4_3 (join4 p1302p2130q1n7d2m12u5_3 (join4 p1302p2130q1n7d2m12u6_3_5 doneSum4)))))))
theorem p1302p2130q1n6d3m7u4_5_1 : value p1302 p2130 1 6 3 (.live [4, 5, 1] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [4, 5, 1] (by decide +kernel)
theorem p1302p2130q1n6d3m7u5_4 : value p1302 p2130 1 6 3 (.live [5, 4] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [5, 4] (by decide +kernel)
theorem p1302p2130q1n5d4m3u4_1_3 : value p1302 p2130 1 5 4 (.live [4, 1, 3] 3) = 2131 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 6), (.live [3, 5, 1] 6), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n6d3m7u0_5 (join4 p1302p2130q1n6d3m7u1_5 (join4 p1302p2130q1n6d3m6u2_5_1 (join4 p1302p2130q1n6d3m6u3_5_1 (join4 p1302p2130q1n6d3m7u4_5_1 (join4 p1302p2130q1n6d3m7u5_4 doneSum4))))))
theorem p1302p2130q1n4d5m1u1_3_0 : value p1302 p2130 1 4 5 (.live [1, 3, 0] 1) = 8647 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n5d4m3u0_2 (join4 p1302p2130q1n5d4m3u1_2 (join4 p1302p2130q1n5d4m2u2_1 (join4 p1302p2130q1n5d4m2u3_1 (join4 p1302p2130q1n5d4m3u4_1_3 doneSum4)))))
theorem p1302p2130p1302q1r5 : (dpRun 4 p1302 p2130 p1302 5).2 = 8647 := by
  exact high_end p1302 p2130 p1302 5 (u := [1, 3, 0]) (by decide) (by decide +kernel) p1302p2130q1n4d5m1u1_3_0
theorem p1302p0213q1n4d3m1u0_2 : value p1302 p0213 1 4 3 (.live [0, 2] 1) = 210 :=
  forced_value p1302 p0213 1 4 3 1 [0, 2] (by decide +kernel)
theorem p1302p0213p0213q1r3 : (dpRun 4 p1302 p0213 p0213 3).2 = 210 := by
  exact high_end p1302 p0213 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p1302p0213q1n4d3m1u0_2
theorem p1302p2130q0n6d3m7u0_1 : value p1302 p2130 0 6 3 (.live [0, 1] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u1_0 : value p1302 p2130 0 6 3 (.live [1, 0] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u2_0 : value p1302 p2130 0 6 3 (.live [2, 0] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u3_0 : value p1302 p2130 0 6 3 (.live [3, 0] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u1_5_0 : value p1302 p2130 0 7 2 (.live [1, 5, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [1, 5, 0] (by decide +kernel)
theorem p1302p2130q0n7d2m14u2_5_0 : value p1302 p2130 0 7 2 (.live [2, 5, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [2, 5, 0] (by decide +kernel)
theorem p1302p2130q0n7d2m14u3_5_0 : value p1302 p2130 0 7 2 (.live [3, 5, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 5, 0] (by decide +kernel)
theorem p1302p2130q0n6d3m7u4_0_3 : value p1302 p2130 0 6 3 (.live [4, 0, 3] 7) = 288 := by
  refine node p1302 p2130 (states := [.full, (.live [1, 5, 0] 14), (.live [2, 5, 0] 14), (.live [3, 5, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u1_5_0 (join4 p1302p2130q0n7d2m14u2_5_0 (join4 p1302p2130q0n7d2m14u3_5_0 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u1_6_0 : value p1302 p2130 0 7 2 (.live [1, 6, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [1, 6, 0] (by decide +kernel)
theorem p1302p2130q0n7d2m14u2_6_0 : value p1302 p2130 0 7 2 (.live [2, 6, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [2, 6, 0] (by decide +kernel)
theorem p1302p2130q0n7d2m14u3_6_0 : value p1302 p2130 0 7 2 (.live [3, 6, 0] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 6, 0] (by decide +kernel)
theorem p1302p2130q0n6d3m7u5_0_3 : value p1302 p2130 0 6 3 (.live [5, 0, 3] 7) = 288 := by
  refine node p1302 p2130 (states := [.full, (.live [1, 6, 0] 14), (.live [2, 6, 0] 14), (.live [3, 6, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u1_6_0 (join4 p1302p2130q0n7d2m14u2_6_0 (join4 p1302p2130q0n7d2m14u3_6_0 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n5d4m3u0_3 : value p1302 p2130 0 5 4 (.live [0, 3] 3) = 2592 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0, 3] 7), (.live [5, 0, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n6d3m7u0_1 (join4 p1302p2130q0n6d3m7u1_0 (join4 p1302p2130q0n6d3m7u2_0 (join4 p1302p2130q0n6d3m7u3_0 (join4 p1302p2130q0n6d3m7u4_0_3 (join4 p1302p2130q0n6d3m7u5_0_3 doneSum4))))))
theorem p1302p2130q0n6d3m7u0_2 : value p1302 p2130 0 6 3 (.live [0, 2] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u1_2 : value p1302 p2130 0 6 3 (.live [1, 2] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u2_1 : value p1302 p2130 0 6 3 (.live [2, 1] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u3_1 : value p1302 p2130 0 6 3 (.live [3, 1] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u2_5_1 : value p1302 p2130 0 7 2 (.live [2, 5, 1] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [2, 5, 1] (by decide +kernel)
theorem p1302p2130q0n7d2m14u3_5_1 : value p1302 p2130 0 7 2 (.live [3, 5, 1] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 5, 1] (by decide +kernel)
theorem p1302p2130q0n6d3m7u4_1_3 : value p1302 p2130 0 6 3 (.live [4, 1, 3] 7) = 360 := by
  refine node p1302 p2130 (states := [.full, .full, (.live [2, 5, 1] 14), (.live [3, 5, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u2_5_1 (join4 p1302p2130q0n7d2m14u3_5_1 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u2_6_1 : value p1302 p2130 0 7 2 (.live [2, 6, 1] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [2, 6, 1] (by decide +kernel)
theorem p1302p2130q0n7d2m14u3_6_1 : value p1302 p2130 0 7 2 (.live [3, 6, 1] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 6, 1] (by decide +kernel)
theorem p1302p2130q0n6d3m7u5_1_3 : value p1302 p2130 0 6 3 (.live [5, 1, 3] 7) = 360 := by
  refine node p1302 p2130 (states := [.full, .full, (.live [2, 6, 1] 14), (.live [3, 6, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u2_6_1 (join4 p1302p2130q0n7d2m14u3_6_1 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n5d4m3u1_3 : value p1302 p2130 0 5 4 (.live [1, 3] 3) = 2736 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1, 3] 7), (.live [5, 1, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n6d3m7u0_2 (join4 p1302p2130q0n6d3m7u1_2 (join4 p1302p2130q0n6d3m7u2_1 (join4 p1302p2130q0n6d3m7u3_1 (join4 p1302p2130q0n6d3m7u4_1_3 (join4 p1302p2130q0n6d3m7u5_1_3 doneSum4))))))
theorem p1302p2130q0n6d3m7u0_3 : value p1302 p2130 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u1_3 : value p1302 p2130 0 6 3 (.live [1, 3] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u2_3 : value p1302 p2130 0 6 3 (.live [2, 3] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m6u3_2 : value p1302 p2130 0 6 3 (.live [3, 2] 6) = 0 :=
  forced_value p1302 p2130 0 6 3 6 [3, 2] (by decide +kernel)
theorem p1302p2130q0n7d2m14u3_5_2 : value p1302 p2130 0 7 2 (.live [3, 5, 2] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 5, 2] (by decide +kernel)
theorem p1302p2130q0n6d3m7u4_2_3 : value p1302 p2130 0 6 3 (.live [4, 2, 3] 7) = 432 := by
  refine node p1302 p2130 (states := [.full, .full, .full, (.live [3, 5, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u3_5_2 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u3_6_2 : value p1302 p2130 0 7 2 (.live [3, 6, 2] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [3, 6, 2] (by decide +kernel)
theorem p1302p2130q0n6d3m7u5_2_3 : value p1302 p2130 0 6 3 (.live [5, 2, 3] 7) = 432 := by
  refine node p1302 p2130 (states := [.full, .full, .full, (.live [3, 6, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u3_6_2 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n5d4m3u2_3_1 : value p1302 p2130 0 5 4 (.live [2, 3, 1] 3) = 2376 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 6), (.live [4, 2, 3] 7), (.live [5, 2, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n6d3m7u0_3 (join4 p1302p2130q0n6d3m7u1_3 (join4 p1302p2130q0n6d3m7u2_3 (join4 p1302p2130q0n6d3m6u3_2 (join4 p1302p2130q0n6d3m7u4_2_3 (join4 p1302p2130q0n6d3m7u5_2_3 doneSum4))))))
theorem p1302p2130q0n6d3m7u0_4 : value p1302 p2130 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u1_4 : value p1302 p2130 0 6 3 (.live [1, 4] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u2_4 : value p1302 p2130 0 6 3 (.live [2, 4] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u4_3 : value p1302 p2130 0 7 2 (.live [4, 3] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [4, 3] (by decide +kernel)
theorem p1302p2130q0n6d3m7u3_4_2 : value p1302 p2130 0 6 3 (.live [3, 4, 2] 7) = 432 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, (.live [4, 3] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u4_3 (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u4_3 : value p1302 p2130 0 6 3 (.live [4, 3] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u5_3 : value p1302 p2130 0 6 3 (.live [5, 3] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n5d4m3u3_2 : value p1302 p2130 0 5 4 (.live [3, 2] 3) = 2952 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4, 2] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n6d3m7u0_4 (join4 p1302p2130q0n6d3m7u1_4 (join4 p1302p2130q0n6d3m7u2_4 (join4 p1302p2130q0n6d3m7u3_4_2 (join4 p1302p2130q0n6d3m7u4_3 (join4 p1302p2130q0n6d3m7u5_3 doneSum4))))))
theorem p1302p2130q0n6d3m7u0_5 : value p1302 p2130 0 6 3 (.live [0, 5] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u1_5 : value p1302 p2130 0 6 3 (.live [1, 5] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u2_5 : value p1302 p2130 0 6 3 (.live [2, 5] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u5_3 : value p1302 p2130 0 7 2 (.live [5, 3] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [5, 3] (by decide +kernel)
theorem p1302p2130q0n6d3m7u3_5_2 : value p1302 p2130 0 6 3 (.live [3, 5, 2] 7) = 360 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, (.live [4, 3] 14), (.live [5, 3] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u4_3 (join4 p1302p2130q0n7d2m14u5_3 (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n7d2m14u5_4 : value p1302 p2130 0 7 2 (.live [5, 4] 14) = 0 :=
  forced_value p1302 p2130 0 7 2 14 [5, 4] (by decide +kernel)
theorem p1302p2130q0n6d3m7u4_5_2 : value p1302 p2130 0 6 3 (.live [4, 5, 2] 7) = 432 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 p1302p2130q0n7d2m14u5_4 (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n6d3m7u5_4 : value p1302 p2130 0 6 3 (.live [5, 4] 7) = 504 := by
  refine node p1302 p2130 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) (join4 (full p1302 p2130 0 7 2) doneSum4)))))))
theorem p1302p2130q0n5d4m3u4_2 : value p1302 p2130 0 5 4 (.live [4, 2] 3) = 2808 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5, 2] 7), (.live [4, 5, 2] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n6d3m7u0_5 (join4 p1302p2130q0n6d3m7u1_5 (join4 p1302p2130q0n6d3m7u2_5 (join4 p1302p2130q0n6d3m7u3_5_2 (join4 p1302p2130q0n6d3m7u4_5_2 (join4 p1302p2130q0n6d3m7u5_4 doneSum4))))))
theorem p1302p2130q0n4d5m1u2_1 : value p1302 p2130 0 4 5 (.live [2, 1] 1) = 13464 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3, 1] 3), (.live [3, 2] 3), (.live [4, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q0n5d4m3u0_3 (join4 p1302p2130q0n5d4m3u1_3 (join4 p1302p2130q0n5d4m3u2_3_1 (join4 p1302p2130q0n5d4m3u3_2 (join4 p1302p2130q0n5d4m3u4_2 doneSum4)))))
theorem p1302p2130p2130q0r5 : (dpRun 4 p1302 p2130 p2130 5).1 = 13464 := by
  exact low_end p1302 p2130 p2130 5 (u := [2, 1]) (by decide) (by decide +kernel) p1302p2130q0n4d5m1u2_1
theorem p1302p0213q0n6d1m7u0_1 : value p1302 p0213 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u1_0_3 : value p1302 p0213 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u2_0_3 : value p1302 p0213 0 6 1 (.live [2, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u3_0_2 : value p1302 p0213 0 6 1 (.live [3, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u4_0_2 : value p1302 p0213 0 6 1 (.live [4, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u5_0_2 : value p1302 p0213 0 6 1 (.live [5, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1302p0213q0n5d2m3u0_2 : value p1302 p0213 0 5 2 (.live [0, 2] 3) = 34 := by
  refine node p1302 p0213 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n6d1m7u0_1 (join4 p1302p0213q0n6d1m7u1_0_3 (join4 p1302p0213q0n6d1m7u2_0_3 (join4 p1302p0213q0n6d1m7u3_0_2 (join4 p1302p0213q0n6d1m7u4_0_2 (join4 p1302p0213q0n6d1m7u5_0_2 doneSum4))))))
theorem p1302p0213q0n6d1m7u0_2 : value p1302 p0213 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u1_2 : value p1302 p0213 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u2_1_3 : value p1302 p0213 0 6 1 (.live [2, 1, 3] 7) = 5 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u3_1_2 : value p1302 p0213 0 6 1 (.live [3, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u4_1_2 : value p1302 p0213 0 6 1 (.live [4, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u5_1_2 : value p1302 p0213 0 6 1 (.live [5, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1302p0213q0n5d2m3u1_2 : value p1302 p0213 0 5 2 (.live [1, 2] 3) = 37 := by
  refine node p1302 p0213 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n6d1m7u0_2 (join4 p1302p0213q0n6d1m7u1_2 (join4 p1302p0213q0n6d1m7u2_1_3 (join4 p1302p0213q0n6d1m7u3_1_2 (join4 p1302p0213q0n6d1m7u4_1_2 (join4 p1302p0213q0n6d1m7u5_1_2 doneSum4))))))
theorem p1302p0213q0n6d1m6u0_3 : value p1302 p0213 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [0, 3] (by decide +kernel)
theorem p1302p0213q0n6d1m6u1_3 : value p1302 p0213 0 6 1 (.live [1, 3] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [1, 3] (by decide +kernel)
theorem p1302p0213q0n6d1m7u2_3 : value p1302 p0213 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u3 : value p1302 p0213 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u4 : value p1302 p0213 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u5 : value p1302 p0213 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n5d2m3u2_1_4 : value p1302 p0213 0 5 2 (.live [2, 1, 4] 3) = 28 := by
  refine node p1302 p0213 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n6d1m6u0_3 (join4 p1302p0213q0n6d1m6u1_3 (join4 p1302p0213q0n6d1m7u2_3 (join4 p1302p0213q0n6d1m7u3 (join4 p1302p0213q0n6d1m7u4 (join4 p1302p0213q0n6d1m7u5 doneSum4))))))
theorem p1302p0213q0n6d1m6u0_4 : value p1302 p0213 0 6 1 (.live [0, 4] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [0, 4] (by decide +kernel)
theorem p1302p0213q0n6d1m6u1_4 : value p1302 p0213 0 6 1 (.live [1, 4] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [1, 4] (by decide +kernel)
theorem p1302p0213q0n6d1m7u2_4 : value p1302 p0213 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u3_4 : value p1302 p0213 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n5d2m3u3_1_4 : value p1302 p0213 0 5 2 (.live [3, 1, 4] 3) = 28 := by
  refine node p1302 p0213 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n6d1m6u0_4 (join4 p1302p0213q0n6d1m6u1_4 (join4 p1302p0213q0n6d1m7u2_4 (join4 p1302p0213q0n6d1m7u3_4 (join4 p1302p0213q0n6d1m7u4 (join4 p1302p0213q0n6d1m7u5 doneSum4))))))
theorem p1302p0213q0n6d1m7u0_5 : value p1302 p0213 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m7u1_5 : value p1302 p0213 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n6d1m6u2_5 : value p1302 p0213 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [2, 5] (by decide +kernel)
theorem p1302p0213q0n6d1m6u3_5 : value p1302 p0213 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p1302 p0213 0 6 1 6 [3, 5] (by decide +kernel)
theorem p1302p0213q0n6d1m7u4_5 : value p1302 p0213 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1302p0213q0n5d2m3u4_1_3 : value p1302 p0213 0 5 2 (.live [4, 1, 3] 3) = 28 := by
  refine node p1302 p0213 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n6d1m7u0_5 (join4 p1302p0213q0n6d1m7u1_5 (join4 p1302p0213q0n6d1m6u2_5 (join4 p1302p0213q0n6d1m6u3_5 (join4 p1302p0213q0n6d1m7u4_5 (join4 p1302p0213q0n6d1m7u5 doneSum4))))))
theorem p1302p0213q0n4d3m1u1_3 : value p1302 p0213 0 4 3 (.live [1, 3] 1) = 155 := by
  refine node p1302 p0213 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 4] 3), (.live [3, 1, 4] 3), (.live [4, 1, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1302p0213q0n5d2m3u0_2 (join4 p1302p0213q0n5d2m3u1_2 (join4 p1302p0213q0n5d2m3u2_1_4 (join4 p1302p0213q0n5d2m3u3_1_4 (join4 p1302p0213q0n5d2m3u4_1_3 doneSum4)))))
theorem p1302p0213p1302q0r3 : (dpRun 4 p1302 p0213 p1302 3).1 = 155 := by
  exact low_end p1302 p0213 p1302 3 (u := [1, 3]) (by decide) (by decide +kernel) p1302p0213q0n4d3m1u1_3
theorem beatp1302p0213 :
    (dpRun 4 p1302 p2130 p1302 5).2 * (dpRun 4 p1302 p0213 p0213 3).2 <
    (dpRun 4 p1302 p2130 p2130 5).1 * (dpRun 4 p1302 p0213 p1302 3).1 := by
  exact strict p1302p2130p1302q1r5 p1302p0213p0213q1r3 p1302p2130p2130q0r5 p1302p0213p1302q0r3 (by decide)
theorem p1302p0231q1n4d3m1u0_2 : value p1302 p0231 1 4 3 (.live [0, 2] 1) = 210 :=
  forced_value p1302 p0231 1 4 3 1 [0, 2] (by decide +kernel)
theorem p1302p0231p0231q1r3 : (dpRun 4 p1302 p0231 p0231 3).2 = 210 := by
  exact high_end p1302 p0231 p0231 3 (u := [0, 2]) (by decide) (by decide +kernel) p1302p0231q1n4d3m1u0_2
theorem p1302p0231q0n5d2m2u0_2 : value p1302 p0231 0 5 2 (.live [0, 2] 2) = 0 :=
  forced_value p1302 p0231 0 5 2 2 [0, 2] (by decide +kernel)
theorem p1302p0231q0n6d1m7u0_2 : value p1302 p0231 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1302p0231q0n6d1m7u1_2 : value p1302 p0231 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1302p0231q0n6d1m7u2_1 : value p1302 p0231 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1302p0231q0n6d1m7u3_1_2 : value p1302 p0231 0 6 1 (.live [3, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1302p0231q0n6d1m7u4_1_2 : value p1302 p0231 0 6 1 (.live [4, 1, 2] 7) = 6 := by
  decide +kernel
end Races.Cert
