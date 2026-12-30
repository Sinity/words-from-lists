import Races30.Numeric3Part12
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p201q0n7d2m1u0_5 : value p021 p201 0 7 2 (.live [0, 5] 1) = 42 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 2), (.live [7, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_1 (join p021p201q0n8d1m3u1_0 (join p021p201q0n8d1m3u2_0 (join p021p201q0n8d1m3u3_0 (join p021p201q0n8d1m3u4_0 (join p021p201q0n8d1m3u5_0 (join p021p201q0n8d1m2u6_0 (join p021p201q0n8d1m2u7_0 doneSum))))))))
theorem p021p201q0n8d1m3u5_1 : value p021 p201 0 8 1 (.live [5, 1] 3) = 7 := by
  decide +kernel
theorem p021p201q0n7d2m1u1_5 : value p021 p201 0 7 2 (.live [1, 5] 1) = 34 := by
  refine node p021 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 2), (.live [7, 1] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_2 (join p021p201q0n8d1m3u1_2 (join p021p201q0n8d1m3u2_1 (join p021p201q0n8d1m3u3_1 (join p021p201q0n8d1m3u4_1 (join p021p201q0n8d1m3u5_1 (join p021p201q0n8d1m2u6_1 (join p021p201q0n8d1m2u7_1 doneSum))))))))
theorem p021p201q0n8d1m3u5_2 : value p021 p201 0 8 1 (.live [5, 2] 3) = 6 := by
  decide +kernel
theorem p021p201q0n7d2m1u2_5 : value p021 p201 0 7 2 (.live [2, 5] 1) = 30 := by
  refine node p021 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_3 (join p021p201q0n8d1m3u1_3 (join p021p201q0n8d1m3u2_3 (join p021p201q0n8d1m3u3_2 (join p021p201q0n8d1m3u4_2 (join p021p201q0n8d1m3u5_2 (join p021p201q0n8d1m2u6_2 (join p021p201q0n8d1m2u7_2 doneSum))))))))
theorem p021p201q0n6d3m4u4_2 : value p021 p201 0 6 3 (.live [4, 2] 4) = 106 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_5 (join p021p201q0n7d2m1u1_5 (join p021p201q0n7d2m1u2_5 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n8d1m3u6_0 : value p021 p201 0 8 1 (.live [6, 0] 3) = 8 := by
  decide +kernel
theorem p021p201q0n7d2m1u0_6 : value p021 p201 0 7 2 (.live [0, 6] 1) = 50 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_1 (join p021p201q0n8d1m3u1_0 (join p021p201q0n8d1m3u2_0 (join p021p201q0n8d1m3u3_0 (join p021p201q0n8d1m3u4_0 (join p021p201q0n8d1m3u5_0 (join p021p201q0n8d1m3u6_0 (join p021p201q0n8d1m2u7_0 doneSum))))))))
theorem p021p201q0n8d1m3u6_1 : value p021 p201 0 8 1 (.live [6, 1] 3) = 7 := by
  decide +kernel
theorem p021p201q0n7d2m1u1_6 : value p021 p201 0 7 2 (.live [1, 6] 1) = 41 := by
  refine node p021 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_2 (join p021p201q0n8d1m3u1_2 (join p021p201q0n8d1m3u2_1 (join p021p201q0n8d1m3u3_1 (join p021p201q0n8d1m3u4_1 (join p021p201q0n8d1m3u5_1 (join p021p201q0n8d1m3u6_1 (join p021p201q0n8d1m2u7_1 doneSum))))))))
theorem p021p201q0n8d1m3u6_2 : value p021 p201 0 8 1 (.live [6, 2] 3) = 6 := by
  decide +kernel
theorem p021p201q0n7d2m1u2_6 : value p021 p201 0 7 2 (.live [2, 6] 1) = 36 := by
  refine node p021 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_3 (join p021p201q0n8d1m3u1_3 (join p021p201q0n8d1m3u2_3 (join p021p201q0n8d1m3u3_2 (join p021p201q0n8d1m3u4_2 (join p021p201q0n8d1m3u5_2 (join p021p201q0n8d1m3u6_2 (join p021p201q0n8d1m2u7_2 doneSum))))))))
theorem p021p201q0n6d3m4u5_2 : value p021 p201 0 6 3 (.live [5, 2] 4) = 127 := by
  refine node p021 p201 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_6 (join p021p201q0n7d2m1u1_6 (join p021p201q0n7d2m1u2_6 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n5d4m6u2_0 : value p021 p201 0 5 4 (.live [2, 0] 6) = 905 := by
  refine node p021 p201 (states := [(.live [0, 3] 5), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m5u0_3 (join p021p201q0n6d3m4u1_3 (join p021p201q0n6d3m4u2_3 (join p021p201q0n6d3m4u3_2 (join p021p201q0n6d3m4u4_2 (join p021p201q0n6d3m4u5_2 doneSum))))))
theorem p021p201q0n6d3m5u0_4 : value p021 p201 0 6 3 (.live [0, 4] 5) = 396 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_1 (join p021p201q0n7d2m3u1_0 (join p021p201q0n7d2m3u2_0 (join p021p201q0n7d2m3u3_0 (join p021p201q0n7d2m3u4_0 (join p021p201q0n7d2m3u5_0 (join p021p201q0n7d2m3u6_0 doneSum)))))))
theorem p021p201q0n6d3m4u1_4 : value p021 p201 0 6 3 (.live [1, 4] 4) = 76 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1), (.live [6, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u5_1 (join p021p201q0n7d2m1u6_1 doneSum)))))))
theorem p021p201q0n6d3m4u2_4 : value p021 p201 0 6 3 (.live [2, 4] 4) = 61 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 2] 1), (.live [6, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u5_2 (join p021p201q0n7d2m1u6_2 doneSum)))))))
theorem p021p201q0n8d1m2u3_6 : value p021 p201 0 8 1 (.live [3, 6] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [3, 6] (by decide +kernel)
theorem p021p201q0n7d2m1u5_3 : value p021 p201 0 7 2 (.live [5, 3] 1) = 20 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 2), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_6 (join p021p201q0n8d1m2u1_6 (join p021p201q0n8d1m2u2_6 (join p021p201q0n8d1m2u3_6 (join p021p201q0n8d1m3u4_6 (join p021p201q0n8d1m3u5_6 (join p021p201q0n8d1m3u6_5 (join p021p201q0n8d1m3u7_5 doneSum))))))))
theorem p021p201q0n8d1m2u3_7 : value p021 p201 0 8 1 (.live [3, 7] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [3, 7] (by decide +kernel)
theorem p021p201q0n7d2m1u6_3 : value p021 p201 0 7 2 (.live [6, 3] 1) = 26 := by
  refine node p021 p201 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 2), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_7 (join p021p201q0n8d1m2u1_7 (join p021p201q0n8d1m2u2_7 (join p021p201q0n8d1m2u3_7 (join p021p201q0n8d1m3u4_7 (join p021p201q0n8d1m3u5_7 (join p021p201q0n8d1m3u6_7 (join p021p201q0n8d1m3u7_6 doneSum))))))))
theorem p021p201q0n6d3m4u3_4 : value p021 p201 0 6 3 (.live [3, 4] 4) = 46 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 3] 1), (.live [6, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u5_3 (join p021p201q0n7d2m1u6_3 doneSum)))))))
theorem p021p201q0n8d1m3u0_4 : value p021 p201 0 8 1 (.live [0, 4] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m3u1_4 : value p021 p201 0 8 1 (.live [1, 4] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m3u2_4 : value p021 p201 0 8 1 (.live [2, 4] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_4 : value p021 p201 0 8 1 (.live [3, 4] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_3 : value p021 p201 0 8 1 (.live [4, 3] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m3u5_3 : value p021 p201 0 8 1 (.live [5, 3] 3) = 5 := by
  decide +kernel
theorem p021p201q0n8d1m2u6_3 : value p021 p201 0 8 1 (.live [6, 3] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [6, 3] (by decide +kernel)
theorem p021p201q0n8d1m2u7_3 : value p021 p201 0 8 1 (.live [7, 3] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [7, 3] (by decide +kernel)
theorem p021p201q0n7d2m1u3_5 : value p021 p201 0 7 2 (.live [3, 5] 1) = 30 := by
  refine node p021 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_4 (join p021p201q0n8d1m3u1_4 (join p021p201q0n8d1m3u2_4 (join p021p201q0n8d1m3u3_4 (join p021p201q0n8d1m3u4_3 (join p021p201q0n8d1m3u5_3 (join p021p201q0n8d1m2u6_3 (join p021p201q0n8d1m2u7_3 doneSum))))))))
theorem p021p201q0n6d3m4u4_3 : value p021 p201 0 6 3 (.live [4, 3] 4) = 136 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_5 (join p021p201q0n7d2m1u1_5 (join p021p201q0n7d2m1u2_5 (join p021p201q0n7d2m1u3_5 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n8d1m3u6_3 : value p021 p201 0 8 1 (.live [6, 3] 3) = 5 := by
  decide +kernel
theorem p021p201q0n7d2m1u3_6 : value p021 p201 0 7 2 (.live [3, 6] 1) = 35 := by
  refine node p021 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_4 (join p021p201q0n8d1m3u1_4 (join p021p201q0n8d1m3u2_4 (join p021p201q0n8d1m3u3_4 (join p021p201q0n8d1m3u4_3 (join p021p201q0n8d1m3u5_3 (join p021p201q0n8d1m3u6_3 (join p021p201q0n8d1m2u7_3 doneSum))))))))
theorem p021p201q0n6d3m4u5_3 : value p021 p201 0 6 3 (.live [5, 3] 4) = 162 := by
  refine node p021 p201 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_6 (join p021p201q0n7d2m1u1_6 (join p021p201q0n7d2m1u2_6 (join p021p201q0n7d2m1u3_6 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n5d4m6u3_0 : value p021 p201 0 5 4 (.live [3, 0] 6) = 877 := by
  refine node p021 p201 (states := [(.live [0, 4] 5), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m5u0_4 (join p021p201q0n6d3m4u1_4 (join p021p201q0n6d3m4u2_4 (join p021p201q0n6d3m4u3_4 (join p021p201q0n6d3m4u4_3 (join p021p201q0n6d3m4u5_3 doneSum))))))
theorem p021p201q0n6d3m5u0_5 : value p021 p201 0 6 3 (.live [0, 5] 5) = 396 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_1 (join p021p201q0n7d2m3u1_0 (join p021p201q0n7d2m3u2_0 (join p021p201q0n7d2m3u3_0 (join p021p201q0n7d2m3u4_0 (join p021p201q0n7d2m3u5_0 (join p021p201q0n7d2m3u6_0 doneSum)))))))
theorem p021p201q0n6d3m4u1_5 : value p021 p201 0 6 3 (.live [1, 5] 4) = 42 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u6_1 doneSum)))))))
theorem p021p201q0n6d3m4u2_5 : value p021 p201 0 6 3 (.live [2, 5] 4) = 34 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u6_2 doneSum)))))))
theorem p021p201q0n6d3m4u3_5 : value p021 p201 0 6 3 (.live [3, 5] 4) = 26 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u6_3 doneSum)))))))
theorem p021p201q0n8d1m2u4_7 : value p021 p201 0 8 1 (.live [4, 7] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [4, 7] (by decide +kernel)
theorem p021p201q0n7d2m1u6_4 : value p021 p201 0 7 2 (.live [6, 4] 1) = 18 := by
  refine node p021 p201 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 2), (.live [4, 7] 2), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_7 (join p021p201q0n8d1m2u1_7 (join p021p201q0n8d1m2u2_7 (join p021p201q0n8d1m2u3_7 (join p021p201q0n8d1m2u4_7 (join p021p201q0n8d1m3u5_7 (join p021p201q0n8d1m3u6_7 (join p021p201q0n8d1m3u7_6 doneSum))))))))
theorem p021p201q0n6d3m4u4_5 : value p021 p201 0 6 3 (.live [4, 5] 4) = 18 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u6_4 doneSum)))))))
theorem p021p201q0n8d1m3u0_5 : value p021 p201 0 8 1 (.live [0, 5] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m3u1_5 : value p021 p201 0 8 1 (.live [1, 5] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m2u7_4 : value p021 p201 0 8 1 (.live [7, 4] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [7, 4] (by decide +kernel)
theorem p021p201q0n7d2m1u4_6 : value p021 p201 0 7 2 (.live [4, 6] 1) = 38 := by
  refine node p021 p201 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_5 (join p021p201q0n8d1m3u1_5 (join p021p201q0n8d1m3u2_5 (join p021p201q0n8d1m3u3_5 (join p021p201q0n8d1m3u4_5 (join p021p201q0n8d1m3u5_4 (join p021p201q0n8d1m3u6_4 (join p021p201q0n8d1m2u7_4 doneSum))))))))
theorem p021p201q0n6d3m4u5_4 : value p021 p201 0 6 3 (.live [5, 4] 4) = 200 := by
  refine node p021 p201 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), (.live [4, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_6 (join p021p201q0n7d2m1u1_6 (join p021p201q0n7d2m1u2_6 (join p021p201q0n7d2m1u3_6 (join p021p201q0n7d2m1u4_6 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n5d4m6u4_0 : value p021 p201 0 5 4 (.live [4, 0] 6) = 716 := by
  refine node p021 p201 (states := [(.live [0, 5] 5), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m5u0_5 (join p021p201q0n6d3m4u1_5 (join p021p201q0n6d3m4u2_5 (join p021p201q0n6d3m4u3_5 (join p021p201q0n6d3m4u4_5 (join p021p201q0n6d3m4u5_4 doneSum))))))
theorem p021p201q0n4d5m3u0_1 : value p021 p201 0 4 5 (.live [0, 1] 3) = 8546 := by
  refine node p021 p201 (states := [.full, .full, (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) (join p021p201q0n5d4m6u2_0 (join p021p201q0n5d4m6u3_0 (join p021p201q0n5d4m6u4_0 doneSum)))))
theorem p021p201q0n8d1m2u0_3 : value p021 p201 0 8 1 (.live [0, 3] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [0, 3] (by decide +kernel)
theorem p021p201q0n8d1m3u7_2 : value p021 p201 0 8 1 (.live [7, 2] 3) = 6 := by
  decide +kernel
theorem p021p201q0n7d2m1u2_0 : value p021 p201 0 7 2 (.live [2, 0] 1) = 38 := by
  refine node p021 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_3 (join p021p201q0n8d1m3u1_3 (join p021p201q0n8d1m3u2_3 (join p021p201q0n8d1m3u3_2 (join p021p201q0n8d1m3u4_2 (join p021p201q0n8d1m3u5_2 (join p021p201q0n8d1m3u6_2 (join p021p201q0n8d1m3u7_2 doneSum))))))))
theorem p021p201q0n8d1m2u0_4 : value p021 p201 0 8 1 (.live [0, 4] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [0, 4] (by decide +kernel)
theorem p021p201q0n8d1m3u7_3 : value p021 p201 0 8 1 (.live [7, 3] 3) = 5 := by
  decide +kernel
theorem p021p201q0n7d2m1u3_0 : value p021 p201 0 7 2 (.live [3, 0] 1) = 35 := by
  refine node p021 p201 (states := [(.live [0, 4] 2), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_4 (join p021p201q0n8d1m3u1_4 (join p021p201q0n8d1m3u2_4 (join p021p201q0n8d1m3u3_4 (join p021p201q0n8d1m3u4_3 (join p021p201q0n8d1m3u5_3 (join p021p201q0n8d1m3u6_3 (join p021p201q0n8d1m3u7_3 doneSum))))))))
theorem p021p201q0n7d2m1u4_0 : value p021 p201 0 7 2 (.live [4, 0] 1) = 36 := by
  refine node p021 p201 (states := [(.live [0, 5] 2), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_5 (join p021p201q0n8d1m3u1_5 (join p021p201q0n8d1m3u2_5 (join p021p201q0n8d1m3u3_5 (join p021p201q0n8d1m3u4_5 (join p021p201q0n8d1m3u5_4 (join p021p201q0n8d1m3u6_4 (join p021p201q0n8d1m3u7_4 doneSum))))))))
theorem p021p201q0n8d1m3u1_6 : value p021 p201 0 8 1 (.live [1, 6] 3) = 7 := by
  decide +kernel
theorem p021p201q0n7d2m1u5_0 : value p021 p201 0 7 2 (.live [5, 0] 1) = 41 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_6 (join p021p201q0n8d1m3u1_6 (join p021p201q0n8d1m3u2_6 (join p021p201q0n8d1m3u3_6 (join p021p201q0n8d1m3u4_6 (join p021p201q0n8d1m3u5_6 (join p021p201q0n8d1m3u6_5 (join p021p201q0n8d1m3u7_5 doneSum))))))))
theorem p021p201q0n8d1m3u1_7 : value p021 p201 0 8 1 (.live [1, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n7d2m1u6_0 : value p021 p201 0 7 2 (.live [6, 0] 1) = 50 := by
  refine node p021 p201 (states := [(.live [0, 7] 2), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_7 (join p021p201q0n8d1m3u1_7 (join p021p201q0n8d1m3u2_7 (join p021p201q0n8d1m3u3_7 (join p021p201q0n8d1m3u4_7 (join p021p201q0n8d1m3u5_7 (join p021p201q0n8d1m3u6_7 (join p021p201q0n8d1m3u7_6 doneSum))))))))
theorem p021p201q0n6d3m4u0_1 : value p021 p201 0 6 3 (.live [0, 1] 4) = 200 := by
  refine node p021 p201 (states := [.dead, .dead, (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u2_0 (join p021p201q0n7d2m1u3_0 (join p021p201q0n7d2m1u4_0 (join p021p201q0n7d2m1u5_0 (join p021p201q0n7d2m1u6_0 doneSum)))))))
theorem p021p201q0n8d1m2u3_0 : value p021 p201 0 8 1 (.live [3, 0] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [3, 0] (by decide +kernel)
theorem p021p201q0n8d1m2u4_0 : value p021 p201 0 8 1 (.live [4, 0] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [4, 0] (by decide +kernel)
theorem p021p201q0n7d2m1u0_2 : value p021 p201 0 7 2 (.live [0, 2] 1) = 18 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_1 (join p021p201q0n8d1m3u1_0 (join p021p201q0n8d1m3u2_0 (join p021p201q0n8d1m2u3_0 (join p021p201q0n8d1m2u4_0 (join p021p201q0n8d1m2u5_0 (join p021p201q0n8d1m2u6_0 (join p021p201q0n8d1m2u7_0 doneSum))))))))
theorem p021p201q0n6d3m4u1_0 : value p021 p201 0 6 3 (.live [1, 0] 4) = 18 := by
  refine node p021 p201 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_2 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n7d2m1u0_3 : value p021 p201 0 7 2 (.live [0, 3] 1) = 26 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_1 (join p021p201q0n8d1m3u1_0 (join p021p201q0n8d1m3u2_0 (join p021p201q0n8d1m3u3_0 (join p021p201q0n8d1m2u4_0 (join p021p201q0n8d1m2u5_0 (join p021p201q0n8d1m2u6_0 (join p021p201q0n8d1m2u7_0 doneSum))))))))
theorem p021p201q0n6d3m4u2_0 : value p021 p201 0 6 3 (.live [2, 0] 4) = 26 := by
  refine node p021 p201 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_3 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n7d2m3u0_4 : value p021 p201 0 7 2 (.live [0, 4] 3) = 45 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u5_0 (join p021p201q0n8d1m6u6_0 (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n8d1m6u5_1 : value p021 p201 0 8 1 (.live [5, 1] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [5, 1] (by decide +kernel)
theorem p021p201q0n8d1m6u6_1 : value p021 p201 0 8 1 (.live [6, 1] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [6, 1] (by decide +kernel)
theorem p021p201q0n8d1m6u7_1 : value p021 p201 0 8 1 (.live [7, 1] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 1] (by decide +kernel)
theorem p021p201q0n7d2m3u1_4 : value p021 p201 0 7 2 (.live [1, 4] 3) = 45 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, (.live [5, 1] 6), (.live [6, 1] 6), (.live [7, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u5_1 (join p021p201q0n8d1m6u6_1 (join p021p201q0n8d1m6u7_1 doneSum))))))))
theorem p021p201q0n8d1m6u5_2 : value p021 p201 0 8 1 (.live [5, 2] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [5, 2] (by decide +kernel)
theorem p021p201q0n8d1m6u6_2 : value p021 p201 0 8 1 (.live [6, 2] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [6, 2] (by decide +kernel)
theorem p021p201q0n8d1m6u7_2 : value p021 p201 0 8 1 (.live [7, 2] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 2] (by decide +kernel)
theorem p021p201q0n7d2m3u2_4 : value p021 p201 0 7 2 (.live [2, 4] 3) = 45 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, (.live [5, 2] 6), (.live [6, 2] 6), (.live [7, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u5_2 (join p021p201q0n8d1m6u6_2 (join p021p201q0n8d1m6u7_2 doneSum))))))))
theorem p021p201q0n8d1m6u5_3 : value p021 p201 0 8 1 (.live [5, 3] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [5, 3] (by decide +kernel)
theorem p021p201q0n8d1m6u6_3 : value p021 p201 0 8 1 (.live [6, 3] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [6, 3] (by decide +kernel)
theorem p021p201q0n8d1m6u7_3 : value p021 p201 0 8 1 (.live [7, 3] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 3] (by decide +kernel)
theorem p021p201q0n7d2m3u3_4 : value p021 p201 0 7 2 (.live [3, 4] 3) = 45 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, (.live [5, 3] 6), (.live [6, 3] 6), (.live [7, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u5_3 (join p021p201q0n8d1m6u6_3 (join p021p201q0n8d1m6u7_3 doneSum))))))))
theorem p021p201q0n8d1m6u1_5 : value p021 p201 0 8 1 (.live [1, 5] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [1, 5] (by decide +kernel)
theorem p021p201q0n8d1m6u2_5 : value p021 p201 0 8 1 (.live [2, 5] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [2, 5] (by decide +kernel)
theorem p021p201q0n8d1m6u3_5 : value p021 p201 0 8 1 (.live [3, 5] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [3, 5] (by decide +kernel)
theorem p021p201q0n7d2m3u4_3 : value p021 p201 0 7 2 (.live [4, 3] 3) = 36 := by
  refine node p021 p201 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_5 (join p021p201q0n8d1m6u1_5 (join p021p201q0n8d1m6u2_5 (join p021p201q0n8d1m6u3_5 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u1_6 : value p021 p201 0 8 1 (.live [1, 6] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [1, 6] (by decide +kernel)
theorem p021p201q0n8d1m6u2_6 : value p021 p201 0 8 1 (.live [2, 6] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [2, 6] (by decide +kernel)
theorem p021p201q0n8d1m6u3_6 : value p021 p201 0 8 1 (.live [3, 6] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [3, 6] (by decide +kernel)
theorem p021p201q0n7d2m3u5_3 : value p021 p201 0 7 2 (.live [5, 3] 3) = 36 := by
  refine node p021 p201 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_6 (join p021p201q0n8d1m6u1_6 (join p021p201q0n8d1m6u2_6 (join p021p201q0n8d1m6u3_6 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u1_7 : value p021 p201 0 8 1 (.live [1, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [1, 7] (by decide +kernel)
theorem p021p201q0n8d1m6u2_7 : value p021 p201 0 8 1 (.live [2, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [2, 7] (by decide +kernel)
theorem p021p201q0n8d1m6u3_7 : value p021 p201 0 8 1 (.live [3, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [3, 7] (by decide +kernel)
theorem p021p201q0n7d2m3u6_3 : value p021 p201 0 7 2 (.live [6, 3] 3) = 36 := by
  refine node p021 p201 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_7 (join p021p201q0n8d1m6u1_7 (join p021p201q0n8d1m6u2_7 (join p021p201q0n8d1m6u3_7 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n6d3m5u3_0 : value p021 p201 0 6 3 (.live [3, 0] 5) = 288 := by
  refine node p021 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_4 (join p021p201q0n7d2m3u1_4 (join p021p201q0n7d2m3u2_4 (join p021p201q0n7d2m3u3_4 (join p021p201q0n7d2m3u4_3 (join p021p201q0n7d2m3u5_3 (join p021p201q0n7d2m3u6_3 doneSum)))))))
theorem p021p201q0n7d2m3u0_5 : value p021 p201 0 7 2 (.live [0, 5] 3) = 54 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 6), (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u6_0 (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n7d2m3u1_5 : value p021 p201 0 7 2 (.live [1, 5] 3) = 54 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 6), (.live [7, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u6_1 (join p021p201q0n8d1m6u7_1 doneSum))))))))
theorem p021p201q0n7d2m3u2_5 : value p021 p201 0 7 2 (.live [2, 5] 3) = 54 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 6), (.live [7, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u6_2 (join p021p201q0n8d1m6u7_2 doneSum))))))))
theorem p021p201q0n7d2m3u3_5 : value p021 p201 0 7 2 (.live [3, 5] 3) = 54 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 3] 6), (.live [7, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u6_3 (join p021p201q0n8d1m6u7_3 doneSum))))))))
theorem p021p201q0n8d1m6u6_4 : value p021 p201 0 8 1 (.live [6, 4] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [6, 4] (by decide +kernel)
theorem p021p201q0n8d1m6u7_4 : value p021 p201 0 8 1 (.live [7, 4] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 4] (by decide +kernel)
theorem p021p201q0n7d2m3u4_5 : value p021 p201 0 7 2 (.live [4, 5] 3) = 54 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 4] 6), (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u6_4 (join p021p201q0n8d1m6u7_4 doneSum))))))))
theorem p021p201q0n8d1m6u4_6 : value p021 p201 0 8 1 (.live [4, 6] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [4, 6] (by decide +kernel)
theorem p021p201q0n7d2m3u5_4 : value p021 p201 0 7 2 (.live [5, 4] 3) = 27 := by
  refine node p021 p201 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_6 (join p021p201q0n8d1m6u1_6 (join p021p201q0n8d1m6u2_6 (join p021p201q0n8d1m6u3_6 (join p021p201q0n8d1m6u4_6 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u4_7 : value p021 p201 0 8 1 (.live [4, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [4, 7] (by decide +kernel)
theorem p021p201q0n7d2m3u6_4 : value p021 p201 0 7 2 (.live [6, 4] 3) = 27 := by
  refine node p021 p201 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_7 (join p021p201q0n8d1m6u1_7 (join p021p201q0n8d1m6u2_7 (join p021p201q0n8d1m6u3_7 (join p021p201q0n8d1m6u4_7 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n6d3m5u4_0 : value p021 p201 0 6 3 (.live [4, 0] 5) = 324 := by
  refine node p021 p201 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_5 (join p021p201q0n7d2m3u1_5 (join p021p201q0n7d2m3u2_5 (join p021p201q0n7d2m3u3_5 (join p021p201q0n7d2m3u4_5 (join p021p201q0n7d2m3u5_4 (join p021p201q0n7d2m3u6_4 doneSum)))))))
theorem p021p201q0n7d2m3u0_6 : value p021 p201 0 7 2 (.live [0, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n7d2m3u1_6 : value p021 p201 0 7 2 (.live [1, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_1 doneSum))))))))
theorem p021p201q0n7d2m3u2_6 : value p021 p201 0 7 2 (.live [2, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_2 doneSum))))))))
theorem p021p201q0n7d2m3u3_6 : value p021 p201 0 7 2 (.live [3, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_3 doneSum))))))))
theorem p021p201q0n7d2m3u4_6 : value p021 p201 0 7 2 (.live [4, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_4 doneSum))))))))
theorem p021p201q0n8d1m6u7_5 : value p021 p201 0 8 1 (.live [7, 5] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 5] (by decide +kernel)
theorem p021p201q0n7d2m3u5_6 : value p021 p201 0 7 2 (.live [5, 6] 3) = 63 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u7_5 doneSum))))))))
theorem p021p201q0n8d1m6u5_7 : value p021 p201 0 8 1 (.live [5, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [5, 7] (by decide +kernel)
theorem p021p201q0n7d2m3u6_5 : value p021 p201 0 7 2 (.live [6, 5] 3) = 18 := by
  refine node p021 p201 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), (.live [5, 7] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_7 (join p021p201q0n8d1m6u1_7 (join p021p201q0n8d1m6u2_7 (join p021p201q0n8d1m6u3_7 (join p021p201q0n8d1m6u4_7 (join p021p201q0n8d1m6u5_7 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n6d3m5u5_0 : value p021 p201 0 6 3 (.live [5, 0] 5) = 396 := by
  refine node p021 p201 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_6 (join p021p201q0n7d2m3u1_6 (join p021p201q0n7d2m3u2_6 (join p021p201q0n7d2m3u3_6 (join p021p201q0n7d2m3u4_6 (join p021p201q0n7d2m3u5_6 (join p021p201q0n7d2m3u6_5 doneSum)))))))
theorem p021p201q0n5d4m6u0_2 : value p021 p201 0 5 4 (.live [0, 2] 6) = 1252 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5)]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m4u0_1 (join p021p201q0n6d3m4u1_0 (join p021p201q0n6d3m4u2_0 (join p021p201q0n6d3m5u3_0 (join p021p201q0n6d3m5u4_0 (join p021p201q0n6d3m5u5_0 doneSum))))))
theorem p021p201q0n4d5m3u1_0 : value p021 p201 0 4 5 (.live [1, 0] 3) = 13348 := by
  refine node p021 p201 (states := [(.live [0, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n5d4m6u0_2 (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) doneSum)))))
theorem p021p201q0n6d3m4u3_0 : value p021 p201 0 6 3 (.live [3, 0] 4) = 34 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_4 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n5d4m6u0_3 : value p021 p201 0 5 4 (.live [0, 3] 6) = 998 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 5), (.live [5, 0] 5)]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m4u0_1 (join p021p201q0n6d3m4u1_0 (join p021p201q0n6d3m4u2_0 (join p021p201q0n6d3m4u3_0 (join p021p201q0n6d3m5u4_0 (join p021p201q0n6d3m5u5_0 doneSum))))))
theorem p021p201q0n4d5m3u2_0 : value p021 p201 0 4 5 (.live [2, 0] 3) = 13094 := by
  refine node p021 p201 (states := [(.live [0, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n5d4m6u0_3 (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) (join (full p021 p201 0 5 4) doneSum)))))
theorem p021p201q0n7d2m2u0_6 : value p021 p201 0 7 2 (.live [0, 6] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [0, 6] (by decide +kernel)
theorem p021p201q0n6d3m1u5_0 : value p021 p201 0 6 3 (.live [5, 0] 1) = 333 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m2u0_6 (join p021p201q0n7d2m3u1_6 (join p021p201q0n7d2m3u2_6 (join p021p201q0n7d2m3u3_6 (join p021p201q0n7d2m3u4_6 (join p021p201q0n7d2m3u5_6 (join p021p201q0n7d2m3u6_5 doneSum)))))))
theorem p021p201q0n5d4m4u0_4 : value p021 p201 0 5 4 (.live [0, 4] 4) = 333 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join p021p201q0n6d3m1u5_0 doneSum))))))
theorem p021p201q0n7d2m2u1_6 : value p021 p201 0 7 2 (.live [1, 6] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [1, 6] (by decide +kernel)
theorem p021p201q0n6d3m1u5_1 : value p021 p201 0 6 3 (.live [5, 1] 1) = 270 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m2u0_6 (join p021p201q0n7d2m2u1_6 (join p021p201q0n7d2m3u2_6 (join p021p201q0n7d2m3u3_6 (join p021p201q0n7d2m3u4_6 (join p021p201q0n7d2m3u5_6 (join p021p201q0n7d2m3u6_5 doneSum)))))))
theorem p021p201q0n5d4m4u1_4 : value p021 p201 0 5 4 (.live [1, 4] 4) = 270 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join p021p201q0n6d3m1u5_1 doneSum))))))
theorem p021p201q0n7d2m2u2_6 : value p021 p201 0 7 2 (.live [2, 6] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [2, 6] (by decide +kernel)
theorem p021p201q0n6d3m1u5_2 : value p021 p201 0 6 3 (.live [5, 2] 1) = 207 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m2u0_6 (join p021p201q0n7d2m2u1_6 (join p021p201q0n7d2m2u2_6 (join p021p201q0n7d2m3u3_6 (join p021p201q0n7d2m3u4_6 (join p021p201q0n7d2m3u5_6 (join p021p201q0n7d2m3u6_5 doneSum)))))))
theorem p021p201q0n5d4m4u2_4 : value p021 p201 0 5 4 (.live [2, 4] 4) = 207 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join p021p201q0n6d3m1u5_2 doneSum))))))
theorem p021p201q0n7d2m2u3_6 : value p021 p201 0 7 2 (.live [3, 6] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [3, 6] (by decide +kernel)
theorem p021p201q0n6d3m1u5_3 : value p021 p201 0 6 3 (.live [5, 3] 1) = 144 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 2), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m2u0_6 (join p021p201q0n7d2m2u1_6 (join p021p201q0n7d2m2u2_6 (join p021p201q0n7d2m2u3_6 (join p021p201q0n7d2m3u4_6 (join p021p201q0n7d2m3u5_6 (join p021p201q0n7d2m3u6_5 doneSum)))))))
theorem p021p201q0n5d4m4u3_4 : value p021 p201 0 5 4 (.live [3, 4] 4) = 144 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) (join p021p201q0n6d3m1u5_3 doneSum))))))
theorem p021p201q0n7d2m2u6_0 : value p021 p201 0 7 2 (.live [6, 0] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [6, 0] (by decide +kernel)
theorem p021p201q0n6d3m1u0_5 : value p021 p201 0 6 3 (.live [0, 5] 1) = 333 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_1 (join p021p201q0n7d2m3u1_0 (join p021p201q0n7d2m3u2_0 (join p021p201q0n7d2m3u3_0 (join p021p201q0n7d2m3u4_0 (join p021p201q0n7d2m3u5_0 (join p021p201q0n7d2m2u6_0 doneSum)))))))
theorem p021p201q0n7d2m3u0_2 : value p021 p201 0 7 2 (.live [0, 2] 3) = 27 := by
  refine node p021 p201 (states := [.full, .full, .full, (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u3_0 (join p021p201q0n8d1m6u4_0 (join p021p201q0n8d1m6u5_0 (join p021p201q0n8d1m6u6_0 (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n8d1m6u3_1 : value p021 p201 0 8 1 (.live [3, 1] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [3, 1] (by decide +kernel)
theorem p021p201q0n8d1m6u4_1 : value p021 p201 0 8 1 (.live [4, 1] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [4, 1] (by decide +kernel)
theorem p021p201q0n7d2m3u1_2 : value p021 p201 0 7 2 (.live [1, 2] 3) = 27 := by
  refine node p021 p201 (states := [.full, .full, .full, (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), (.live [6, 1] 6), (.live [7, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u3_1 (join p021p201q0n8d1m6u4_1 (join p021p201q0n8d1m6u5_1 (join p021p201q0n8d1m6u6_1 (join p021p201q0n8d1m6u7_1 doneSum))))))))
theorem p021p201q0n8d1m6u1_3 : value p021 p201 0 8 1 (.live [1, 3] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [1, 3] (by decide +kernel)
theorem p021p201q0n7d2m3u2_1 : value p021 p201 0 7 2 (.live [2, 1] 3) = 54 := by
  refine node p021 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_3 (join p021p201q0n8d1m6u1_3 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u1_4 : value p021 p201 0 8 1 (.live [1, 4] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [1, 4] (by decide +kernel)
theorem p021p201q0n7d2m3u3_1 : value p021 p201 0 7 2 (.live [3, 1] 3) = 54 := by
  refine node p021 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_4 (join p021p201q0n8d1m6u1_4 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m3u4_1 : value p021 p201 0 7 2 (.live [4, 1] 3) = 54 := by
  refine node p021 p201 (states := [(.live [0, 5] 6), (.live [1, 5] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_5 (join p021p201q0n8d1m6u1_5 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m3u5_1 : value p021 p201 0 7 2 (.live [5, 1] 3) = 54 := by
  refine node p021 p201 (states := [(.live [0, 6] 6), (.live [1, 6] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_6 (join p021p201q0n8d1m6u1_6 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m2u6_1 : value p021 p201 0 7 2 (.live [6, 1] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [6, 1] (by decide +kernel)
theorem p021p201q0n6d3m1u1_5 : value p021 p201 0 6 3 (.live [1, 5] 1) = 270 := by
  refine node p021 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_2 (join p021p201q0n7d2m3u1_2 (join p021p201q0n7d2m3u2_1 (join p021p201q0n7d2m3u3_1 (join p021p201q0n7d2m3u4_1 (join p021p201q0n7d2m3u5_1 (join p021p201q0n7d2m2u6_1 doneSum)))))))
theorem p021p201q0n7d2m3u0_3 : value p021 p201 0 7 2 (.live [0, 3] 3) = 36 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u4_0 (join p021p201q0n8d1m6u5_0 (join p021p201q0n8d1m6u6_0 (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n7d2m3u1_3 : value p021 p201 0 7 2 (.live [1, 3] 3) = 36 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, (.live [4, 1] 6), (.live [5, 1] 6), (.live [6, 1] 6), (.live [7, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u4_1 (join p021p201q0n8d1m6u5_1 (join p021p201q0n8d1m6u6_1 (join p021p201q0n8d1m6u7_1 doneSum))))))))
theorem p021p201q0n8d1m6u4_2 : value p021 p201 0 8 1 (.live [4, 2] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [4, 2] (by decide +kernel)
theorem p021p201q0n7d2m3u2_3 : value p021 p201 0 7 2 (.live [2, 3] 3) = 36 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, (.live [4, 2] 6), (.live [5, 2] 6), (.live [6, 2] 6), (.live [7, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u4_2 (join p021p201q0n8d1m6u5_2 (join p021p201q0n8d1m6u6_2 (join p021p201q0n8d1m6u7_2 doneSum))))))))
theorem p021p201q0n8d1m6u2_4 : value p021 p201 0 8 1 (.live [2, 4] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [2, 4] (by decide +kernel)
theorem p021p201q0n7d2m3u3_2 : value p021 p201 0 7 2 (.live [3, 2] 3) = 45 := by
  refine node p021 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_4 (join p021p201q0n8d1m6u1_4 (join p021p201q0n8d1m6u2_4 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m3u4_2 : value p021 p201 0 7 2 (.live [4, 2] 3) = 45 := by
  refine node p021 p201 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_5 (join p021p201q0n8d1m6u1_5 (join p021p201q0n8d1m6u2_5 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m3u5_2 : value p021 p201 0 7 2 (.live [5, 2] 3) = 45 := by
  refine node p021 p201 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_6 (join p021p201q0n8d1m6u1_6 (join p021p201q0n8d1m6u2_6 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n7d2m2u6_2 : value p021 p201 0 7 2 (.live [6, 2] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [6, 2] (by decide +kernel)
theorem p021p201q0n6d3m1u2_5 : value p021 p201 0 6 3 (.live [2, 5] 1) = 243 := by
  refine node p021 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_3 (join p021p201q0n7d2m3u1_3 (join p021p201q0n7d2m3u2_3 (join p021p201q0n7d2m3u3_2 (join p021p201q0n7d2m3u4_2 (join p021p201q0n7d2m3u5_2 (join p021p201q0n7d2m2u6_2 doneSum)))))))
theorem p021p201q0n7d2m2u6_3 : value p021 p201 0 7 2 (.live [6, 3] 2) = 0 :=
  forced_value p021 p201 0 7 2 2 [6, 3] (by decide +kernel)
theorem p021p201q0n6d3m1u3_5 : value p021 p201 0 6 3 (.live [3, 5] 1) = 252 := by
  refine node p021 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_4 (join p021p201q0n7d2m3u1_4 (join p021p201q0n7d2m3u2_4 (join p021p201q0n7d2m3u3_4 (join p021p201q0n7d2m3u4_3 (join p021p201q0n7d2m3u5_3 (join p021p201q0n7d2m2u6_3 doneSum)))))))
theorem p021p201q0n5d4m4u4_3 : value p021 p201 0 5 4 (.live [4, 3] 4) = 1098 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n6d3m1u0_5 (join p021p201q0n6d3m1u1_5 (join p021p201q0n6d3m1u2_5 (join p021p201q0n6d3m1u3_5 (join (dead p021 p201 0 6 3) (join (dead p021 p201 0 6 3) doneSum))))))
end Races.Cert
