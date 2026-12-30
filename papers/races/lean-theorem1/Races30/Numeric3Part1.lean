import Races30.Numeric3Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p012p201q0n7d2m3u4_5 : value p012 p201 0 7 2 (.live [4, 5] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), .full, (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_5 (join p012p201q0n8d1m6u1_5 (join p012p201q0n8d1m6u2_5 (join p012p201q0n8d1m6u3_5 (join p012p201q0n8d1m6u4_5 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n6d3m5u4 : value p012 p201 0 6 3 (.live [4] 5) = 279 := by
  refine node p012 p201 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_5 (join p012p201q0n7d2m3u1_5 (join p012p201q0n7d2m3u2_5 (join p012p201q0n7d2m3u3_5 (join p012p201q0n7d2m3u4_5 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n7d2m3u0_6 : value p012 p201 0 7 2 (.live [0, 6] 3) = 54 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, .full, .full, .full, .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u1_6 : value p012 p201 0 7 2 (.live [1, 6] 3) = 45 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, .full, .full, .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_2 (join p012p201q0n8d1m6u1_2 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u2_6 : value p012 p201 0 7 2 (.live [2, 6] 3) = 36 := by
  refine node p012 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, .full, .full, .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_3 (join p012p201q0n8d1m6u1_3 (join p012p201q0n8d1m6u2_3 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u3_6 : value p012 p201 0 7 2 (.live [3, 6] 3) = 27 := by
  refine node p012 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), .full, .full, .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_4 (join p012p201q0n8d1m6u1_4 (join p012p201q0n8d1m6u2_4 (join p012p201q0n8d1m6u3_4 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u4_6 : value p012 p201 0 7 2 (.live [4, 6] 3) = 18 := by
  refine node p012 p201 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), .full, .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_5 (join p012p201q0n8d1m6u1_5 (join p012p201q0n8d1m6u2_5 (join p012p201q0n8d1m6u3_5 (join p012p201q0n8d1m6u4_5 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n8d1m6u0_6 : value p012 p201 0 8 1 (.live [0, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 6] (by decide +kernel)
theorem p012p201q0n8d1m6u1_6 : value p012 p201 0 8 1 (.live [1, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [1, 6] (by decide +kernel)
theorem p012p201q0n8d1m6u2_6 : value p012 p201 0 8 1 (.live [2, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [2, 6] (by decide +kernel)
theorem p012p201q0n8d1m6u3_6 : value p012 p201 0 8 1 (.live [3, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [3, 6] (by decide +kernel)
theorem p012p201q0n8d1m6u4_6 : value p012 p201 0 8 1 (.live [4, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [4, 6] (by decide +kernel)
theorem p012p201q0n8d1m6u5_6 : value p012 p201 0 8 1 (.live [5, 6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [5, 6] (by decide +kernel)
theorem p012p201q0n7d2m3u5_6 : value p012 p201 0 7 2 (.live [5, 6] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), (.live [5, 6] 6), .full, (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_6 (join p012p201q0n8d1m6u1_6 (join p012p201q0n8d1m6u2_6 (join p012p201q0n8d1m6u3_6 (join p012p201q0n8d1m6u4_6 (join p012p201q0n8d1m6u5_6 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n6d3m5u5 : value p012 p201 0 6 3 (.live [5] 5) = 261 := by
  refine node p012 p201 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_6 (join p012p201q0n7d2m3u1_6 (join p012p201q0n7d2m3u2_6 (join p012p201q0n7d2m3u3_6 (join p012p201q0n7d2m3u4_6 (join p012p201q0n7d2m3u5_6 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n5d4m6u0_1 : value p012 p201 0 5 4 (.live [0, 1] 6) = 1629 := by
  refine node p012 p201 (states := [(.live [0, 1] 5), (.live [1] 4), (.live [2] 5), (.live [3] 5), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_1 (join p012p201q0n6d3m4u1 (join p012p201q0n6d3m5u2 (join p012p201q0n6d3m5u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n8d1m2u0_1 : value p012 p201 0 8 1 (.live [0, 1] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [0, 1] (by decide +kernel)
theorem p012p201q0n8d1m3u1 : value p012 p201 0 8 1 (.live [1] 3) = 9 := by
  decide +kernel
theorem p012p201q0n8d1m2u2 : value p012 p201 0 8 1 (.live [2] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [2] (by decide +kernel)
theorem p012p201q0n8d1m2u3 : value p012 p201 0 8 1 (.live [3] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [3] (by decide +kernel)
theorem p012p201q0n8d1m2u4 : value p012 p201 0 8 1 (.live [4] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [4] (by decide +kernel)
theorem p012p201q0n8d1m2u5 : value p012 p201 0 8 1 (.live [5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [5] (by decide +kernel)
theorem p012p201q0n8d1m2u6 : value p012 p201 0 8 1 (.live [6] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [6] (by decide +kernel)
theorem p012p201q0n8d1m2u7 : value p012 p201 0 8 1 (.live [7] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [7] (by decide +kernel)
theorem p012p201q0n7d2m1u0_1 : value p012 p201 0 7 2 (.live [0, 1] 1) = 9 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 2), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_1 (join p012p201q0n8d1m3u1 (join p012p201q0n8d1m2u2 (join p012p201q0n8d1m2u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n8d1m3u0_7 : value p012 p201 0 8 1 (.live [0, 7] 3) = 7 := by
  decide +kernel
theorem p012p201q0n8d1m3u1_7 : value p012 p201 0 8 1 (.live [1, 7] 3) = 6 := by
  decide +kernel
theorem p012p201q0n8d1m3u2_7 : value p012 p201 0 8 1 (.live [2, 7] 3) = 5 := by
  decide +kernel
theorem p012p201q0n8d1m3u3_7 : value p012 p201 0 8 1 (.live [3, 7] 3) = 4 := by
  decide +kernel
theorem p012p201q0n8d1m3u4_7 : value p012 p201 0 8 1 (.live [4, 7] 3) = 3 := by
  decide +kernel
theorem p012p201q0n8d1m3u5_7 : value p012 p201 0 8 1 (.live [5, 7] 3) = 2 := by
  decide +kernel
theorem p012p201q0n8d1m3u6_7 : value p012 p201 0 8 1 (.live [6, 7] 3) = 1 := by
  decide +kernel
theorem p012p201q0n8d1m3u7 : value p012 p201 0 8 1 (.live [7] 3) = 9 := by
  decide +kernel
theorem p012p201q0n7d2m1u6 : value p012 p201 0 7 2 (.live [6] 1) = 37 := by
  refine node p012 p201 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m3u0_7 (join p012p201q0n8d1m3u1_7 (join p012p201q0n8d1m3u2_7 (join p012p201q0n8d1m3u3_7 (join p012p201q0n8d1m3u4_7 (join p012p201q0n8d1m3u5_7 (join p012p201q0n8d1m3u6_7 (join p012p201q0n8d1m3u7 doneSum))))))))
theorem p012p201q0n6d3m4u0_5 : value p012 p201 0 6 3 (.live [0, 5] 4) = 46 := by
  refine node p012 p201 (states := [(.live [0, 1] 1), .dead, .dead, .dead, .dead, .dead, (.live [6] 1)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m1u0_1 (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join p012p201q0n7d2m1u6 doneSum)))))))
theorem p012p201q0n8d1m3u2 : value p012 p201 0 8 1 (.live [2] 3) = 9 := by
  decide +kernel
theorem p012p201q0n7d2m1u0_2 : value p012 p201 0 7 2 (.live [0, 2] 1) = 18 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_1 (join p012p201q0n8d1m3u1 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m2u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n8d1m2u0_2 : value p012 p201 0 8 1 (.live [0, 2] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [0, 2] (by decide +kernel)
theorem p012p201q0n8d1m2u1_2 : value p012 p201 0 8 1 (.live [1, 2] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [1, 2] (by decide +kernel)
theorem p012p201q0n7d2m1u1_2 : value p012 p201 0 7 2 (.live [1, 2] 1) = 9 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_2 (join p012p201q0n8d1m2u1_2 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m2u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n6d3m4u1_5 : value p012 p201 0 6 3 (.live [1, 5] 4) = 64 := by
  refine node p012 p201 (states := [(.live [0, 2] 1), (.live [1, 2] 1), .dead, .dead, .dead, .dead, (.live [6] 1)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m1u0_2 (join p012p201q0n7d2m1u1_2 (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join p012p201q0n7d2m1u6 doneSum)))))))
theorem p012p201q0n8d1m3u3 : value p012 p201 0 8 1 (.live [3] 3) = 9 := by
  decide +kernel
theorem p012p201q0n7d2m1u0_3 : value p012 p201 0 7 2 (.live [0, 3] 1) = 27 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_1 (join p012p201q0n8d1m3u1 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u1_3 : value p012 p201 0 7 2 (.live [1, 3] 1) = 18 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_2 (join p012p201q0n8d1m2u1_2 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n8d1m2u0_3 : value p012 p201 0 8 1 (.live [0, 3] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [0, 3] (by decide +kernel)
theorem p012p201q0n8d1m2u1_3 : value p012 p201 0 8 1 (.live [1, 3] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [1, 3] (by decide +kernel)
theorem p012p201q0n8d1m2u2_3 : value p012 p201 0 8 1 (.live [2, 3] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [2, 3] (by decide +kernel)
theorem p012p201q0n7d2m1u2_3 : value p012 p201 0 7 2 (.live [2, 3] 1) = 9 := by
  refine node p012 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_3 (join p012p201q0n8d1m2u1_3 (join p012p201q0n8d1m2u2_3 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m2u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n6d3m4u2_5 : value p012 p201 0 6 3 (.live [2, 5] 4) = 91 := by
  refine node p012 p201 (states := [(.live [0, 3] 1), (.live [1, 3] 1), (.live [2, 3] 1), .dead, .dead, .dead, (.live [6] 1)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m1u0_3 (join p012p201q0n7d2m1u1_3 (join p012p201q0n7d2m1u2_3 (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join p012p201q0n7d2m1u6 doneSum)))))))
theorem p012p201q0n8d1m3u4 : value p012 p201 0 8 1 (.live [4] 3) = 9 := by
  decide +kernel
theorem p012p201q0n7d2m1u0_4 : value p012 p201 0 7 2 (.live [0, 4] 1) = 36 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_1 (join p012p201q0n8d1m3u1 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u1_4 : value p012 p201 0 7 2 (.live [1, 4] 1) = 27 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_2 (join p012p201q0n8d1m2u1_2 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u2_4 : value p012 p201 0 7 2 (.live [2, 4] 1) = 18 := by
  refine node p012 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_3 (join p012p201q0n8d1m2u1_3 (join p012p201q0n8d1m2u2_3 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n8d1m2u0_4 : value p012 p201 0 8 1 (.live [0, 4] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [0, 4] (by decide +kernel)
theorem p012p201q0n8d1m2u1_4 : value p012 p201 0 8 1 (.live [1, 4] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [1, 4] (by decide +kernel)
theorem p012p201q0n8d1m2u2_4 : value p012 p201 0 8 1 (.live [2, 4] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [2, 4] (by decide +kernel)
theorem p012p201q0n8d1m2u3_4 : value p012 p201 0 8 1 (.live [3, 4] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [3, 4] (by decide +kernel)
theorem p012p201q0n7d2m1u3_4 : value p012 p201 0 7 2 (.live [3, 4] 1) = 9 := by
  refine node p012 p201 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 2), (.live [4] 3), (.live [5] 2), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_4 (join p012p201q0n8d1m2u1_4 (join p012p201q0n8d1m2u2_4 (join p012p201q0n8d1m2u3_4 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m2u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n6d3m4u3_5 : value p012 p201 0 6 3 (.live [3, 5] 4) = 127 := by
  refine node p012 p201 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), (.live [3, 4] 1), .dead, .dead, (.live [6] 1)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m1u0_4 (join p012p201q0n7d2m1u1_4 (join p012p201q0n7d2m1u2_4 (join p012p201q0n7d2m1u3_4 (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join p012p201q0n7d2m1u6 doneSum)))))))
theorem p012p201q0n8d1m3u5 : value p012 p201 0 8 1 (.live [5] 3) = 9 := by
  decide +kernel
theorem p012p201q0n7d2m1u0_5 : value p012 p201 0 7 2 (.live [0, 5] 1) = 45 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_1 (join p012p201q0n8d1m3u1 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m3u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u1_5 : value p012 p201 0 7 2 (.live [1, 5] 1) = 36 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_2 (join p012p201q0n8d1m2u1_2 (join p012p201q0n8d1m3u2 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m3u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u2_5 : value p012 p201 0 7 2 (.live [2, 5] 1) = 27 := by
  refine node p012 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_3 (join p012p201q0n8d1m2u1_3 (join p012p201q0n8d1m2u2_3 (join p012p201q0n8d1m3u3 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m3u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n7d2m1u3_5 : value p012 p201 0 7 2 (.live [3, 5] 1) = 18 := by
  refine node p012 p201 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 2), (.live [4] 3), (.live [5] 3), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_4 (join p012p201q0n8d1m2u1_4 (join p012p201q0n8d1m2u2_4 (join p012p201q0n8d1m2u3_4 (join p012p201q0n8d1m3u4 (join p012p201q0n8d1m3u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n8d1m2u0_5 : value p012 p201 0 8 1 (.live [0, 5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [0, 5] (by decide +kernel)
theorem p012p201q0n8d1m2u1_5 : value p012 p201 0 8 1 (.live [1, 5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [1, 5] (by decide +kernel)
theorem p012p201q0n8d1m2u2_5 : value p012 p201 0 8 1 (.live [2, 5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [2, 5] (by decide +kernel)
theorem p012p201q0n8d1m2u3_5 : value p012 p201 0 8 1 (.live [3, 5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [3, 5] (by decide +kernel)
theorem p012p201q0n8d1m2u4_5 : value p012 p201 0 8 1 (.live [4, 5] 2) = 0 :=
  forced_value p012 p201 0 8 1 2 [4, 5] (by decide +kernel)
theorem p012p201q0n7d2m1u4_5 : value p012 p201 0 7 2 (.live [4, 5] 1) = 9 := by
  refine node p012 p201 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 2), (.live [3, 5] 2), (.live [4, 5] 2), (.live [5] 3), (.live [6] 2), (.live [7] 2)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m2u0_5 (join p012p201q0n8d1m2u1_5 (join p012p201q0n8d1m2u2_5 (join p012p201q0n8d1m2u3_5 (join p012p201q0n8d1m2u4_5 (join p012p201q0n8d1m3u5 (join p012p201q0n8d1m2u6 (join p012p201q0n8d1m2u7 doneSum))))))))
theorem p012p201q0n6d3m4u4_5 : value p012 p201 0 6 3 (.live [4, 5] 4) = 172 := by
  refine node p012 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), (.live [4, 5] 1), .dead, (.live [6] 1)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m1u0_5 (join p012p201q0n7d2m1u1_5 (join p012p201q0n7d2m1u2_5 (join p012p201q0n7d2m1u3_5 (join p012p201q0n7d2m1u4_5 (join (dead p012 p201 0 7 2) (join p012p201q0n7d2m1u6 doneSum)))))))
theorem p012p201q0n6d3m4u5 : value p012 p201 0 6 3 (.live [5] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) doneSum)))))))
theorem p012p201q0n5d4m6u4 : value p012 p201 0 5 4 (.live [4] 6) = 500 := by
  refine node p012 p201 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m4u0_5 (join p012p201q0n6d3m4u1_5 (join p012p201q0n6d3m4u2_5 (join p012p201q0n6d3m4u3_5 (join p012p201q0n6d3m4u4_5 (join p012p201q0n6d3m4u5 doneSum))))))
theorem p012p201q0n4d5m3u0_3 : value p012 p201 0 4 5 (.live [0, 3] 3) = 11201 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, .full, (.live [4] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n5d4m6u0_1 (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join p012p201q0n5d4m6u4 doneSum)))))
theorem p012p201q0n6d3m4u2 : value p012 p201 0 6 3 (.live [2] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) doneSum)))))))
theorem p012p201q0n5d4m6u0_2 : value p012 p201 0 5 4 (.live [0, 2] 6) = 1287 := by
  refine node p012 p201 (states := [(.live [0, 1] 5), (.live [1] 4), (.live [2] 4), (.live [3] 5), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_1 (join p012p201q0n6d3m4u1 (join p012p201q0n6d3m4u2 (join p012p201q0n6d3m5u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n6d3m5u0_2 : value p012 p201 0 6 3 (.live [0, 2] 5) = 441 := by
  refine node p012 p201 (states := [(.live [0, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_1 (join p012p201q0n7d2m3u1 (join p012p201q0n7d2m3u2 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n7d2m3u0_2 : value p012 p201 0 7 2 (.live [0, 2] 3) = 18 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u3 (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u1_2 : value p012 p201 0 7 2 (.live [1, 2] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_2 (join p012p201q0n8d1m6u1_2 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u3 (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n6d3m5u1_2 : value p012 p201 0 6 3 (.live [1, 2] 5) = 387 := by
  refine node p012 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_2 (join p012p201q0n7d2m3u1_2 (join p012p201q0n7d2m3u2 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n5d4m6u1_2 : value p012 p201 0 5 4 (.live [1, 2] 6) = 1674 := by
  refine node p012 p201 (states := [(.live [0, 2] 5), (.live [1, 2] 5), (.live [2] 4), (.live [3] 5), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_2 (join p012p201q0n6d3m5u1_2 (join p012p201q0n6d3m4u2 (join p012p201q0n6d3m5u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n4d5m3u1_3 : value p012 p201 0 4 5 (.live [1, 3] 3) = 9509 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, (.live [4] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n5d4m6u0_2 (join p012p201q0n5d4m6u1_2 (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join p012p201q0n5d4m6u4 doneSum)))))
theorem p012p201q0n6d3m4u3 : value p012 p201 0 6 3 (.live [3] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) doneSum)))))))
theorem p012p201q0n5d4m6u0_3 : value p012 p201 0 5 4 (.live [0, 3] 6) = 981 := by
  refine node p012 p201 (states := [(.live [0, 1] 5), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_1 (join p012p201q0n6d3m4u1 (join p012p201q0n6d3m4u2 (join p012p201q0n6d3m4u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n5d4m6u1_3 : value p012 p201 0 5 4 (.live [1, 3] 6) = 1368 := by
  refine node p012 p201 (states := [(.live [0, 2] 5), (.live [1, 2] 5), (.live [2] 4), (.live [3] 4), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_2 (join p012p201q0n6d3m5u1_2 (join p012p201q0n6d3m4u2 (join p012p201q0n6d3m4u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n6d3m5u0_3 : value p012 p201 0 6 3 (.live [0, 3] 5) = 441 := by
  refine node p012 p201 (states := [(.live [0, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_1 (join p012p201q0n7d2m3u1 (join p012p201q0n7d2m3u2 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n6d3m5u1_3 : value p012 p201 0 6 3 (.live [1, 3] 5) = 387 := by
  refine node p012 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_2 (join p012p201q0n7d2m3u1_2 (join p012p201q0n7d2m3u2 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n6d3m5u2_3 : value p012 p201 0 6 3 (.live [2, 3] 5) = 342 := by
  refine node p012 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_3 (join p012p201q0n7d2m3u1_3 (join p012p201q0n7d2m3u2_3 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n5d4m6u2_3 : value p012 p201 0 5 4 (.live [2, 3] 6) = 1710 := by
  refine node p012 p201 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 5), (.live [3] 4), (.live [4] 5), (.live [5] 5)]) (by decide +kernel) ?_
  exact (join p012p201q0n6d3m5u0_3 (join p012p201q0n6d3m5u1_3 (join p012p201q0n6d3m5u2_3 (join p012p201q0n6d3m4u3 (join p012p201q0n6d3m5u4 (join p012p201q0n6d3m5u5 doneSum))))))
theorem p012p201q0n4d5m3u2_3 : value p012 p201 0 4 5 (.live [2, 3] 3) = 7583 := by
  refine node p012 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, (.live [4] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n5d4m6u0_3 (join p012p201q0n5d4m6u1_3 (join p012p201q0n5d4m6u2_3 (join (full p012 p201 0 5 4) (join p012p201q0n5d4m6u4 doneSum)))))
theorem p012p201q0n4d5m3u3 : value p012 p201 0 4 5 (.live [3] 3) = 15120 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) (join (full p012 p201 0 5 4) doneSum)))))
theorem p012p201q0n3d6m1u2 : value p012 p201 0 3 6 (.live [2] 1) = 43413 := by
  refine node p012 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n4d5m3u0_3 (join p012p201q0n4d5m3u1_3 (join p012p201q0n4d5m3u2_3 (join p012p201q0n4d5m3u3 doneSum))))
theorem p012p201p201q0r6 : (dpRun 3 p012 p201 p201 6).1 = 43413 := by
  exact low_end p012 p201 p201 6 (u := [2]) (by decide) (by decide +kernel) p012p201q0n3d6m1u2
theorem p012p021q0n4d2m2u0_1 : value p012 p021 0 4 2 (.live [0, 1] 2) = 0 :=
  forced_value p012 p021 0 4 2 2 [0, 1] (by decide +kernel)
theorem p012p021q0n5d1m6u0_2 : value p012 p021 0 5 1 (.live [0, 2] 6) = 0 :=
  forced_value p012 p021 0 5 1 6 [0, 2] (by decide +kernel)
theorem p012p021q0n4d2m3u1_0 : value p012 p021 0 4 2 (.live [1, 0] 3) = 24 := by
  refine node p012 p021 (states := [(.live [0, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p012p021q0n5d1m6u0_2 (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) doneSum)))))
theorem p012p021q0n5d1m6u0_3 : value p012 p021 0 5 1 (.live [0, 3] 6) = 0 :=
  forced_value p012 p021 0 5 1 6 [0, 3] (by decide +kernel)
theorem p012p021q0n4d2m3u2_0 : value p012 p021 0 4 2 (.live [2, 0] 3) = 24 := by
  refine node p012 p021 (states := [(.live [0, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p012p021q0n5d1m6u0_3 (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) doneSum)))))
theorem p012p021q0n5d1m6u0_4 : value p012 p021 0 5 1 (.live [0, 4] 6) = 0 :=
  forced_value p012 p021 0 5 1 6 [0, 4] (by decide +kernel)
theorem p012p021q0n4d2m3u3_0 : value p012 p021 0 4 2 (.live [3, 0] 3) = 24 := by
  refine node p012 p021 (states := [(.live [0, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p012p021q0n5d1m6u0_4 (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) (join (full p012 p021 0 5 1) doneSum)))))
theorem p012p021q0n3d3m1u0_1 : value p012 p021 0 3 3 (.live [0, 1] 1) = 72 := by
  refine node p012 p021 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p012p021q0n4d2m2u0_1 (join p012p021q0n4d2m3u1_0 (join p012p021q0n4d2m3u2_0 (join p012p021q0n4d2m3u3_0 doneSum))))
theorem p012p021p012q0r3 : (dpRun 3 p012 p021 p012 3).1 = 72 := by
  exact low_end p012 p021 p012 3 (u := [0, 1]) (by decide) (by decide +kernel) p012p021q0n3d3m1u0_1
theorem beatp012p021 :
    (dpRun 3 p012 p201 p012 6).2 * (dpRun 3 p012 p021 p021 3).2 <
    (dpRun 3 p012 p201 p201 6).1 * (dpRun 3 p012 p021 p012 3).1 := by
  exact strict p012p201p012q1r6 p012p021p021q1r3 p012p201p201q0r6 p012p021p012q0r3 (by decide)
theorem p012p102q1n6d1m5u0_1 : value p012 p102 1 6 1 (.live [0, 1] 5) = 7 :=
  forced_value p012 p102 1 6 1 5 [0, 1] (by decide +kernel)
theorem p012p102q1n6d1m5u1 : value p012 p102 1 6 1 (.live [1] 5) = 7 :=
  forced_value p012 p102 1 6 1 5 [1] (by decide +kernel)
theorem p012p102q1n6d1m4u2 : value p012 p102 1 6 1 (.live [2] 4) = 0 := by
  decide +kernel
theorem p012p102q1n6d1m4u3 : value p012 p102 1 6 1 (.live [3] 4) = 0 := by
  decide +kernel
theorem p012p102q1n6d1m4u4 : value p012 p102 1 6 1 (.live [4] 4) = 0 := by
  decide +kernel
theorem p012p102q1n6d1m4u5 : value p012 p102 1 6 1 (.live [5] 4) = 0 := by
  decide +kernel
theorem p012p102q1n5d2m6u0_1 : value p012 p102 1 5 2 (.live [0, 1] 6) = 14 := by
  refine node p012 p102 (states := [(.live [0, 1] 5), (.live [1] 5), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p102q1n6d1m5u0_1 (join p012p102q1n6d1m5u1 (join p012p102q1n6d1m4u2 (join p012p102q1n6d1m4u3 (join p012p102q1n6d1m4u4 (join p012p102q1n6d1m4u5 doneSum))))))
theorem p012p102q1n6d1m4u0_2 : value p012 p102 1 6 1 (.live [0, 2] 4) = 3 := by
  decide +kernel
theorem p012p102q1n6d1m4u1_2 : value p012 p102 1 6 1 (.live [1, 2] 4) = 3 := by
  decide +kernel
theorem p012p102q1n5d2m6u1 : value p012 p102 1 5 2 (.live [1] 6) = 6 := by
  refine node p012 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p102q1n6d1m4u0_2 (join p012p102q1n6d1m4u1_2 (join p012p102q1n6d1m4u2 (join p012p102q1n6d1m4u3 (join p012p102q1n6d1m4u4 (join p012p102q1n6d1m4u5 doneSum))))))
theorem p012p102q1n6d1m4u0_3 : value p012 p102 1 6 1 (.live [0, 3] 4) = 4 := by
  decide +kernel
theorem p012p102q1n6d1m4u1_3 : value p012 p102 1 6 1 (.live [1, 3] 4) = 4 := by
  decide +kernel
theorem p012p102q1n6d1m4u2_3 : value p012 p102 1 6 1 (.live [2, 3] 4) = 4 := by
  decide +kernel
theorem p012p102q1n5d2m6u2 : value p012 p102 1 5 2 (.live [2] 6) = 12 := by
  refine node p012 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p102q1n6d1m4u0_3 (join p012p102q1n6d1m4u1_3 (join p012p102q1n6d1m4u2_3 (join p012p102q1n6d1m4u3 (join p012p102q1n6d1m4u4 (join p012p102q1n6d1m4u5 doneSum))))))
theorem p012p102q1n4d3m3u0_2 : value p012 p102 1 4 3 (.live [0, 2] 3) = 116 := by
  refine node p012 p102 (states := [(.live [0, 1] 6), (.live [1] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p012p102q1n5d2m6u0_1 (join p012p102q1n5d2m6u1 (join p012p102q1n5d2m6u2 (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) doneSum)))))
theorem p012p102q1n6d1m5u2 : value p012 p102 1 6 1 (.live [2] 5) = 7 :=
  forced_value p012 p102 1 6 1 5 [2] (by decide +kernel)
theorem p012p102q1n5d2m6u0_2 : value p012 p102 1 5 2 (.live [0, 2] 6) = 21 := by
  refine node p012 p102 (states := [(.live [0, 1] 5), (.live [1] 5), (.live [2] 5), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p102q1n6d1m5u0_1 (join p012p102q1n6d1m5u1 (join p012p102q1n6d1m5u2 (join p012p102q1n6d1m4u3 (join p012p102q1n6d1m4u4 (join p012p102q1n6d1m4u5 doneSum))))))
theorem p012p102q1n6d1m5u0_2 : value p012 p102 1 6 1 (.live [0, 2] 5) = 7 :=
  forced_value p012 p102 1 6 1 5 [0, 2] (by decide +kernel)
theorem p012p102q1n6d1m5u1_2 : value p012 p102 1 6 1 (.live [1, 2] 5) = 7 :=
  forced_value p012 p102 1 6 1 5 [1, 2] (by decide +kernel)
theorem p012p102q1n5d2m6u1_2 : value p012 p102 1 5 2 (.live [1, 2] 6) = 21 := by
  refine node p012 p102 (states := [(.live [0, 2] 5), (.live [1, 2] 5), (.live [2] 5), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p012p102q1n6d1m5u0_2 (join p012p102q1n6d1m5u1_2 (join p012p102q1n6d1m5u2 (join p012p102q1n6d1m4u3 (join p012p102q1n6d1m4u4 (join p012p102q1n6d1m4u5 doneSum))))))
theorem p012p102q1n4d3m3u1_2 : value p012 p102 1 4 3 (.live [1, 2] 3) = 138 := by
  refine node p012 p102 (states := [(.live [0, 2] 6), (.live [1, 2] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p012p102q1n5d2m6u0_2 (join p012p102q1n5d2m6u1_2 (join p012p102q1n5d2m6u2 (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) doneSum)))))
theorem p012p102q1n4d3m3u2 : value p012 p102 1 4 3 (.live [2] 3) = 210 := by
  refine node p012 p102 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) doneSum)))))
theorem p012p102q1n4d3m3u3 : value p012 p102 1 4 3 (.live [3] 3) = 210 := by
  refine node p012 p102 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) (join (full p012 p102 1 5 2) doneSum)))))
theorem p012p102q1n3d4m1u1 : value p012 p102 1 3 4 (.live [1] 1) = 674 := by
  refine node p012 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p012p102q1n4d3m3u0_2 (join p012p102q1n4d3m3u1_2 (join p012p102q1n4d3m3u2 (join p012p102q1n4d3m3u3 doneSum))))
theorem p012p102p102q1r4 : (dpRun 3 p012 p102 p102 4).2 = 674 := by
  exact high_end p012 p102 p102 4 (u := [1]) (by decide) (by decide +kernel) p012p102q1n3d4m1u1
theorem p012p102q0n4d3m2u0_1 : value p012 p102 0 4 3 (.live [0, 1] 2) = 0 :=
  forced_value p012 p102 0 4 3 2 [0, 1] (by decide +kernel)
theorem p012p102q0n4d3m2u1 : value p012 p102 0 4 3 (.live [1] 2) = 0 :=
  forced_value p012 p102 0 4 3 2 [1] (by decide +kernel)
theorem p012p102q0n4d3m3u2 : value p012 p102 0 4 3 (.live [2] 3) = 210 := by
  refine node p012 p102 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) doneSum)))))
theorem p012p102q0n4d3m3u3 : value p012 p102 0 4 3 (.live [3] 3) = 210 := by
  refine node p012 p102 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) (join (full p012 p102 0 5 2) doneSum)))))
theorem p012p102q0n3d4m1u0_1 : value p012 p102 0 3 4 (.live [0, 1] 1) = 420 := by
  refine node p012 p102 (states := [(.live [0, 1] 2), (.live [1] 2), (.live [2] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p012p102q0n4d3m2u0_1 (join p012p102q0n4d3m2u1 (join p012p102q0n4d3m3u2 (join p012p102q0n4d3m3u3 doneSum))))
theorem p012p102p012q0r4 : (dpRun 3 p012 p102 p012 4).1 = 420 := by
  exact low_end p012 p102 p012 4 (u := [0, 1]) (by decide) (by decide +kernel) p012p102q0n3d4m1u0_1
theorem beatp012p102 :
    (dpRun 3 p012 p201 p012 6).2 * (dpRun 3 p012 p102 p102 4).2 <
    (dpRun 3 p012 p201 p201 6).1 * (dpRun 3 p012 p102 p012 4).1 := by
  exact strict p012p201p012q1r6 p012p102p102q1r4 p012p201p201q0r6 p012p102p012q0r4 (by decide)
theorem p012p120q1n5d1m4u0_1 : value p012 p120 1 5 1 (.live [0, 1] 4) = 1 := by
  decide +kernel
theorem p012p120q1n5d1m4u1_0 : value p012 p120 1 5 1 (.live [1, 0] 4) = 1 := by
  decide +kernel
theorem p012p120q1n5d1m4u2_0 : value p012 p120 1 5 1 (.live [2, 0] 4) = 2 := by
  decide +kernel
theorem p012p120q1n5d1m4u3_0 : value p012 p120 1 5 1 (.live [3, 0] 4) = 3 := by
  decide +kernel
theorem p012p120q1n5d1m4u4_0 : value p012 p120 1 5 1 (.live [4, 0] 4) = 4 := by
  decide +kernel
theorem p012p120q1n4d2m2u0_2 : value p012 p120 1 4 2 (.live [0, 2] 2) = 11 := by
  refine node p012 p120 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p012p120q1n5d1m4u0_1 (join p012p120q1n5d1m4u1_0 (join p012p120q1n5d1m4u2_0 (join p012p120q1n5d1m4u3_0 (join p012p120q1n5d1m4u4_0 doneSum)))))
theorem p012p120q1n5d1m4u0_2 : value p012 p120 1 5 1 (.live [0, 2] 4) = 1 := by
  decide +kernel
theorem p012p120q1n5d1m4u1_2 : value p012 p120 1 5 1 (.live [1, 2] 4) = 2 := by
  decide +kernel
theorem p012p120q1n5d1m4u2_1 : value p012 p120 1 5 1 (.live [2, 1] 4) = 1 := by
  decide +kernel
theorem p012p120q1n5d1m4u3_1 : value p012 p120 1 5 1 (.live [3, 1] 4) = 2 := by
  decide +kernel
theorem p012p120q1n5d1m4u4_1 : value p012 p120 1 5 1 (.live [4, 1] 4) = 3 := by
  decide +kernel
theorem p012p120q1n4d2m2u1_2 : value p012 p120 1 4 2 (.live [1, 2] 2) = 9 := by
  refine node p012 p120 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4)]) (by decide +kernel) ?_
  exact (join p012p120q1n5d1m4u0_2 (join p012p120q1n5d1m4u1_2 (join p012p120q1n5d1m4u2_1 (join p012p120q1n5d1m4u3_1 (join p012p120q1n5d1m4u4_1 doneSum)))))
theorem p012p120q1n4d2m3u2_1 : value p012 p120 1 4 2 (.live [2, 1] 3) = 30 :=
  forced_value p012 p120 1 4 2 3 [2, 1] (by decide +kernel)
theorem p012p120q1n4d2m3u3_1 : value p012 p120 1 4 2 (.live [3, 1] 3) = 30 :=
  forced_value p012 p120 1 4 2 3 [3, 1] (by decide +kernel)
theorem p012p120q1n3d3m1u1_2 : value p012 p120 1 3 3 (.live [1, 2] 1) = 80 := by
  refine node p012 p120 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2, 1] 3), (.live [3, 1] 3)]) (by decide +kernel) ?_
  exact (join p012p120q1n4d2m2u0_2 (join p012p120q1n4d2m2u1_2 (join p012p120q1n4d2m3u2_1 (join p012p120q1n4d2m3u3_1 doneSum))))
theorem p012p120p120q1r3 : (dpRun 3 p012 p120 p120 3).2 = 80 := by
  exact high_end p012 p120 p120 3 (u := [1, 2]) (by decide) (by decide +kernel) p012p120q1n3d3m1u1_2
theorem p012p120q0n4d2m2u0_1 : value p012 p120 0 4 2 (.live [0, 1] 2) = 0 :=
  forced_value p012 p120 0 4 2 2 [0, 1] (by decide +kernel)
theorem p012p120q0n5d1m6u1_2 : value p012 p120 0 5 1 (.live [1, 2] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [1, 2] (by decide +kernel)
theorem p012p120q0n4d2m3u1_0 : value p012 p120 0 4 2 (.live [1, 0] 3) = 24 := by
  refine node p012 p120 (states := [.full, (.live [1, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p120 0 5 1) (join p012p120q0n5d1m6u1_2 (join (full p012 p120 0 5 1) (join (full p012 p120 0 5 1) (join (full p012 p120 0 5 1) doneSum)))))
theorem p012p120q0n5d1m6u1_3 : value p012 p120 0 5 1 (.live [1, 3] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [1, 3] (by decide +kernel)
theorem p012p120q0n5d1m6u2_3 : value p012 p120 0 5 1 (.live [2, 3] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [2, 3] (by decide +kernel)
theorem p012p120q0n4d2m3u2_0 : value p012 p120 0 4 2 (.live [2, 0] 3) = 18 := by
  refine node p012 p120 (states := [.full, (.live [1, 3] 6), (.live [2, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p120 0 5 1) (join p012p120q0n5d1m6u1_3 (join p012p120q0n5d1m6u2_3 (join (full p012 p120 0 5 1) (join (full p012 p120 0 5 1) doneSum)))))
theorem p012p120q0n5d1m6u1_4 : value p012 p120 0 5 1 (.live [1, 4] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [1, 4] (by decide +kernel)
theorem p012p120q0n5d1m6u2_4 : value p012 p120 0 5 1 (.live [2, 4] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [2, 4] (by decide +kernel)
theorem p012p120q0n5d1m6u3_4 : value p012 p120 0 5 1 (.live [3, 4] 6) = 0 :=
  forced_value p012 p120 0 5 1 6 [3, 4] (by decide +kernel)
end Races.Cert
