import Races30.Numeric3Part11
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p201q1n7d2m2u6_0 : value p021 p201 1 7 2 (.live [6, 0] 2) = 14 := by
  refine node p021 p201 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_7 (join p021p201q1n8d1m4u1_7 (join p021p201q1n8d1m4u2_7 (join p021p201q1n8d1m4u3_7 (join p021p201q1n8d1m4u4_7 (join p021p201q1n8d1m4u5_7 (join p021p201q1n8d1m4u6_7 (join p021p201q1n8d1m4u7_6 doneSum))))))))
theorem p021p201q1n6d3m1u0_2 : value p021 p201 1 6 3 (.live [0, 2] 1) = 316 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m3u0_1 (join p021p201q1n7d2m3u1_0 (join p021p201q1n7d2m3u2_0 (join p021p201q1n7d2m2u3_0 (join p021p201q1n7d2m2u4_0 (join p021p201q1n7d2m2u5_0 (join p021p201q1n7d2m2u6_0 doneSum)))))))
theorem p021p201q1n5d4m4u1_0 : value p021 p201 1 5 4 (.live [1, 0] 4) = 316 := by
  refine node p021 p201 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m1u0_2 (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) doneSum))))))
theorem p021p201q1n7d2m3u3_0 : value p021 p201 1 7 2 (.live [3, 0] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [3, 0] (by decide +kernel)
theorem p021p201q1n6d3m1u0_3 : value p021 p201 1 6 3 (.live [0, 3] 1) = 356 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m3u0_1 (join p021p201q1n7d2m3u1_0 (join p021p201q1n7d2m3u2_0 (join p021p201q1n7d2m3u3_0 (join p021p201q1n7d2m2u4_0 (join p021p201q1n7d2m2u5_0 (join p021p201q1n7d2m2u6_0 doneSum)))))))
theorem p021p201q1n5d4m4u2_0 : value p021 p201 1 5 4 (.live [2, 0] 4) = 356 := by
  refine node p021 p201 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m1u0_3 (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) doneSum))))))
theorem p021p201q1n7d2m3u4_0 : value p021 p201 1 7 2 (.live [4, 0] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [4, 0] (by decide +kernel)
theorem p021p201q1n6d3m1u0_4 : value p021 p201 1 6 3 (.live [0, 4] 1) = 398 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 2), (.live [6, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m3u0_1 (join p021p201q1n7d2m3u1_0 (join p021p201q1n7d2m3u2_0 (join p021p201q1n7d2m3u3_0 (join p021p201q1n7d2m3u4_0 (join p021p201q1n7d2m2u5_0 (join p021p201q1n7d2m2u6_0 doneSum)))))))
theorem p021p201q1n5d4m4u3_0 : value p021 p201 1 5 4 (.live [3, 0] 4) = 398 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m1u0_4 (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) doneSum))))))
theorem p021p201q1n7d2m3u5_0 : value p021 p201 1 7 2 (.live [5, 0] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [5, 0] (by decide +kernel)
theorem p021p201q1n6d3m1u0_5 : value p021 p201 1 6 3 (.live [0, 5] 1) = 446 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m3u0_1 (join p021p201q1n7d2m3u1_0 (join p021p201q1n7d2m3u2_0 (join p021p201q1n7d2m3u3_0 (join p021p201q1n7d2m3u4_0 (join p021p201q1n7d2m3u5_0 (join p021p201q1n7d2m2u6_0 doneSum)))))))
theorem p021p201q1n5d4m4u4_0 : value p021 p201 1 5 4 (.live [4, 0] 4) = 446 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m1u0_5 (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) doneSum))))))
theorem p021p201q1n4d5m2u0_3 : value p021 p201 1 4 5 (.live [0, 3] 2) = 3300 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n5d4m4u0_1 (join p021p201q1n5d4m4u1_0 (join p021p201q1n5d4m4u2_0 (join p021p201q1n5d4m4u3_0 (join p021p201q1n5d4m4u4_0 doneSum)))))
theorem p021p201q1n6d3m5u0_5 : value p021 p201 1 6 3 (.live [0, 5] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [0, 5] (by decide +kernel)
theorem p021p201q1n6d3m5u1_5 : value p021 p201 1 6 3 (.live [1, 5] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [1, 5] (by decide +kernel)
theorem p021p201q1n7d2m1u6_2 : value p021 p201 1 7 2 (.live [6, 2] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [6, 2] (by decide +kernel)
theorem p021p201q1n6d3m4u2_5 : value p021 p201 1 6 3 (.live [2, 5] 4) = 72 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u6_2 doneSum)))))))
theorem p021p201q1n7d2m1u6_3 : value p021 p201 1 7 2 (.live [6, 3] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [6, 3] (by decide +kernel)
theorem p021p201q1n6d3m4u3_5 : value p021 p201 1 6 3 (.live [3, 5] 4) = 72 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u6_3 doneSum)))))))
theorem p021p201q1n7d2m1u6_4 : value p021 p201 1 7 2 (.live [6, 4] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [6, 4] (by decide +kernel)
theorem p021p201q1n6d3m4u4_5 : value p021 p201 1 6 3 (.live [4, 5] 4) = 72 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u6_4 doneSum)))))))
theorem p021p201q1n7d2m1u0_6 : value p021 p201 1 7 2 (.live [0, 6] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [0, 6] (by decide +kernel)
theorem p021p201q1n7d2m1u1_6 : value p021 p201 1 7 2 (.live [1, 6] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [1, 6] (by decide +kernel)
theorem p021p201q1n7d2m1u2_6 : value p021 p201 1 7 2 (.live [2, 6] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [2, 6] (by decide +kernel)
theorem p021p201q1n7d2m1u3_6 : value p021 p201 1 7 2 (.live [3, 6] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [3, 6] (by decide +kernel)
theorem p021p201q1n7d2m1u4_6 : value p021 p201 1 7 2 (.live [4, 6] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [4, 6] (by decide +kernel)
theorem p021p201q1n6d3m4u5_4 : value p021 p201 1 6 3 (.live [5, 4] 4) = 360 := by
  refine node p021 p201 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), (.live [4, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_6 (join p021p201q1n7d2m1u1_6 (join p021p201q1n7d2m1u2_6 (join p021p201q1n7d2m1u3_6 (join p021p201q1n7d2m1u4_6 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n5d4m6u4_1 : value p021 p201 1 5 4 (.live [4, 1] 6) = 1584 := by
  refine node p021 p201 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m5u0_5 (join p021p201q1n6d3m5u1_5 (join p021p201q1n6d3m4u2_5 (join p021p201q1n6d3m4u3_5 (join p021p201q1n6d3m4u4_5 (join p021p201q1n6d3m4u5_4 doneSum))))))
theorem p021p201q1n4d5m3u1_3 : value p021 p201 1 4 5 (.live [1, 3] 3) = 13680 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, (.live [4, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join p021p201q1n5d4m6u4_1 doneSum)))))
theorem p021p201q1n6d3m5u2_5 : value p021 p201 1 6 3 (.live [2, 5] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [2, 5] (by decide +kernel)
theorem p021p201q1n5d4m6u4_2 : value p021 p201 1 5 4 (.live [4, 2] 6) = 2016 := by
  refine node p021 p201 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 5), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m5u0_5 (join p021p201q1n6d3m5u1_5 (join p021p201q1n6d3m5u2_5 (join p021p201q1n6d3m4u3_5 (join p021p201q1n6d3m4u4_5 (join p021p201q1n6d3m4u5_4 doneSum))))))
theorem p021p201q1n4d5m3u2_3 : value p021 p201 1 4 5 (.live [2, 3] 3) = 14112 := by
  refine node p021 p201 (states := [.full, .full, .full, .full, (.live [4, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) (join p021p201q1n5d4m6u4_2 doneSum)))))
theorem p021p201q1n7d2m1u2_0 : value p021 p201 1 7 2 (.live [2, 0] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [2, 0] (by decide +kernel)
theorem p021p201q1n7d2m1u3_0 : value p021 p201 1 7 2 (.live [3, 0] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [3, 0] (by decide +kernel)
theorem p021p201q1n7d2m1u4_0 : value p021 p201 1 7 2 (.live [4, 0] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [4, 0] (by decide +kernel)
theorem p021p201q1n7d2m1u5_0 : value p021 p201 1 7 2 (.live [5, 0] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [5, 0] (by decide +kernel)
theorem p021p201q1n7d2m1u6_0 : value p021 p201 1 7 2 (.live [6, 0] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [6, 0] (by decide +kernel)
theorem p021p201q1n6d3m4u0_1 : value p021 p201 1 6 3 (.live [0, 1] 4) = 360 := by
  refine node p021 p201 (states := [.dead, .dead, (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u2_0 (join p021p201q1n7d2m1u3_0 (join p021p201q1n7d2m1u4_0 (join p021p201q1n7d2m1u5_0 (join p021p201q1n7d2m1u6_0 doneSum)))))))
theorem p021p201q1n7d2m1u0_2 : value p021 p201 1 7 2 (.live [0, 2] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [0, 2] (by decide +kernel)
theorem p021p201q1n6d3m4u1_0 : value p021 p201 1 6 3 (.live [1, 0] 4) = 72 := by
  refine node p021 p201 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_2 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u0_3 : value p021 p201 1 7 2 (.live [0, 3] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [0, 3] (by decide +kernel)
theorem p021p201q1n6d3m4u2_0 : value p021 p201 1 6 3 (.live [2, 0] 4) = 72 := by
  refine node p021 p201 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_3 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u0_4 : value p021 p201 1 7 2 (.live [0, 4] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [0, 4] (by decide +kernel)
theorem p021p201q1n6d3m4u3_0 : value p021 p201 1 6 3 (.live [3, 0] 4) = 72 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_4 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u0_5 : value p021 p201 1 7 2 (.live [0, 5] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [0, 5] (by decide +kernel)
theorem p021p201q1n6d3m4u4_0 : value p021 p201 1 6 3 (.live [4, 0] 4) = 72 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_5 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n6d3m5u5_0 : value p021 p201 1 6 3 (.live [5, 0] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [5, 0] (by decide +kernel)
theorem p021p201q1n5d4m6u0_4 : value p021 p201 1 5 4 (.live [0, 4] 6) = 1152 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 5)]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m4u0_1 (join p021p201q1n6d3m4u1_0 (join p021p201q1n6d3m4u2_0 (join p021p201q1n6d3m4u3_0 (join p021p201q1n6d3m4u4_0 (join p021p201q1n6d3m5u5_0 doneSum))))))
theorem p021p201q1n6d3m4u0_2 : value p021 p201 1 6 3 (.live [0, 2] 4) = 288 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u3_0 (join p021p201q1n7d2m1u4_0 (join p021p201q1n7d2m1u5_0 (join p021p201q1n7d2m1u6_0 doneSum)))))))
theorem p021p201q1n7d2m1u3_1 : value p021 p201 1 7 2 (.live [3, 1] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [3, 1] (by decide +kernel)
theorem p021p201q1n7d2m1u4_1 : value p021 p201 1 7 2 (.live [4, 1] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [4, 1] (by decide +kernel)
theorem p021p201q1n7d2m1u5_1 : value p021 p201 1 7 2 (.live [5, 1] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [5, 1] (by decide +kernel)
theorem p021p201q1n7d2m1u6_1 : value p021 p201 1 7 2 (.live [6, 1] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [6, 1] (by decide +kernel)
theorem p021p201q1n6d3m4u1_2 : value p021 p201 1 6 3 (.live [1, 2] 4) = 288 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u3_1 (join p021p201q1n7d2m1u4_1 (join p021p201q1n7d2m1u5_1 (join p021p201q1n7d2m1u6_1 doneSum)))))))
theorem p021p201q1n7d2m1u1_3 : value p021 p201 1 7 2 (.live [1, 3] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [1, 3] (by decide +kernel)
theorem p021p201q1n6d3m4u2_1 : value p021 p201 1 6 3 (.live [2, 1] 4) = 144 := by
  refine node p021 p201 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_3 (join p021p201q1n7d2m1u1_3 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u1_4 : value p021 p201 1 7 2 (.live [1, 4] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [1, 4] (by decide +kernel)
theorem p021p201q1n6d3m4u3_1 : value p021 p201 1 6 3 (.live [3, 1] 4) = 144 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_4 (join p021p201q1n7d2m1u1_4 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u1_5 : value p021 p201 1 7 2 (.live [1, 5] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [1, 5] (by decide +kernel)
theorem p021p201q1n6d3m4u4_1 : value p021 p201 1 6 3 (.live [4, 1] 4) = 144 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_5 (join p021p201q1n7d2m1u1_5 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n6d3m5u5_1 : value p021 p201 1 6 3 (.live [5, 1] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [5, 1] (by decide +kernel)
theorem p021p201q1n5d4m6u1_4 : value p021 p201 1 5 4 (.live [1, 4] 6) = 1512 := by
  refine node p021 p201 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 5)]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m4u0_2 (join p021p201q1n6d3m4u1_2 (join p021p201q1n6d3m4u2_1 (join p021p201q1n6d3m4u3_1 (join p021p201q1n6d3m4u4_1 (join p021p201q1n6d3m5u5_1 doneSum))))))
theorem p021p201q1n6d3m4u0_3 : value p021 p201 1 6 3 (.live [0, 3] 4) = 216 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u4_0 (join p021p201q1n7d2m1u5_0 (join p021p201q1n7d2m1u6_0 doneSum)))))))
theorem p021p201q1n6d3m4u1_3 : value p021 p201 1 6 3 (.live [1, 3] 4) = 216 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u4_1 (join p021p201q1n7d2m1u5_1 (join p021p201q1n7d2m1u6_1 doneSum)))))))
theorem p021p201q1n7d2m1u4_2 : value p021 p201 1 7 2 (.live [4, 2] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [4, 2] (by decide +kernel)
theorem p021p201q1n7d2m1u5_2 : value p021 p201 1 7 2 (.live [5, 2] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [5, 2] (by decide +kernel)
theorem p021p201q1n6d3m4u2_3 : value p021 p201 1 6 3 (.live [2, 3] 4) = 216 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join p021p201q1n7d2m1u4_2 (join p021p201q1n7d2m1u5_2 (join p021p201q1n7d2m1u6_2 doneSum)))))))
theorem p021p201q1n7d2m1u2_4 : value p021 p201 1 7 2 (.live [2, 4] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [2, 4] (by decide +kernel)
theorem p021p201q1n6d3m4u3_2 : value p021 p201 1 6 3 (.live [3, 2] 4) = 216 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_4 (join p021p201q1n7d2m1u1_4 (join p021p201q1n7d2m1u2_4 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n7d2m1u2_5 : value p021 p201 1 7 2 (.live [2, 5] 1) = 72 :=
  forced_value p021 p201 1 7 2 1 [2, 5] (by decide +kernel)
theorem p021p201q1n6d3m4u4_2 : value p021 p201 1 6 3 (.live [4, 2] 4) = 216 := by
  refine node p021 p201 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m1u0_5 (join p021p201q1n7d2m1u1_5 (join p021p201q1n7d2m1u2_5 (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) (join (dead p021 p201 1 7 2) doneSum)))))))
theorem p021p201q1n6d3m5u5_2 : value p021 p201 1 6 3 (.live [5, 2] 5) = 504 :=
  forced_value p021 p201 1 6 3 5 [5, 2] (by decide +kernel)
theorem p021p201q1n5d4m6u2_4 : value p021 p201 1 5 4 (.live [2, 4] 6) = 1584 := by
  refine node p021 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 5)]) (by decide +kernel) ?_
  exact (join p021p201q1n6d3m4u0_3 (join p021p201q1n6d3m4u1_3 (join p021p201q1n6d3m4u2_3 (join p021p201q1n6d3m4u3_2 (join p021p201q1n6d3m4u4_2 (join p021p201q1n6d3m5u5_2 doneSum))))))
theorem p021p201q1n4d5m3u3_2 : value p021 p201 1 4 5 (.live [3, 2] 3) = 10296 := by
  refine node p021 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q1n5d4m6u0_4 (join p021p201q1n5d4m6u1_4 (join p021p201q1n5d4m6u2_4 (join (full p021 p201 1 5 4) (join (full p021 p201 1 5 4) doneSum)))))
theorem p021p201q1n3d6m1u2_0 : value p021 p201 1 3 6 (.live [2, 0] 1) = 41388 := by
  refine node p021 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p201q1n4d5m2u0_3 (join p021p201q1n4d5m3u1_3 (join p021p201q1n4d5m3u2_3 (join p021p201q1n4d5m3u3_2 doneSum))))
theorem p021p201p201q1r6 : (dpRun 3 p021 p201 p201 6).2 = 41388 := by
  exact high_end p021 p201 p201 6 (u := [2, 0]) (by decide) (by decide +kernel) p021p201q1n3d6m1u2_0
theorem p021p201q0n8d1m6u2_0 : value p021 p201 0 8 1 (.live [2, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [2, 0] (by decide +kernel)
theorem p021p201q0n8d1m6u3_0 : value p021 p201 0 8 1 (.live [3, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [3, 0] (by decide +kernel)
theorem p021p201q0n8d1m6u4_0 : value p021 p201 0 8 1 (.live [4, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [4, 0] (by decide +kernel)
theorem p021p201q0n8d1m6u5_0 : value p021 p201 0 8 1 (.live [5, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [5, 0] (by decide +kernel)
theorem p021p201q0n8d1m6u6_0 : value p021 p201 0 8 1 (.live [6, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [6, 0] (by decide +kernel)
theorem p021p201q0n8d1m6u7_0 : value p021 p201 0 8 1 (.live [7, 0] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [7, 0] (by decide +kernel)
theorem p021p201q0n7d2m3u0_1 : value p021 p201 0 7 2 (.live [0, 1] 3) = 18 := by
  refine node p021 p201 (states := [.full, .full, (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6)]) (by decide +kernel) ?_
  exact (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join p021p201q0n8d1m6u2_0 (join p021p201q0n8d1m6u3_0 (join p021p201q0n8d1m6u4_0 (join p021p201q0n8d1m6u5_0 (join p021p201q0n8d1m6u6_0 (join p021p201q0n8d1m6u7_0 doneSum))))))))
theorem p021p201q0n8d1m6u0_2 : value p021 p201 0 8 1 (.live [0, 2] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 2] (by decide +kernel)
theorem p021p201q0n7d2m3u1_0 : value p021 p201 0 7 2 (.live [1, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 2] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_2 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u0_3 : value p021 p201 0 8 1 (.live [0, 3] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 3] (by decide +kernel)
theorem p021p201q0n7d2m3u2_0 : value p021 p201 0 7 2 (.live [2, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 3] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_3 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u0_4 : value p021 p201 0 8 1 (.live [0, 4] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 4] (by decide +kernel)
theorem p021p201q0n7d2m3u3_0 : value p021 p201 0 7 2 (.live [3, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 4] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_4 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u0_5 : value p021 p201 0 8 1 (.live [0, 5] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 5] (by decide +kernel)
theorem p021p201q0n7d2m3u4_0 : value p021 p201 0 7 2 (.live [4, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 5] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_5 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u0_6 : value p021 p201 0 8 1 (.live [0, 6] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 6] (by decide +kernel)
theorem p021p201q0n7d2m3u5_0 : value p021 p201 0 7 2 (.live [5, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 6] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_6 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n8d1m6u0_7 : value p021 p201 0 8 1 (.live [0, 7] 6) = 0 :=
  forced_value p021 p201 0 8 1 6 [0, 7] (by decide +kernel)
theorem p021p201q0n7d2m3u6_0 : value p021 p201 0 7 2 (.live [6, 0] 3) = 63 := by
  refine node p021 p201 (states := [(.live [0, 7] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m6u0_7 (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) (join (full p021 p201 0 8 1) doneSum))))))))
theorem p021p201q0n6d3m5u0_3 : value p021 p201 0 6 3 (.live [0, 3] 5) = 396 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m3u0_1 (join p021p201q0n7d2m3u1_0 (join p021p201q0n7d2m3u2_0 (join p021p201q0n7d2m3u3_0 (join p021p201q0n7d2m3u4_0 (join p021p201q0n7d2m3u5_0 (join p021p201q0n7d2m3u6_0 doneSum)))))))
theorem p021p201q0n8d1m2u0_5 : value p021 p201 0 8 1 (.live [0, 5] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [0, 5] (by decide +kernel)
theorem p021p201q0n8d1m2u1_5 : value p021 p201 0 8 1 (.live [1, 5] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [1, 5] (by decide +kernel)
theorem p021p201q0n8d1m3u2_5 : value p021 p201 0 8 1 (.live [2, 5] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_5 : value p021 p201 0 8 1 (.live [3, 5] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_5 : value p021 p201 0 8 1 (.live [4, 5] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m3u5_4 : value p021 p201 0 8 1 (.live [5, 4] 3) = 4 := by
  decide +kernel
theorem p021p201q0n8d1m3u6_4 : value p021 p201 0 8 1 (.live [6, 4] 3) = 4 := by
  decide +kernel
theorem p021p201q0n8d1m3u7_4 : value p021 p201 0 8 1 (.live [7, 4] 3) = 4 := by
  decide +kernel
theorem p021p201q0n7d2m1u4_1 : value p021 p201 0 7 2 (.live [4, 1] 1) = 30 := by
  refine node p021 p201 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_5 (join p021p201q0n8d1m2u1_5 (join p021p201q0n8d1m3u2_5 (join p021p201q0n8d1m3u3_5 (join p021p201q0n8d1m3u4_5 (join p021p201q0n8d1m3u5_4 (join p021p201q0n8d1m3u6_4 (join p021p201q0n8d1m3u7_4 doneSum))))))))
theorem p021p201q0n8d1m2u0_6 : value p021 p201 0 8 1 (.live [0, 6] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [0, 6] (by decide +kernel)
theorem p021p201q0n8d1m2u1_6 : value p021 p201 0 8 1 (.live [1, 6] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [1, 6] (by decide +kernel)
theorem p021p201q0n8d1m3u2_6 : value p021 p201 0 8 1 (.live [2, 6] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_6 : value p021 p201 0 8 1 (.live [3, 6] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_6 : value p021 p201 0 8 1 (.live [4, 6] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u5_6 : value p021 p201 0 8 1 (.live [5, 6] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u6_5 : value p021 p201 0 8 1 (.live [6, 5] 3) = 3 := by
  decide +kernel
theorem p021p201q0n8d1m3u7_5 : value p021 p201 0 8 1 (.live [7, 5] 3) = 3 := by
  decide +kernel
theorem p021p201q0n7d2m1u5_1 : value p021 p201 0 7 2 (.live [5, 1] 1) = 34 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_6 (join p021p201q0n8d1m2u1_6 (join p021p201q0n8d1m3u2_6 (join p021p201q0n8d1m3u3_6 (join p021p201q0n8d1m3u4_6 (join p021p201q0n8d1m3u5_6 (join p021p201q0n8d1m3u6_5 (join p021p201q0n8d1m3u7_5 doneSum))))))))
theorem p021p201q0n8d1m2u0_7 : value p021 p201 0 8 1 (.live [0, 7] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [0, 7] (by decide +kernel)
theorem p021p201q0n8d1m2u1_7 : value p021 p201 0 8 1 (.live [1, 7] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [1, 7] (by decide +kernel)
theorem p021p201q0n8d1m3u2_7 : value p021 p201 0 8 1 (.live [2, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_7 : value p021 p201 0 8 1 (.live [3, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_7 : value p021 p201 0 8 1 (.live [4, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u5_7 : value p021 p201 0 8 1 (.live [5, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u6_7 : value p021 p201 0 8 1 (.live [6, 7] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u7_6 : value p021 p201 0 8 1 (.live [7, 6] 3) = 2 := by
  decide +kernel
theorem p021p201q0n7d2m1u6_1 : value p021 p201 0 7 2 (.live [6, 1] 1) = 42 := by
  refine node p021 p201 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_7 (join p021p201q0n8d1m2u1_7 (join p021p201q0n8d1m3u2_7 (join p021p201q0n8d1m3u3_7 (join p021p201q0n8d1m3u4_7 (join p021p201q0n8d1m3u5_7 (join p021p201q0n8d1m3u6_7 (join p021p201q0n8d1m3u7_6 doneSum))))))))
theorem p021p201q0n6d3m4u1_3 : value p021 p201 0 6 3 (.live [1, 3] 4) = 106 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u4_1 (join p021p201q0n7d2m1u5_1 (join p021p201q0n7d2m1u6_1 doneSum)))))))
theorem p021p201q0n8d1m2u2_5 : value p021 p201 0 8 1 (.live [2, 5] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [2, 5] (by decide +kernel)
theorem p021p201q0n7d2m1u4_2 : value p021 p201 0 7 2 (.live [4, 2] 1) = 24 := by
  refine node p021 p201 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 2), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_5 (join p021p201q0n8d1m2u1_5 (join p021p201q0n8d1m2u2_5 (join p021p201q0n8d1m3u3_5 (join p021p201q0n8d1m3u4_5 (join p021p201q0n8d1m3u5_4 (join p021p201q0n8d1m3u6_4 (join p021p201q0n8d1m3u7_4 doneSum))))))))
theorem p021p201q0n8d1m2u2_6 : value p021 p201 0 8 1 (.live [2, 6] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [2, 6] (by decide +kernel)
theorem p021p201q0n7d2m1u5_2 : value p021 p201 0 7 2 (.live [5, 2] 1) = 27 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_6 (join p021p201q0n8d1m2u1_6 (join p021p201q0n8d1m2u2_6 (join p021p201q0n8d1m3u3_6 (join p021p201q0n8d1m3u4_6 (join p021p201q0n8d1m3u5_6 (join p021p201q0n8d1m3u6_5 (join p021p201q0n8d1m3u7_5 doneSum))))))))
theorem p021p201q0n8d1m2u2_7 : value p021 p201 0 8 1 (.live [2, 7] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [2, 7] (by decide +kernel)
theorem p021p201q0n7d2m1u6_2 : value p021 p201 0 7 2 (.live [6, 2] 1) = 34 := by
  refine node p021 p201 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m2u0_7 (join p021p201q0n8d1m2u1_7 (join p021p201q0n8d1m2u2_7 (join p021p201q0n8d1m3u3_7 (join p021p201q0n8d1m3u4_7 (join p021p201q0n8d1m3u5_7 (join p021p201q0n8d1m3u6_7 (join p021p201q0n8d1m3u7_6 doneSum))))))))
theorem p021p201q0n6d3m4u2_3 : value p021 p201 0 6 3 (.live [2, 3] 4) = 85 := by
  refine node p021 p201 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join p021p201q0n7d2m1u4_2 (join p021p201q0n7d2m1u5_2 (join p021p201q0n7d2m1u6_2 doneSum)))))))
theorem p021p201q0n8d1m3u0_1 : value p021 p201 0 8 1 (.live [0, 1] 3) = 2 := by
  decide +kernel
theorem p021p201q0n8d1m3u1_0 : value p021 p201 0 8 1 (.live [1, 0] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u2_0 : value p021 p201 0 8 1 (.live [2, 0] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_0 : value p021 p201 0 8 1 (.live [3, 0] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_0 : value p021 p201 0 8 1 (.live [4, 0] 3) = 8 := by
  decide +kernel
theorem p021p201q0n8d1m2u5_0 : value p021 p201 0 8 1 (.live [5, 0] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [5, 0] (by decide +kernel)
theorem p021p201q0n8d1m2u6_0 : value p021 p201 0 8 1 (.live [6, 0] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [6, 0] (by decide +kernel)
theorem p021p201q0n8d1m2u7_0 : value p021 p201 0 8 1 (.live [7, 0] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [7, 0] (by decide +kernel)
theorem p021p201q0n7d2m1u0_4 : value p021 p201 0 7 2 (.live [0, 4] 1) = 34 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_1 (join p021p201q0n8d1m3u1_0 (join p021p201q0n8d1m3u2_0 (join p021p201q0n8d1m3u3_0 (join p021p201q0n8d1m3u4_0 (join p021p201q0n8d1m2u5_0 (join p021p201q0n8d1m2u6_0 (join p021p201q0n8d1m2u7_0 doneSum))))))))
theorem p021p201q0n8d1m3u0_2 : value p021 p201 0 8 1 (.live [0, 2] 3) = 3 := by
  decide +kernel
theorem p021p201q0n8d1m3u1_2 : value p021 p201 0 8 1 (.live [1, 2] 3) = 3 := by
  decide +kernel
theorem p021p201q0n8d1m3u2_1 : value p021 p201 0 8 1 (.live [2, 1] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_1 : value p021 p201 0 8 1 (.live [3, 1] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_1 : value p021 p201 0 8 1 (.live [4, 1] 3) = 7 := by
  decide +kernel
theorem p021p201q0n8d1m2u5_1 : value p021 p201 0 8 1 (.live [5, 1] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [5, 1] (by decide +kernel)
theorem p021p201q0n8d1m2u6_1 : value p021 p201 0 8 1 (.live [6, 1] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [6, 1] (by decide +kernel)
theorem p021p201q0n8d1m2u7_1 : value p021 p201 0 8 1 (.live [7, 1] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [7, 1] (by decide +kernel)
theorem p021p201q0n7d2m1u1_4 : value p021 p201 0 7 2 (.live [1, 4] 1) = 27 := by
  refine node p021 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_2 (join p021p201q0n8d1m3u1_2 (join p021p201q0n8d1m3u2_1 (join p021p201q0n8d1m3u3_1 (join p021p201q0n8d1m3u4_1 (join p021p201q0n8d1m2u5_1 (join p021p201q0n8d1m2u6_1 (join p021p201q0n8d1m2u7_1 doneSum))))))))
theorem p021p201q0n8d1m3u0_3 : value p021 p201 0 8 1 (.live [0, 3] 3) = 4 := by
  decide +kernel
theorem p021p201q0n8d1m3u1_3 : value p021 p201 0 8 1 (.live [1, 3] 3) = 4 := by
  decide +kernel
theorem p021p201q0n8d1m3u2_3 : value p021 p201 0 8 1 (.live [2, 3] 3) = 4 := by
  decide +kernel
theorem p021p201q0n8d1m3u3_2 : value p021 p201 0 8 1 (.live [3, 2] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m3u4_2 : value p021 p201 0 8 1 (.live [4, 2] 3) = 6 := by
  decide +kernel
theorem p021p201q0n8d1m2u5_2 : value p021 p201 0 8 1 (.live [5, 2] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [5, 2] (by decide +kernel)
theorem p021p201q0n8d1m2u6_2 : value p021 p201 0 8 1 (.live [6, 2] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [6, 2] (by decide +kernel)
theorem p021p201q0n8d1m2u7_2 : value p021 p201 0 8 1 (.live [7, 2] 2) = 0 :=
  forced_value p021 p201 0 8 1 2 [7, 2] (by decide +kernel)
theorem p021p201q0n7d2m1u2_4 : value p021 p201 0 7 2 (.live [2, 4] 1) = 24 := by
  refine node p021 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n8d1m3u0_3 (join p021p201q0n8d1m3u1_3 (join p021p201q0n8d1m3u2_3 (join p021p201q0n8d1m3u3_2 (join p021p201q0n8d1m3u4_2 (join p021p201q0n8d1m2u5_2 (join p021p201q0n8d1m2u6_2 (join p021p201q0n8d1m2u7_2 doneSum))))))))
theorem p021p201q0n6d3m4u3_2 : value p021 p201 0 6 3 (.live [3, 2] 4) = 85 := by
  refine node p021 p201 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p201q0n7d2m1u0_4 (join p021p201q0n7d2m1u1_4 (join p021p201q0n7d2m1u2_4 (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) (join (dead p021 p201 0 7 2) doneSum)))))))
theorem p021p201q0n8d1m3u5_0 : value p021 p201 0 8 1 (.live [5, 0] 3) = 8 := by
  decide +kernel
end Races.Cert
