import Races30.Numeric3Part3
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q1n10d1m1u7_4 : value p021 p102 1 10 1 (.live [7, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 4] (by decide +kernel)
theorem p021p102q1n9d2m4u4_7 : value p021 p102 1 9 2 (.live [4, 7] 4) = 33 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), (.live [7, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u5_4 (join p021p102q1n10d1m1u6_4 (join p021p102q1n10d1m1u7_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u7_5 : value p021 p102 1 10 1 (.live [7, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 5] (by decide +kernel)
theorem p021p102q1n9d2m4u5_7 : value p021 p102 1 9 2 (.live [5, 7] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), (.live [7, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u6_5 (join p021p102q1n10d1m1u7_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u7_6 : value p021 p102 1 10 1 (.live [7, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 6] (by decide +kernel)
theorem p021p102q1n9d2m4u6_7 : value p021 p102 1 9 2 (.live [6, 7] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u7_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_8 : value p021 p102 1 10 1 (.live [6, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_6 : value p021 p102 1 9 2 (.live [7, 6] 4) = 77 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), (.live [5, 8] 1), (.live [6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join p021p102q1n10d1m1u2_8 (join p021p102q1n10d1m1u3_8 (join p021p102q1n10d1m1u4_8 (join p021p102q1n10d1m1u5_8 (join p021p102q1n10d1m1u6_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_9 : value p021 p102 1 10 1 (.live [6, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_6 : value p021 p102 1 9 2 (.live [8, 6] 4) = 77 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), (.live [2, 9] 1), (.live [3, 9] 1), (.live [4, 9] 1), (.live [5, 9] 1), (.live [6, 9] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join p021p102q1n10d1m1u2_9 (join p021p102q1n10d1m1u3_9 (join p021p102q1n10d1m1u4_9 (join p021p102q1n10d1m1u5_9 (join p021p102q1n10d1m1u6_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u6_0 : value p021 p102 1 8 3 (.live [6, 0] 2) = 462 := by
  refine node p021 p102 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_7 (join p021p102q1n9d2m4u1_7 (join p021p102q1n9d2m4u2_7 (join p021p102q1n9d2m4u3_7 (join p021p102q1n9d2m4u4_7 (join p021p102q1n9d2m4u5_7 (join p021p102q1n9d2m4u6_7 (join p021p102q1n9d2m4u7_6 (join p021p102q1n9d2m4u8_6 doneSum)))))))))
theorem p021p102q1n7d4m1u0_6 : value p021 p102 1 7 4 (.live [0, 6] 1) = 3935 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_1 (join p021p102q1n8d3m2u1_0 (join p021p102q1n8d3m2u2_0 (join p021p102q1n8d3m2u3_0 (join p021p102q1n8d3m2u4_0 (join p021p102q1n8d3m2u5_0 (join p021p102q1n8d3m2u6_0 (join p021p102q1n8d3m3u7_0 doneSum))))))))
theorem p021p102q1n8d3m2u6_1 : value p021 p102 1 8 3 (.live [6, 1] 2) = 462 := by
  refine node p021 p102 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_7 (join p021p102q1n9d2m4u1_7 (join p021p102q1n9d2m4u2_7 (join p021p102q1n9d2m4u3_7 (join p021p102q1n9d2m4u4_7 (join p021p102q1n9d2m4u5_7 (join p021p102q1n9d2m4u6_7 (join p021p102q1n9d2m4u7_6 (join p021p102q1n9d2m4u8_6 doneSum)))))))))
theorem p021p102q1n7d4m1u1_6 : value p021 p102 1 7 4 (.live [1, 6] 1) = 4569 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_2 (join p021p102q1n8d3m3u1_2 (join p021p102q1n8d3m2u2_1 (join p021p102q1n8d3m2u3_1 (join p021p102q1n8d3m2u4_1 (join p021p102q1n8d3m2u5_1 (join p021p102q1n8d3m2u6_1 (join p021p102q1n8d3m3u7_1 doneSum))))))))
theorem p021p102q1n6d5m4u5_1 : value p021 p102 1 6 5 (.live [5, 1] 4) = 8504 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m1u0_6 (join p021p102q1n7d4m1u1_6 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n5d6m6u1_0 : value p021 p102 1 5 6 (.live [1, 0] 6) = 97481 := by
  refine node p021 p102 (states := [(.live [0, 2] 5), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m5u0_2 (join p021p102q1n6d5m4u1_2 (join p021p102q1n6d5m4u2_1 (join p021p102q1n6d5m4u3_1 (join p021p102q1n6d5m4u4_1 (join p021p102q1n6d5m4u5_1 doneSum))))))
theorem p021p102q1n4d7m3u0_1 : value p021 p102 1 4 7 (.live [0, 1] 3) = 1428041 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 5 6) (join p021p102q1n5d6m6u1_0 (join (full p021 p102 1 5 6) (join (full p021 p102 1 5 6) (join (full p021 p102 1 5 6) doneSum)))))
theorem p021p102q1n9d2m1u1_0 : value p021 p102 1 9 2 (.live [1, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_1 : value p021 p102 1 8 3 (.live [0, 1] 4) = 110 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_2 : value p021 p102 1 9 2 (.live [0, 2] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 2] (by decide +kernel)
theorem p021p102q1n8d3m4u1_0 : value p021 p102 1 8 3 (.live [1, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_2 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_3 : value p021 p102 1 9 2 (.live [0, 3] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 3] (by decide +kernel)
theorem p021p102q1n8d3m4u2_0 : value p021 p102 1 8 3 (.live [2, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_3 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_4 : value p021 p102 1 9 2 (.live [0, 4] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 4] (by decide +kernel)
theorem p021p102q1n8d3m4u3_0 : value p021 p102 1 8 3 (.live [3, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_4 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_5 : value p021 p102 1 9 2 (.live [0, 5] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 5] (by decide +kernel)
theorem p021p102q1n8d3m4u4_0 : value p021 p102 1 8 3 (.live [4, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_5 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_6 : value p021 p102 1 9 2 (.live [0, 6] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 6] (by decide +kernel)
theorem p021p102q1n8d3m4u5_0 : value p021 p102 1 8 3 (.live [5, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_6 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_7 : value p021 p102 1 9 2 (.live [0, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_0 : value p021 p102 1 8 3 (.live [6, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u0_8 : value p021 p102 1 9 2 (.live [0, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [0, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_0 : value p021 p102 1 8 3 (.live [7, 0] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u0_2 : value p021 p102 1 7 4 (.live [0, 2] 2) = 880 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_1 (join p021p102q1n8d3m4u1_0 (join p021p102q1n8d3m4u2_0 (join p021p102q1n8d3m4u3_0 (join p021p102q1n8d3m4u4_0 (join p021p102q1n8d3m4u5_0 (join p021p102q1n8d3m4u6_0 (join p021p102q1n8d3m4u7_0 doneSum))))))))
theorem p021p102q1n9d2m5u0_3 : value p021 p102 1 9 2 (.live [0, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [0, 3] (by decide +kernel)
theorem p021p102q1n9d2m5u1_3 : value p021 p102 1 9 2 (.live [1, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [1, 3] (by decide +kernel)
theorem p021p102q1n8d3m6u2_1 : value p021 p102 1 8 3 (.live [2, 1] 6) = 429 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_3 (join p021p102q1n9d2m5u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m4u3_2 (join p021p102q1n9d2m4u4_2 (join p021p102q1n9d2m4u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u1_2 : value p021 p102 1 7 4 (.live [1, 2] 3) = 7359 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u2_1 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u2_1 : value p021 p102 1 9 2 (.live [2, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [2, 1] (by decide +kernel)
theorem p021p102q1n9d2m5u3_1 : value p021 p102 1 9 2 (.live [3, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [3, 1] (by decide +kernel)
theorem p021p102q1n8d3m6u1_3 : value p021 p102 1 8 3 (.live [1, 3] 6) = 363 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m5u2_1 (join p021p102q1n9d2m5u3_1 (join p021p102q1n9d2m4u4_1 (join p021p102q1n9d2m4u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u2_1 : value p021 p102 1 7 4 (.live [2, 1] 3) = 6699 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_3 (join p021p102q1n8d3m6u1_3 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u4_1 : value p021 p102 1 9 2 (.live [4, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [4, 1] (by decide +kernel)
theorem p021p102q1n8d3m6u1_4 : value p021 p102 1 8 3 (.live [1, 4] 6) = 451 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m5u2_1 (join p021p102q1n9d2m5u3_1 (join p021p102q1n9d2m5u4_1 (join p021p102q1n9d2m4u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u3_1 : value p021 p102 1 7 4 (.live [3, 1] 3) = 6886 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_4 (join p021p102q1n8d3m6u1_4 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u5_1 : value p021 p102 1 9 2 (.live [5, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [5, 1] (by decide +kernel)
theorem p021p102q1n8d3m6u1_5 : value p021 p102 1 8 3 (.live [1, 5] 6) = 539 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m5u2_1 (join p021p102q1n9d2m5u3_1 (join p021p102q1n9d2m5u4_1 (join p021p102q1n9d2m5u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u4_1 : value p021 p102 1 7 4 (.live [4, 1] 3) = 7073 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_5 (join p021p102q1n8d3m6u1_5 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u6_1 : value p021 p102 1 9 2 (.live [6, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [6, 1] (by decide +kernel)
theorem p021p102q1n8d3m6u1_6 : value p021 p102 1 8 3 (.live [1, 6] 6) = 627 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m5u2_1 (join p021p102q1n9d2m5u3_1 (join p021p102q1n9d2m5u4_1 (join p021p102q1n9d2m5u5_1 (join p021p102q1n9d2m5u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u5_1 : value p021 p102 1 7 4 (.live [5, 1] 3) = 7260 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_6 (join p021p102q1n8d3m6u1_6 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u7_1 : value p021 p102 1 9 2 (.live [7, 1] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [7, 1] (by decide +kernel)
theorem p021p102q1n8d3m6u1_7 : value p021 p102 1 8 3 (.live [1, 7] 6) = 715 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 5), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m5u2_1 (join p021p102q1n9d2m5u3_1 (join p021p102q1n9d2m5u4_1 (join p021p102q1n9d2m5u5_1 (join p021p102q1n9d2m5u6_1 (join p021p102q1n9d2m5u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u6_1 : value p021 p102 1 7 4 (.live [6, 1] 3) = 7447 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_7 (join p021p102q1n8d3m6u1_7 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m1u1_0 : value p021 p102 1 6 5 (.live [1, 0] 1) = 43604 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_2 (join p021p102q1n7d4m3u1_2 (join p021p102q1n7d4m3u2_1 (join p021p102q1n7d4m3u3_1 (join p021p102q1n7d4m3u4_1 (join p021p102q1n7d4m3u5_1 (join p021p102q1n7d4m3u6_1 doneSum)))))))
theorem p021p102q1n7d4m2u0_3 : value p021 p102 1 7 4 (.live [0, 3] 2) = 880 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_1 (join p021p102q1n8d3m4u1_0 (join p021p102q1n8d3m4u2_0 (join p021p102q1n8d3m4u3_0 (join p021p102q1n8d3m4u4_0 (join p021p102q1n8d3m4u5_0 (join p021p102q1n8d3m4u6_0 (join p021p102q1n8d3m4u7_0 doneSum))))))))
theorem p021p102q1n9d2m5u0_4 : value p021 p102 1 9 2 (.live [0, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [0, 4] (by decide +kernel)
theorem p021p102q1n9d2m5u1_4 : value p021 p102 1 9 2 (.live [1, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [1, 4] (by decide +kernel)
theorem p021p102q1n8d3m6u3_1 : value p021 p102 1 8 3 (.live [3, 1] 6) = 473 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 5), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_4 (join p021p102q1n9d2m5u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m4u4_3 (join p021p102q1n9d2m4u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u1_3 : value p021 p102 1 7 4 (.live [1, 3] 3) = 6842 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u2_1 (join p021p102q1n8d3m6u3_1 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u2_4 : value p021 p102 1 9 2 (.live [2, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [2, 4] (by decide +kernel)
theorem p021p102q1n8d3m6u3_2 : value p021 p102 1 8 3 (.live [3, 2] 6) = 561 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 5), (.live [2, 4] 5), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_4 (join p021p102q1n9d2m5u1_4 (join p021p102q1n9d2m5u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m4u4_3 (join p021p102q1n9d2m4u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u2_3 : value p021 p102 1 7 4 (.live [2, 3] 3) = 7491 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u3_2 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u3_2 : value p021 p102 1 9 2 (.live [3, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [3, 2] (by decide +kernel)
theorem p021p102q1n9d2m5u4_2 : value p021 p102 1 9 2 (.live [4, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [4, 2] (by decide +kernel)
theorem p021p102q1n8d3m6u2_4 : value p021 p102 1 8 3 (.live [2, 4] 6) = 418 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m5u3_2 (join p021p102q1n9d2m5u4_2 (join p021p102q1n9d2m4u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u3_2 : value p021 p102 1 7 4 (.live [3, 2] 3) = 6314 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_4 (join p021p102q1n8d3m6u1_4 (join p021p102q1n8d3m6u2_4 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u5_2 : value p021 p102 1 9 2 (.live [5, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [5, 2] (by decide +kernel)
theorem p021p102q1n8d3m6u2_5 : value p021 p102 1 8 3 (.live [2, 5] 6) = 495 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m5u3_2 (join p021p102q1n9d2m5u4_2 (join p021p102q1n9d2m5u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u4_2 : value p021 p102 1 7 4 (.live [4, 2] 3) = 6578 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_5 (join p021p102q1n8d3m6u1_5 (join p021p102q1n8d3m6u2_5 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u6_2 : value p021 p102 1 9 2 (.live [6, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [6, 2] (by decide +kernel)
theorem p021p102q1n8d3m6u2_6 : value p021 p102 1 8 3 (.live [2, 6] 6) = 572 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m5u3_2 (join p021p102q1n9d2m5u4_2 (join p021p102q1n9d2m5u5_2 (join p021p102q1n9d2m5u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u5_2 : value p021 p102 1 7 4 (.live [5, 2] 3) = 6842 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_6 (join p021p102q1n8d3m6u1_6 (join p021p102q1n8d3m6u2_6 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u7_2 : value p021 p102 1 9 2 (.live [7, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [7, 2] (by decide +kernel)
theorem p021p102q1n8d3m6u2_7 : value p021 p102 1 8 3 (.live [2, 7] 6) = 649 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m5u3_2 (join p021p102q1n9d2m5u4_2 (join p021p102q1n9d2m5u5_2 (join p021p102q1n9d2m5u6_2 (join p021p102q1n9d2m5u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u6_2 : value p021 p102 1 7 4 (.live [6, 2] 3) = 7106 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_7 (join p021p102q1n8d3m6u1_7 (join p021p102q1n8d3m6u2_7 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m1u2_0 : value p021 p102 1 6 5 (.live [2, 0] 1) = 42053 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_3 (join p021p102q1n7d4m3u1_3 (join p021p102q1n7d4m3u2_3 (join p021p102q1n7d4m3u3_2 (join p021p102q1n7d4m3u4_2 (join p021p102q1n7d4m3u5_2 (join p021p102q1n7d4m3u6_2 doneSum)))))))
theorem p021p102q1n5d6m4u0_2 : value p021 p102 1 5 6 (.live [0, 2] 4) = 85657 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 6 5) (join p021p102q1n6d5m1u1_0 (join p021p102q1n6d5m1u2_0 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n9d2m1u2_0 : value p021 p102 1 9 2 (.live [2, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_2 : value p021 p102 1 8 3 (.live [0, 2] 4) = 220 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join p021p102q1n9d2m1u2_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_1 : value p021 p102 1 9 2 (.live [2, 1] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 1] (by decide +kernel)
theorem p021p102q1n8d3m4u1_2 : value p021 p102 1 8 3 (.live [1, 2] 4) = 110 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u2_1 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_3 : value p021 p102 1 9 2 (.live [1, 3] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 3] (by decide +kernel)
theorem p021p102q1n8d3m4u2_1 : value p021 p102 1 8 3 (.live [2, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_3 (join p021p102q1n9d2m1u1_3 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_4 : value p021 p102 1 9 2 (.live [1, 4] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 4] (by decide +kernel)
theorem p021p102q1n8d3m4u3_1 : value p021 p102 1 8 3 (.live [3, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_4 (join p021p102q1n9d2m1u1_4 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_5 : value p021 p102 1 9 2 (.live [1, 5] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 5] (by decide +kernel)
theorem p021p102q1n8d3m4u4_1 : value p021 p102 1 8 3 (.live [4, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_5 (join p021p102q1n9d2m1u1_5 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_6 : value p021 p102 1 9 2 (.live [1, 6] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 6] (by decide +kernel)
theorem p021p102q1n8d3m4u5_1 : value p021 p102 1 8 3 (.live [5, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_6 (join p021p102q1n9d2m1u1_6 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_7 : value p021 p102 1 9 2 (.live [1, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_1 : value p021 p102 1 8 3 (.live [6, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join p021p102q1n9d2m1u1_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u1_8 : value p021 p102 1 9 2 (.live [1, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [1, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_1 : value p021 p102 1 8 3 (.live [7, 1] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join p021p102q1n9d2m1u1_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u1_3 : value p021 p102 1 7 4 (.live [1, 3] 2) = 1650 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_2 (join p021p102q1n8d3m4u1_2 (join p021p102q1n8d3m4u2_1 (join p021p102q1n8d3m4u3_1 (join p021p102q1n8d3m4u4_1 (join p021p102q1n8d3m4u5_1 (join p021p102q1n8d3m4u6_1 (join p021p102q1n8d3m4u7_1 doneSum))))))))
theorem p021p102q1n6d5m1u2_1 : value p021 p102 1 6 5 (.live [2, 1] 1) = 36861 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_3 (join p021p102q1n7d4m2u1_3 (join p021p102q1n7d4m3u2_3 (join p021p102q1n7d4m3u3_2 (join p021p102q1n7d4m3u4_2 (join p021p102q1n7d4m3u5_2 (join p021p102q1n7d4m3u6_2 doneSum)))))))
theorem p021p102q1n5d6m4u1_2 : value p021 p102 1 5 6 (.live [1, 2] 4) = 36861 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join p021p102q1n6d5m1u2_1 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n7d4m2u1_0 : value p021 p102 1 7 4 (.live [1, 0] 2) = 1650 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_2 (join p021p102q1n8d3m4u1_2 (join p021p102q1n8d3m4u2_1 (join p021p102q1n8d3m4u3_1 (join p021p102q1n8d3m4u4_1 (join p021p102q1n8d3m4u5_1 (join p021p102q1n8d3m4u6_1 (join p021p102q1n8d3m4u7_1 doneSum))))))))
theorem p021p102q1n9d2m1u3_0 : value p021 p102 1 9 2 (.live [3, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_3 : value p021 p102 1 8 3 (.live [0, 3] 4) = 330 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join p021p102q1n9d2m1u2_0 (join p021p102q1n9d2m1u3_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_1 : value p021 p102 1 9 2 (.live [3, 1] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 1] (by decide +kernel)
theorem p021p102q1n8d3m4u1_3 : value p021 p102 1 8 3 (.live [1, 3] 4) = 220 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u2_1 (join p021p102q1n9d2m1u3_1 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_2 : value p021 p102 1 9 2 (.live [3, 2] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 2] (by decide +kernel)
theorem p021p102q1n8d3m4u2_3 : value p021 p102 1 8 3 (.live [2, 3] 4) = 110 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u3_2 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_4 : value p021 p102 1 9 2 (.live [2, 4] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 4] (by decide +kernel)
theorem p021p102q1n8d3m4u3_2 : value p021 p102 1 8 3 (.live [3, 2] 4) = 330 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_4 (join p021p102q1n9d2m1u1_4 (join p021p102q1n9d2m1u2_4 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_5 : value p021 p102 1 9 2 (.live [2, 5] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 5] (by decide +kernel)
theorem p021p102q1n8d3m4u4_2 : value p021 p102 1 8 3 (.live [4, 2] 4) = 330 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_5 (join p021p102q1n9d2m1u1_5 (join p021p102q1n9d2m1u2_5 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_6 : value p021 p102 1 9 2 (.live [2, 6] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 6] (by decide +kernel)
theorem p021p102q1n8d3m4u5_2 : value p021 p102 1 8 3 (.live [5, 2] 4) = 330 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_6 (join p021p102q1n9d2m1u1_6 (join p021p102q1n9d2m1u2_6 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_7 : value p021 p102 1 9 2 (.live [2, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_2 : value p021 p102 1 8 3 (.live [6, 2] 4) = 330 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join p021p102q1n9d2m1u1_7 (join p021p102q1n9d2m1u2_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u2_8 : value p021 p102 1 9 2 (.live [2, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [2, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_2 : value p021 p102 1 8 3 (.live [7, 2] 4) = 330 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join p021p102q1n9d2m1u1_8 (join p021p102q1n9d2m1u2_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u2_0 : value p021 p102 1 7 4 (.live [2, 0] 2) = 2310 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_3 (join p021p102q1n8d3m4u1_3 (join p021p102q1n8d3m4u2_3 (join p021p102q1n8d3m4u3_2 (join p021p102q1n8d3m4u4_2 (join p021p102q1n8d3m4u5_2 (join p021p102q1n8d3m4u6_2 (join p021p102q1n8d3m4u7_2 doneSum))))))))
theorem p021p102q1n9d2m1u4_0 : value p021 p102 1 9 2 (.live [4, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_4 : value p021 p102 1 8 3 (.live [0, 4] 4) = 440 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join p021p102q1n9d2m1u2_0 (join p021p102q1n9d2m1u3_0 (join p021p102q1n9d2m1u4_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_1 : value p021 p102 1 9 2 (.live [4, 1] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 1] (by decide +kernel)
theorem p021p102q1n8d3m4u1_4 : value p021 p102 1 8 3 (.live [1, 4] 4) = 330 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u2_1 (join p021p102q1n9d2m1u3_1 (join p021p102q1n9d2m1u4_1 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_2 : value p021 p102 1 9 2 (.live [4, 2] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 2] (by decide +kernel)
theorem p021p102q1n8d3m4u2_4 : value p021 p102 1 8 3 (.live [2, 4] 4) = 220 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u3_2 (join p021p102q1n9d2m1u4_2 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_3 : value p021 p102 1 9 2 (.live [4, 3] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 3] (by decide +kernel)
theorem p021p102q1n8d3m4u3_4 : value p021 p102 1 8 3 (.live [3, 4] 4) = 110 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u4_3 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_5 : value p021 p102 1 9 2 (.live [3, 5] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 5] (by decide +kernel)
theorem p021p102q1n8d3m4u4_3 : value p021 p102 1 8 3 (.live [4, 3] 4) = 440 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_5 (join p021p102q1n9d2m1u1_5 (join p021p102q1n9d2m1u2_5 (join p021p102q1n9d2m1u3_5 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_6 : value p021 p102 1 9 2 (.live [3, 6] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 6] (by decide +kernel)
theorem p021p102q1n8d3m4u5_3 : value p021 p102 1 8 3 (.live [5, 3] 4) = 440 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_6 (join p021p102q1n9d2m1u1_6 (join p021p102q1n9d2m1u2_6 (join p021p102q1n9d2m1u3_6 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_7 : value p021 p102 1 9 2 (.live [3, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_3 : value p021 p102 1 8 3 (.live [6, 3] 4) = 440 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join p021p102q1n9d2m1u1_7 (join p021p102q1n9d2m1u2_7 (join p021p102q1n9d2m1u3_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u3_8 : value p021 p102 1 9 2 (.live [3, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [3, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_3 : value p021 p102 1 8 3 (.live [7, 3] 4) = 440 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join p021p102q1n9d2m1u1_8 (join p021p102q1n9d2m1u2_8 (join p021p102q1n9d2m1u3_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u3_0 : value p021 p102 1 7 4 (.live [3, 0] 2) = 2860 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_4 (join p021p102q1n8d3m4u1_4 (join p021p102q1n8d3m4u2_4 (join p021p102q1n8d3m4u3_4 (join p021p102q1n8d3m4u4_3 (join p021p102q1n8d3m4u5_3 (join p021p102q1n8d3m4u6_3 (join p021p102q1n8d3m4u7_3 doneSum))))))))
theorem p021p102q1n6d5m1u0_3 : value p021 p102 1 6 5 (.live [0, 3] 1) = 36894 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_1 (join p021p102q1n7d4m2u1_0 (join p021p102q1n7d4m2u2_0 (join p021p102q1n7d4m2u3_0 (join p021p102q1n7d4m3u4_0 (join p021p102q1n7d4m3u5_0 (join p021p102q1n7d4m3u6_0 doneSum)))))))
theorem p021p102q1n8d3m6u2_0 : value p021 p102 1 8 3 (.live [2, 0] 6) = 341 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m4u3_2 (join p021p102q1n9d2m4u4_2 (join p021p102q1n9d2m4u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n7d4m3u0_2 : value p021 p102 1 7 4 (.live [0, 2] 3) = 6556 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u1_0 (join p021p102q1n8d3m6u2_0 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n7d4m2u2_1 : value p021 p102 1 7 4 (.live [2, 1] 2) = 2310 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_3 (join p021p102q1n8d3m4u1_3 (join p021p102q1n8d3m4u2_3 (join p021p102q1n8d3m4u3_2 (join p021p102q1n8d3m4u4_2 (join p021p102q1n8d3m4u5_2 (join p021p102q1n8d3m4u6_2 (join p021p102q1n8d3m4u7_2 doneSum))))))))
theorem p021p102q1n7d4m2u3_1 : value p021 p102 1 7 4 (.live [3, 1] 2) = 2860 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_4 (join p021p102q1n8d3m4u1_4 (join p021p102q1n8d3m4u2_4 (join p021p102q1n8d3m4u3_4 (join p021p102q1n8d3m4u4_3 (join p021p102q1n8d3m4u5_3 (join p021p102q1n8d3m4u6_3 (join p021p102q1n8d3m4u7_3 doneSum))))))))
theorem p021p102q1n6d5m1u1_3 : value p021 p102 1 6 5 (.live [1, 3] 1) = 40865 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_2 (join p021p102q1n7d4m3u1_2 (join p021p102q1n7d4m2u2_1 (join p021p102q1n7d4m2u3_1 (join p021p102q1n7d4m3u4_1 (join p021p102q1n7d4m3u5_1 (join p021p102q1n7d4m3u6_1 doneSum)))))))
theorem p021p102q1n5d6m4u2_1 : value p021 p102 1 5 6 (.live [2, 1] 4) = 77759 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m1u0_3 (join p021p102q1n6d5m1u1_3 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n9d2m1u5_0 : value p021 p102 1 9 2 (.live [5, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_5 : value p021 p102 1 8 3 (.live [0, 5] 4) = 550 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join p021p102q1n9d2m1u2_0 (join p021p102q1n9d2m1u3_0 (join p021p102q1n9d2m1u4_0 (join p021p102q1n9d2m1u5_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_1 : value p021 p102 1 9 2 (.live [5, 1] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 1] (by decide +kernel)
theorem p021p102q1n8d3m4u1_5 : value p021 p102 1 8 3 (.live [1, 5] 4) = 440 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u2_1 (join p021p102q1n9d2m1u3_1 (join p021p102q1n9d2m1u4_1 (join p021p102q1n9d2m1u5_1 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_2 : value p021 p102 1 9 2 (.live [5, 2] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 2] (by decide +kernel)
theorem p021p102q1n8d3m4u2_5 : value p021 p102 1 8 3 (.live [2, 5] 4) = 330 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u3_2 (join p021p102q1n9d2m1u4_2 (join p021p102q1n9d2m1u5_2 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_3 : value p021 p102 1 9 2 (.live [5, 3] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 3] (by decide +kernel)
theorem p021p102q1n8d3m4u3_5 : value p021 p102 1 8 3 (.live [3, 5] 4) = 220 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u4_3 (join p021p102q1n9d2m1u5_3 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_4 : value p021 p102 1 9 2 (.live [5, 4] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 4] (by decide +kernel)
theorem p021p102q1n8d3m4u4_5 : value p021 p102 1 8 3 (.live [4, 5] 4) = 110 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u5_4 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_6 : value p021 p102 1 9 2 (.live [4, 6] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 6] (by decide +kernel)
theorem p021p102q1n8d3m4u5_4 : value p021 p102 1 8 3 (.live [5, 4] 4) = 550 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), (.live [4, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_6 (join p021p102q1n9d2m1u1_6 (join p021p102q1n9d2m1u2_6 (join p021p102q1n9d2m1u3_6 (join p021p102q1n9d2m1u4_6 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_7 : value p021 p102 1 9 2 (.live [4, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_4 : value p021 p102 1 8 3 (.live [6, 4] 4) = 550 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join p021p102q1n9d2m1u1_7 (join p021p102q1n9d2m1u2_7 (join p021p102q1n9d2m1u3_7 (join p021p102q1n9d2m1u4_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u4_8 : value p021 p102 1 9 2 (.live [4, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [4, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_4 : value p021 p102 1 8 3 (.live [7, 4] 4) = 550 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join p021p102q1n9d2m1u1_8 (join p021p102q1n9d2m1u2_8 (join p021p102q1n9d2m1u3_8 (join p021p102q1n9d2m1u4_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u4_0 : value p021 p102 1 7 4 (.live [4, 0] 2) = 3300 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_5 (join p021p102q1n8d3m4u1_5 (join p021p102q1n8d3m4u2_5 (join p021p102q1n8d3m4u3_5 (join p021p102q1n8d3m4u4_5 (join p021p102q1n8d3m4u5_4 (join p021p102q1n8d3m4u6_4 (join p021p102q1n8d3m4u7_4 doneSum))))))))
theorem p021p102q1n6d5m1u0_4 : value p021 p102 1 6 5 (.live [0, 4] 1) = 32670 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_1 (join p021p102q1n7d4m2u1_0 (join p021p102q1n7d4m2u2_0 (join p021p102q1n7d4m2u3_0 (join p021p102q1n7d4m2u4_0 (join p021p102q1n7d4m3u5_0 (join p021p102q1n7d4m3u6_0 doneSum)))))))
theorem p021p102q1n7d4m2u4_1 : value p021 p102 1 7 4 (.live [4, 1] 2) = 3300 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_5 (join p021p102q1n8d3m4u1_5 (join p021p102q1n8d3m4u2_5 (join p021p102q1n8d3m4u3_5 (join p021p102q1n8d3m4u4_5 (join p021p102q1n8d3m4u5_4 (join p021p102q1n8d3m4u6_4 (join p021p102q1n8d3m4u7_4 doneSum))))))))
theorem p021p102q1n6d5m1u1_4 : value p021 p102 1 6 5 (.live [1, 4] 1) = 37092 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_2 (join p021p102q1n7d4m3u1_2 (join p021p102q1n7d4m2u2_1 (join p021p102q1n7d4m2u3_1 (join p021p102q1n7d4m2u4_1 (join p021p102q1n7d4m3u5_1 (join p021p102q1n7d4m3u6_1 doneSum)))))))
theorem p021p102q1n5d6m4u3_1 : value p021 p102 1 5 6 (.live [3, 1] 4) = 69762 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m1u0_4 (join p021p102q1n6d5m1u1_4 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
end Races.Cert
