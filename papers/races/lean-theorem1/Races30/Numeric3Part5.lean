import Races30.Numeric3Part4
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q1n9d2m1u6_0 : value p021 p102 1 9 2 (.live [6, 0] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 0] (by decide +kernel)
theorem p021p102q1n8d3m4u0_6 : value p021 p102 1 8 3 (.live [0, 6] 4) = 660 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u1_0 (join p021p102q1n9d2m1u2_0 (join p021p102q1n9d2m1u3_0 (join p021p102q1n9d2m1u4_0 (join p021p102q1n9d2m1u5_0 (join p021p102q1n9d2m1u6_0 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u6_1 : value p021 p102 1 9 2 (.live [6, 1] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 1] (by decide +kernel)
theorem p021p102q1n8d3m4u1_6 : value p021 p102 1 8 3 (.live [1, 6] 4) = 550 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u2_1 (join p021p102q1n9d2m1u3_1 (join p021p102q1n9d2m1u4_1 (join p021p102q1n9d2m1u5_1 (join p021p102q1n9d2m1u6_1 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u6_2 : value p021 p102 1 9 2 (.live [6, 2] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 2] (by decide +kernel)
theorem p021p102q1n8d3m4u2_6 : value p021 p102 1 8 3 (.live [2, 6] 4) = 440 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u3_2 (join p021p102q1n9d2m1u4_2 (join p021p102q1n9d2m1u5_2 (join p021p102q1n9d2m1u6_2 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u6_3 : value p021 p102 1 9 2 (.live [6, 3] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 3] (by decide +kernel)
theorem p021p102q1n8d3m4u3_6 : value p021 p102 1 8 3 (.live [3, 6] 4) = 330 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u4_3 (join p021p102q1n9d2m1u5_3 (join p021p102q1n9d2m1u6_3 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u6_4 : value p021 p102 1 9 2 (.live [6, 4] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 4] (by decide +kernel)
theorem p021p102q1n8d3m4u4_6 : value p021 p102 1 8 3 (.live [4, 6] 4) = 220 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u5_4 (join p021p102q1n9d2m1u6_4 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u6_5 : value p021 p102 1 9 2 (.live [6, 5] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [6, 5] (by decide +kernel)
theorem p021p102q1n8d3m4u5_6 : value p021 p102 1 8 3 (.live [5, 6] 4) = 110 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join p021p102q1n9d2m1u6_5 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_7 : value p021 p102 1 9 2 (.live [5, 7] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 7] (by decide +kernel)
theorem p021p102q1n8d3m4u6_5 : value p021 p102 1 8 3 (.live [6, 5] 4) = 660 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), (.live [5, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_7 (join p021p102q1n9d2m1u1_7 (join p021p102q1n9d2m1u2_7 (join p021p102q1n9d2m1u3_7 (join p021p102q1n9d2m1u4_7 (join p021p102q1n9d2m1u5_7 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n9d2m1u5_8 : value p021 p102 1 9 2 (.live [5, 8] 1) = 110 :=
  forced_value p021 p102 1 9 2 1 [5, 8] (by decide +kernel)
theorem p021p102q1n8d3m4u7_5 : value p021 p102 1 8 3 (.live [7, 5] 4) = 660 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), (.live [5, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m1u0_8 (join p021p102q1n9d2m1u1_8 (join p021p102q1n9d2m1u2_8 (join p021p102q1n9d2m1u3_8 (join p021p102q1n9d2m1u4_8 (join p021p102q1n9d2m1u5_8 (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) (join (dead p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m2u5_0 : value p021 p102 1 7 4 (.live [5, 0] 2) = 3630 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_6 (join p021p102q1n8d3m4u1_6 (join p021p102q1n8d3m4u2_6 (join p021p102q1n8d3m4u3_6 (join p021p102q1n8d3m4u4_6 (join p021p102q1n8d3m4u5_6 (join p021p102q1n8d3m4u6_5 (join p021p102q1n8d3m4u7_5 doneSum))))))))
theorem p021p102q1n6d5m1u0_5 : value p021 p102 1 6 5 (.live [0, 5] 1) = 28677 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_1 (join p021p102q1n7d4m2u1_0 (join p021p102q1n7d4m2u2_0 (join p021p102q1n7d4m2u3_0 (join p021p102q1n7d4m2u4_0 (join p021p102q1n7d4m2u5_0 (join p021p102q1n7d4m3u6_0 doneSum)))))))
theorem p021p102q1n7d4m2u5_1 : value p021 p102 1 7 4 (.live [5, 1] 2) = 3630 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_6 (join p021p102q1n8d3m4u1_6 (join p021p102q1n8d3m4u2_6 (join p021p102q1n8d3m4u3_6 (join p021p102q1n8d3m4u4_6 (join p021p102q1n8d3m4u5_6 (join p021p102q1n8d3m4u6_5 (join p021p102q1n8d3m4u7_5 doneSum))))))))
theorem p021p102q1n6d5m1u1_5 : value p021 p102 1 6 5 (.live [1, 5] 1) = 33462 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_2 (join p021p102q1n7d4m3u1_2 (join p021p102q1n7d4m2u2_1 (join p021p102q1n7d4m2u3_1 (join p021p102q1n7d4m2u4_1 (join p021p102q1n7d4m2u5_1 (join p021p102q1n7d4m3u6_1 doneSum)))))))
theorem p021p102q1n5d6m4u4_1 : value p021 p102 1 5 6 (.live [4, 1] 4) = 62139 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m1u0_5 (join p021p102q1n6d5m1u1_5 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n4d7m2u1_0 : value p021 p102 1 4 7 (.live [1, 0] 2) = 332178 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n5d6m4u0_2 (join p021p102q1n5d6m4u1_2 (join p021p102q1n5d6m4u2_1 (join p021p102q1n5d6m4u3_1 (join p021p102q1n5d6m4u4_1 doneSum)))))
theorem p021p102q1n7d4m2u0_4 : value p021 p102 1 7 4 (.live [0, 4] 2) = 880 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_1 (join p021p102q1n8d3m4u1_0 (join p021p102q1n8d3m4u2_0 (join p021p102q1n8d3m4u3_0 (join p021p102q1n8d3m4u4_0 (join p021p102q1n8d3m4u5_0 (join p021p102q1n8d3m4u6_0 (join p021p102q1n8d3m4u7_0 doneSum))))))))
theorem p021p102q1n9d2m5u0_5 : value p021 p102 1 9 2 (.live [0, 5] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [0, 5] (by decide +kernel)
theorem p021p102q1n9d2m5u1_5 : value p021 p102 1 9 2 (.live [1, 5] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [1, 5] (by decide +kernel)
theorem p021p102q1n8d3m6u4_1 : value p021 p102 1 8 3 (.live [4, 1] 6) = 506 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_5 (join p021p102q1n9d2m5u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u1_4 : value p021 p102 1 7 4 (.live [1, 4] 3) = 6358 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u2_1 (join p021p102q1n8d3m6u3_1 (join p021p102q1n8d3m6u4_1 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u2_5 : value p021 p102 1 9 2 (.live [2, 5] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [2, 5] (by decide +kernel)
theorem p021p102q1n8d3m6u4_2 : value p021 p102 1 8 3 (.live [4, 2] 6) = 583 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 5), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_5 (join p021p102q1n9d2m5u1_5 (join p021p102q1n9d2m5u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u2_4 : value p021 p102 1 7 4 (.live [2, 4] 3) = 7084 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u3_2 (join p021p102q1n8d3m6u4_2 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u3_5 : value p021 p102 1 9 2 (.live [3, 5] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [3, 5] (by decide +kernel)
theorem p021p102q1n8d3m6u4_3 : value p021 p102 1 8 3 (.live [4, 3] 6) = 671 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 5), (.live [3, 5] 5), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_5 (join p021p102q1n9d2m5u1_5 (join p021p102q1n9d2m5u2_5 (join p021p102q1n9d2m5u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u3_4 : value p021 p102 1 7 4 (.live [3, 4] 3) = 7601 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u4_3 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u4_3 : value p021 p102 1 9 2 (.live [4, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [4, 3] (by decide +kernel)
theorem p021p102q1n9d2m5u5_3 : value p021 p102 1 9 2 (.live [5, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [5, 3] (by decide +kernel)
theorem p021p102q1n8d3m6u3_5 : value p021 p102 1 8 3 (.live [3, 5] 6) = 462 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m5u4_3 (join p021p102q1n9d2m5u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u4_3 : value p021 p102 1 7 4 (.live [4, 3] 3) = 6050 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_5 (join p021p102q1n8d3m6u1_5 (join p021p102q1n8d3m6u2_5 (join p021p102q1n8d3m6u3_5 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u6_3 : value p021 p102 1 9 2 (.live [6, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [6, 3] (by decide +kernel)
theorem p021p102q1n8d3m6u3_6 : value p021 p102 1 8 3 (.live [3, 6] 6) = 528 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m5u4_3 (join p021p102q1n9d2m5u5_3 (join p021p102q1n9d2m5u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u5_3 : value p021 p102 1 7 4 (.live [5, 3] 3) = 6380 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_6 (join p021p102q1n8d3m6u1_6 (join p021p102q1n8d3m6u2_6 (join p021p102q1n8d3m6u3_6 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u7_3 : value p021 p102 1 9 2 (.live [7, 3] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [7, 3] (by decide +kernel)
theorem p021p102q1n8d3m6u3_7 : value p021 p102 1 8 3 (.live [3, 7] 6) = 594 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m5u4_3 (join p021p102q1n9d2m5u5_3 (join p021p102q1n9d2m5u6_3 (join p021p102q1n9d2m5u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u6_3 : value p021 p102 1 7 4 (.live [6, 3] 3) = 6710 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_7 (join p021p102q1n8d3m6u1_7 (join p021p102q1n8d3m6u2_7 (join p021p102q1n8d3m6u3_7 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m1u3_0 : value p021 p102 1 6 5 (.live [3, 0] 1) = 41063 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_4 (join p021p102q1n7d4m3u1_4 (join p021p102q1n7d4m3u2_4 (join p021p102q1n7d4m3u3_4 (join p021p102q1n7d4m3u4_3 (join p021p102q1n7d4m3u5_3 (join p021p102q1n7d4m3u6_3 doneSum)))))))
theorem p021p102q1n5d6m4u0_3 : value p021 p102 1 5 6 (.live [0, 3] 4) = 126720 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 6 5) (join p021p102q1n6d5m1u1_0 (join p021p102q1n6d5m1u2_0 (join p021p102q1n6d5m1u3_0 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n7d4m2u1_4 : value p021 p102 1 7 4 (.live [1, 4] 2) = 1650 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_2 (join p021p102q1n8d3m4u1_2 (join p021p102q1n8d3m4u2_1 (join p021p102q1n8d3m4u3_1 (join p021p102q1n8d3m4u4_1 (join p021p102q1n8d3m4u5_1 (join p021p102q1n8d3m4u6_1 (join p021p102q1n8d3m4u7_1 doneSum))))))))
theorem p021p102q1n6d5m1u3_1 : value p021 p102 1 6 5 (.live [3, 1] 1) = 36355 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_4 (join p021p102q1n7d4m2u1_4 (join p021p102q1n7d4m3u2_4 (join p021p102q1n7d4m3u3_4 (join p021p102q1n7d4m3u4_3 (join p021p102q1n7d4m3u5_3 (join p021p102q1n7d4m3u6_3 doneSum)))))))
theorem p021p102q1n5d6m4u1_3 : value p021 p102 1 5 6 (.live [1, 3] 4) = 73216 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join p021p102q1n6d5m1u2_1 (join p021p102q1n6d5m1u3_1 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n7d4m2u2_4 : value p021 p102 1 7 4 (.live [2, 4] 2) = 2310 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_3 (join p021p102q1n8d3m4u1_3 (join p021p102q1n8d3m4u2_3 (join p021p102q1n8d3m4u3_2 (join p021p102q1n8d3m4u4_2 (join p021p102q1n8d3m4u5_2 (join p021p102q1n8d3m4u6_2 (join p021p102q1n8d3m4u7_2 doneSum))))))))
theorem p021p102q1n6d5m1u3_2 : value p021 p102 1 6 5 (.live [3, 2] 1) = 31581 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m2u0_4 (join p021p102q1n7d4m2u1_4 (join p021p102q1n7d4m2u2_4 (join p021p102q1n7d4m3u3_4 (join p021p102q1n7d4m3u4_3 (join p021p102q1n7d4m3u5_3 (join p021p102q1n7d4m3u6_3 doneSum)))))))
theorem p021p102q1n5d6m4u2_3 : value p021 p102 1 5 6 (.live [2, 3] 4) = 31581 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join p021p102q1n6d5m1u3_2 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n8d3m6u3_0 : value p021 p102 1 8 3 (.live [3, 0] 6) = 396 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m4u4_3 (join p021p102q1n9d2m4u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n7d4m3u0_3 : value p021 p102 1 7 4 (.live [0, 3] 3) = 5962 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u1_0 (join p021p102q1n8d3m6u2_0 (join p021p102q1n8d3m6u3_0 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n7d4m2u3_2 : value p021 p102 1 7 4 (.live [3, 2] 2) = 2860 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_4 (join p021p102q1n8d3m4u1_4 (join p021p102q1n8d3m4u2_4 (join p021p102q1n8d3m4u3_4 (join p021p102q1n8d3m4u4_3 (join p021p102q1n8d3m4u5_3 (join p021p102q1n8d3m4u6_3 (join p021p102q1n8d3m4u7_3 doneSum))))))))
theorem p021p102q1n7d4m2u4_2 : value p021 p102 1 7 4 (.live [4, 2] 2) = 3300 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_5 (join p021p102q1n8d3m4u1_5 (join p021p102q1n8d3m4u2_5 (join p021p102q1n8d3m4u3_5 (join p021p102q1n8d3m4u4_5 (join p021p102q1n8d3m4u5_4 (join p021p102q1n8d3m4u6_4 (join p021p102q1n8d3m4u7_4 doneSum))))))))
theorem p021p102q1n6d5m1u2_4 : value p021 p102 1 6 5 (.live [2, 4] 1) = 40403 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_3 (join p021p102q1n7d4m3u1_3 (join p021p102q1n7d4m3u2_3 (join p021p102q1n7d4m2u3_2 (join p021p102q1n7d4m2u4_2 (join p021p102q1n7d4m3u5_2 (join p021p102q1n7d4m3u6_2 doneSum)))))))
theorem p021p102q1n5d6m4u3_2 : value p021 p102 1 5 6 (.live [3, 2] 4) = 110165 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m1u0_4 (join p021p102q1n6d5m1u1_4 (join p021p102q1n6d5m1u2_4 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n7d4m2u5_2 : value p021 p102 1 7 4 (.live [5, 2] 2) = 3630 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m4u0_6 (join p021p102q1n8d3m4u1_6 (join p021p102q1n8d3m4u2_6 (join p021p102q1n8d3m4u3_6 (join p021p102q1n8d3m4u4_6 (join p021p102q1n8d3m4u5_6 (join p021p102q1n8d3m4u6_5 (join p021p102q1n8d3m4u7_5 doneSum))))))))
theorem p021p102q1n6d5m1u2_5 : value p021 p102 1 6 5 (.live [2, 5] 1) = 37191 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_3 (join p021p102q1n7d4m3u1_3 (join p021p102q1n7d4m3u2_3 (join p021p102q1n7d4m2u3_2 (join p021p102q1n7d4m2u4_2 (join p021p102q1n7d4m2u5_2 (join p021p102q1n7d4m3u6_2 doneSum)))))))
theorem p021p102q1n5d6m4u4_2 : value p021 p102 1 5 6 (.live [4, 2] 4) = 99330 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m1u0_5 (join p021p102q1n6d5m1u1_5 (join p021p102q1n6d5m1u2_5 (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) (join (dead p021 p102 1 6 5) doneSum))))))
theorem p021p102q1n4d7m2u2_0 : value p021 p102 1 4 7 (.live [2, 0] 2) = 441012 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n5d6m4u0_3 (join p021p102q1n5d6m4u1_3 (join p021p102q1n5d6m4u2_3 (join p021p102q1n5d6m4u3_2 (join p021p102q1n5d6m4u4_2 doneSum)))))
theorem p021p102q1n8d3m2u0_2 : value p021 p102 1 8 3 (.live [0, 2] 2) = 99 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m4u1_0 (join p021p102q1n9d2m4u2_0 (join p021p102q1n9d2m4u3_0 (join p021p102q1n9d2m4u4_0 (join p021p102q1n9d2m4u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n10d1m4u4_0 : value p021 p102 1 10 1 (.live [4, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n9d2m6u0_3 : value p021 p102 1 9 2 (.live [0, 3] 6) = 40 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m4u4_0 (join p021p102q1n10d1m4u5_0 (join p021p102q1n10d1m4u6_0 (join p021p102q1n10d1m4u7_0 (join p021p102q1n10d1m4u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n9d2m6u1_3 : value p021 p102 1 9 2 (.live [1, 3] 6) = 37 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m4u4_1 (join p021p102q1n10d1m4u5_1 (join p021p102q1n10d1m4u6_1 (join p021p102q1n10d1m4u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n8d3m3u2_1 : value p021 p102 1 8 3 (.live [2, 1] 3) = 847 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_3 (join p021p102q1n9d2m6u1_3 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u3_1 : value p021 p102 1 8 3 (.live [3, 1] 3) = 866 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_4 (join p021p102q1n9d2m6u1_4 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m1u1_0 : value p021 p102 1 7 4 (.live [1, 0] 1) = 6390 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m2u0_2 (join p021p102q1n8d3m3u1_2 (join p021p102q1n8d3m3u2_1 (join p021p102q1n8d3m3u3_1 (join p021p102q1n8d3m3u4_1 (join p021p102q1n8d3m3u5_1 (join p021p102q1n8d3m3u6_1 (join p021p102q1n8d3m3u7_1 doneSum))))))))
theorem p021p102q1n6d5m4u0_1 : value p021 p102 1 6 5 (.live [0, 1] 4) = 6390 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 7 4) (join p021p102q1n7d4m1u1_0 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n6d5m5u1_0 : value p021 p102 1 6 5 (.live [1, 0] 5) = 49280 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_2 (join p021p102q1n7d4m3u1_2 (join p021p102q1n7d4m3u2_1 (join p021p102q1n7d4m3u3_1 (join p021p102q1n7d4m3u4_1 (join p021p102q1n7d4m3u5_1 (join p021p102q1n7d4m3u6_1 doneSum)))))))
theorem p021p102q1n6d5m5u2_0 : value p021 p102 1 6 5 (.live [2, 0] 5) = 47135 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_3 (join p021p102q1n7d4m3u1_3 (join p021p102q1n7d4m3u2_3 (join p021p102q1n7d4m3u3_2 (join p021p102q1n7d4m3u4_2 (join p021p102q1n7d4m3u5_2 (join p021p102q1n7d4m3u6_2 doneSum)))))))
theorem p021p102q1n8d3m6u4_0 : value p021 p102 1 8 3 (.live [4, 0] 6) = 440 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_5 (join p021p102q1n9d2m4u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u0_4 : value p021 p102 1 7 4 (.live [0, 4] 3) = 5412 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u1_0 (join p021p102q1n8d3m6u2_0 (join p021p102q1n8d3m6u3_0 (join p021p102q1n8d3m6u4_0 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m5u3_0 : value p021 p102 1 6 5 (.live [3, 0] 5) = 45595 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_4 (join p021p102q1n7d4m3u1_4 (join p021p102q1n7d4m3u2_4 (join p021p102q1n7d4m3u3_4 (join p021p102q1n7d4m3u4_3 (join p021p102q1n7d4m3u5_3 (join p021p102q1n7d4m3u6_3 doneSum)))))))
theorem p021p102q1n9d2m5u0_6 : value p021 p102 1 9 2 (.live [0, 6] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [0, 6] (by decide +kernel)
theorem p021p102q1n8d3m6u5_0 : value p021 p102 1 8 3 (.live [5, 0] 6) = 473 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_6 (join p021p102q1n9d2m4u1_6 (join p021p102q1n9d2m4u2_6 (join p021p102q1n9d2m4u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m3u0_5 : value p021 p102 1 7 4 (.live [0, 5] 3) = 4895 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u1_0 (join p021p102q1n8d3m6u2_0 (join p021p102q1n8d3m6u3_0 (join p021p102q1n8d3m6u4_0 (join p021p102q1n8d3m6u5_0 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u1_6 : value p021 p102 1 9 2 (.live [1, 6] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [1, 6] (by decide +kernel)
theorem p021p102q1n8d3m6u5_1 : value p021 p102 1 8 3 (.live [5, 1] 6) = 528 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_6 (join p021p102q1n9d2m5u1_6 (join p021p102q1n9d2m4u2_6 (join p021p102q1n9d2m4u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m3u1_5 : value p021 p102 1 7 4 (.live [1, 5] 3) = 5896 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u2_1 (join p021p102q1n8d3m6u3_1 (join p021p102q1n8d3m6u4_1 (join p021p102q1n8d3m6u5_1 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u2_6 : value p021 p102 1 9 2 (.live [2, 6] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [2, 6] (by decide +kernel)
theorem p021p102q1n8d3m6u5_2 : value p021 p102 1 8 3 (.live [5, 2] 6) = 594 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_6 (join p021p102q1n9d2m5u1_6 (join p021p102q1n9d2m5u2_6 (join p021p102q1n9d2m4u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m3u2_5 : value p021 p102 1 7 4 (.live [2, 5] 3) = 6688 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u3_2 (join p021p102q1n8d3m6u4_2 (join p021p102q1n8d3m6u5_2 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u3_6 : value p021 p102 1 9 2 (.live [3, 6] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [3, 6] (by decide +kernel)
theorem p021p102q1n8d3m6u5_3 : value p021 p102 1 8 3 (.live [5, 3] 6) = 671 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_6 (join p021p102q1n9d2m5u1_6 (join p021p102q1n9d2m5u2_6 (join p021p102q1n9d2m5u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m3u3_5 : value p021 p102 1 7 4 (.live [3, 5] 3) = 7282 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u4_3 (join p021p102q1n8d3m6u5_3 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u4_6 : value p021 p102 1 9 2 (.live [4, 6] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [4, 6] (by decide +kernel)
theorem p021p102q1n8d3m6u5_4 : value p021 p102 1 8 3 (.live [5, 4] 6) = 759 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 5), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_6 (join p021p102q1n9d2m5u1_6 (join p021p102q1n9d2m5u2_6 (join p021p102q1n9d2m5u3_6 (join p021p102q1n9d2m5u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m3u4_5 : value p021 p102 1 7 4 (.live [4, 5] 3) = 7689 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u5_4 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u5_4 : value p021 p102 1 9 2 (.live [5, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [5, 4] (by decide +kernel)
theorem p021p102q1n9d2m5u6_4 : value p021 p102 1 9 2 (.live [6, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [6, 4] (by decide +kernel)
theorem p021p102q1n8d3m6u4_6 : value p021 p102 1 8 3 (.live [4, 6] 6) = 495 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_5 (join p021p102q1n9d2m4u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m5u5_4 (join p021p102q1n9d2m5u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u5_4 : value p021 p102 1 7 4 (.live [5, 4] 3) = 5885 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_6 (join p021p102q1n8d3m6u1_6 (join p021p102q1n8d3m6u2_6 (join p021p102q1n8d3m6u3_6 (join p021p102q1n8d3m6u4_6 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u7_4 : value p021 p102 1 9 2 (.live [7, 4] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [7, 4] (by decide +kernel)
theorem p021p102q1n8d3m6u4_7 : value p021 p102 1 8 3 (.live [4, 7] 6) = 550 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_5 (join p021p102q1n9d2m4u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m5u5_4 (join p021p102q1n9d2m5u6_4 (join p021p102q1n9d2m5u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m3u6_4 : value p021 p102 1 7 4 (.live [6, 4] 3) = 6270 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_7 (join p021p102q1n8d3m6u1_7 (join p021p102q1n8d3m6u2_7 (join p021p102q1n8d3m6u3_7 (join p021p102q1n8d3m6u4_7 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m5u4_0 : value p021 p102 1 6 5 (.live [4, 0] 5) = 44605 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_5 (join p021p102q1n7d4m3u1_5 (join p021p102q1n7d4m3u2_5 (join p021p102q1n7d4m3u3_5 (join p021p102q1n7d4m3u4_5 (join p021p102q1n7d4m3u5_4 (join p021p102q1n7d4m3u6_4 doneSum)))))))
theorem p021p102q1n6d5m4u5_0 : value p021 p102 1 6 5 (.live [5, 0] 4) = 3935 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m1u0_6 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n5d6m6u0_4 : value p021 p102 1 5 6 (.live [0, 4] 6) = 196940 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n6d5m4u0_1 (join p021p102q1n6d5m5u1_0 (join p021p102q1n6d5m5u2_0 (join p021p102q1n6d5m5u3_0 (join p021p102q1n6d5m5u4_0 (join p021p102q1n6d5m4u5_0 doneSum))))))
theorem p021p102q1n4d7m3u3_0 : value p021 p102 1 4 7 (.live [3, 0] 3) = 1527500 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n5d6m6u0_4 (join (full p021 p102 1 5 6) (join (full p021 p102 1 5 6) (join (full p021 p102 1 5 6) (join (full p021 p102 1 5 6) doneSum)))))
theorem p021p102q1n3d8m1u0_2 : value p021 p102 1 3 8 (.live [0, 2] 1) = 3728731 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n4d7m3u0_1 (join p021p102q1n4d7m2u1_0 (join p021p102q1n4d7m2u2_0 (join p021p102q1n4d7m3u3_0 doneSum))))
theorem p021p102p021q1r8 : (dpRun 3 p021 p102 p021 8).2 = 3728731 := by
  exact high_end p021 p102 p021 8 (u := [0, 2]) (by decide) (by decide +kernel) p021p102q1n3d8m1u0_2
theorem p021p012q1n6d2m1u0_1 : value p021 p012 1 6 2 (.live [0, 1] 1) = 56 :=
  forced_value p021 p012 1 6 2 1 [0, 1] (by decide +kernel)
theorem p021p012q1n5d3m4u0_1 : value p021 p012 1 5 3 (.live [0, 1] 4) = 56 := by
  refine node p021 p012 (states := [(.live [0, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m1u0_1 (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) doneSum))))))
theorem p021p012q1n6d2m1u0_2 : value p021 p012 1 6 2 (.live [0, 2] 1) = 56 :=
  forced_value p021 p012 1 6 2 1 [0, 2] (by decide +kernel)
theorem p021p012q1n5d3m4u1_0 : value p021 p012 1 5 3 (.live [1, 0] 4) = 56 := by
  refine node p021 p012 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m1u0_2 (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) doneSum))))))
theorem p021p012q1n6d2m1u0_3 : value p021 p012 1 6 2 (.live [0, 3] 1) = 56 :=
  forced_value p021 p012 1 6 2 1 [0, 3] (by decide +kernel)
theorem p021p012q1n5d3m4u2_0 : value p021 p012 1 5 3 (.live [2, 0] 4) = 56 := by
  refine node p021 p012 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m1u0_3 (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) doneSum))))))
theorem p021p012q1n6d2m1u0_4 : value p021 p012 1 6 2 (.live [0, 4] 1) = 56 :=
  forced_value p021 p012 1 6 2 1 [0, 4] (by decide +kernel)
theorem p021p012q1n5d3m4u3_0 : value p021 p012 1 5 3 (.live [3, 0] 4) = 56 := by
  refine node p021 p012 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m1u0_4 (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) doneSum))))))
theorem p021p012q1n6d2m1u0_5 : value p021 p012 1 6 2 (.live [0, 5] 1) = 56 :=
  forced_value p021 p012 1 6 2 1 [0, 5] (by decide +kernel)
theorem p021p012q1n5d3m4u4_0 : value p021 p012 1 5 3 (.live [4, 0] 4) = 56 := by
  refine node p021 p012 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m1u0_5 (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) (join (dead p021 p012 1 6 2) doneSum))))))
theorem p021p012q1n4d4m2u0_1 : value p021 p012 1 4 4 (.live [0, 1] 2) = 280 := by
  refine node p021 p012 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q1n5d3m4u0_1 (join p021p012q1n5d3m4u1_0 (join p021p012q1n5d3m4u2_0 (join p021p012q1n5d3m4u3_0 (join p021p012q1n5d3m4u4_0 doneSum)))))
theorem p021p012q1n6d2m5u0_1 : value p021 p012 1 6 2 (.live [0, 1] 5) = 56 :=
  forced_value p021 p012 1 6 2 5 [0, 1] (by decide +kernel)
theorem p021p012q1n7d1m1u0_2 : value p021 p012 1 7 1 (.live [0, 2] 1) = 8 :=
  forced_value p021 p012 1 7 1 1 [0, 2] (by decide +kernel)
theorem p021p012q1n6d2m4u1_0 : value p021 p012 1 6 2 (.live [1, 0] 4) = 8 := by
  refine node p021 p012 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n7d1m1u0_2 (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) doneSum)))))))
theorem p021p012q1n7d1m1u0_3 : value p021 p012 1 7 1 (.live [0, 3] 1) = 8 :=
  forced_value p021 p012 1 7 1 1 [0, 3] (by decide +kernel)
theorem p021p012q1n6d2m4u2_0 : value p021 p012 1 6 2 (.live [2, 0] 4) = 8 := by
  refine node p021 p012 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n7d1m1u0_3 (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) doneSum)))))))
theorem p021p012q1n7d1m1u0_4 : value p021 p012 1 7 1 (.live [0, 4] 1) = 8 :=
  forced_value p021 p012 1 7 1 1 [0, 4] (by decide +kernel)
theorem p021p012q1n6d2m4u3_0 : value p021 p012 1 6 2 (.live [3, 0] 4) = 8 := by
  refine node p021 p012 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n7d1m1u0_4 (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) doneSum)))))))
theorem p021p012q1n7d1m1u0_5 : value p021 p012 1 7 1 (.live [0, 5] 1) = 8 :=
  forced_value p021 p012 1 7 1 1 [0, 5] (by decide +kernel)
theorem p021p012q1n6d2m4u4_0 : value p021 p012 1 6 2 (.live [4, 0] 4) = 8 := by
  refine node p021 p012 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n7d1m1u0_5 (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) doneSum)))))))
theorem p021p012q1n7d1m1u0_6 : value p021 p012 1 7 1 (.live [0, 6] 1) = 8 :=
  forced_value p021 p012 1 7 1 1 [0, 6] (by decide +kernel)
theorem p021p012q1n6d2m4u5_0 : value p021 p012 1 6 2 (.live [5, 0] 4) = 8 := by
  refine node p021 p012 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q1n7d1m1u0_6 (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) (join (dead p021 p012 1 7 1) doneSum)))))))
theorem p021p012q1n5d3m6u0_2 : value p021 p012 1 5 3 (.live [0, 2] 6) = 96 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m5u0_1 (join p021p012q1n6d2m4u1_0 (join p021p012q1n6d2m4u2_0 (join p021p012q1n6d2m4u3_0 (join p021p012q1n6d2m4u4_0 (join p021p012q1n6d2m4u5_0 doneSum))))))
theorem p021p012q1n4d4m3u1_0 : value p021 p012 1 4 4 (.live [1, 0] 3) = 1440 := by
  refine node p021 p012 (states := [(.live [0, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q1n5d3m6u0_2 (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) doneSum)))))
theorem p021p012q1n5d3m6u0_3 : value p021 p012 1 5 3 (.live [0, 3] 6) = 96 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m5u0_1 (join p021p012q1n6d2m4u1_0 (join p021p012q1n6d2m4u2_0 (join p021p012q1n6d2m4u3_0 (join p021p012q1n6d2m4u4_0 (join p021p012q1n6d2m4u5_0 doneSum))))))
theorem p021p012q1n4d4m3u2_0 : value p021 p012 1 4 4 (.live [2, 0] 3) = 1440 := by
  refine node p021 p012 (states := [(.live [0, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q1n5d3m6u0_3 (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) doneSum)))))
theorem p021p012q1n5d3m6u0_4 : value p021 p012 1 5 3 (.live [0, 4] 6) = 96 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q1n6d2m5u0_1 (join p021p012q1n6d2m4u1_0 (join p021p012q1n6d2m4u2_0 (join p021p012q1n6d2m4u3_0 (join p021p012q1n6d2m4u4_0 (join p021p012q1n6d2m4u5_0 doneSum))))))
theorem p021p012q1n4d4m3u3_0 : value p021 p012 1 4 4 (.live [3, 0] 3) = 1440 := by
  refine node p021 p012 (states := [(.live [0, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q1n5d3m6u0_4 (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) (join (full p021 p012 1 5 3) doneSum)))))
theorem p021p012q1n3d5m1u0_1 : value p021 p012 1 3 5 (.live [0, 1] 1) = 4600 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q1n4d4m2u0_1 (join p021p012q1n4d4m3u1_0 (join p021p012q1n4d4m3u2_0 (join p021p012q1n4d4m3u3_0 doneSum))))
theorem p021p012p012q1r5 : (dpRun 3 p021 p012 p012 5).2 = 4600 := by
  exact high_end p021 p012 p012 5 (u := [0, 1]) (by decide) (by decide +kernel) p021p012q1n3d5m1u0_1
theorem p021p102q0n10d1m2u0_2 : value p021 p102 0 10 1 (.live [0, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 2] (by decide +kernel)
theorem p021p102q0n10d1m3u1_2 : value p021 p102 0 10 1 (.live [1, 2] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_1 : value p021 p102 0 10 1 (.live [2, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_1 : value p021 p102 0 10 1 (.live [3, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_1 : value p021 p102 0 10 1 (.live [4, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_1 : value p021 p102 0 10 1 (.live [5, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_1 : value p021 p102 0 10 1 (.live [6, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_1 : value p021 p102 0 10 1 (.live [7, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_1 : value p021 p102 0 10 1 (.live [8, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_1 : value p021 p102 0 10 1 (.live [9, 1] 3) = 9 := by
  decide +kernel
theorem p021p102q0n9d2m1u1_0 : value p021 p102 0 9 2 (.live [1, 0] 1) = 82 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u0_1 : value p021 p102 0 8 3 (.live [0, 1] 4) = 82 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m3u0_1 : value p021 p102 0 10 1 (.live [0, 1] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m2u1_0 : value p021 p102 0 10 1 (.live [1, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 0] (by decide +kernel)
theorem p021p102q0n10d1m2u2_0 : value p021 p102 0 10 1 (.live [2, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 0] (by decide +kernel)
theorem p021p102q0n10d1m3u3_0 : value p021 p102 0 10 1 (.live [3, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_0 : value p021 p102 0 10 1 (.live [4, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_0 : value p021 p102 0 10 1 (.live [5, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_0 : value p021 p102 0 10 1 (.live [6, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_0 : value p021 p102 0 10 1 (.live [7, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_0 : value p021 p102 0 10 1 (.live [8, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_0 : value p021 p102 0 10 1 (.live [9, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n9d2m1u0_2 : value p021 p102 0 9 2 (.live [0, 2] 1) = 80 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u1_0 : value p021 p102 0 8 3 (.live [1, 0] 4) = 80 := by
  refine node p021 p102 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_2 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u3_0 : value p021 p102 0 10 1 (.live [3, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 0] (by decide +kernel)
theorem p021p102q0n9d2m1u0_3 : value p021 p102 0 9 2 (.live [0, 3] 1) = 70 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u2_0 : value p021 p102 0 8 3 (.live [2, 0] 4) = 70 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_3 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u4_0 : value p021 p102 0 10 1 (.live [4, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 0] (by decide +kernel)
end Races.Cert
