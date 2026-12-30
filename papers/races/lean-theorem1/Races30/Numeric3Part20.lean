import Races30.Numeric3Part19
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p120q1n9d1m1u5_4 : value p102 p120 1 9 1 (.live [5, 4] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [5, 4] (by decide +kernel)
theorem p102p120q1n8d2m4u4_5 : value p102 p120 1 8 2 (.live [4, 5] 4) = 10 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u5_4 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n8d2m4u5_4 : value p102 p120 1 8 2 (.live [5, 4] 4) = 10 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u5_6 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n8d2m4u6_4 : value p102 p120 1 8 2 (.live [6, 4] 4) = 20 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7] 1), (.live [6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u5_7 (join p102p120q1n9d1m1u6_7 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n8d2m4u7_4 : value p102 p120 1 8 2 (.live [7, 4] 4) = 30 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 8] 1), (.live [6, 8] 1), (.live [7, 8] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u5_8 (join p102p120q1n9d1m1u6_8 (join p102p120q1n9d1m1u7_8 (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n7d3m2u4_3 : value p102 p120 1 7 3 (.live [4, 3] 2) = 210 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m4u0_5 (join p102p120q1n8d2m4u1_5 (join p102p120q1n8d2m4u2_5 (join p102p120q1n8d2m4u3_5 (join p102p120q1n8d2m4u4_5 (join p102p120q1n8d2m4u5_4 (join p102p120q1n8d2m4u6_4 (join p102p120q1n8d2m4u7_4 doneSum))))))))
theorem p102p120q1n6d4m1u3_4 : value p102 p120 1 6 4 (.live [3, 4] 1) = 3816 := by
  refine node p102 p120 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_4 (join p102p120q1n7d3m3u1_4 (join p102p120q1n7d3m3u2_4 (join p102p120q1n7d3m3u3_4 (join p102p120q1n7d3m2u4_3 (join p102p120q1n7d3m3u5_3 (join p102p120q1n7d3m3u6_3 doneSum)))))))
theorem p102p120q1n5d5m4u3_2 : value p102 p120 1 5 5 (.live [3, 2] 4) = 3816 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, (.live [3, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 6 4) (join (dead p102 p120 1 6 4) (join (dead p102 p120 1 6 4) (join p102p120q1n6d4m1u3_4 (join (dead p102 p120 1 6 4) (join (dead p102 p120 1 6 4) doneSum))))))
theorem p102p120q1n9d1m1u6_0 : value p102 p120 1 9 1 (.live [6, 0] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 0] (by decide +kernel)
theorem p102p120q1n8d2m4u0_6 : value p102 p120 1 8 2 (.live [0, 6] 4) = 60 := by
  refine node p102 p120 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u1_0 (join p102p120q1n9d1m1u2_0 (join p102p120q1n9d1m1u3_0 (join p102p120q1n9d1m1u4_0 (join p102p120q1n9d1m1u5_0 (join p102p120q1n9d1m1u6_0 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n9d1m1u6_1 : value p102 p120 1 9 1 (.live [6, 1] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 1] (by decide +kernel)
theorem p102p120q1n8d2m4u1_6 : value p102 p120 1 8 2 (.live [1, 6] 4) = 50 := by
  refine node p102 p120 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u2_1 (join p102p120q1n9d1m1u3_1 (join p102p120q1n9d1m1u4_1 (join p102p120q1n9d1m1u5_1 (join p102p120q1n9d1m1u6_1 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n9d1m1u6_2 : value p102 p120 1 9 1 (.live [6, 2] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 2] (by decide +kernel)
theorem p102p120q1n8d2m4u2_6 : value p102 p120 1 8 2 (.live [2, 6] 4) = 40 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u3_2 (join p102p120q1n9d1m1u4_2 (join p102p120q1n9d1m1u5_2 (join p102p120q1n9d1m1u6_2 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n9d1m1u6_3 : value p102 p120 1 9 1 (.live [6, 3] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 3] (by decide +kernel)
theorem p102p120q1n8d2m4u3_6 : value p102 p120 1 8 2 (.live [3, 6] 4) = 30 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u4_3 (join p102p120q1n9d1m1u5_3 (join p102p120q1n9d1m1u6_3 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n9d1m1u6_4 : value p102 p120 1 9 1 (.live [6, 4] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 4] (by decide +kernel)
theorem p102p120q1n8d2m4u4_6 : value p102 p120 1 8 2 (.live [4, 6] 4) = 20 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u5_4 (join p102p120q1n9d1m1u6_4 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n9d1m1u6_5 : value p102 p120 1 9 1 (.live [6, 5] 1) = 10 :=
  forced_value p102 p120 1 9 1 1 [6, 5] (by decide +kernel)
theorem p102p120q1n8d2m4u5_6 : value p102 p120 1 8 2 (.live [5, 6] 4) = 10 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u6_5 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n8d2m4u6_5 : value p102 p120 1 8 2 (.live [6, 5] 4) = 10 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u6_7 (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n8d2m4u7_5 : value p102 p120 1 8 2 (.live [7, 5] 4) = 20 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 8] 1), (.live [7, 8] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join (dead p102 p120 1 9 1) (join p102p120q1n9d1m1u6_8 (join p102p120q1n9d1m1u7_8 (join (dead p102 p120 1 9 1) doneSum)))))))))
theorem p102p120q1n7d3m2u5_3 : value p102 p120 1 7 3 (.live [5, 3] 2) = 240 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m4u0_6 (join p102p120q1n8d2m4u1_6 (join p102p120q1n8d2m4u2_6 (join p102p120q1n8d2m4u3_6 (join p102p120q1n8d2m4u4_6 (join p102p120q1n8d2m4u5_6 (join p102p120q1n8d2m4u6_5 (join p102p120q1n8d2m4u7_5 doneSum))))))))
theorem p102p120q1n6d4m1u3_5 : value p102 p120 1 6 4 (.live [3, 5] 1) = 3438 := by
  refine node p102 p120 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_4 (join p102p120q1n7d3m3u1_4 (join p102p120q1n7d3m3u2_4 (join p102p120q1n7d3m3u3_4 (join p102p120q1n7d3m2u4_3 (join p102p120q1n7d3m2u5_3 (join p102p120q1n7d3m3u6_3 doneSum)))))))
theorem p102p120q1n9d1m5u1_6 : value p102 p120 1 9 1 (.live [1, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [1, 6] (by decide +kernel)
theorem p102p120q1n9d1m5u2_6 : value p102 p120 1 9 1 (.live [2, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [2, 6] (by decide +kernel)
theorem p102p120q1n9d1m5u3_6 : value p102 p120 1 9 1 (.live [3, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [3, 6] (by decide +kernel)
theorem p102p120q1n9d1m5u4_6 : value p102 p120 1 9 1 (.live [4, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [4, 6] (by decide +kernel)
theorem p102p120q1n9d1m5u5_6 : value p102 p120 1 9 1 (.live [5, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [5, 6] (by decide +kernel)
theorem p102p120q1n8d2m6u5_0 : value p102 p120 1 8 2 (.live [5, 0] 6) = 62 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 5), (.live [5, 6] 5), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m5u1_6 (join p102p120q1n9d1m5u2_6 (join p102p120q1n9d1m5u3_6 (join p102p120q1n9d1m5u4_6 (join p102p120q1n9d1m5u5_6 (join p102p120q1n9d1m4u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u0_5 : value p102 p120 1 7 3 (.live [0, 5] 3) = 520 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u1_0 (join p102p120q1n8d2m6u2_0 (join p102p120q1n8d2m6u3_0 (join p102p120q1n8d2m6u4_0 (join p102p120q1n8d2m6u5_0 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n8d2m6u5_1 : value p102 p120 1 8 2 (.live [5, 1] 6) = 57 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 5), (.live [5, 6] 5), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m5u2_6 (join p102p120q1n9d1m5u3_6 (join p102p120q1n9d1m5u4_6 (join p102p120q1n9d1m5u5_6 (join p102p120q1n9d1m4u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u1_5 : value p102 p120 1 7 3 (.live [1, 5] 3) = 544 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_1 (join p102p120q1n8d2m6u3_1 (join p102p120q1n8d2m6u4_1 (join p102p120q1n8d2m6u5_1 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n8d2m6u5_2 : value p102 p120 1 8 2 (.live [5, 2] 6) = 51 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 5), (.live [4, 6] 5), (.live [5, 6] 5), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m4u2_6 (join p102p120q1n9d1m5u3_6 (join p102p120q1n9d1m5u4_6 (join p102p120q1n9d1m5u5_6 (join p102p120q1n9d1m4u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u2_5 : value p102 p120 1 7 3 (.live [2, 5] 3) = 577 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u3_2 (join p102p120q1n8d2m6u4_2 (join p102p120q1n8d2m6u5_2 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n8d2m6u5_3 : value p102 p120 1 8 2 (.live [5, 3] 6) = 44 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 5), (.live [5, 6] 5), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m4u2_6 (join p102p120q1n9d1m4u3_6 (join p102p120q1n9d1m5u4_6 (join p102p120q1n9d1m5u5_6 (join p102p120q1n9d1m4u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u3_5 : value p102 p120 1 7 3 (.live [3, 5] 3) = 618 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u4_3 (join p102p120q1n8d2m6u5_3 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n8d2m6u5_4 : value p102 p120 1 8 2 (.live [5, 4] 6) = 36 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 5), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m4u2_6 (join p102p120q1n9d1m4u3_6 (join p102p120q1n9d1m4u4_6 (join p102p120q1n9d1m5u5_6 (join p102p120q1n9d1m4u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u4_5 : value p102 p120 1 7 3 (.live [4, 5] 3) = 666 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u5_4 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n7d3m2u5_4 : value p102 p120 1 7 3 (.live [5, 4] 2) = 240 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m4u0_6 (join p102p120q1n8d2m4u1_6 (join p102p120q1n8d2m4u2_6 (join p102p120q1n8d2m4u3_6 (join p102p120q1n8d2m4u4_6 (join p102p120q1n8d2m4u5_6 (join p102p120q1n8d2m4u6_5 (join p102p120q1n8d2m4u7_5 doneSum))))))))
theorem p102p120q1n7d3m3u6_4 : value p102 p120 1 7 3 (.live [6, 4] 3) = 624 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, .full, (.live [5, 7] 6), (.live [6, 7] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u5_7 (join p102p120q1n8d2m6u6_7 (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n6d4m1u4_5 : value p102 p120 1 6 4 (.live [4, 5] 1) = 3789 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_5 (join p102p120q1n7d3m3u1_5 (join p102p120q1n7d3m3u2_5 (join p102p120q1n7d3m3u3_5 (join p102p120q1n7d3m3u4_5 (join p102p120q1n7d3m2u5_4 (join p102p120q1n7d3m3u6_4 doneSum)))))))
theorem p102p120q1n5d5m4u4_2 : value p102 p120 1 5 5 (.live [4, 2] 4) = 7227 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, (.live [3, 5] 1), (.live [4, 5] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 6 4) (join (dead p102 p120 1 6 4) (join (dead p102 p120 1 6 4) (join p102p120q1n6d4m1u3_5 (join p102p120q1n6d4m1u4_5 (join (dead p102 p120 1 6 4) doneSum))))))
theorem p102p120q1n4d6m2u2_1 : value p102 p120 1 4 6 (.live [2, 1] 2) = 32355 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n5d5m4u0_3 (join p102p120q1n5d5m4u1_3 (join p102p120q1n5d5m4u2_3 (join p102p120q1n5d5m4u3_2 (join p102p120q1n5d5m4u4_2 doneSum)))))
theorem p102p120q1n7d3m1u3_2 : value p102 p120 1 7 3 (.live [3, 2] 1) = 655 := by
  refine node p102 p120 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 2), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_4 (join p102p120q1n8d2m3u1_4 (join p102p120q1n8d2m3u2_4 (join p102p120q1n8d2m2u3_4 (join p102p120q1n8d2m3u4_3 (join p102p120q1n8d2m3u5_3 (join p102p120q1n8d2m3u6_3 (join p102p120q1n8d2m3u7_3 doneSum))))))))
theorem p102p120q1n6d4m4u2_3 : value p102 p120 1 6 4 (.live [2, 3] 4) = 655 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u3_2 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n6d4m5u3_2 : value p102 p120 1 6 4 (.live [3, 2] 5) = 4270 := by
  refine node p102 p120 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_4 (join p102p120q1n7d3m3u1_4 (join p102p120q1n7d3m3u2_4 (join p102p120q1n7d3m3u3_4 (join p102p120q1n7d3m3u4_3 (join p102p120q1n7d3m3u5_3 (join p102p120q1n7d3m3u6_3 doneSum)))))))
theorem p102p120q1n7d3m3u5_4 : value p102 p120 1 7 3 (.live [5, 4] 3) = 666 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, .full, (.live [5, 6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u5_6 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n6d4m5u4_2 : value p102 p120 1 6 4 (.live [4, 2] 5) = 4215 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_5 (join p102p120q1n7d3m3u1_5 (join p102p120q1n7d3m3u2_5 (join p102p120q1n7d3m3u3_5 (join p102p120q1n7d3m3u4_5 (join p102p120q1n7d3m3u5_4 (join p102p120q1n7d3m3u6_4 doneSum)))))))
theorem p102p120q1n5d5m6u2_4 : value p102 p120 1 5 5 (.live [2, 4] 6) = 13973 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n6d4m4u0_3 (join p102p120q1n6d4m4u1_3 (join p102p120q1n6d4m4u2_3 (join p102p120q1n6d4m5u3_2 (join p102p120q1n6d4m5u4_2 (join p102p120q1n6d4m4u5_2 doneSum))))))
theorem p102p120q1n8d2m2u1_5 : value p102 p120 1 8 2 (.live [1, 5] 2) = 31 := by
  refine node p102 p120 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_2 (join p102p120q1n9d1m4u1_2 (join p102p120q1n9d1m4u2_1 (join p102p120q1n9d1m4u3_1 (join p102p120q1n9d1m4u4_1 (join p102p120q1n9d1m4u5_1 (join p102p120q1n9d1m4u6_1 (join p102p120q1n9d1m4u7_1 (join p102p120q1n9d1m4u8_1 doneSum)))))))))
theorem p102p120q1n8d2m2u2_5 : value p102 p120 1 8 2 (.live [2, 5] 2) = 27 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m4u3_2 (join p102p120q1n9d1m4u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n8d2m2u3_5 : value p102 p120 1 8 2 (.live [3, 5] 2) = 25 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m4u4_3 (join p102p120q1n9d1m4u5_3 (join p102p120q1n9d1m4u6_3 (join p102p120q1n9d1m4u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n8d2m2u4_5 : value p102 p120 1 8 2 (.live [4, 5] 2) = 25 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m4u5_4 (join p102p120q1n9d1m4u6_4 (join p102p120q1n9d1m4u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n8d2m3u5_4 : value p102 p120 1 8 2 (.live [5, 4] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [5, 4] (by decide +kernel)
theorem p102p120q1n7d3m1u4_0 : value p102 p120 1 7 3 (.live [4, 0] 1) = 468 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 2), (.live [2, 5] 2), (.live [3, 5] 2), (.live [4, 5] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_5 (join p102p120q1n8d2m2u1_5 (join p102p120q1n8d2m2u2_5 (join p102p120q1n8d2m2u3_5 (join p102p120q1n8d2m2u4_5 (join p102p120q1n8d2m3u5_4 (join p102p120q1n8d2m3u6_4 (join p102p120q1n8d2m3u7_4 doneSum))))))))
theorem p102p120q1n6d4m4u0_4 : value p102 p120 1 6 4 (.live [0, 4] 4) = 2260 := by
  refine node p102 p120 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u1_0 (join p102p120q1n7d3m1u2_0 (join p102p120q1n7d3m1u3_0 (join p102p120q1n7d3m1u4_0 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n7d3m1u4_1 : value p102 p120 1 7 3 (.live [4, 1] 1) = 527 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 2), (.live [3, 5] 2), (.live [4, 5] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_5 (join p102p120q1n8d2m3u1_5 (join p102p120q1n8d2m2u2_5 (join p102p120q1n8d2m2u3_5 (join p102p120q1n8d2m2u4_5 (join p102p120q1n8d2m3u5_4 (join p102p120q1n8d2m3u6_4 (join p102p120q1n8d2m3u7_4 doneSum))))))))
theorem p102p120q1n6d4m4u1_4 : value p102 p120 1 6 4 (.live [1, 4] 4) = 1776 := by
  refine node p102 p120 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u2_1 (join p102p120q1n7d3m1u3_1 (join p102p120q1n7d3m1u4_1 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n7d3m1u4_2 : value p102 p120 1 7 3 (.live [4, 2] 1) = 590 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 2), (.live [4, 5] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_5 (join p102p120q1n8d2m3u1_5 (join p102p120q1n8d2m3u2_5 (join p102p120q1n8d2m2u3_5 (join p102p120q1n8d2m2u4_5 (join p102p120q1n8d2m3u5_4 (join p102p120q1n8d2m3u6_4 (join p102p120q1n8d2m3u7_4 doneSum))))))))
theorem p102p120q1n6d4m4u2_4 : value p102 p120 1 6 4 (.live [2, 4] 4) = 1245 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u3_2 (join p102p120q1n7d3m1u4_2 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n7d3m1u4_3 : value p102 p120 1 7 3 (.live [4, 3] 1) = 655 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_5 (join p102p120q1n8d2m3u1_5 (join p102p120q1n8d2m3u2_5 (join p102p120q1n8d2m3u3_5 (join p102p120q1n8d2m2u4_5 (join p102p120q1n8d2m3u5_4 (join p102p120q1n8d2m3u6_4 (join p102p120q1n8d2m3u7_4 doneSum))))))))
theorem p102p120q1n6d4m4u3_4 : value p102 p120 1 6 4 (.live [3, 4] 4) = 655 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u4_3 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n6d4m5u4_3 : value p102 p120 1 6 4 (.live [4, 3] 5) = 4215 := by
  refine node p102 p120 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_5 (join p102p120q1n7d3m3u1_5 (join p102p120q1n7d3m3u2_5 (join p102p120q1n7d3m3u3_5 (join p102p120q1n7d3m3u4_5 (join p102p120q1n7d3m3u5_4 (join p102p120q1n7d3m3u6_4 doneSum)))))))
theorem p102p120q1n6d4m4u5_3 : value p102 p120 1 6 4 (.live [5, 3] 4) = 1259 := by
  refine node p102 p120 (states := [.dead, .dead, .dead, .dead, (.live [4, 6] 1), (.live [5, 6] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u4_6 (join p102p120q1n7d3m1u5_6 (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n5d5m6u3_4 : value p102 p120 1 5 5 (.live [3, 4] 6) = 11410 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n6d4m4u0_4 (join p102p120q1n6d4m4u1_4 (join p102p120q1n6d4m4u2_4 (join p102p120q1n6d4m4u3_4 (join p102p120q1n6d4m5u4_3 (join p102p120q1n6d4m4u5_3 doneSum))))))
theorem p102p120q1n4d6m3u3_1 : value p102 p120 1 4 6 (.live [3, 1] 3) = 116103 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 4] 6), (.live [3, 4] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 5 5) (join (full p102 p120 1 5 5) (join p102p120q1n5d5m6u2_4 (join p102p120q1n5d5m6u3_4 (join (full p102 p120 1 5 5) doneSum)))))
theorem p102p120q1n3d7m1u1_2 : value p102 p120 1 3 7 (.live [1, 2] 1) = 396528 := by
  refine node p102 p120 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n4d6m3u0_2 (join p102p120q1n4d6m3u1_2 (join p102p120q1n4d6m2u2_1 (join p102p120q1n4d6m3u3_1 doneSum))))
theorem p102p120p120q1r7 : (dpRun 3 p102 p120 p120 7).2 = 396528 := by
  exact high_end p102 p120 p120 7 (u := [1, 2]) (by decide) (by decide +kernel) p102p120q1n3d7m1u1_2
theorem p102p120q0n9d1m6u1_0 : value p102 p120 0 9 1 (.live [1, 0] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [1, 0] (by decide +kernel)
theorem p102p120q0n9d1m6u2_0 : value p102 p120 0 9 1 (.live [2, 0] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 0] (by decide +kernel)
theorem p102p120q0n8d2m3u0_2 : value p102 p120 0 8 2 (.live [0, 2] 3) = 70 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u1_0 (join p102p120q0n9d1m6u2_0 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m2u1_2 : value p102 p120 0 8 2 (.live [1, 2] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [1, 2] (by decide +kernel)
theorem p102p120q0n9d1m6u2_3 : value p102 p120 0 9 1 (.live [2, 3] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 3] (by decide +kernel)
theorem p102p120q0n8d2m3u2_1 : value p102 p120 0 8 2 (.live [2, 1] 3) = 80 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 3] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_3 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u2_4 : value p102 p120 0 9 1 (.live [2, 4] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 4] (by decide +kernel)
theorem p102p120q0n9d1m6u3_4 : value p102 p120 0 9 1 (.live [3, 4] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 4] (by decide +kernel)
theorem p102p120q0n8d2m3u3_1 : value p102 p120 0 8 2 (.live [3, 1] 3) = 70 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 4] 6), (.live [3, 4] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_4 (join p102p120q0n9d1m6u3_4 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u2_5 : value p102 p120 0 9 1 (.live [2, 5] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 5] (by decide +kernel)
theorem p102p120q0n9d1m6u3_5 : value p102 p120 0 9 1 (.live [3, 5] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 5] (by decide +kernel)
theorem p102p120q0n9d1m6u4_5 : value p102 p120 0 9 1 (.live [4, 5] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 5] (by decide +kernel)
theorem p102p120q0n8d2m3u4_1 : value p102 p120 0 8 2 (.live [4, 1] 3) = 60 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_5 (join p102p120q0n9d1m6u3_5 (join p102p120q0n9d1m6u4_5 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u2_6 : value p102 p120 0 9 1 (.live [2, 6] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 6] (by decide +kernel)
theorem p102p120q0n9d1m6u3_6 : value p102 p120 0 9 1 (.live [3, 6] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 6] (by decide +kernel)
theorem p102p120q0n9d1m6u4_6 : value p102 p120 0 9 1 (.live [4, 6] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 6] (by decide +kernel)
theorem p102p120q0n9d1m6u5_6 : value p102 p120 0 9 1 (.live [5, 6] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [5, 6] (by decide +kernel)
theorem p102p120q0n8d2m3u5_1 : value p102 p120 0 8 2 (.live [5, 1] 3) = 50 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), (.live [5, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_6 (join p102p120q0n9d1m6u3_6 (join p102p120q0n9d1m6u4_6 (join p102p120q0n9d1m6u5_6 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u2_7 : value p102 p120 0 9 1 (.live [2, 7] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 7] (by decide +kernel)
theorem p102p120q0n9d1m6u3_7 : value p102 p120 0 9 1 (.live [3, 7] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 7] (by decide +kernel)
theorem p102p120q0n9d1m6u4_7 : value p102 p120 0 9 1 (.live [4, 7] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 7] (by decide +kernel)
theorem p102p120q0n9d1m6u5_7 : value p102 p120 0 9 1 (.live [5, 7] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [5, 7] (by decide +kernel)
theorem p102p120q0n9d1m6u6_7 : value p102 p120 0 9 1 (.live [6, 7] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [6, 7] (by decide +kernel)
theorem p102p120q0n8d2m3u6_1 : value p102 p120 0 8 2 (.live [6, 1] 3) = 40 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), (.live [5, 7] 6), (.live [6, 7] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_7 (join p102p120q0n9d1m6u3_7 (join p102p120q0n9d1m6u4_7 (join p102p120q0n9d1m6u5_7 (join p102p120q0n9d1m6u6_7 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u2_8 : value p102 p120 0 9 1 (.live [2, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 8] (by decide +kernel)
theorem p102p120q0n9d1m6u3_8 : value p102 p120 0 9 1 (.live [3, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 8] (by decide +kernel)
theorem p102p120q0n9d1m6u4_8 : value p102 p120 0 9 1 (.live [4, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 8] (by decide +kernel)
theorem p102p120q0n9d1m6u5_8 : value p102 p120 0 9 1 (.live [5, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [5, 8] (by decide +kernel)
theorem p102p120q0n9d1m6u6_8 : value p102 p120 0 9 1 (.live [6, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [6, 8] (by decide +kernel)
theorem p102p120q0n9d1m6u7_8 : value p102 p120 0 9 1 (.live [7, 8] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [7, 8] (by decide +kernel)
theorem p102p120q0n8d2m3u7_1 : value p102 p120 0 8 2 (.live [7, 1] 3) = 30 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 8] 6), (.live [3, 8] 6), (.live [4, 8] 6), (.live [5, 8] 6), (.live [6, 8] 6), (.live [7, 8] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_8 (join p102p120q0n9d1m6u3_8 (join p102p120q0n9d1m6u4_8 (join p102p120q0n9d1m6u5_8 (join p102p120q0n9d1m6u6_8 (join p102p120q0n9d1m6u7_8 (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n7d3m1u1_0 : value p102 p120 0 7 3 (.live [1, 0] 1) = 400 := by
  refine node p102 p120 (states := [(.live [0, 2] 3), (.live [1, 2] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p120q0n8d2m3u0_2 (join p102p120q0n8d2m2u1_2 (join p102p120q0n8d2m3u2_1 (join p102p120q0n8d2m3u3_1 (join p102p120q0n8d2m3u4_1 (join p102p120q0n8d2m3u5_1 (join p102p120q0n8d2m3u6_1 (join p102p120q0n8d2m3u7_1 doneSum))))))))
theorem p102p120q0n9d1m6u3_0 : value p102 p120 0 9 1 (.live [3, 0] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 0] (by decide +kernel)
theorem p102p120q0n8d2m3u0_3 : value p102 p120 0 8 2 (.live [0, 3] 3) = 60 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u1_0 (join p102p120q0n9d1m6u2_0 (join p102p120q0n9d1m6u3_0 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m2u1_3 : value p102 p120 0 8 2 (.live [1, 3] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [1, 3] (by decide +kernel)
theorem p102p120q0n8d2m2u2_3 : value p102 p120 0 8 2 (.live [2, 3] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [2, 3] (by decide +kernel)
theorem p102p120q0n8d2m3u3_2 : value p102 p120 0 8 2 (.live [3, 2] 3) = 80 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 4] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_4 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u4_2 : value p102 p120 0 8 2 (.live [4, 2] 3) = 70 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 5] 6), (.live [4, 5] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_5 (join p102p120q0n9d1m6u4_5 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u5_2 : value p102 p120 0 8 2 (.live [5, 2] 3) = 60 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 6] 6), (.live [4, 6] 6), (.live [5, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_6 (join p102p120q0n9d1m6u4_6 (join p102p120q0n9d1m6u5_6 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u6_2 : value p102 p120 0 8 2 (.live [6, 2] 3) = 50 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 7] 6), (.live [4, 7] 6), (.live [5, 7] 6), (.live [6, 7] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_7 (join p102p120q0n9d1m6u4_7 (join p102p120q0n9d1m6u5_7 (join p102p120q0n9d1m6u6_7 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u7_2 : value p102 p120 0 8 2 (.live [7, 2] 3) = 40 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 8] 6), (.live [4, 8] 6), (.live [5, 8] 6), (.live [6, 8] 6), (.live [7, 8] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_8 (join p102p120q0n9d1m6u4_8 (join p102p120q0n9d1m6u5_8 (join p102p120q0n9d1m6u6_8 (join p102p120q0n9d1m6u7_8 (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n7d3m1u2_0 : value p102 p120 0 7 3 (.live [2, 0] 1) = 360 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q0n8d2m3u0_3 (join p102p120q0n8d2m2u1_3 (join p102p120q0n8d2m2u2_3 (join p102p120q0n8d2m3u3_2 (join p102p120q0n8d2m3u4_2 (join p102p120q0n8d2m3u5_2 (join p102p120q0n8d2m3u6_2 (join p102p120q0n8d2m3u7_2 doneSum))))))))
theorem p102p120q0n6d4m4u0_2 : value p102 p120 0 6 4 (.live [0, 2] 4) = 760 := by
  refine node p102 p120 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 0 7 3) (join p102p120q0n7d3m1u1_0 (join p102p120q0n7d3m1u2_0 (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) doneSum)))))))
theorem p102p120q0n8d2m6u1_0 : value p102 p120 0 8 2 (.live [1, 0] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [1, 0] (by decide +kernel)
theorem p102p120q0n8d2m6u2_0 : value p102 p120 0 8 2 (.live [2, 0] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 0] (by decide +kernel)
theorem p102p120q0n7d3m3u0_2 : value p102 p120 0 7 3 (.live [0, 2] 3) = 540 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u1_0 (join p102p120q0n8d2m6u2_0 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_1 : value p102 p120 0 8 2 (.live [2, 1] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 1] (by decide +kernel)
theorem p102p120q0n7d3m3u1_2 : value p102 p120 0 7 3 (.live [1, 2] 3) = 630 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_1 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_3 : value p102 p120 0 8 2 (.live [2, 3] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 3] (by decide +kernel)
theorem p102p120q0n7d3m3u2_1 : value p102 p120 0 7 3 (.live [2, 1] 3) = 630 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_3 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_4 : value p102 p120 0 8 2 (.live [2, 4] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 4] (by decide +kernel)
theorem p102p120q0n8d2m6u3_4 : value p102 p120 0 8 2 (.live [3, 4] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [3, 4] (by decide +kernel)
theorem p102p120q0n7d3m3u3_1 : value p102 p120 0 7 3 (.live [3, 1] 3) = 540 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 4] 6), (.live [3, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_4 (join p102p120q0n8d2m6u3_4 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_5 : value p102 p120 0 8 2 (.live [2, 5] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 5] (by decide +kernel)
theorem p102p120q0n8d2m6u3_5 : value p102 p120 0 8 2 (.live [3, 5] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [3, 5] (by decide +kernel)
theorem p102p120q0n8d2m6u4_5 : value p102 p120 0 8 2 (.live [4, 5] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [4, 5] (by decide +kernel)
theorem p102p120q0n7d3m3u4_1 : value p102 p120 0 7 3 (.live [4, 1] 3) = 450 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_5 (join p102p120q0n8d2m6u3_5 (join p102p120q0n8d2m6u4_5 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_6 : value p102 p120 0 8 2 (.live [2, 6] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 6] (by decide +kernel)
theorem p102p120q0n8d2m6u3_6 : value p102 p120 0 8 2 (.live [3, 6] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [3, 6] (by decide +kernel)
theorem p102p120q0n8d2m6u4_6 : value p102 p120 0 8 2 (.live [4, 6] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [4, 6] (by decide +kernel)
theorem p102p120q0n8d2m6u5_6 : value p102 p120 0 8 2 (.live [5, 6] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [5, 6] (by decide +kernel)
theorem p102p120q0n7d3m3u5_1 : value p102 p120 0 7 3 (.live [5, 1] 3) = 360 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), (.live [5, 6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_6 (join p102p120q0n8d2m6u3_6 (join p102p120q0n8d2m6u4_6 (join p102p120q0n8d2m6u5_6 (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n8d2m6u2_7 : value p102 p120 0 8 2 (.live [2, 7] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [2, 7] (by decide +kernel)
theorem p102p120q0n8d2m6u3_7 : value p102 p120 0 8 2 (.live [3, 7] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [3, 7] (by decide +kernel)
theorem p102p120q0n8d2m6u4_7 : value p102 p120 0 8 2 (.live [4, 7] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [4, 7] (by decide +kernel)
theorem p102p120q0n8d2m6u5_7 : value p102 p120 0 8 2 (.live [5, 7] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [5, 7] (by decide +kernel)
theorem p102p120q0n8d2m6u6_7 : value p102 p120 0 8 2 (.live [6, 7] 6) = 0 :=
  forced_value p102 p120 0 8 2 6 [6, 7] (by decide +kernel)
theorem p102p120q0n7d3m3u6_1 : value p102 p120 0 7 3 (.live [6, 1] 3) = 270 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), (.live [5, 7] 6), (.live [6, 7] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 8 2) (join (full p102 p120 0 8 2) (join p102p120q0n8d2m6u2_7 (join p102p120q0n8d2m6u3_7 (join p102p120q0n8d2m6u4_7 (join p102p120q0n8d2m6u5_7 (join p102p120q0n8d2m6u6_7 (join (full p102 p120 0 8 2) doneSum))))))))
theorem p102p120q0n6d4m5u1_2 : value p102 p120 0 6 4 (.live [1, 2] 5) = 3420 := by
  refine node p102 p120 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p120q0n7d3m3u0_2 (join p102p120q0n7d3m3u1_2 (join p102p120q0n7d3m3u2_1 (join p102p120q0n7d3m3u3_1 (join p102p120q0n7d3m3u4_1 (join p102p120q0n7d3m3u5_1 (join p102p120q0n7d3m3u6_1 doneSum)))))))
theorem p102p120q0n9d1m6u2_1 : value p102 p120 0 9 1 (.live [2, 1] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [2, 1] (by decide +kernel)
theorem p102p120q0n9d1m6u3_1 : value p102 p120 0 9 1 (.live [3, 1] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 1] (by decide +kernel)
theorem p102p120q0n8d2m3u1_3 : value p102 p120 0 8 2 (.live [1, 3] 3) = 70 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_1 (join p102p120q0n9d1m6u3_1 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u3_2 : value p102 p120 0 9 1 (.live [3, 2] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [3, 2] (by decide +kernel)
theorem p102p120q0n8d2m3u2_3 : value p102 p120 0 8 2 (.live [2, 3] 3) = 80 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_2 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m2u3_2 : value p102 p120 0 8 2 (.live [3, 2] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [3, 2] (by decide +kernel)
theorem p102p120q0n7d3m1u2_3 : value p102 p120 0 7 3 (.live [2, 3] 1) = 430 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q0n8d2m3u0_3 (join p102p120q0n8d2m3u1_3 (join p102p120q0n8d2m3u2_3 (join p102p120q0n8d2m2u3_2 (join p102p120q0n8d2m3u4_2 (join p102p120q0n8d2m3u5_2 (join p102p120q0n8d2m3u6_2 (join p102p120q0n8d2m3u7_2 doneSum))))))))
theorem p102p120q0n6d4m4u2_1 : value p102 p120 0 6 4 (.live [2, 1] 4) = 430 := by
  refine node p102 p120 (states := [.dead, .dead, (.live [2, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) (join p102p120q0n7d3m1u2_3 (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) (join (dead p102 p120 0 7 3) doneSum)))))))
theorem p102p120q0n8d2m2u4_2 : value p102 p120 0 8 2 (.live [4, 2] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [4, 2] (by decide +kernel)
theorem p102p120q0n7d3m1u2_4 : value p102 p120 0 7 3 (.live [2, 4] 1) = 360 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q0n8d2m3u0_3 (join p102p120q0n8d2m3u1_3 (join p102p120q0n8d2m3u2_3 (join p102p120q0n8d2m2u3_2 (join p102p120q0n8d2m2u4_2 (join p102p120q0n8d2m3u5_2 (join p102p120q0n8d2m3u6_2 (join p102p120q0n8d2m3u7_2 doneSum))))))))
theorem p102p120q0n9d1m6u4_0 : value p102 p120 0 9 1 (.live [4, 0] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 0] (by decide +kernel)
theorem p102p120q0n8d2m3u0_4 : value p102 p120 0 8 2 (.live [0, 4] 3) = 50 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u1_0 (join p102p120q0n9d1m6u2_0 (join p102p120q0n9d1m6u3_0 (join p102p120q0n9d1m6u4_0 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u4_1 : value p102 p120 0 9 1 (.live [4, 1] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 1] (by decide +kernel)
theorem p102p120q0n8d2m3u1_4 : value p102 p120 0 8 2 (.live [1, 4] 3) = 60 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u2_1 (join p102p120q0n9d1m6u3_1 (join p102p120q0n9d1m6u4_1 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u4_2 : value p102 p120 0 9 1 (.live [4, 2] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 2] (by decide +kernel)
theorem p102p120q0n8d2m3u2_4 : value p102 p120 0 8 2 (.live [2, 4] 3) = 70 := by
  refine node p102 p120 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u3_2 (join p102p120q0n9d1m6u4_2 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n9d1m6u4_3 : value p102 p120 0 9 1 (.live [4, 3] 6) = 0 :=
  forced_value p102 p120 0 9 1 6 [4, 3] (by decide +kernel)
theorem p102p120q0n8d2m3u3_4 : value p102 p120 0 8 2 (.live [3, 4] 3) = 80 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u4_3 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m2u4_3 : value p102 p120 0 8 2 (.live [4, 3] 2) = 0 :=
  forced_value p102 p120 0 8 2 2 [4, 3] (by decide +kernel)
theorem p102p120q0n8d2m3u5_3 : value p102 p120 0 8 2 (.live [5, 3] 3) = 70 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, (.live [4, 6] 6), (.live [5, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u4_6 (join p102p120q0n9d1m6u5_6 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u6_3 : value p102 p120 0 8 2 (.live [6, 3] 3) = 60 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, (.live [4, 7] 6), (.live [5, 7] 6), (.live [6, 7] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u4_7 (join p102p120q0n9d1m6u5_7 (join p102p120q0n9d1m6u6_7 (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) doneSum)))))))))
theorem p102p120q0n8d2m3u7_3 : value p102 p120 0 8 2 (.live [7, 3] 3) = 50 := by
  refine node p102 p120 (states := [.full, .full, .full, .full, (.live [4, 8] 6), (.live [5, 8] 6), (.live [6, 8] 6), (.live [7, 8] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join (full p102 p120 0 9 1) (join p102p120q0n9d1m6u4_8 (join p102p120q0n9d1m6u5_8 (join p102p120q0n9d1m6u6_8 (join p102p120q0n9d1m6u7_8 (join (full p102 p120 0 9 1) doneSum)))))))))
end Races.Cert
