import Races30.Numeric3Part6
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q0n9d2m1u1_8 : value p021 p102 0 9 2 (.live [1, 8] 1) = 28 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 2), (.live [8, 1] 2), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m2u4_1 (join p021p102q0n10d1m2u5_1 (join p021p102q0n10d1m2u6_1 (join p021p102q0n10d1m2u7_1 (join p021p102q0n10d1m2u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u7_1 : value p021 p102 0 8 3 (.live [7, 1] 4) = 48 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join p021p102q0n9d2m1u1_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u1_0 : value p021 p102 0 7 4 (.live [1, 0] 2) = 796 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_2 (join p021p102q0n8d3m4u1_2 (join p021p102q0n8d3m4u2_1 (join p021p102q0n8d3m4u3_1 (join p021p102q0n8d3m4u4_1 (join p021p102q0n8d3m4u5_1 (join p021p102q0n8d3m4u6_1 (join p021p102q0n8d3m4u7_1 doneSum))))))))
theorem p021p102q0n10d1m2u0_4 : value p021 p102 0 10 1 (.live [0, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u3_0 : value p021 p102 0 9 2 (.live [3, 0] 1) = 69 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u0_3 : value p021 p102 0 8 3 (.live [0, 3] 4) = 226 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join p021p102q0n9d2m1u2_0 (join p021p102q0n9d2m1u3_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u1_4 : value p021 p102 0 10 1 (.live [1, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u3_1 : value p021 p102 0 9 2 (.live [3, 1] 1) = 61 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_4 (join p021p102q0n10d1m2u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u1_3 : value p021 p102 0 8 3 (.live [1, 3] 4) = 127 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u2_1 (join p021p102q0n9d2m1u3_1 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u2_4 : value p021 p102 0 10 1 (.live [2, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u3_2 : value p021 p102 0 9 2 (.live [3, 2] 1) = 52 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_4 (join p021p102q0n10d1m2u1_4 (join p021p102q0n10d1m2u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u2_3 : value p021 p102 0 8 3 (.live [2, 3] 4) = 52 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u3_2 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u3_2 : value p021 p102 0 10 1 (.live [3, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 2] (by decide +kernel)
theorem p021p102q0n10d1m2u4_2 : value p021 p102 0 10 1 (.live [4, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 2] (by decide +kernel)
theorem p021p102q0n9d2m1u2_4 : value p021 p102 0 9 2 (.live [2, 4] 1) = 67 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m2u3_2 (join p021p102q0n10d1m2u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u3_2 : value p021 p102 0 8 3 (.live [3, 2] 4) = 191 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_4 (join p021p102q0n9d2m1u1_4 (join p021p102q0n9d2m1u2_4 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u5_2 : value p021 p102 0 10 1 (.live [5, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 2] (by decide +kernel)
theorem p021p102q0n9d2m1u2_5 : value p021 p102 0 9 2 (.live [2, 5] 1) = 59 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m2u3_2 (join p021p102q0n10d1m2u4_2 (join p021p102q0n10d1m2u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u4_2 : value p021 p102 0 8 3 (.live [4, 2] 4) = 164 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_5 (join p021p102q0n9d2m1u1_5 (join p021p102q0n9d2m1u2_5 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u6_2 : value p021 p102 0 10 1 (.live [6, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 2] (by decide +kernel)
theorem p021p102q0n9d2m1u2_6 : value p021 p102 0 9 2 (.live [2, 6] 1) = 51 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m2u3_2 (join p021p102q0n10d1m2u4_2 (join p021p102q0n10d1m2u5_2 (join p021p102q0n10d1m2u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u5_2 : value p021 p102 0 8 3 (.live [5, 2] 4) = 137 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_6 (join p021p102q0n9d2m1u1_6 (join p021p102q0n9d2m1u2_6 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u7_2 : value p021 p102 0 10 1 (.live [7, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 2] (by decide +kernel)
theorem p021p102q0n9d2m1u2_7 : value p021 p102 0 9 2 (.live [2, 7] 1) = 43 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m2u3_2 (join p021p102q0n10d1m2u4_2 (join p021p102q0n10d1m2u5_2 (join p021p102q0n10d1m2u6_2 (join p021p102q0n10d1m2u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u6_2 : value p021 p102 0 8 3 (.live [6, 2] 4) = 110 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join p021p102q0n9d2m1u1_7 (join p021p102q0n9d2m1u2_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_2 : value p021 p102 0 10 1 (.live [8, 2] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 2] (by decide +kernel)
theorem p021p102q0n9d2m1u2_8 : value p021 p102 0 9 2 (.live [2, 8] 1) = 35 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2), (.live [8, 2] 2), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m2u3_2 (join p021p102q0n10d1m2u4_2 (join p021p102q0n10d1m2u5_2 (join p021p102q0n10d1m2u6_2 (join p021p102q0n10d1m2u7_2 (join p021p102q0n10d1m2u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u7_2 : value p021 p102 0 8 3 (.live [7, 2] 4) = 83 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join p021p102q0n9d2m1u1_8 (join p021p102q0n9d2m1u2_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u2_0 : value p021 p102 0 7 4 (.live [2, 0] 2) = 1090 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_3 (join p021p102q0n8d3m4u1_3 (join p021p102q0n8d3m4u2_3 (join p021p102q0n8d3m4u3_2 (join p021p102q0n8d3m4u4_2 (join p021p102q0n8d3m4u5_2 (join p021p102q0n8d3m4u6_2 (join p021p102q0n8d3m4u7_2 doneSum))))))))
theorem p021p102q0n7d4m3u3_0 : value p021 p102 0 7 4 (.live [3, 0] 3) = 7250 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_4 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n7d4m3u4_0 : value p021 p102 0 7 4 (.live [4, 0] 3) = 7315 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_5 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n7d4m3u5_0 : value p021 p102 0 7 4 (.live [5, 0] 3) = 7376 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_6 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n7d4m3u6_0 : value p021 p102 0 7 4 (.live [6, 0] 3) = 7434 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_7 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m1u0_2 : value p021 p102 0 6 5 (.live [0, 2] 1) = 38291 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_1 (join p021p102q0n7d4m2u1_0 (join p021p102q0n7d4m2u2_0 (join p021p102q0n7d4m3u3_0 (join p021p102q0n7d4m3u4_0 (join p021p102q0n7d4m3u5_0 (join p021p102q0n7d4m3u6_0 doneSum)))))))
theorem p021p102q0n5d6m4u1_0 : value p021 p102 0 5 6 (.live [1, 0] 4) = 38291 := by
  refine node p021 p102 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m1u0_2 (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) doneSum))))))
theorem p021p102q0n10d1m2u0_5 : value p021 p102 0 10 1 (.live [0, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u4_0 : value p021 p102 0 9 2 (.live [4, 0] 1) = 64 := by
  refine node p021 p102 (states := [(.live [0, 5] 2), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u0_4 : value p021 p102 0 8 3 (.live [0, 4] 4) = 290 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join p021p102q0n9d2m1u2_0 (join p021p102q0n9d2m1u3_0 (join p021p102q0n9d2m1u4_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u1_5 : value p021 p102 0 10 1 (.live [1, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u4_1 : value p021 p102 0 9 2 (.live [4, 1] 1) = 57 := by
  refine node p021 p102 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_5 (join p021p102q0n10d1m2u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u1_4 : value p021 p102 0 8 3 (.live [1, 4] 4) = 184 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u2_1 (join p021p102q0n9d2m1u3_1 (join p021p102q0n9d2m1u4_1 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u2_5 : value p021 p102 0 10 1 (.live [2, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u4_2 : value p021 p102 0 9 2 (.live [4, 2] 1) = 49 := by
  refine node p021 p102 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 2), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_5 (join p021p102q0n10d1m2u1_5 (join p021p102q0n10d1m2u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u2_4 : value p021 p102 0 8 3 (.live [2, 4] 4) = 101 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u3_2 (join p021p102q0n9d2m1u4_2 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u3_5 : value p021 p102 0 10 1 (.live [3, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u4_3 : value p021 p102 0 9 2 (.live [4, 3] 1) = 40 := by
  refine node p021 p102 (states := [(.live [0, 5] 2), (.live [1, 5] 2), (.live [2, 5] 2), (.live [3, 5] 2), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_5 (join p021p102q0n10d1m2u1_5 (join p021p102q0n10d1m2u2_5 (join p021p102q0n10d1m2u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u3_4 : value p021 p102 0 8 3 (.live [3, 4] 4) = 40 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u4_3 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u4_3 : value p021 p102 0 10 1 (.live [4, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 3] (by decide +kernel)
theorem p021p102q0n10d1m2u5_3 : value p021 p102 0 10 1 (.live [5, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u3_5 : value p021 p102 0 9 2 (.live [3, 5] 1) = 62 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m2u4_3 (join p021p102q0n10d1m2u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u4_3 : value p021 p102 0 8 3 (.live [4, 3] 4) = 226 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_5 (join p021p102q0n9d2m1u1_5 (join p021p102q0n9d2m1u2_5 (join p021p102q0n9d2m1u3_5 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u6_3 : value p021 p102 0 10 1 (.live [6, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u3_6 : value p021 p102 0 9 2 (.live [3, 6] 1) = 55 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m2u4_3 (join p021p102q0n10d1m2u5_3 (join p021p102q0n10d1m2u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u5_3 : value p021 p102 0 8 3 (.live [5, 3] 4) = 192 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_6 (join p021p102q0n9d2m1u1_6 (join p021p102q0n9d2m1u2_6 (join p021p102q0n9d2m1u3_6 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u7_3 : value p021 p102 0 10 1 (.live [7, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u3_7 : value p021 p102 0 9 2 (.live [3, 7] 1) = 48 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m2u4_3 (join p021p102q0n10d1m2u5_3 (join p021p102q0n10d1m2u6_3 (join p021p102q0n10d1m2u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u6_3 : value p021 p102 0 8 3 (.live [6, 3] 4) = 158 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join p021p102q0n9d2m1u1_7 (join p021p102q0n9d2m1u2_7 (join p021p102q0n9d2m1u3_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_3 : value p021 p102 0 10 1 (.live [8, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u3_8 : value p021 p102 0 9 2 (.live [3, 8] 1) = 41 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2), (.live [8, 3] 2), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m2u4_3 (join p021p102q0n10d1m2u5_3 (join p021p102q0n10d1m2u6_3 (join p021p102q0n10d1m2u7_3 (join p021p102q0n10d1m2u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m4u7_3 : value p021 p102 0 8 3 (.live [7, 3] 4) = 124 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join p021p102q0n9d2m1u1_8 (join p021p102q0n9d2m1u2_8 (join p021p102q0n9d2m1u3_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u3_0 : value p021 p102 0 7 4 (.live [3, 0] 2) = 1315 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_4 (join p021p102q0n8d3m4u1_4 (join p021p102q0n8d3m4u2_4 (join p021p102q0n8d3m4u3_4 (join p021p102q0n8d3m4u4_3 (join p021p102q0n8d3m4u5_3 (join p021p102q0n8d3m4u6_3 (join p021p102q0n8d3m4u7_3 doneSum))))))))
theorem p021p102q0n6d5m1u0_3 : value p021 p102 0 6 5 (.live [0, 3] 1) = 32356 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_1 (join p021p102q0n7d4m2u1_0 (join p021p102q0n7d4m2u2_0 (join p021p102q0n7d4m2u3_0 (join p021p102q0n7d4m3u4_0 (join p021p102q0n7d4m3u5_0 (join p021p102q0n7d4m3u6_0 doneSum)))))))
theorem p021p102q0n5d6m4u2_0 : value p021 p102 0 5 6 (.live [2, 0] 4) = 32356 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m1u0_3 (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) doneSum))))))
theorem p021p102q0n10d1m2u0_6 : value p021 p102 0 10 1 (.live [0, 6] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 6] (by decide +kernel)
theorem p021p102q0n9d2m1u5_0 : value p021 p102 0 9 2 (.live [5, 0] 1) = 60 := by
  refine node p021 p102 (states := [(.live [0, 6] 2), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u0_5 : value p021 p102 0 8 3 (.live [0, 5] 4) = 350 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join p021p102q0n9d2m1u2_0 (join p021p102q0n9d2m1u3_0 (join p021p102q0n9d2m1u4_0 (join p021p102q0n9d2m1u5_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u1_6 : value p021 p102 0 10 1 (.live [1, 6] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 6] (by decide +kernel)
theorem p021p102q0n9d2m1u5_1 : value p021 p102 0 9 2 (.live [5, 1] 1) = 54 := by
  refine node p021 p102 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_6 (join p021p102q0n10d1m2u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u1_5 : value p021 p102 0 8 3 (.live [1, 5] 4) = 238 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u2_1 (join p021p102q0n9d2m1u3_1 (join p021p102q0n9d2m1u4_1 (join p021p102q0n9d2m1u5_1 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u2_6 : value p021 p102 0 10 1 (.live [2, 6] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 6] (by decide +kernel)
theorem p021p102q0n9d2m1u5_2 : value p021 p102 0 9 2 (.live [5, 2] 1) = 47 := by
  refine node p021 p102 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_6 (join p021p102q0n10d1m2u1_6 (join p021p102q0n10d1m2u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u2_5 : value p021 p102 0 8 3 (.live [2, 5] 4) = 148 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u3_2 (join p021p102q0n9d2m1u4_2 (join p021p102q0n9d2m1u5_2 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u3_6 : value p021 p102 0 10 1 (.live [3, 6] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 6] (by decide +kernel)
theorem p021p102q0n9d2m1u5_3 : value p021 p102 0 9 2 (.live [5, 3] 1) = 39 := by
  refine node p021 p102 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 2), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_6 (join p021p102q0n10d1m2u1_6 (join p021p102q0n10d1m2u2_6 (join p021p102q0n10d1m2u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u3_5 : value p021 p102 0 8 3 (.live [3, 5] 4) = 79 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u4_3 (join p021p102q0n9d2m1u5_3 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u4_6 : value p021 p102 0 10 1 (.live [4, 6] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 6] (by decide +kernel)
theorem p021p102q0n9d2m1u5_4 : value p021 p102 0 9 2 (.live [5, 4] 1) = 30 := by
  refine node p021 p102 (states := [(.live [0, 6] 2), (.live [1, 6] 2), (.live [2, 6] 2), (.live [3, 6] 2), (.live [4, 6] 2), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_6 (join p021p102q0n10d1m2u1_6 (join p021p102q0n10d1m2u2_6 (join p021p102q0n10d1m2u3_6 (join p021p102q0n10d1m2u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u4_5 : value p021 p102 0 8 3 (.live [4, 5] 4) = 30 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u5_4 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u5_4 : value p021 p102 0 10 1 (.live [5, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 4] (by decide +kernel)
theorem p021p102q0n10d1m2u6_4 : value p021 p102 0 10 1 (.live [6, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u4_6 : value p021 p102 0 9 2 (.live [4, 6] 1) = 58 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m2u5_4 (join p021p102q0n10d1m2u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u5_4 : value p021 p102 0 8 3 (.live [5, 4] 4) = 250 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), (.live [4, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_6 (join p021p102q0n9d2m1u1_6 (join p021p102q0n9d2m1u2_6 (join p021p102q0n9d2m1u3_6 (join p021p102q0n9d2m1u4_6 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u7_4 : value p021 p102 0 10 1 (.live [7, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u4_7 : value p021 p102 0 9 2 (.live [4, 7] 1) = 52 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m2u5_4 (join p021p102q0n10d1m2u6_4 (join p021p102q0n10d1m2u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u6_4 : value p021 p102 0 8 3 (.live [6, 4] 4) = 210 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join p021p102q0n9d2m1u1_7 (join p021p102q0n9d2m1u2_7 (join p021p102q0n9d2m1u3_7 (join p021p102q0n9d2m1u4_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_4 : value p021 p102 0 10 1 (.live [8, 4] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 4] (by decide +kernel)
theorem p021p102q0n9d2m1u4_8 : value p021 p102 0 9 2 (.live [4, 8] 1) = 46 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2), (.live [8, 4] 2), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m2u5_4 (join p021p102q0n10d1m2u6_4 (join p021p102q0n10d1m2u7_4 (join p021p102q0n10d1m2u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m4u7_4 : value p021 p102 0 8 3 (.live [7, 4] 4) = 170 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join p021p102q0n9d2m1u1_8 (join p021p102q0n9d2m1u2_8 (join p021p102q0n9d2m1u3_8 (join p021p102q0n9d2m1u4_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u4_0 : value p021 p102 0 7 4 (.live [4, 0] 2) = 1475 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_5 (join p021p102q0n8d3m4u1_5 (join p021p102q0n8d3m4u2_5 (join p021p102q0n8d3m4u3_5 (join p021p102q0n8d3m4u4_5 (join p021p102q0n8d3m4u5_4 (join p021p102q0n8d3m4u6_4 (join p021p102q0n8d3m4u7_4 doneSum))))))))
theorem p021p102q0n6d5m1u0_4 : value p021 p102 0 6 5 (.live [0, 4] 1) = 26516 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_1 (join p021p102q0n7d4m2u1_0 (join p021p102q0n7d4m2u2_0 (join p021p102q0n7d4m2u3_0 (join p021p102q0n7d4m2u4_0 (join p021p102q0n7d4m3u5_0 (join p021p102q0n7d4m3u6_0 doneSum)))))))
theorem p021p102q0n5d6m4u3_0 : value p021 p102 0 5 6 (.live [3, 0] 4) = 26516 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m1u0_4 (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) doneSum))))))
theorem p021p102q0n10d1m2u0_7 : value p021 p102 0 10 1 (.live [0, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_0 : value p021 p102 0 9 2 (.live [6, 0] 1) = 57 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u0_6 : value p021 p102 0 8 3 (.live [0, 6] 4) = 407 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join p021p102q0n9d2m1u2_0 (join p021p102q0n9d2m1u3_0 (join p021p102q0n9d2m1u4_0 (join p021p102q0n9d2m1u5_0 (join p021p102q0n9d2m1u6_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u1_7 : value p021 p102 0 10 1 (.live [1, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_1 : value p021 p102 0 9 2 (.live [6, 1] 1) = 52 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m2u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u1_6 : value p021 p102 0 8 3 (.live [1, 6] 4) = 290 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u2_1 (join p021p102q0n9d2m1u3_1 (join p021p102q0n9d2m1u4_1 (join p021p102q0n9d2m1u5_1 (join p021p102q0n9d2m1u6_1 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u2_7 : value p021 p102 0 10 1 (.live [2, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_2 : value p021 p102 0 9 2 (.live [6, 2] 1) = 46 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m2u1_7 (join p021p102q0n10d1m2u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u2_6 : value p021 p102 0 8 3 (.live [2, 6] 4) = 194 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u3_2 (join p021p102q0n9d2m1u4_2 (join p021p102q0n9d2m1u5_2 (join p021p102q0n9d2m1u6_2 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u3_7 : value p021 p102 0 10 1 (.live [3, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_3 : value p021 p102 0 9 2 (.live [6, 3] 1) = 39 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 2), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m2u1_7 (join p021p102q0n10d1m2u2_7 (join p021p102q0n10d1m2u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u3_6 : value p021 p102 0 8 3 (.live [3, 6] 4) = 118 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u4_3 (join p021p102q0n9d2m1u5_3 (join p021p102q0n9d2m1u6_3 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u4_7 : value p021 p102 0 10 1 (.live [4, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_4 : value p021 p102 0 9 2 (.live [6, 4] 1) = 31 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 2), (.live [4, 7] 2), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m2u1_7 (join p021p102q0n10d1m2u2_7 (join p021p102q0n10d1m2u3_7 (join p021p102q0n10d1m2u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u4_6 : value p021 p102 0 8 3 (.live [4, 6] 4) = 61 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u5_4 (join p021p102q0n9d2m1u6_4 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u5_7 : value p021 p102 0 10 1 (.live [5, 7] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 7] (by decide +kernel)
theorem p021p102q0n9d2m1u6_5 : value p021 p102 0 9 2 (.live [6, 5] 1) = 22 := by
  refine node p021 p102 (states := [(.live [0, 7] 2), (.live [1, 7] 2), (.live [2, 7] 2), (.live [3, 7] 2), (.live [4, 7] 2), (.live [5, 7] 2), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_7 (join p021p102q0n10d1m2u1_7 (join p021p102q0n10d1m2u2_7 (join p021p102q0n10d1m2u3_7 (join p021p102q0n10d1m2u4_7 (join p021p102q0n10d1m2u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m4u5_6 : value p021 p102 0 8 3 (.live [5, 6] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u6_5 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u6_5 : value p021 p102 0 10 1 (.live [6, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 5] (by decide +kernel)
theorem p021p102q0n10d1m2u7_5 : value p021 p102 0 10 1 (.live [7, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u5_7 : value p021 p102 0 9 2 (.live [5, 7] 1) = 55 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 2), (.live [7, 5] 2), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m2u6_5 (join p021p102q0n10d1m2u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u6_5 : value p021 p102 0 8 3 (.live [6, 5] 4) = 265 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), (.live [5, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join p021p102q0n9d2m1u1_7 (join p021p102q0n9d2m1u2_7 (join p021p102q0n9d2m1u3_7 (join p021p102q0n9d2m1u4_7 (join p021p102q0n9d2m1u5_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_5 : value p021 p102 0 10 1 (.live [8, 5] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 5] (by decide +kernel)
theorem p021p102q0n9d2m1u5_8 : value p021 p102 0 9 2 (.live [5, 8] 1) = 50 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 2), (.live [7, 5] 2), (.live [8, 5] 2), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m2u6_5 (join p021p102q0n10d1m2u7_5 (join p021p102q0n10d1m2u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m4u7_5 : value p021 p102 0 8 3 (.live [7, 5] 4) = 220 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), (.live [5, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join p021p102q0n9d2m1u1_8 (join p021p102q0n9d2m1u2_8 (join p021p102q0n9d2m1u3_8 (join p021p102q0n9d2m1u4_8 (join p021p102q0n9d2m1u5_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u5_0 : value p021 p102 0 7 4 (.live [5, 0] 2) = 1577 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_6 (join p021p102q0n8d3m4u1_6 (join p021p102q0n8d3m4u2_6 (join p021p102q0n8d3m4u3_6 (join p021p102q0n8d3m4u4_6 (join p021p102q0n8d3m4u5_6 (join p021p102q0n8d3m4u6_5 (join p021p102q0n8d3m4u7_5 doneSum))))))))
theorem p021p102q0n6d5m1u0_5 : value p021 p102 0 6 5 (.live [0, 5] 1) = 20717 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_1 (join p021p102q0n7d4m2u1_0 (join p021p102q0n7d4m2u2_0 (join p021p102q0n7d4m2u3_0 (join p021p102q0n7d4m2u4_0 (join p021p102q0n7d4m2u5_0 (join p021p102q0n7d4m3u6_0 doneSum)))))))
theorem p021p102q0n5d6m4u4_0 : value p021 p102 0 5 6 (.live [4, 0] 4) = 20717 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m1u0_5 (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) doneSum))))))
theorem p021p102q0n4d7m2u0_2 : value p021 p102 0 4 7 (.live [0, 2] 2) = 158488 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n5d6m4u0_1 (join p021p102q0n5d6m4u1_0 (join p021p102q0n5d6m4u2_0 (join p021p102q0n5d6m4u3_0 (join p021p102q0n5d6m4u4_0 doneSum)))))
theorem p021p102q0n9d2m4u3_0 : value p021 p102 0 9 2 (.live [3, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 0] (by decide +kernel)
theorem p021p102q0n8d3m6u0_2 : value p021 p102 0 8 3 (.live [0, 2] 6) = 174 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m4u3_0 (join p021p102q0n9d2m4u4_0 (join p021p102q0n9d2m4u5_0 (join p021p102q0n9d2m4u6_0 (join p021p102q0n9d2m4u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n7d4m3u1_0 : value p021 p102 0 7 4 (.live [1, 0] 3) = 7104 := by
  refine node p021 p102 (states := [(.live [0, 2] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_2 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n7d4m3u2_0 : value p021 p102 0 7 4 (.live [2, 0] 3) = 7180 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_3 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m5u0_3 : value p021 p102 0 6 5 (.live [0, 3] 5) = 50689 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_1 (join p021p102q0n7d4m3u1_0 (join p021p102q0n7d4m3u2_0 (join p021p102q0n7d4m3u3_0 (join p021p102q0n7d4m3u4_0 (join p021p102q0n7d4m3u5_0 (join p021p102q0n7d4m3u6_0 doneSum)))))))
theorem p021p102q0n9d2m4u1_3 : value p021 p102 0 9 2 (.live [1, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [1, 3] (by decide +kernel)
theorem p021p102q0n8d3m6u2_0 : value p021 p102 0 8 3 (.live [2, 0] 6) = 100 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_3 (join p021p102q0n9d2m4u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m4u3_2 (join p021p102q0n9d2m4u4_2 (join p021p102q0n9d2m4u5_2 (join p021p102q0n9d2m4u6_2 (join p021p102q0n9d2m4u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u0_2 : value p021 p102 0 7 4 (.live [0, 2] 3) = 6140 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u1_0 (join p021p102q0n8d3m6u2_0 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m5u1_3 : value p021 p102 0 6 5 (.live [1, 3] 5) = 46316 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_2 (join p021p102q0n7d4m3u1_2 (join p021p102q0n7d4m3u2_1 (join p021p102q0n7d4m3u3_1 (join p021p102q0n7d4m3u4_1 (join p021p102q0n7d4m3u5_1 (join p021p102q0n7d4m3u6_1 doneSum)))))))
theorem p021p102q0n8d3m2u0_4 : value p021 p102 0 8 3 (.live [0, 4] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [0, 4] (by decide +kernel)
theorem p021p102q0n8d3m2u1_4 : value p021 p102 0 8 3 (.live [1, 4] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [1, 4] (by decide +kernel)
theorem p021p102q0n8d3m2u2_4 : value p021 p102 0 8 3 (.live [2, 4] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [2, 4] (by decide +kernel)
theorem p021p102q0n9d2m6u4_3 : value p021 p102 0 9 2 (.live [4, 3] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [4, 3] (by decide +kernel)
theorem p021p102q0n8d3m3u3_4 : value p021 p102 0 8 3 (.live [3, 4] 3) = 880 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u4_3 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u0_5 : value p021 p102 0 9 2 (.live [0, 5] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 5] (by decide +kernel)
theorem p021p102q0n9d2m6u1_5 : value p021 p102 0 9 2 (.live [1, 5] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 5] (by decide +kernel)
theorem p021p102q0n9d2m6u2_5 : value p021 p102 0 9 2 (.live [2, 5] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 5] (by decide +kernel)
theorem p021p102q0n9d2m6u3_5 : value p021 p102 0 9 2 (.live [3, 5] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 5] (by decide +kernel)
theorem p021p102q0n8d3m3u4_3 : value p021 p102 0 8 3 (.live [4, 3] 3) = 550 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_5 (join p021p102q0n9d2m6u1_5 (join p021p102q0n9d2m6u2_5 (join p021p102q0n9d2m6u3_5 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u0_6 : value p021 p102 0 9 2 (.live [0, 6] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 6] (by decide +kernel)
theorem p021p102q0n9d2m6u1_6 : value p021 p102 0 9 2 (.live [1, 6] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 6] (by decide +kernel)
theorem p021p102q0n9d2m6u2_6 : value p021 p102 0 9 2 (.live [2, 6] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 6] (by decide +kernel)
theorem p021p102q0n9d2m6u3_6 : value p021 p102 0 9 2 (.live [3, 6] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 6] (by decide +kernel)
theorem p021p102q0n8d3m3u5_3 : value p021 p102 0 8 3 (.live [5, 3] 3) = 550 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_6 (join p021p102q0n9d2m6u1_6 (join p021p102q0n9d2m6u2_6 (join p021p102q0n9d2m6u3_6 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u0_7 : value p021 p102 0 9 2 (.live [0, 7] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 7] (by decide +kernel)
theorem p021p102q0n9d2m6u1_7 : value p021 p102 0 9 2 (.live [1, 7] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 7] (by decide +kernel)
theorem p021p102q0n9d2m6u2_7 : value p021 p102 0 9 2 (.live [2, 7] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 7] (by decide +kernel)
theorem p021p102q0n9d2m6u3_7 : value p021 p102 0 9 2 (.live [3, 7] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 7] (by decide +kernel)
theorem p021p102q0n8d3m3u6_3 : value p021 p102 0 8 3 (.live [6, 3] 3) = 550 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_7 (join p021p102q0n9d2m6u1_7 (join p021p102q0n9d2m6u2_7 (join p021p102q0n9d2m6u3_7 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u0_8 : value p021 p102 0 9 2 (.live [0, 8] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 8] (by decide +kernel)
theorem p021p102q0n9d2m6u1_8 : value p021 p102 0 9 2 (.live [1, 8] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 8] (by decide +kernel)
theorem p021p102q0n9d2m6u2_8 : value p021 p102 0 9 2 (.live [2, 8] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 8] (by decide +kernel)
theorem p021p102q0n9d2m6u3_8 : value p021 p102 0 9 2 (.live [3, 8] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 8] (by decide +kernel)
theorem p021p102q0n8d3m3u7_3 : value p021 p102 0 8 3 (.live [7, 3] 3) = 550 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), (.live [1, 8] 6), (.live [2, 8] 6), (.live [3, 8] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_8 (join p021p102q0n9d2m6u1_8 (join p021p102q0n9d2m6u2_8 (join p021p102q0n9d2m6u3_8 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u3_2 : value p021 p102 0 7 4 (.live [3, 2] 1) = 3080 := by
  refine node p021 p102 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m2u0_4 (join p021p102q0n8d3m2u1_4 (join p021p102q0n8d3m2u2_4 (join p021p102q0n8d3m3u3_4 (join p021p102q0n8d3m3u4_3 (join p021p102q0n8d3m3u5_3 (join p021p102q0n8d3m3u6_3 (join p021p102q0n8d3m3u7_3 doneSum))))))))
theorem p021p102q0n6d5m4u2_3 : value p021 p102 0 6 5 (.live [2, 3] 4) = 3080 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join p021p102q0n7d4m1u3_2 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n9d2m6u1_0 : value p021 p102 0 9 2 (.live [1, 0] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 0] (by decide +kernel)
theorem p021p102q0n8d3m3u0_1 : value p021 p102 0 8 3 (.live [0, 1] 3) = 880 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u1_0 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m2u1_0 : value p021 p102 0 8 3 (.live [1, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [1, 0] (by decide +kernel)
theorem p021p102q0n8d3m2u2_0 : value p021 p102 0 8 3 (.live [2, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [2, 0] (by decide +kernel)
end Races.Cert
