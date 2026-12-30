import Races30.Numeric3Part2
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q1n10d1m4u2_3 : value p021 p102 1 10 1 (.live [2, 3] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m5u3_2 : value p021 p102 1 10 1 (.live [3, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [3, 2] (by decide +kernel)
theorem p021p102q1n10d1m5u4_2 : value p021 p102 1 10 1 (.live [4, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [4, 2] (by decide +kernel)
theorem p021p102q1n10d1m4u5_2 : value p021 p102 1 10 1 (.live [5, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u6_2 : value p021 p102 1 10 1 (.live [6, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u7_2 : value p021 p102 1 10 1 (.live [7, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u8_2 : value p021 p102 1 10 1 (.live [8, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u9_2 : value p021 p102 1 10 1 (.live [9, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n9d2m6u2_4 : value p021 p102 1 9 2 (.live [2, 4] 6) = 43 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m5u3_2 (join p021p102q1n10d1m5u4_2 (join p021p102q1n10d1m4u5_2 (join p021p102q1n10d1m4u6_2 (join p021p102q1n10d1m4u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u3_2 : value p021 p102 1 8 3 (.live [3, 2] 3) = 799 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_4 (join p021p102q1n9d2m6u1_4 (join p021p102q1n9d2m6u2_4 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m5u5_0 : value p021 p102 1 10 1 (.live [5, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [5, 0] (by decide +kernel)
theorem p021p102q1n9d2m6u0_5 : value p021 p102 1 9 2 (.live [0, 5] 6) = 60 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m5u4_0 (join p021p102q1n10d1m5u5_0 (join p021p102q1n10d1m4u6_0 (join p021p102q1n10d1m4u7_0 (join p021p102q1n10d1m4u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n10d1m5u5_1 : value p021 p102 1 10 1 (.live [5, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [5, 1] (by decide +kernel)
theorem p021p102q1n9d2m6u1_5 : value p021 p102 1 9 2 (.live [1, 5] 6) = 55 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m5u4_1 (join p021p102q1n10d1m5u5_1 (join p021p102q1n10d1m4u6_1 (join p021p102q1n10d1m4u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n10d1m5u5_2 : value p021 p102 1 10 1 (.live [5, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [5, 2] (by decide +kernel)
theorem p021p102q1n9d2m6u2_5 : value p021 p102 1 9 2 (.live [2, 5] 6) = 51 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m5u3_2 (join p021p102q1n10d1m5u4_2 (join p021p102q1n10d1m5u5_2 (join p021p102q1n10d1m4u6_2 (join p021p102q1n10d1m4u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u4_2 : value p021 p102 1 8 3 (.live [4, 2] 3) = 826 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_5 (join p021p102q1n9d2m6u1_5 (join p021p102q1n9d2m6u2_5 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m5u6_0 : value p021 p102 1 10 1 (.live [6, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [6, 0] (by decide +kernel)
theorem p021p102q1n9d2m6u0_6 : value p021 p102 1 9 2 (.live [0, 6] 6) = 70 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m5u4_0 (join p021p102q1n10d1m5u5_0 (join p021p102q1n10d1m5u6_0 (join p021p102q1n10d1m4u7_0 (join p021p102q1n10d1m4u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n10d1m5u6_1 : value p021 p102 1 10 1 (.live [6, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [6, 1] (by decide +kernel)
theorem p021p102q1n9d2m6u1_6 : value p021 p102 1 9 2 (.live [1, 6] 6) = 64 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m5u4_1 (join p021p102q1n10d1m5u5_1 (join p021p102q1n10d1m5u6_1 (join p021p102q1n10d1m4u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n10d1m5u6_2 : value p021 p102 1 10 1 (.live [6, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [6, 2] (by decide +kernel)
theorem p021p102q1n9d2m6u2_6 : value p021 p102 1 9 2 (.live [2, 6] 6) = 59 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m5u3_2 (join p021p102q1n10d1m5u4_2 (join p021p102q1n10d1m5u5_2 (join p021p102q1n10d1m5u6_2 (join p021p102q1n10d1m4u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u5_2 : value p021 p102 1 8 3 (.live [5, 2] 3) = 853 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_6 (join p021p102q1n9d2m6u1_6 (join p021p102q1n9d2m6u2_6 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m5u7_0 : value p021 p102 1 10 1 (.live [7, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [7, 0] (by decide +kernel)
theorem p021p102q1n9d2m6u0_7 : value p021 p102 1 9 2 (.live [0, 7] 6) = 80 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 5), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m5u4_0 (join p021p102q1n10d1m5u5_0 (join p021p102q1n10d1m5u6_0 (join p021p102q1n10d1m5u7_0 (join p021p102q1n10d1m4u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n10d1m5u7_1 : value p021 p102 1 10 1 (.live [7, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [7, 1] (by decide +kernel)
theorem p021p102q1n9d2m6u1_7 : value p021 p102 1 9 2 (.live [1, 7] 6) = 73 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 5), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m5u4_1 (join p021p102q1n10d1m5u5_1 (join p021p102q1n10d1m5u6_1 (join p021p102q1n10d1m5u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n10d1m5u7_2 : value p021 p102 1 10 1 (.live [7, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [7, 2] (by decide +kernel)
theorem p021p102q1n9d2m6u2_7 : value p021 p102 1 9 2 (.live [2, 7] 6) = 67 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m5u3_2 (join p021p102q1n10d1m5u4_2 (join p021p102q1n10d1m5u5_2 (join p021p102q1n10d1m5u6_2 (join p021p102q1n10d1m5u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u6_2 : value p021 p102 1 8 3 (.live [6, 2] 3) = 880 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_7 (join p021p102q1n9d2m6u1_7 (join p021p102q1n9d2m6u2_7 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m5u8_0 : value p021 p102 1 10 1 (.live [8, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [8, 0] (by decide +kernel)
theorem p021p102q1n9d2m6u0_8 : value p021 p102 1 9 2 (.live [0, 8] 6) = 90 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 5), (.live [8, 0] 5), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m5u4_0 (join p021p102q1n10d1m5u5_0 (join p021p102q1n10d1m5u6_0 (join p021p102q1n10d1m5u7_0 (join p021p102q1n10d1m5u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n10d1m5u8_1 : value p021 p102 1 10 1 (.live [8, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [8, 1] (by decide +kernel)
theorem p021p102q1n9d2m6u1_8 : value p021 p102 1 9 2 (.live [1, 8] 6) = 82 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 5), (.live [8, 1] 5), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m5u4_1 (join p021p102q1n10d1m5u5_1 (join p021p102q1n10d1m5u6_1 (join p021p102q1n10d1m5u7_1 (join p021p102q1n10d1m5u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n10d1m5u8_2 : value p021 p102 1 10 1 (.live [8, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [8, 2] (by decide +kernel)
theorem p021p102q1n9d2m6u2_8 : value p021 p102 1 9 2 (.live [2, 8] 6) = 75 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 5), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m5u3_2 (join p021p102q1n10d1m5u4_2 (join p021p102q1n10d1m5u5_2 (join p021p102q1n10d1m5u6_2 (join p021p102q1n10d1m5u7_2 (join p021p102q1n10d1m5u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u7_2 : value p021 p102 1 8 3 (.live [7, 2] 3) = 907 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), (.live [1, 8] 6), (.live [2, 8] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_8 (join p021p102q1n9d2m6u1_8 (join p021p102q1n9d2m6u2_8 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m1u2_1 : value p021 p102 1 7 4 (.live [2, 1] 1) = 5489 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m2u0_3 (join p021p102q1n8d3m2u1_3 (join p021p102q1n8d3m3u2_3 (join p021p102q1n8d3m3u3_2 (join p021p102q1n8d3m3u4_2 (join p021p102q1n8d3m3u5_2 (join p021p102q1n8d3m3u6_2 (join p021p102q1n8d3m3u7_2 doneSum))))))))
theorem p021p102q1n6d5m4u1_2 : value p021 p102 1 6 5 (.live [1, 2] 4) = 5489 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join p021p102q1n7d4m1u2_1 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n10d1m5u0_2 : value p021 p102 1 10 1 (.live [0, 2] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [0, 2] (by decide +kernel)
theorem p021p102q1n10d1m4u2_1 : value p021 p102 1 10 1 (.live [2, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u3_1 : value p021 p102 1 10 1 (.live [3, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u4_1 : value p021 p102 1 10 1 (.live [4, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n9d2m6u1_0 : value p021 p102 1 9 2 (.live [1, 0] 6) = 28 := by
  refine node p021 p102 (states := [(.live [0, 2] 5), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m5u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m4u2_1 (join p021p102q1n10d1m4u3_1 (join p021p102q1n10d1m4u4_1 (join p021p102q1n10d1m4u5_1 (join p021p102q1n10d1m4u6_1 (join p021p102q1n10d1m4u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n8d3m3u0_1 : value p021 p102 1 8 3 (.live [0, 1] 3) = 908 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 9 2) (join p021p102q1n9d2m6u1_0 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m2u1_0 : value p021 p102 1 8 3 (.live [1, 0] 2) = 187 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m4u2_1 (join p021p102q1n9d2m4u3_1 (join p021p102q1n9d2m4u4_1 (join p021p102q1n9d2m4u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n10d1m1u3_0 : value p021 p102 1 10 1 (.live [3, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_3 : value p021 p102 1 9 2 (.live [0, 3] 4) = 33 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join p021p102q1n10d1m1u3_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_1 : value p021 p102 1 10 1 (.live [3, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_3 : value p021 p102 1 9 2 (.live [1, 3] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join p021p102q1n10d1m1u3_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_2 : value p021 p102 1 10 1 (.live [3, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u2_3 : value p021 p102 1 9 2 (.live [2, 3] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u3_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_4 : value p021 p102 1 10 1 (.live [2, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 4] (by decide +kernel)
theorem p021p102q1n9d2m4u3_2 : value p021 p102 1 9 2 (.live [3, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_4 (join p021p102q1n10d1m1u1_4 (join p021p102q1n10d1m1u2_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_5 : value p021 p102 1 10 1 (.live [2, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 5] (by decide +kernel)
theorem p021p102q1n9d2m4u4_2 : value p021 p102 1 9 2 (.live [4, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_5 (join p021p102q1n10d1m1u1_5 (join p021p102q1n10d1m1u2_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_6 : value p021 p102 1 10 1 (.live [2, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 6] (by decide +kernel)
theorem p021p102q1n9d2m4u5_2 : value p021 p102 1 9 2 (.live [5, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_6 (join p021p102q1n10d1m1u1_6 (join p021p102q1n10d1m1u2_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_7 : value p021 p102 1 10 1 (.live [2, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 7] (by decide +kernel)
theorem p021p102q1n9d2m4u6_2 : value p021 p102 1 9 2 (.live [6, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join p021p102q1n10d1m1u1_7 (join p021p102q1n10d1m1u2_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_8 : value p021 p102 1 10 1 (.live [2, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_2 : value p021 p102 1 9 2 (.live [7, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join p021p102q1n10d1m1u2_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u2_9 : value p021 p102 1 10 1 (.live [2, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_2 : value p021 p102 1 9 2 (.live [8, 2] 4) = 33 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), (.live [2, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join p021p102q1n10d1m1u2_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u2_0 : value p021 p102 1 8 3 (.live [2, 0] 2) = 264 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m4u3_2 (join p021p102q1n9d2m4u4_2 (join p021p102q1n9d2m4u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n10d1m1u4_0 : value p021 p102 1 10 1 (.live [4, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_4 : value p021 p102 1 9 2 (.live [0, 4] 4) = 44 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join p021p102q1n10d1m1u3_0 (join p021p102q1n10d1m1u4_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_1 : value p021 p102 1 10 1 (.live [4, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_4 : value p021 p102 1 9 2 (.live [1, 4] 4) = 33 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join p021p102q1n10d1m1u3_1 (join p021p102q1n10d1m1u4_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_2 : value p021 p102 1 10 1 (.live [4, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u2_4 : value p021 p102 1 9 2 (.live [2, 4] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u3_2 (join p021p102q1n10d1m1u4_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_3 : value p021 p102 1 10 1 (.live [4, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 3] (by decide +kernel)
theorem p021p102q1n9d2m4u3_4 : value p021 p102 1 9 2 (.live [3, 4] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u4_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_5 : value p021 p102 1 10 1 (.live [3, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 5] (by decide +kernel)
theorem p021p102q1n9d2m4u4_3 : value p021 p102 1 9 2 (.live [4, 3] 4) = 44 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), (.live [3, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_5 (join p021p102q1n10d1m1u1_5 (join p021p102q1n10d1m1u2_5 (join p021p102q1n10d1m1u3_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_6 : value p021 p102 1 10 1 (.live [3, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 6] (by decide +kernel)
theorem p021p102q1n9d2m4u5_3 : value p021 p102 1 9 2 (.live [5, 3] 4) = 44 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_6 (join p021p102q1n10d1m1u1_6 (join p021p102q1n10d1m1u2_6 (join p021p102q1n10d1m1u3_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_7 : value p021 p102 1 10 1 (.live [3, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 7] (by decide +kernel)
theorem p021p102q1n9d2m4u6_3 : value p021 p102 1 9 2 (.live [6, 3] 4) = 44 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join p021p102q1n10d1m1u1_7 (join p021p102q1n10d1m1u2_7 (join p021p102q1n10d1m1u3_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_8 : value p021 p102 1 10 1 (.live [3, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_3 : value p021 p102 1 9 2 (.live [7, 3] 4) = 44 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join p021p102q1n10d1m1u2_8 (join p021p102q1n10d1m1u3_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u3_9 : value p021 p102 1 10 1 (.live [3, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [3, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_3 : value p021 p102 1 9 2 (.live [8, 3] 4) = 44 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), (.live [2, 9] 1), (.live [3, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join p021p102q1n10d1m1u2_9 (join p021p102q1n10d1m1u3_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u3_0 : value p021 p102 1 8 3 (.live [3, 0] 2) = 330 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m4u4_3 (join p021p102q1n9d2m4u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n8d3m3u4_0 : value p021 p102 1 8 3 (.live [4, 0] 3) = 940 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_5 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u5_0 : value p021 p102 1 8 3 (.live [5, 0] 3) = 950 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_6 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u6_0 : value p021 p102 1 8 3 (.live [6, 0] 3) = 960 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_7 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u7_0 : value p021 p102 1 8 3 (.live [7, 0] 3) = 970 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_8 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m1u0_3 : value p021 p102 1 7 4 (.live [0, 3] 1) = 5509 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_1 (join p021p102q1n8d3m2u1_0 (join p021p102q1n8d3m2u2_0 (join p021p102q1n8d3m2u3_0 (join p021p102q1n8d3m3u4_0 (join p021p102q1n8d3m3u5_0 (join p021p102q1n8d3m3u6_0 (join p021p102q1n8d3m3u7_0 doneSum))))))))
theorem p021p102q1n10d1m5u0_3 : value p021 p102 1 10 1 (.live [0, 3] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [0, 3] (by decide +kernel)
theorem p021p102q1n10d1m4u3_2 : value p021 p102 1 10 1 (.live [3, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u4_2 : value p021 p102 1 10 1 (.live [4, 2] 4) = 3 := by
  decide +kernel
theorem p021p102q1n9d2m6u2_0 : value p021 p102 1 9 2 (.live [2, 0] 6) = 35 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m5u0_3 (join p021p102q1n10d1m4u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m4u3_2 (join p021p102q1n10d1m4u4_2 (join p021p102q1n10d1m4u5_2 (join p021p102q1n10d1m4u6_2 (join p021p102q1n10d1m4u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u0_2 : value p021 p102 1 8 3 (.live [0, 2] 3) = 833 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 9 2) (join p021p102q1n9d2m6u1_0 (join p021p102q1n9d2m6u2_0 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m5u1_3 : value p021 p102 1 10 1 (.live [1, 3] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [1, 3] (by decide +kernel)
theorem p021p102q1n9d2m6u2_1 : value p021 p102 1 9 2 (.live [2, 1] 6) = 44 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m5u0_3 (join p021p102q1n10d1m5u1_3 (join p021p102q1n10d1m4u2_3 (join p021p102q1n10d1m4u3_2 (join p021p102q1n10d1m4u4_2 (join p021p102q1n10d1m4u5_2 (join p021p102q1n10d1m4u6_2 (join p021p102q1n10d1m4u7_2 (join p021p102q1n10d1m4u8_2 (join p021p102q1n10d1m4u9_2 doneSum))))))))))
theorem p021p102q1n8d3m3u1_2 : value p021 p102 1 8 3 (.live [1, 2] 3) = 924 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join p021p102q1n9d2m6u2_1 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m2u2_1 : value p021 p102 1 8 3 (.live [2, 1] 2) = 264 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_3 (join p021p102q1n9d2m4u1_3 (join p021p102q1n9d2m4u2_3 (join p021p102q1n9d2m4u3_2 (join p021p102q1n9d2m4u4_2 (join p021p102q1n9d2m4u5_2 (join p021p102q1n9d2m4u6_2 (join p021p102q1n9d2m4u7_2 (join p021p102q1n9d2m4u8_2 doneSum)))))))))
theorem p021p102q1n8d3m2u3_1 : value p021 p102 1 8 3 (.live [3, 1] 2) = 330 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_4 (join p021p102q1n9d2m4u1_4 (join p021p102q1n9d2m4u2_4 (join p021p102q1n9d2m4u3_4 (join p021p102q1n9d2m4u4_3 (join p021p102q1n9d2m4u5_3 (join p021p102q1n9d2m4u6_3 (join p021p102q1n9d2m4u7_3 (join p021p102q1n9d2m4u8_3 doneSum)))))))))
theorem p021p102q1n8d3m3u4_1 : value p021 p102 1 8 3 (.live [4, 1] 3) = 885 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_5 (join p021p102q1n9d2m6u1_5 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u5_1 : value p021 p102 1 8 3 (.live [5, 1] 3) = 904 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_6 (join p021p102q1n9d2m6u1_6 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u6_1 : value p021 p102 1 8 3 (.live [6, 1] 3) = 923 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_7 (join p021p102q1n9d2m6u1_7 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n8d3m3u7_1 : value p021 p102 1 8 3 (.live [7, 1] 3) = 942 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), (.live [1, 8] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m6u0_8 (join p021p102q1n9d2m6u1_8 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n7d4m1u1_3 : value p021 p102 1 7 4 (.live [1, 3] 1) = 6005 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_2 (join p021p102q1n8d3m3u1_2 (join p021p102q1n8d3m2u2_1 (join p021p102q1n8d3m2u3_1 (join p021p102q1n8d3m3u4_1 (join p021p102q1n8d3m3u5_1 (join p021p102q1n8d3m3u6_1 (join p021p102q1n8d3m3u7_1 doneSum))))))))
theorem p021p102q1n6d5m4u2_1 : value p021 p102 1 6 5 (.live [2, 1] 4) = 11514 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m1u0_3 (join p021p102q1n7d4m1u1_3 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n10d1m1u5_0 : value p021 p102 1 10 1 (.live [5, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_5 : value p021 p102 1 9 2 (.live [0, 5] 4) = 55 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join p021p102q1n10d1m1u3_0 (join p021p102q1n10d1m1u4_0 (join p021p102q1n10d1m1u5_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_1 : value p021 p102 1 10 1 (.live [5, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_5 : value p021 p102 1 9 2 (.live [1, 5] 4) = 44 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join p021p102q1n10d1m1u3_1 (join p021p102q1n10d1m1u4_1 (join p021p102q1n10d1m1u5_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_2 : value p021 p102 1 10 1 (.live [5, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u2_5 : value p021 p102 1 9 2 (.live [2, 5] 4) = 33 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u3_2 (join p021p102q1n10d1m1u4_2 (join p021p102q1n10d1m1u5_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_3 : value p021 p102 1 10 1 (.live [5, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 3] (by decide +kernel)
theorem p021p102q1n9d2m4u3_5 : value p021 p102 1 9 2 (.live [3, 5] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u4_3 (join p021p102q1n10d1m1u5_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_4 : value p021 p102 1 10 1 (.live [5, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 4] (by decide +kernel)
theorem p021p102q1n9d2m4u4_5 : value p021 p102 1 9 2 (.live [4, 5] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u5_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_6 : value p021 p102 1 10 1 (.live [4, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 6] (by decide +kernel)
theorem p021p102q1n9d2m4u5_4 : value p021 p102 1 9 2 (.live [5, 4] 4) = 55 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), (.live [3, 6] 1), (.live [4, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_6 (join p021p102q1n10d1m1u1_6 (join p021p102q1n10d1m1u2_6 (join p021p102q1n10d1m1u3_6 (join p021p102q1n10d1m1u4_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_7 : value p021 p102 1 10 1 (.live [4, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 7] (by decide +kernel)
theorem p021p102q1n9d2m4u6_4 : value p021 p102 1 9 2 (.live [6, 4] 4) = 55 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join p021p102q1n10d1m1u1_7 (join p021p102q1n10d1m1u2_7 (join p021p102q1n10d1m1u3_7 (join p021p102q1n10d1m1u4_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_8 : value p021 p102 1 10 1 (.live [4, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_4 : value p021 p102 1 9 2 (.live [7, 4] 4) = 55 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join p021p102q1n10d1m1u2_8 (join p021p102q1n10d1m1u3_8 (join p021p102q1n10d1m1u4_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u4_9 : value p021 p102 1 10 1 (.live [4, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [4, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_4 : value p021 p102 1 9 2 (.live [8, 4] 4) = 55 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), (.live [2, 9] 1), (.live [3, 9] 1), (.live [4, 9] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join p021p102q1n10d1m1u2_9 (join p021p102q1n10d1m1u3_9 (join p021p102q1n10d1m1u4_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u4_0 : value p021 p102 1 8 3 (.live [4, 0] 2) = 385 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_5 (join p021p102q1n9d2m4u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m1u0_4 : value p021 p102 1 7 4 (.live [0, 4] 1) = 4954 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_1 (join p021p102q1n8d3m2u1_0 (join p021p102q1n8d3m2u2_0 (join p021p102q1n8d3m2u3_0 (join p021p102q1n8d3m2u4_0 (join p021p102q1n8d3m3u5_0 (join p021p102q1n8d3m3u6_0 (join p021p102q1n8d3m3u7_0 doneSum))))))))
theorem p021p102q1n8d3m2u4_1 : value p021 p102 1 8 3 (.live [4, 1] 2) = 385 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_5 (join p021p102q1n9d2m4u1_5 (join p021p102q1n9d2m4u2_5 (join p021p102q1n9d2m4u3_5 (join p021p102q1n9d2m4u4_5 (join p021p102q1n9d2m4u5_4 (join p021p102q1n9d2m4u6_4 (join p021p102q1n9d2m4u7_4 (join p021p102q1n9d2m4u8_4 doneSum)))))))))
theorem p021p102q1n7d4m1u1_4 : value p021 p102 1 7 4 (.live [1, 4] 1) = 5505 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_2 (join p021p102q1n8d3m3u1_2 (join p021p102q1n8d3m2u2_1 (join p021p102q1n8d3m2u3_1 (join p021p102q1n8d3m2u4_1 (join p021p102q1n8d3m3u5_1 (join p021p102q1n8d3m3u6_1 (join p021p102q1n8d3m3u7_1 doneSum))))))))
theorem p021p102q1n6d5m4u3_1 : value p021 p102 1 6 5 (.live [3, 1] 4) = 10459 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m1u0_4 (join p021p102q1n7d4m1u1_4 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n10d1m1u6_0 : value p021 p102 1 10 1 (.live [6, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_6 : value p021 p102 1 9 2 (.live [0, 6] 4) = 66 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join p021p102q1n10d1m1u3_0 (join p021p102q1n10d1m1u4_0 (join p021p102q1n10d1m1u5_0 (join p021p102q1n10d1m1u6_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_1 : value p021 p102 1 10 1 (.live [6, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_6 : value p021 p102 1 9 2 (.live [1, 6] 4) = 55 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join p021p102q1n10d1m1u3_1 (join p021p102q1n10d1m1u4_1 (join p021p102q1n10d1m1u5_1 (join p021p102q1n10d1m1u6_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_2 : value p021 p102 1 10 1 (.live [6, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u2_6 : value p021 p102 1 9 2 (.live [2, 6] 4) = 44 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u3_2 (join p021p102q1n10d1m1u4_2 (join p021p102q1n10d1m1u5_2 (join p021p102q1n10d1m1u6_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_3 : value p021 p102 1 10 1 (.live [6, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 3] (by decide +kernel)
theorem p021p102q1n9d2m4u3_6 : value p021 p102 1 9 2 (.live [3, 6] 4) = 33 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u4_3 (join p021p102q1n10d1m1u5_3 (join p021p102q1n10d1m1u6_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_4 : value p021 p102 1 10 1 (.live [6, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 4] (by decide +kernel)
theorem p021p102q1n9d2m4u4_6 : value p021 p102 1 9 2 (.live [4, 6] 4) = 22 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u5_4 (join p021p102q1n10d1m1u6_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u6_5 : value p021 p102 1 10 1 (.live [6, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [6, 5] (by decide +kernel)
theorem p021p102q1n9d2m4u5_6 : value p021 p102 1 9 2 (.live [5, 6] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u6_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_7 : value p021 p102 1 10 1 (.live [5, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 7] (by decide +kernel)
theorem p021p102q1n9d2m4u6_5 : value p021 p102 1 9 2 (.live [6, 5] 4) = 66 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), (.live [2, 7] 1), (.live [3, 7] 1), (.live [4, 7] 1), (.live [5, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join p021p102q1n10d1m1u1_7 (join p021p102q1n10d1m1u2_7 (join p021p102q1n10d1m1u3_7 (join p021p102q1n10d1m1u4_7 (join p021p102q1n10d1m1u5_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_8 : value p021 p102 1 10 1 (.live [5, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_5 : value p021 p102 1 9 2 (.live [7, 5] 4) = 66 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), (.live [2, 8] 1), (.live [3, 8] 1), (.live [4, 8] 1), (.live [5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join p021p102q1n10d1m1u2_8 (join p021p102q1n10d1m1u3_8 (join p021p102q1n10d1m1u4_8 (join p021p102q1n10d1m1u5_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u5_9 : value p021 p102 1 10 1 (.live [5, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [5, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_5 : value p021 p102 1 9 2 (.live [8, 5] 4) = 66 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), (.live [2, 9] 1), (.live [3, 9] 1), (.live [4, 9] 1), (.live [5, 9] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join p021p102q1n10d1m1u2_9 (join p021p102q1n10d1m1u3_9 (join p021p102q1n10d1m1u4_9 (join p021p102q1n10d1m1u5_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u5_0 : value p021 p102 1 8 3 (.live [5, 0] 2) = 429 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_6 (join p021p102q1n9d2m4u1_6 (join p021p102q1n9d2m4u2_6 (join p021p102q1n9d2m4u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m1u0_5 : value p021 p102 1 7 4 (.live [0, 5] 1) = 4433 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_1 (join p021p102q1n8d3m2u1_0 (join p021p102q1n8d3m2u2_0 (join p021p102q1n8d3m2u3_0 (join p021p102q1n8d3m2u4_0 (join p021p102q1n8d3m2u5_0 (join p021p102q1n8d3m3u6_0 (join p021p102q1n8d3m3u7_0 doneSum))))))))
theorem p021p102q1n8d3m2u5_1 : value p021 p102 1 8 3 (.live [5, 1] 2) = 429 := by
  refine node p021 p102 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_6 (join p021p102q1n9d2m4u1_6 (join p021p102q1n9d2m4u2_6 (join p021p102q1n9d2m4u3_6 (join p021p102q1n9d2m4u4_6 (join p021p102q1n9d2m4u5_6 (join p021p102q1n9d2m4u6_5 (join p021p102q1n9d2m4u7_5 (join p021p102q1n9d2m4u8_5 doneSum)))))))))
theorem p021p102q1n7d4m1u1_5 : value p021 p102 1 7 4 (.live [1, 5] 1) = 5030 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m3u0_2 (join p021p102q1n8d3m3u1_2 (join p021p102q1n8d3m2u2_1 (join p021p102q1n8d3m2u3_1 (join p021p102q1n8d3m2u4_1 (join p021p102q1n8d3m2u5_1 (join p021p102q1n8d3m3u6_1 (join p021p102q1n8d3m3u7_1 doneSum))))))))
theorem p021p102q1n6d5m4u4_1 : value p021 p102 1 6 5 (.live [4, 1] 4) = 9463 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m1u0_5 (join p021p102q1n7d4m1u1_5 (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) (join (dead p021 p102 1 7 4) doneSum)))))))
theorem p021p102q1n10d1m1u7_0 : value p021 p102 1 10 1 (.live [7, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_7 : value p021 p102 1 9 2 (.live [0, 7] 4) = 77 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join p021p102q1n10d1m1u3_0 (join p021p102q1n10d1m1u4_0 (join p021p102q1n10d1m1u5_0 (join p021p102q1n10d1m1u6_0 (join p021p102q1n10d1m1u7_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u7_1 : value p021 p102 1 10 1 (.live [7, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_7 : value p021 p102 1 9 2 (.live [1, 7] 4) = 66 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), (.live [7, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join p021p102q1n10d1m1u3_1 (join p021p102q1n10d1m1u4_1 (join p021p102q1n10d1m1u5_1 (join p021p102q1n10d1m1u6_1 (join p021p102q1n10d1m1u7_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u7_2 : value p021 p102 1 10 1 (.live [7, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u2_7 : value p021 p102 1 9 2 (.live [2, 7] 4) = 55 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), (.live [7, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u3_2 (join p021p102q1n10d1m1u4_2 (join p021p102q1n10d1m1u5_2 (join p021p102q1n10d1m1u6_2 (join p021p102q1n10d1m1u7_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u7_3 : value p021 p102 1 10 1 (.live [7, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [7, 3] (by decide +kernel)
theorem p021p102q1n9d2m4u3_7 : value p021 p102 1 9 2 (.live [3, 7] 4) = 44 := by
  refine node p021 p102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), (.live [7, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u4_3 (join p021p102q1n10d1m1u5_3 (join p021p102q1n10d1m1u6_3 (join p021p102q1n10d1m1u7_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
end Races.Cert
