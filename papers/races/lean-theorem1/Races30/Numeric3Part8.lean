import Races30.Numeric3Part7
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q0n8d3m2u3_0 : value p021 p102 0 8 3 (.live [3, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [3, 0] (by decide +kernel)
theorem p021p102q0n8d3m2u4_0 : value p021 p102 0 8 3 (.live [4, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [4, 0] (by decide +kernel)
theorem p021p102q0n8d3m3u5_0 : value p021 p102 0 8 3 (.live [5, 0] 3) = 880 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_6 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u6_0 : value p021 p102 0 8 3 (.live [6, 0] 3) = 880 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_7 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u7_0 : value p021 p102 0 8 3 (.live [7, 0] 3) = 880 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_8 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u0_4 : value p021 p102 0 7 4 (.live [0, 4] 1) = 3520 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_1 (join p021p102q0n8d3m2u1_0 (join p021p102q0n8d3m2u2_0 (join p021p102q0n8d3m2u3_0 (join p021p102q0n8d3m2u4_0 (join p021p102q0n8d3m3u5_0 (join p021p102q0n8d3m3u6_0 (join p021p102q0n8d3m3u7_0 doneSum))))))))
theorem p021p102q0n9d2m6u2_0 : value p021 p102 0 9 2 (.live [2, 0] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 0] (by decide +kernel)
theorem p021p102q0n8d3m3u0_2 : value p021 p102 0 8 3 (.live [0, 2] 3) = 770 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u1_0 (join p021p102q0n9d2m6u2_0 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u2_1 : value p021 p102 0 9 2 (.live [2, 1] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 1] (by decide +kernel)
theorem p021p102q0n8d3m3u1_2 : value p021 p102 0 8 3 (.live [1, 2] 3) = 880 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u2_1 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m2u2_1 : value p021 p102 0 8 3 (.live [2, 1] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [2, 1] (by decide +kernel)
theorem p021p102q0n8d3m2u3_1 : value p021 p102 0 8 3 (.live [3, 1] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [3, 1] (by decide +kernel)
theorem p021p102q0n8d3m2u4_1 : value p021 p102 0 8 3 (.live [4, 1] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [4, 1] (by decide +kernel)
theorem p021p102q0n8d3m3u5_1 : value p021 p102 0 8 3 (.live [5, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_6 (join p021p102q0n9d2m6u1_6 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u6_1 : value p021 p102 0 8 3 (.live [6, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_7 (join p021p102q0n9d2m6u1_7 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u7_1 : value p021 p102 0 8 3 (.live [7, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), (.live [1, 8] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_8 (join p021p102q0n9d2m6u1_8 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u1_4 : value p021 p102 0 7 4 (.live [1, 4] 1) = 3960 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_2 (join p021p102q0n8d3m3u1_2 (join p021p102q0n8d3m2u2_1 (join p021p102q0n8d3m2u3_1 (join p021p102q0n8d3m2u4_1 (join p021p102q0n8d3m3u5_1 (join p021p102q0n8d3m3u6_1 (join p021p102q0n8d3m3u7_1 doneSum))))))))
theorem p021p102q0n9d2m6u3_0 : value p021 p102 0 9 2 (.live [3, 0] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 0] (by decide +kernel)
theorem p021p102q0n8d3m3u0_3 : value p021 p102 0 8 3 (.live [0, 3] 3) = 660 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u1_0 (join p021p102q0n9d2m6u2_0 (join p021p102q0n9d2m6u3_0 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u3_1 : value p021 p102 0 9 2 (.live [3, 1] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 1] (by decide +kernel)
theorem p021p102q0n8d3m3u1_3 : value p021 p102 0 8 3 (.live [1, 3] 3) = 770 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u2_1 (join p021p102q0n9d2m6u3_1 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u3_2 : value p021 p102 0 9 2 (.live [3, 2] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [3, 2] (by decide +kernel)
theorem p021p102q0n8d3m3u2_3 : value p021 p102 0 8 3 (.live [2, 3] 3) = 880 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join p021p102q0n9d2m6u3_2 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m2u3_2 : value p021 p102 0 8 3 (.live [3, 2] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [3, 2] (by decide +kernel)
theorem p021p102q0n8d3m2u4_2 : value p021 p102 0 8 3 (.live [4, 2] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [4, 2] (by decide +kernel)
theorem p021p102q0n8d3m3u5_2 : value p021 p102 0 8 3 (.live [5, 2] 3) = 660 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_6 (join p021p102q0n9d2m6u1_6 (join p021p102q0n9d2m6u2_6 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u6_2 : value p021 p102 0 8 3 (.live [6, 2] 3) = 660 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_7 (join p021p102q0n9d2m6u1_7 (join p021p102q0n9d2m6u2_7 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u7_2 : value p021 p102 0 8 3 (.live [7, 2] 3) = 660 := by
  refine node p021 p102 (states := [(.live [0, 8] 6), (.live [1, 8] 6), (.live [2, 8] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_8 (join p021p102q0n9d2m6u1_8 (join p021p102q0n9d2m6u2_8 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u2_4 : value p021 p102 0 7 4 (.live [2, 4] 1) = 4290 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_3 (join p021p102q0n8d3m3u1_3 (join p021p102q0n8d3m3u2_3 (join p021p102q0n8d3m2u3_2 (join p021p102q0n8d3m2u4_2 (join p021p102q0n8d3m3u5_2 (join p021p102q0n8d3m3u6_2 (join p021p102q0n8d3m3u7_2 doneSum))))))))
theorem p021p102q0n6d5m4u3_2 : value p021 p102 0 6 5 (.live [3, 2] 4) = 11770 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_4 (join p021p102q0n7d4m1u1_4 (join p021p102q0n7d4m1u2_4 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n8d3m2u5_0 : value p021 p102 0 8 3 (.live [5, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [5, 0] (by decide +kernel)
theorem p021p102q0n7d4m1u0_5 : value p021 p102 0 7 4 (.live [0, 5] 1) = 2640 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_1 (join p021p102q0n8d3m2u1_0 (join p021p102q0n8d3m2u2_0 (join p021p102q0n8d3m2u3_0 (join p021p102q0n8d3m2u4_0 (join p021p102q0n8d3m2u5_0 (join p021p102q0n8d3m3u6_0 (join p021p102q0n8d3m3u7_0 doneSum))))))))
theorem p021p102q0n8d3m2u5_1 : value p021 p102 0 8 3 (.live [5, 1] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [5, 1] (by decide +kernel)
theorem p021p102q0n7d4m1u1_5 : value p021 p102 0 7 4 (.live [1, 5] 1) = 3190 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_2 (join p021p102q0n8d3m3u1_2 (join p021p102q0n8d3m2u2_1 (join p021p102q0n8d3m2u3_1 (join p021p102q0n8d3m2u4_1 (join p021p102q0n8d3m2u5_1 (join p021p102q0n8d3m3u6_1 (join p021p102q0n8d3m3u7_1 doneSum))))))))
theorem p021p102q0n8d3m2u5_2 : value p021 p102 0 8 3 (.live [5, 2] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [5, 2] (by decide +kernel)
theorem p021p102q0n7d4m1u2_5 : value p021 p102 0 7 4 (.live [2, 5] 1) = 3630 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_3 (join p021p102q0n8d3m3u1_3 (join p021p102q0n8d3m3u2_3 (join p021p102q0n8d3m2u3_2 (join p021p102q0n8d3m2u4_2 (join p021p102q0n8d3m2u5_2 (join p021p102q0n8d3m3u6_2 (join p021p102q0n8d3m3u7_2 doneSum))))))))
theorem p021p102q0n6d5m4u4_2 : value p021 p102 0 6 5 (.live [4, 2] 4) = 9460 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_5 (join p021p102q0n7d4m1u1_5 (join p021p102q0n7d4m1u2_5 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n8d3m2u6_0 : value p021 p102 0 8 3 (.live [6, 0] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [6, 0] (by decide +kernel)
theorem p021p102q0n7d4m1u0_6 : value p021 p102 0 7 4 (.live [0, 6] 1) = 1760 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_1 (join p021p102q0n8d3m2u1_0 (join p021p102q0n8d3m2u2_0 (join p021p102q0n8d3m2u3_0 (join p021p102q0n8d3m2u4_0 (join p021p102q0n8d3m2u5_0 (join p021p102q0n8d3m2u6_0 (join p021p102q0n8d3m3u7_0 doneSum))))))))
theorem p021p102q0n8d3m2u6_1 : value p021 p102 0 8 3 (.live [6, 1] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [6, 1] (by decide +kernel)
theorem p021p102q0n7d4m1u1_6 : value p021 p102 0 7 4 (.live [1, 6] 1) = 2420 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_2 (join p021p102q0n8d3m3u1_2 (join p021p102q0n8d3m2u2_1 (join p021p102q0n8d3m2u3_1 (join p021p102q0n8d3m2u4_1 (join p021p102q0n8d3m2u5_1 (join p021p102q0n8d3m2u6_1 (join p021p102q0n8d3m3u7_1 doneSum))))))))
theorem p021p102q0n8d3m2u6_2 : value p021 p102 0 8 3 (.live [6, 2] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [6, 2] (by decide +kernel)
theorem p021p102q0n7d4m1u2_6 : value p021 p102 0 7 4 (.live [2, 6] 1) = 2970 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m3u0_3 (join p021p102q0n8d3m3u1_3 (join p021p102q0n8d3m3u2_3 (join p021p102q0n8d3m2u3_2 (join p021p102q0n8d3m2u4_2 (join p021p102q0n8d3m2u5_2 (join p021p102q0n8d3m2u6_2 (join p021p102q0n8d3m3u7_2 doneSum))))))))
theorem p021p102q0n6d5m4u5_2 : value p021 p102 0 6 5 (.live [5, 2] 4) = 7150 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), (.live [2, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_6 (join p021p102q0n7d4m1u1_6 (join p021p102q0n7d4m1u2_6 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n5d6m6u2_1 : value p021 p102 0 5 6 (.live [2, 1] 6) = 128465 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m5u0_3 (join p021p102q0n6d5m5u1_3 (join p021p102q0n6d5m4u2_3 (join p021p102q0n6d5m4u3_2 (join p021p102q0n6d5m4u4_2 (join p021p102q0n6d5m4u5_2 doneSum))))))
theorem p021p102q0n4d7m3u1_2 : value p021 p102 0 4 7 (.live [1, 2] 3) = 1459025 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) (join p021p102q0n5d6m6u2_1 (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) doneSum)))))
theorem p021p102q0n8d3m2u0_2 : value p021 p102 0 8 3 (.live [0, 2] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [0, 2] (by decide +kernel)
theorem p021p102q0n9d2m6u0_3 : value p021 p102 0 9 2 (.live [0, 3] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 3] (by decide +kernel)
theorem p021p102q0n9d2m6u1_3 : value p021 p102 0 9 2 (.live [1, 3] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 3] (by decide +kernel)
theorem p021p102q0n8d3m3u2_1 : value p021 p102 0 8 3 (.live [2, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_3 (join p021p102q0n9d2m6u1_3 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n9d2m6u0_4 : value p021 p102 0 9 2 (.live [0, 4] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [0, 4] (by decide +kernel)
theorem p021p102q0n9d2m6u1_4 : value p021 p102 0 9 2 (.live [1, 4] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [1, 4] (by decide +kernel)
theorem p021p102q0n8d3m3u3_1 : value p021 p102 0 8 3 (.live [3, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_4 (join p021p102q0n9d2m6u1_4 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u4_1 : value p021 p102 0 8 3 (.live [4, 1] 3) = 770 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_5 (join p021p102q0n9d2m6u1_5 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u1_0 : value p021 p102 0 7 4 (.live [1, 0] 1) = 5500 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m2u0_2 (join p021p102q0n8d3m3u1_2 (join p021p102q0n8d3m3u2_1 (join p021p102q0n8d3m3u3_1 (join p021p102q0n8d3m3u4_1 (join p021p102q0n8d3m3u5_1 (join p021p102q0n8d3m3u6_1 (join p021p102q0n8d3m3u7_1 doneSum))))))))
theorem p021p102q0n6d5m4u0_1 : value p021 p102 0 6 5 (.live [0, 1] 4) = 5500 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 7 4) (join p021p102q0n7d4m1u1_0 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n6d5m5u1_0 : value p021 p102 0 6 5 (.live [1, 0] 5) = 46316 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_2 (join p021p102q0n7d4m3u1_2 (join p021p102q0n7d4m3u2_1 (join p021p102q0n7d4m3u3_1 (join p021p102q0n7d4m3u4_1 (join p021p102q0n7d4m3u5_1 (join p021p102q0n7d4m3u6_1 doneSum)))))))
theorem p021p102q0n9d2m5u0_4 : value p021 p102 0 9 2 (.live [0, 4] 5) = 100 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m3u1_0 (join p021p102q0n10d1m3u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n9d2m4u1_4 : value p021 p102 0 9 2 (.live [1, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [1, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u2_4 : value p021 p102 0 9 2 (.live [2, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [2, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u3_4 : value p021 p102 0 9 2 (.live [3, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u4_3 : value p021 p102 0 9 2 (.live [4, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 3] (by decide +kernel)
theorem p021p102q0n9d2m4u5_3 : value p021 p102 0 9 2 (.live [5, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 3] (by decide +kernel)
theorem p021p102q0n9d2m4u6_3 : value p021 p102 0 9 2 (.live [6, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 3] (by decide +kernel)
theorem p021p102q0n9d2m4u7_3 : value p021 p102 0 9 2 (.live [7, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 3] (by decide +kernel)
theorem p021p102q0n9d2m4u8_3 : value p021 p102 0 9 2 (.live [8, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 3] (by decide +kernel)
theorem p021p102q0n8d3m6u3_0 : value p021 p102 0 8 3 (.live [3, 0] 6) = 100 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_4 (join p021p102q0n9d2m4u1_4 (join p021p102q0n9d2m4u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m4u4_3 (join p021p102q0n9d2m4u5_3 (join p021p102q0n9d2m4u6_3 (join p021p102q0n9d2m4u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u0_3 : value p021 p102 0 7 4 (.live [0, 3] 3) = 5250 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u1_0 (join p021p102q0n8d3m6u2_0 (join p021p102q0n8d3m6u3_0 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u1_4 : value p021 p102 0 9 2 (.live [1, 4] 5) = 91 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m6u3_1 : value p021 p102 0 8 3 (.live [3, 1] 6) = 191 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 5), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_4 (join p021p102q0n9d2m5u1_4 (join p021p102q0n9d2m4u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m4u4_3 (join p021p102q0n9d2m4u5_3 (join p021p102q0n9d2m4u6_3 (join p021p102q0n9d2m4u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u1_3 : value p021 p102 0 7 4 (.live [1, 3] 3) = 6322 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u2_1 (join p021p102q0n8d3m6u3_1 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u2_4 : value p021 p102 0 9 2 (.live [2, 4] 5) = 83 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m6u3_2 : value p021 p102 0 8 3 (.live [3, 2] 6) = 274 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 5), (.live [2, 4] 5), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_4 (join p021p102q0n9d2m5u1_4 (join p021p102q0n9d2m5u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m4u4_3 (join p021p102q0n9d2m4u5_3 (join p021p102q0n9d2m4u6_3 (join p021p102q0n9d2m4u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u2_3 : value p021 p102 0 7 4 (.live [2, 3] 3) = 7204 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u3_2 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m4u0_3 : value p021 p102 0 9 2 (.live [0, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [0, 3] (by decide +kernel)
theorem p021p102q0n9d2m5u3_2 : value p021 p102 0 9 2 (.live [3, 2] 5) = 76 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n9d2m5u4_2 : value p021 p102 0 9 2 (.live [4, 2] 5) = 70 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m6u2_4 : value p021 p102 0 8 3 (.live [2, 4] 6) = 146 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_3 (join p021p102q0n9d2m4u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m5u3_2 (join p021p102q0n9d2m5u4_2 (join p021p102q0n9d2m4u5_2 (join p021p102q0n9d2m4u6_2 (join p021p102q0n9d2m4u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u3_2 : value p021 p102 0 7 4 (.live [3, 2] 3) = 5645 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_4 (join p021p102q0n8d3m6u1_4 (join p021p102q0n8d3m6u2_4 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u5_2 : value p021 p102 0 9 2 (.live [5, 2] 5) = 65 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m6u2_5 : value p021 p102 0 8 3 (.live [2, 5] 6) = 211 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_3 (join p021p102q0n9d2m4u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m5u3_2 (join p021p102q0n9d2m5u4_2 (join p021p102q0n9d2m5u5_2 (join p021p102q0n9d2m4u6_2 (join p021p102q0n9d2m4u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u4_2 : value p021 p102 0 7 4 (.live [4, 2] 3) = 5840 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_5 (join p021p102q0n8d3m6u1_5 (join p021p102q0n8d3m6u2_5 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u6_2 : value p021 p102 0 9 2 (.live [6, 2] 5) = 61 := by
  refine node p021 p102 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m6u2_6 : value p021 p102 0 8 3 (.live [2, 6] 6) = 272 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_3 (join p021p102q0n9d2m4u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m5u3_2 (join p021p102q0n9d2m5u4_2 (join p021p102q0n9d2m5u5_2 (join p021p102q0n9d2m5u6_2 (join p021p102q0n9d2m4u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u5_2 : value p021 p102 0 7 4 (.live [5, 2] 3) = 6023 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_6 (join p021p102q0n8d3m6u1_6 (join p021p102q0n8d3m6u2_6 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u7_2 : value p021 p102 0 9 2 (.live [7, 2] 5) = 58 := by
  refine node p021 p102 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8] 3), (.live [6, 8] 3), (.live [7, 8] 3), (.live [8, 7] 3), (.live [9, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_8 (join p021p102q0n10d1m3u1_8 (join p021p102q0n10d1m3u2_8 (join p021p102q0n10d1m3u3_8 (join p021p102q0n10d1m3u4_8 (join p021p102q0n10d1m3u5_8 (join p021p102q0n10d1m3u6_8 (join p021p102q0n10d1m3u7_8 (join p021p102q0n10d1m3u8_7 (join p021p102q0n10d1m3u9_7 doneSum))))))))))
theorem p021p102q0n8d3m6u2_7 : value p021 p102 0 8 3 (.live [2, 7] 6) = 330 := by
  refine node p021 p102 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_3 (join p021p102q0n9d2m4u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m5u3_2 (join p021p102q0n9d2m5u4_2 (join p021p102q0n9d2m5u5_2 (join p021p102q0n9d2m5u6_2 (join p021p102q0n9d2m5u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u6_2 : value p021 p102 0 7 4 (.live [6, 2] 3) = 6197 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_7 (join p021p102q0n8d3m6u1_7 (join p021p102q0n8d3m6u2_7 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m5u2_0 : value p021 p102 0 6 5 (.live [2, 0] 5) = 42481 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_3 (join p021p102q0n7d4m3u1_3 (join p021p102q0n7d4m3u2_3 (join p021p102q0n7d4m3u3_2 (join p021p102q0n7d4m3u4_2 (join p021p102q0n7d4m3u5_2 (join p021p102q0n7d4m3u6_2 doneSum)))))))
theorem p021p102q0n9d2m5u0_5 : value p021 p102 0 9 2 (.live [0, 5] 5) = 100 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m3u1_0 (join p021p102q0n10d1m3u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n9d2m4u1_5 : value p021 p102 0 9 2 (.live [1, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [1, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u2_5 : value p021 p102 0 9 2 (.live [2, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [2, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u3_5 : value p021 p102 0 9 2 (.live [3, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u4_5 : value p021 p102 0 9 2 (.live [4, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u5_4 : value p021 p102 0 9 2 (.live [5, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u6_4 : value p021 p102 0 9 2 (.live [6, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u7_4 : value p021 p102 0 9 2 (.live [7, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 4] (by decide +kernel)
theorem p021p102q0n9d2m4u8_4 : value p021 p102 0 9 2 (.live [8, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 4] (by decide +kernel)
theorem p021p102q0n8d3m6u4_0 : value p021 p102 0 8 3 (.live [4, 0] 6) = 100 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_5 (join p021p102q0n9d2m4u1_5 (join p021p102q0n9d2m4u2_5 (join p021p102q0n9d2m4u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m4u5_4 (join p021p102q0n9d2m4u6_4 (join p021p102q0n9d2m4u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u0_4 : value p021 p102 0 7 4 (.live [0, 4] 3) = 4360 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u1_0 (join p021p102q0n8d3m6u2_0 (join p021p102q0n8d3m6u3_0 (join p021p102q0n8d3m6u4_0 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u1_5 : value p021 p102 0 9 2 (.live [1, 5] 5) = 91 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m6u4_1 : value p021 p102 0 8 3 (.live [4, 1] 6) = 191 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_5 (join p021p102q0n9d2m5u1_5 (join p021p102q0n9d2m4u2_5 (join p021p102q0n9d2m4u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m4u5_4 (join p021p102q0n9d2m4u6_4 (join p021p102q0n9d2m4u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u1_4 : value p021 p102 0 7 4 (.live [1, 4] 3) = 5523 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u2_1 (join p021p102q0n8d3m6u3_1 (join p021p102q0n8d3m6u4_1 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u2_5 : value p021 p102 0 9 2 (.live [2, 5] 5) = 83 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m6u4_2 : value p021 p102 0 8 3 (.live [4, 2] 6) = 274 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 5), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_5 (join p021p102q0n9d2m5u1_5 (join p021p102q0n9d2m5u2_5 (join p021p102q0n9d2m4u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m4u5_4 (join p021p102q0n9d2m4u6_4 (join p021p102q0n9d2m4u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u2_4 : value p021 p102 0 7 4 (.live [2, 4] 3) = 6488 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u3_2 (join p021p102q0n8d3m6u4_2 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u3_5 : value p021 p102 0 9 2 (.live [3, 5] 5) = 76 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m6u4_3 : value p021 p102 0 8 3 (.live [4, 3] 6) = 350 := by
  refine node p021 p102 (states := [(.live [0, 5] 5), (.live [1, 5] 5), (.live [2, 5] 5), (.live [3, 5] 5), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_5 (join p021p102q0n9d2m5u1_5 (join p021p102q0n9d2m5u2_5 (join p021p102q0n9d2m5u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m4u5_4 (join p021p102q0n9d2m4u6_4 (join p021p102q0n9d2m4u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u3_4 : value p021 p102 0 7 4 (.live [3, 4] 3) = 7280 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u4_3 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m4u0_4 : value p021 p102 0 9 2 (.live [0, 4] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [0, 4] (by decide +kernel)
theorem p021p102q0n9d2m5u4_3 : value p021 p102 0 9 2 (.live [4, 3] 5) = 70 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n9d2m5u5_3 : value p021 p102 0 9 2 (.live [5, 3] 5) = 65 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m6u3_5 : value p021 p102 0 8 3 (.live [3, 5] 6) = 135 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_4 (join p021p102q0n9d2m4u1_4 (join p021p102q0n9d2m4u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m5u4_3 (join p021p102q0n9d2m5u5_3 (join p021p102q0n9d2m4u6_3 (join p021p102q0n9d2m4u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u4_3 : value p021 p102 0 7 4 (.live [4, 3] 3) = 4985 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_5 (join p021p102q0n8d3m6u1_5 (join p021p102q0n8d3m6u2_5 (join p021p102q0n8d3m6u3_5 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u6_3 : value p021 p102 0 9 2 (.live [6, 3] 5) = 61 := by
  refine node p021 p102 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m6u3_6 : value p021 p102 0 8 3 (.live [3, 6] 6) = 196 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_4 (join p021p102q0n9d2m4u1_4 (join p021p102q0n9d2m4u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m5u4_3 (join p021p102q0n9d2m5u5_3 (join p021p102q0n9d2m5u6_3 (join p021p102q0n9d2m4u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u5_3 : value p021 p102 0 7 4 (.live [5, 3] 3) = 5229 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_6 (join p021p102q0n8d3m6u1_6 (join p021p102q0n8d3m6u2_6 (join p021p102q0n8d3m6u3_6 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u7_3 : value p021 p102 0 9 2 (.live [7, 3] 5) = 58 := by
  refine node p021 p102 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8] 3), (.live [6, 8] 3), (.live [7, 8] 3), (.live [8, 7] 3), (.live [9, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_8 (join p021p102q0n10d1m3u1_8 (join p021p102q0n10d1m3u2_8 (join p021p102q0n10d1m3u3_8 (join p021p102q0n10d1m3u4_8 (join p021p102q0n10d1m3u5_8 (join p021p102q0n10d1m3u6_8 (join p021p102q0n10d1m3u7_8 (join p021p102q0n10d1m3u8_7 (join p021p102q0n10d1m3u9_7 doneSum))))))))))
theorem p021p102q0n8d3m6u3_7 : value p021 p102 0 8 3 (.live [3, 7] 6) = 254 := by
  refine node p021 p102 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_4 (join p021p102q0n9d2m4u1_4 (join p021p102q0n9d2m4u2_4 (join p021p102q0n9d2m4u3_4 (join p021p102q0n9d2m5u4_3 (join p021p102q0n9d2m5u5_3 (join p021p102q0n9d2m5u6_3 (join p021p102q0n9d2m5u7_3 (join p021p102q0n9d2m4u8_3 doneSum)))))))))
theorem p021p102q0n7d4m3u6_3 : value p021 p102 0 7 4 (.live [6, 3] 3) = 5461 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_7 (join p021p102q0n8d3m6u1_7 (join p021p102q0n8d3m6u2_7 (join p021p102q0n8d3m6u3_7 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m5u3_0 : value p021 p102 0 6 5 (.live [3, 0] 5) = 39326 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_4 (join p021p102q0n7d4m3u1_4 (join p021p102q0n7d4m3u2_4 (join p021p102q0n7d4m3u3_4 (join p021p102q0n7d4m3u4_3 (join p021p102q0n7d4m3u5_3 (join p021p102q0n7d4m3u6_3 doneSum)))))))
theorem p021p102q0n6d5m4u4_0 : value p021 p102 0 6 5 (.live [4, 0] 4) = 2640 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_5 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n6d5m4u5_0 : value p021 p102 0 6 5 (.live [5, 0] 4) = 1760 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_6 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n5d6m6u0_3 : value p021 p102 0 5 6 (.live [0, 3] 6) = 138023 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m4u0_1 (join p021p102q0n6d5m5u1_0 (join p021p102q0n6d5m5u2_0 (join p021p102q0n6d5m5u3_0 (join p021p102q0n6d5m4u4_0 (join p021p102q0n6d5m4u5_0 doneSum))))))
theorem p021p102q0n8d3m2u0_3 : value p021 p102 0 8 3 (.live [0, 3] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [0, 3] (by decide +kernel)
theorem p021p102q0n9d2m6u2_4 : value p021 p102 0 9 2 (.live [2, 4] 6) = 0 :=
  forced_value p021 p102 0 9 2 6 [2, 4] (by decide +kernel)
theorem p021p102q0n8d3m3u3_2 : value p021 p102 0 8 3 (.live [3, 2] 3) = 660 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_4 (join p021p102q0n9d2m6u1_4 (join p021p102q0n9d2m6u2_4 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n8d3m3u4_2 : value p021 p102 0 8 3 (.live [4, 2] 3) = 660 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m6u0_5 (join p021p102q0n9d2m6u1_5 (join p021p102q0n9d2m6u2_5 (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) (join (full p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m1u2_0 : value p021 p102 0 7 4 (.live [2, 0] 1) = 4950 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m2u0_3 (join p021p102q0n8d3m3u1_3 (join p021p102q0n8d3m3u2_3 (join p021p102q0n8d3m3u3_2 (join p021p102q0n8d3m3u4_2 (join p021p102q0n8d3m3u5_2 (join p021p102q0n8d3m3u6_2 (join p021p102q0n8d3m3u7_2 doneSum))))))))
theorem p021p102q0n6d5m4u0_2 : value p021 p102 0 6 5 (.live [0, 2] 4) = 10450 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 7 4) (join p021p102q0n7d4m1u1_0 (join p021p102q0n7d4m1u2_0 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n8d3m2u1_3 : value p021 p102 0 8 3 (.live [1, 3] 2) = 0 :=
  forced_value p021 p102 0 8 3 2 [1, 3] (by decide +kernel)
theorem p021p102q0n7d4m1u2_1 : value p021 p102 0 7 4 (.live [2, 1] 1) = 4180 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m2u0_3 (join p021p102q0n8d3m2u1_3 (join p021p102q0n8d3m3u2_3 (join p021p102q0n8d3m3u3_2 (join p021p102q0n8d3m3u4_2 (join p021p102q0n8d3m3u5_2 (join p021p102q0n8d3m3u6_2 (join p021p102q0n8d3m3u7_2 doneSum))))))))
theorem p021p102q0n6d5m4u1_2 : value p021 p102 0 6 5 (.live [1, 2] 4) = 4180 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join p021p102q0n7d4m1u2_1 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n6d5m5u2_1 : value p021 p102 0 6 5 (.live [2, 1] 5) = 42481 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_3 (join p021p102q0n7d4m3u1_3 (join p021p102q0n7d4m3u2_3 (join p021p102q0n7d4m3u3_2 (join p021p102q0n7d4m3u4_2 (join p021p102q0n7d4m3u5_2 (join p021p102q0n7d4m3u6_2 doneSum)))))))
theorem p021p102q0n6d5m5u3_1 : value p021 p102 0 6 5 (.live [3, 1] 5) = 39326 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_4 (join p021p102q0n7d4m3u1_4 (join p021p102q0n7d4m3u2_4 (join p021p102q0n7d4m3u3_4 (join p021p102q0n7d4m3u4_3 (join p021p102q0n7d4m3u5_3 (join p021p102q0n7d4m3u6_3 doneSum)))))))
theorem p021p102q0n6d5m4u4_1 : value p021 p102 0 6 5 (.live [4, 1] 4) = 5830 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_5 (join p021p102q0n7d4m1u1_5 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n6d5m4u5_1 : value p021 p102 0 6 5 (.live [5, 1] 4) = 4180 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m1u0_6 (join p021p102q0n7d4m1u1_6 (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) (join (dead p021 p102 0 7 4) doneSum)))))))
theorem p021p102q0n5d6m6u1_3 : value p021 p102 0 5 6 (.live [1, 3] 6) = 106447 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m4u0_2 (join p021p102q0n6d5m4u1_2 (join p021p102q0n6d5m5u2_1 (join p021p102q0n6d5m5u3_1 (join p021p102q0n6d5m4u4_1 (join p021p102q0n6d5m4u5_1 doneSum))))))
theorem p021p102q0n4d7m3u2_1 : value p021 p102 0 4 7 (.live [2, 1] 3) = 1242390 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n5d6m6u0_3 (join p021p102q0n5d6m6u1_3 (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) doneSum)))))
theorem p021p102q0n9d2m5u0_6 : value p021 p102 0 9 2 (.live [0, 6] 5) = 100 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m3u1_0 (join p021p102q0n10d1m3u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n9d2m4u1_6 : value p021 p102 0 9 2 (.live [1, 6] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [1, 6] (by decide +kernel)
theorem p021p102q0n9d2m4u2_6 : value p021 p102 0 9 2 (.live [2, 6] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [2, 6] (by decide +kernel)
theorem p021p102q0n9d2m4u3_6 : value p021 p102 0 9 2 (.live [3, 6] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 6] (by decide +kernel)
theorem p021p102q0n9d2m4u4_6 : value p021 p102 0 9 2 (.live [4, 6] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 6] (by decide +kernel)
theorem p021p102q0n9d2m4u5_6 : value p021 p102 0 9 2 (.live [5, 6] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 6] (by decide +kernel)
theorem p021p102q0n9d2m4u6_5 : value p021 p102 0 9 2 (.live [6, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u7_5 : value p021 p102 0 9 2 (.live [7, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 5] (by decide +kernel)
theorem p021p102q0n9d2m4u8_5 : value p021 p102 0 9 2 (.live [8, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 5] (by decide +kernel)
theorem p021p102q0n8d3m6u5_0 : value p021 p102 0 8 3 (.live [5, 0] 6) = 100 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_6 (join p021p102q0n9d2m4u1_6 (join p021p102q0n9d2m4u2_6 (join p021p102q0n9d2m4u3_6 (join p021p102q0n9d2m4u4_6 (join p021p102q0n9d2m4u5_6 (join p021p102q0n9d2m4u6_5 (join p021p102q0n9d2m4u7_5 (join p021p102q0n9d2m4u8_5 doneSum)))))))))
theorem p021p102q0n7d4m3u0_5 : value p021 p102 0 7 4 (.live [0, 5] 3) = 3470 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u1_0 (join p021p102q0n8d3m6u2_0 (join p021p102q0n8d3m6u3_0 (join p021p102q0n8d3m6u4_0 (join p021p102q0n8d3m6u5_0 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u1_6 : value p021 p102 0 9 2 (.live [1, 6] 5) = 91 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m6u5_1 : value p021 p102 0 8 3 (.live [5, 1] 6) = 191 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_6 (join p021p102q0n9d2m5u1_6 (join p021p102q0n9d2m4u2_6 (join p021p102q0n9d2m4u3_6 (join p021p102q0n9d2m4u4_6 (join p021p102q0n9d2m4u5_6 (join p021p102q0n9d2m4u6_5 (join p021p102q0n9d2m4u7_5 (join p021p102q0n9d2m4u8_5 doneSum)))))))))
theorem p021p102q0n7d4m3u1_5 : value p021 p102 0 7 4 (.live [1, 5] 3) = 4724 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u2_1 (join p021p102q0n8d3m6u3_1 (join p021p102q0n8d3m6u4_1 (join p021p102q0n8d3m6u5_1 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u2_6 : value p021 p102 0 9 2 (.live [2, 6] 5) = 83 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m6u5_2 : value p021 p102 0 8 3 (.live [5, 2] 6) = 274 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_6 (join p021p102q0n9d2m5u1_6 (join p021p102q0n9d2m5u2_6 (join p021p102q0n9d2m4u3_6 (join p021p102q0n9d2m4u4_6 (join p021p102q0n9d2m4u5_6 (join p021p102q0n9d2m4u6_5 (join p021p102q0n9d2m4u7_5 (join p021p102q0n9d2m4u8_5 doneSum)))))))))
theorem p021p102q0n7d4m3u2_5 : value p021 p102 0 7 4 (.live [2, 5] 3) = 5772 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u3_2 (join p021p102q0n8d3m6u4_2 (join p021p102q0n8d3m6u5_2 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u3_6 : value p021 p102 0 9 2 (.live [3, 6] 5) = 76 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n8d3m6u5_3 : value p021 p102 0 8 3 (.live [5, 3] 6) = 350 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_6 (join p021p102q0n9d2m5u1_6 (join p021p102q0n9d2m5u2_6 (join p021p102q0n9d2m5u3_6 (join p021p102q0n9d2m4u4_6 (join p021p102q0n9d2m4u5_6 (join p021p102q0n9d2m4u6_5 (join p021p102q0n9d2m4u7_5 (join p021p102q0n9d2m4u8_5 doneSum)))))))))
theorem p021p102q0n7d4m3u3_5 : value p021 p102 0 7 4 (.live [3, 5] 3) = 6640 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u4_3 (join p021p102q0n8d3m6u5_3 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u4_6 : value p021 p102 0 9 2 (.live [4, 6] 5) = 70 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
end Races.Cert
