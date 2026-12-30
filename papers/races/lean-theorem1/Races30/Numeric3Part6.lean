import Races30.Numeric3Part5
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q0n9d2m1u0_4 : value p021 p102 0 9 2 (.live [0, 4] 1) = 60 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m2u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u3_0 : value p021 p102 0 8 3 (.live [3, 0] 4) = 60 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_4 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u5_0 : value p021 p102 0 10 1 (.live [5, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 0] (by decide +kernel)
theorem p021p102q0n9d2m1u0_5 : value p021 p102 0 9 2 (.live [0, 5] 1) = 50 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m2u4_0 (join p021p102q0n10d1m2u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u4_0 : value p021 p102 0 8 3 (.live [4, 0] 4) = 50 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_5 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u6_0 : value p021 p102 0 10 1 (.live [6, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 0] (by decide +kernel)
theorem p021p102q0n9d2m1u0_6 : value p021 p102 0 9 2 (.live [0, 6] 1) = 40 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m2u4_0 (join p021p102q0n10d1m2u5_0 (join p021p102q0n10d1m2u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u5_0 : value p021 p102 0 8 3 (.live [5, 0] 4) = 40 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_6 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u7_0 : value p021 p102 0 10 1 (.live [7, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 0] (by decide +kernel)
theorem p021p102q0n9d2m1u0_7 : value p021 p102 0 9 2 (.live [0, 7] 1) = 30 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 2), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m2u4_0 (join p021p102q0n10d1m2u5_0 (join p021p102q0n10d1m2u6_0 (join p021p102q0n10d1m2u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u6_0 : value p021 p102 0 8 3 (.live [6, 0] 4) = 30 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_0 : value p021 p102 0 10 1 (.live [8, 0] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 0] (by decide +kernel)
theorem p021p102q0n9d2m1u0_8 : value p021 p102 0 9 2 (.live [0, 8] 1) = 20 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 2), (.live [7, 0] 2), (.live [8, 0] 2), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m2u1_0 (join p021p102q0n10d1m2u2_0 (join p021p102q0n10d1m2u3_0 (join p021p102q0n10d1m2u4_0 (join p021p102q0n10d1m2u5_0 (join p021p102q0n10d1m2u6_0 (join p021p102q0n10d1m2u7_0 (join p021p102q0n10d1m2u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n8d3m4u7_0 : value p021 p102 0 8 3 (.live [7, 0] 4) = 20 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_8 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n7d4m2u0_2 : value p021 p102 0 7 4 (.live [0, 2] 2) = 432 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m4u0_1 (join p021p102q0n8d3m4u1_0 (join p021p102q0n8d3m4u2_0 (join p021p102q0n8d3m4u3_0 (join p021p102q0n8d3m4u4_0 (join p021p102q0n8d3m4u5_0 (join p021p102q0n8d3m4u6_0 (join p021p102q0n8d3m4u7_0 doneSum))))))))
theorem p021p102q0n10d1m3u1_0 : value p021 p102 0 10 1 (.live [1, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_0 : value p021 p102 0 10 1 (.live [2, 0] 3) = 10 := by
  decide +kernel
theorem p021p102q0n9d2m5u0_3 : value p021 p102 0 9 2 (.live [0, 3] 5) = 100 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m3u1_0 (join p021p102q0n10d1m3u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n10d1m3u0_2 : value p021 p102 0 10 1 (.live [0, 2] 3) = 9 := by
  decide +kernel
theorem p021p102q0n9d2m5u1_3 : value p021 p102 0 9 2 (.live [1, 3] 5) = 91 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n9d2m4u2_3 : value p021 p102 0 9 2 (.live [2, 3] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [2, 3] (by decide +kernel)
theorem p021p102q0n9d2m4u3_2 : value p021 p102 0 9 2 (.live [3, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u4_2 : value p021 p102 0 9 2 (.live [4, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u5_2 : value p021 p102 0 9 2 (.live [5, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u6_2 : value p021 p102 0 9 2 (.live [6, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u7_2 : value p021 p102 0 9 2 (.live [7, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u8_2 : value p021 p102 0 9 2 (.live [8, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 2] (by decide +kernel)
theorem p021p102q0n8d3m6u2_1 : value p021 p102 0 8 3 (.live [2, 1] 6) = 191 := by
  refine node p021 p102 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_3 (join p021p102q0n9d2m5u1_3 (join p021p102q0n9d2m4u2_3 (join p021p102q0n9d2m4u3_2 (join p021p102q0n9d2m4u4_2 (join p021p102q0n9d2m4u5_2 (join p021p102q0n9d2m4u6_2 (join p021p102q0n9d2m4u7_2 (join p021p102q0n9d2m4u8_2 doneSum)))))))))
theorem p021p102q0n7d4m3u1_2 : value p021 p102 0 7 4 (.live [1, 2] 3) = 7121 := by
  refine node p021 p102 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u2_1 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m4u0_1 : value p021 p102 0 9 2 (.live [0, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [0, 1] (by decide +kernel)
theorem p021p102q0n9d2m5u1_0 : value p021 p102 0 9 2 (.live [1, 0] 5) = 91 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m3u2_1 (join p021p102q0n10d1m3u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n10d1m3u0_3 : value p021 p102 0 10 1 (.live [0, 3] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_3 : value p021 p102 0 10 1 (.live [1, 3] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_3 : value p021 p102 0 10 1 (.live [2, 3] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_2 : value p021 p102 0 10 1 (.live [3, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_2 : value p021 p102 0 10 1 (.live [4, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_2 : value p021 p102 0 10 1 (.live [5, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_2 : value p021 p102 0 10 1 (.live [6, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_2 : value p021 p102 0 10 1 (.live [7, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_2 : value p021 p102 0 10 1 (.live [8, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_2 : value p021 p102 0 10 1 (.live [9, 2] 3) = 8 := by
  decide +kernel
theorem p021p102q0n9d2m5u2_0 : value p021 p102 0 9 2 (.live [2, 0] 5) = 83 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n10d1m3u0_4 : value p021 p102 0 10 1 (.live [0, 4] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_4 : value p021 p102 0 10 1 (.live [1, 4] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_4 : value p021 p102 0 10 1 (.live [2, 4] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_4 : value p021 p102 0 10 1 (.live [3, 4] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_3 : value p021 p102 0 10 1 (.live [4, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_3 : value p021 p102 0 10 1 (.live [5, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_3 : value p021 p102 0 10 1 (.live [6, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_3 : value p021 p102 0 10 1 (.live [7, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_3 : value p021 p102 0 10 1 (.live [8, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_3 : value p021 p102 0 10 1 (.live [9, 3] 3) = 7 := by
  decide +kernel
theorem p021p102q0n9d2m5u3_0 : value p021 p102 0 9 2 (.live [3, 0] 5) = 76 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n9d2m4u4_0 : value p021 p102 0 9 2 (.live [4, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 0] (by decide +kernel)
theorem p021p102q0n9d2m4u5_0 : value p021 p102 0 9 2 (.live [5, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 0] (by decide +kernel)
theorem p021p102q0n9d2m4u6_0 : value p021 p102 0 9 2 (.live [6, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 0] (by decide +kernel)
theorem p021p102q0n9d2m4u7_0 : value p021 p102 0 9 2 (.live [7, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 0] (by decide +kernel)
theorem p021p102q0n9d2m4u8_0 : value p021 p102 0 9 2 (.live [8, 0] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 0] (by decide +kernel)
theorem p021p102q0n8d3m6u0_3 : value p021 p102 0 8 3 (.live [0, 3] 6) = 250 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m5u3_0 (join p021p102q0n9d2m4u4_0 (join p021p102q0n9d2m4u5_0 (join p021p102q0n9d2m4u6_0 (join p021p102q0n9d2m4u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n9d2m4u0_2 : value p021 p102 0 9 2 (.live [0, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [0, 2] (by decide +kernel)
theorem p021p102q0n9d2m4u1_2 : value p021 p102 0 9 2 (.live [1, 2] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [1, 2] (by decide +kernel)
theorem p021p102q0n9d2m5u2_1 : value p021 p102 0 9 2 (.live [2, 1] 5) = 83 := by
  refine node p021 p102 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n9d2m5u3_1 : value p021 p102 0 9 2 (.live [3, 1] 5) = 76 := by
  refine node p021 p102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_4 (join p021p102q0n10d1m3u1_4 (join p021p102q0n10d1m3u2_4 (join p021p102q0n10d1m3u3_4 (join p021p102q0n10d1m3u4_3 (join p021p102q0n10d1m3u5_3 (join p021p102q0n10d1m3u6_3 (join p021p102q0n10d1m3u7_3 (join p021p102q0n10d1m3u8_3 (join p021p102q0n10d1m3u9_3 doneSum))))))))))
theorem p021p102q0n9d2m4u4_1 : value p021 p102 0 9 2 (.live [4, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [4, 1] (by decide +kernel)
theorem p021p102q0n9d2m4u5_1 : value p021 p102 0 9 2 (.live [5, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [5, 1] (by decide +kernel)
theorem p021p102q0n9d2m4u6_1 : value p021 p102 0 9 2 (.live [6, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [6, 1] (by decide +kernel)
theorem p021p102q0n9d2m4u7_1 : value p021 p102 0 9 2 (.live [7, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [7, 1] (by decide +kernel)
theorem p021p102q0n9d2m4u8_1 : value p021 p102 0 9 2 (.live [8, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [8, 1] (by decide +kernel)
theorem p021p102q0n8d3m6u1_3 : value p021 p102 0 8 3 (.live [1, 3] 6) = 159 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m5u2_1 (join p021p102q0n9d2m5u3_1 (join p021p102q0n9d2m4u4_1 (join p021p102q0n9d2m4u5_1 (join p021p102q0n9d2m4u6_1 (join p021p102q0n9d2m4u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u2_1 : value p021 p102 0 7 4 (.live [2, 1] 3) = 6349 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_3 (join p021p102q0n8d3m6u1_3 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n10d1m3u0_5 : value p021 p102 0 10 1 (.live [0, 5] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_5 : value p021 p102 0 10 1 (.live [1, 5] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_5 : value p021 p102 0 10 1 (.live [2, 5] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_5 : value p021 p102 0 10 1 (.live [3, 5] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_5 : value p021 p102 0 10 1 (.live [4, 5] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_4 : value p021 p102 0 10 1 (.live [5, 4] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_4 : value p021 p102 0 10 1 (.live [6, 4] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_4 : value p021 p102 0 10 1 (.live [7, 4] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_4 : value p021 p102 0 10 1 (.live [8, 4] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_4 : value p021 p102 0 10 1 (.live [9, 4] 3) = 6 := by
  decide +kernel
theorem p021p102q0n9d2m5u4_0 : value p021 p102 0 9 2 (.live [4, 0] 5) = 70 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m6u0_4 : value p021 p102 0 8 3 (.live [0, 4] 6) = 320 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m5u3_0 (join p021p102q0n9d2m5u4_0 (join p021p102q0n9d2m4u5_0 (join p021p102q0n9d2m4u6_0 (join p021p102q0n9d2m4u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n9d2m5u4_1 : value p021 p102 0 9 2 (.live [4, 1] 5) = 70 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_5 (join p021p102q0n10d1m3u1_5 (join p021p102q0n10d1m3u2_5 (join p021p102q0n10d1m3u3_5 (join p021p102q0n10d1m3u4_5 (join p021p102q0n10d1m3u5_4 (join p021p102q0n10d1m3u6_4 (join p021p102q0n10d1m3u7_4 (join p021p102q0n10d1m3u8_4 (join p021p102q0n10d1m3u9_4 doneSum))))))))))
theorem p021p102q0n8d3m6u1_4 : value p021 p102 0 8 3 (.live [1, 4] 6) = 229 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m5u2_1 (join p021p102q0n9d2m5u3_1 (join p021p102q0n9d2m5u4_1 (join p021p102q0n9d2m4u5_1 (join p021p102q0n9d2m4u6_1 (join p021p102q0n9d2m4u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u3_1 : value p021 p102 0 7 4 (.live [3, 1] 3) = 6489 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_4 (join p021p102q0n8d3m6u1_4 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n10d1m3u0_6 : value p021 p102 0 10 1 (.live [0, 6] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_6 : value p021 p102 0 10 1 (.live [1, 6] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_6 : value p021 p102 0 10 1 (.live [2, 6] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_6 : value p021 p102 0 10 1 (.live [3, 6] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_6 : value p021 p102 0 10 1 (.live [4, 6] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_6 : value p021 p102 0 10 1 (.live [5, 6] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_5 : value p021 p102 0 10 1 (.live [6, 5] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_5 : value p021 p102 0 10 1 (.live [7, 5] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_5 : value p021 p102 0 10 1 (.live [8, 5] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_5 : value p021 p102 0 10 1 (.live [9, 5] 3) = 5 := by
  decide +kernel
theorem p021p102q0n9d2m5u5_0 : value p021 p102 0 9 2 (.live [5, 0] 5) = 65 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m6u0_5 : value p021 p102 0 8 3 (.live [0, 5] 6) = 385 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m5u3_0 (join p021p102q0n9d2m5u4_0 (join p021p102q0n9d2m5u5_0 (join p021p102q0n9d2m4u6_0 (join p021p102q0n9d2m4u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n9d2m5u5_1 : value p021 p102 0 9 2 (.live [5, 1] 5) = 65 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n8d3m6u1_5 : value p021 p102 0 8 3 (.live [1, 5] 6) = 294 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m5u2_1 (join p021p102q0n9d2m5u3_1 (join p021p102q0n9d2m5u4_1 (join p021p102q0n9d2m5u5_1 (join p021p102q0n9d2m4u6_1 (join p021p102q0n9d2m4u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u4_1 : value p021 p102 0 7 4 (.live [4, 1] 3) = 6619 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), (.live [1, 5] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_5 (join p021p102q0n8d3m6u1_5 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n10d1m3u0_7 : value p021 p102 0 10 1 (.live [0, 7] 3) = 4 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_7 : value p021 p102 0 10 1 (.live [1, 7] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_7 : value p021 p102 0 10 1 (.live [2, 7] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_7 : value p021 p102 0 10 1 (.live [3, 7] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_7 : value p021 p102 0 10 1 (.live [4, 7] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_7 : value p021 p102 0 10 1 (.live [5, 7] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_7 : value p021 p102 0 10 1 (.live [6, 7] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_6 : value p021 p102 0 10 1 (.live [7, 6] 3) = 4 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_6 : value p021 p102 0 10 1 (.live [8, 6] 3) = 4 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_6 : value p021 p102 0 10 1 (.live [9, 6] 3) = 4 := by
  decide +kernel
theorem p021p102q0n9d2m5u6_0 : value p021 p102 0 9 2 (.live [6, 0] 5) = 61 := by
  refine node p021 p102 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m6u0_6 : value p021 p102 0 8 3 (.live [0, 6] 6) = 446 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m5u3_0 (join p021p102q0n9d2m5u4_0 (join p021p102q0n9d2m5u5_0 (join p021p102q0n9d2m5u6_0 (join p021p102q0n9d2m4u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n9d2m5u6_1 : value p021 p102 0 9 2 (.live [6, 1] 5) = 61 := by
  refine node p021 p102 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m6u1_6 : value p021 p102 0 8 3 (.live [1, 6] 6) = 355 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m5u2_1 (join p021p102q0n9d2m5u3_1 (join p021p102q0n9d2m5u4_1 (join p021p102q0n9d2m5u5_1 (join p021p102q0n9d2m5u6_1 (join p021p102q0n9d2m4u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u5_1 : value p021 p102 0 7 4 (.live [5, 1] 3) = 6741 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_6 (join p021p102q0n8d3m6u1_6 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n10d1m3u0_8 : value p021 p102 0 10 1 (.live [0, 8] 3) = 3 := by
  decide +kernel
theorem p021p102q0n10d1m3u1_8 : value p021 p102 0 10 1 (.live [1, 8] 3) = 4 := by
  decide +kernel
theorem p021p102q0n10d1m3u2_8 : value p021 p102 0 10 1 (.live [2, 8] 3) = 5 := by
  decide +kernel
theorem p021p102q0n10d1m3u3_8 : value p021 p102 0 10 1 (.live [3, 8] 3) = 6 := by
  decide +kernel
theorem p021p102q0n10d1m3u4_8 : value p021 p102 0 10 1 (.live [4, 8] 3) = 7 := by
  decide +kernel
theorem p021p102q0n10d1m3u5_8 : value p021 p102 0 10 1 (.live [5, 8] 3) = 8 := by
  decide +kernel
theorem p021p102q0n10d1m3u6_8 : value p021 p102 0 10 1 (.live [6, 8] 3) = 9 := by
  decide +kernel
theorem p021p102q0n10d1m3u7_8 : value p021 p102 0 10 1 (.live [7, 8] 3) = 10 := by
  decide +kernel
theorem p021p102q0n10d1m3u8_7 : value p021 p102 0 10 1 (.live [8, 7] 3) = 3 := by
  decide +kernel
theorem p021p102q0n10d1m3u9_7 : value p021 p102 0 10 1 (.live [9, 7] 3) = 3 := by
  decide +kernel
theorem p021p102q0n9d2m5u7_0 : value p021 p102 0 9 2 (.live [7, 0] 5) = 58 := by
  refine node p021 p102 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8] 3), (.live [6, 8] 3), (.live [7, 8] 3), (.live [8, 7] 3), (.live [9, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_8 (join p021p102q0n10d1m3u1_8 (join p021p102q0n10d1m3u2_8 (join p021p102q0n10d1m3u3_8 (join p021p102q0n10d1m3u4_8 (join p021p102q0n10d1m3u5_8 (join p021p102q0n10d1m3u6_8 (join p021p102q0n10d1m3u7_8 (join p021p102q0n10d1m3u8_7 (join p021p102q0n10d1m3u9_7 doneSum))))))))))
theorem p021p102q0n8d3m6u0_7 : value p021 p102 0 8 3 (.live [0, 7] 6) = 504 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 5), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_1 (join p021p102q0n9d2m5u1_0 (join p021p102q0n9d2m5u2_0 (join p021p102q0n9d2m5u3_0 (join p021p102q0n9d2m5u4_0 (join p021p102q0n9d2m5u5_0 (join p021p102q0n9d2m5u6_0 (join p021p102q0n9d2m5u7_0 (join p021p102q0n9d2m4u8_0 doneSum)))))))))
theorem p021p102q0n9d2m5u7_1 : value p021 p102 0 9 2 (.live [7, 1] 5) = 58 := by
  refine node p021 p102 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8] 3), (.live [6, 8] 3), (.live [7, 8] 3), (.live [8, 7] 3), (.live [9, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_8 (join p021p102q0n10d1m3u1_8 (join p021p102q0n10d1m3u2_8 (join p021p102q0n10d1m3u3_8 (join p021p102q0n10d1m3u4_8 (join p021p102q0n10d1m3u5_8 (join p021p102q0n10d1m3u6_8 (join p021p102q0n10d1m3u7_8 (join p021p102q0n10d1m3u8_7 (join p021p102q0n10d1m3u9_7 doneSum))))))))))
theorem p021p102q0n8d3m6u1_7 : value p021 p102 0 8 3 (.live [1, 7] 6) = 413 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 5), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m5u2_1 (join p021p102q0n9d2m5u3_1 (join p021p102q0n9d2m5u4_1 (join p021p102q0n9d2m5u5_1 (join p021p102q0n9d2m5u6_1 (join p021p102q0n9d2m5u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u6_1 : value p021 p102 0 7 4 (.live [6, 1] 3) = 6857 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_7 (join p021p102q0n8d3m6u1_7 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m1u1_0 : value p021 p102 0 6 5 (.live [1, 0] 1) = 40608 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m2u0_2 (join p021p102q0n7d4m3u1_2 (join p021p102q0n7d4m3u2_1 (join p021p102q0n7d4m3u3_1 (join p021p102q0n7d4m3u4_1 (join p021p102q0n7d4m3u5_1 (join p021p102q0n7d4m3u6_1 doneSum)))))))
theorem p021p102q0n5d6m4u0_1 : value p021 p102 0 5 6 (.live [0, 1] 4) = 40608 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 6 5) (join p021p102q0n6d5m1u1_0 (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) (join (dead p021 p102 0 6 5) doneSum))))))
theorem p021p102q0n9d2m5u0_2 : value p021 p102 0 9 2 (.live [0, 2] 5) = 100 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_1 (join p021p102q0n10d1m3u1_0 (join p021p102q0n10d1m3u2_0 (join p021p102q0n10d1m3u3_0 (join p021p102q0n10d1m3u4_0 (join p021p102q0n10d1m3u5_0 (join p021p102q0n10d1m3u6_0 (join p021p102q0n10d1m3u7_0 (join p021p102q0n10d1m3u8_0 (join p021p102q0n10d1m3u9_0 doneSum))))))))))
theorem p021p102q0n9d2m4u2_1 : value p021 p102 0 9 2 (.live [2, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [2, 1] (by decide +kernel)
theorem p021p102q0n9d2m4u3_1 : value p021 p102 0 9 2 (.live [3, 1] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [3, 1] (by decide +kernel)
theorem p021p102q0n8d3m6u1_0 : value p021 p102 0 8 3 (.live [1, 0] 6) = 100 := by
  refine node p021 p102 (states := [(.live [0, 2] 5), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_2 (join p021p102q0n9d2m4u1_2 (join p021p102q0n9d2m4u2_1 (join p021p102q0n9d2m4u3_1 (join p021p102q0n9d2m4u4_1 (join p021p102q0n9d2m4u5_1 (join p021p102q0n9d2m4u6_1 (join p021p102q0n9d2m4u7_1 (join p021p102q0n9d2m4u8_1 doneSum)))))))))
theorem p021p102q0n7d4m3u0_1 : value p021 p102 0 7 4 (.live [0, 1] 3) = 7030 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u1_0 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n10d1m2u0_3 : value p021 p102 0 10 1 (.live [0, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [0, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u2_0 : value p021 p102 0 9 2 (.live [2, 0] 1) = 75 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_3 (join p021p102q0n10d1m3u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u0_2 : value p021 p102 0 8 3 (.live [0, 2] 4) = 157 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u1_0 (join p021p102q0n9d2m1u2_0 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u1_3 : value p021 p102 0 10 1 (.live [1, 3] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [1, 3] (by decide +kernel)
theorem p021p102q0n9d2m1u2_1 : value p021 p102 0 9 2 (.live [2, 1] 1) = 66 := by
  refine node p021 p102 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m2u0_3 (join p021p102q0n10d1m2u1_3 (join p021p102q0n10d1m3u2_3 (join p021p102q0n10d1m3u3_2 (join p021p102q0n10d1m3u4_2 (join p021p102q0n10d1m3u5_2 (join p021p102q0n10d1m3u6_2 (join p021p102q0n10d1m3u7_2 (join p021p102q0n10d1m3u8_2 (join p021p102q0n10d1m3u9_2 doneSum))))))))))
theorem p021p102q0n8d3m4u1_2 : value p021 p102 0 8 3 (.live [1, 2] 4) = 66 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join p021p102q0n9d2m1u2_1 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u2_1 : value p021 p102 0 10 1 (.live [2, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [2, 1] (by decide +kernel)
theorem p021p102q0n10d1m2u3_1 : value p021 p102 0 10 1 (.live [3, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [3, 1] (by decide +kernel)
theorem p021p102q0n9d2m1u1_3 : value p021 p102 0 9 2 (.live [1, 3] 1) = 73 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m3u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u2_1 : value p021 p102 0 8 3 (.live [2, 1] 4) = 143 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_3 (join p021p102q0n9d2m1u1_3 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u4_1 : value p021 p102 0 10 1 (.live [4, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [4, 1] (by decide +kernel)
theorem p021p102q0n9d2m1u1_4 : value p021 p102 0 9 2 (.live [1, 4] 1) = 64 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m2u4_1 (join p021p102q0n10d1m3u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u3_1 : value p021 p102 0 8 3 (.live [3, 1] 4) = 124 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_4 (join p021p102q0n9d2m1u1_4 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u5_1 : value p021 p102 0 10 1 (.live [5, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [5, 1] (by decide +kernel)
theorem p021p102q0n9d2m1u1_5 : value p021 p102 0 9 2 (.live [1, 5] 1) = 55 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m2u4_1 (join p021p102q0n10d1m2u5_1 (join p021p102q0n10d1m3u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u4_1 : value p021 p102 0 8 3 (.live [4, 1] 4) = 105 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_5 (join p021p102q0n9d2m1u1_5 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u6_1 : value p021 p102 0 10 1 (.live [6, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [6, 1] (by decide +kernel)
theorem p021p102q0n9d2m1u1_6 : value p021 p102 0 9 2 (.live [1, 6] 1) = 46 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m2u4_1 (join p021p102q0n10d1m2u5_1 (join p021p102q0n10d1m2u6_1 (join p021p102q0n10d1m3u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u5_1 : value p021 p102 0 8 3 (.live [5, 1] 4) = 86 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_6 (join p021p102q0n9d2m1u1_6 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u7_1 : value p021 p102 0 10 1 (.live [7, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [7, 1] (by decide +kernel)
theorem p021p102q0n9d2m1u1_7 : value p021 p102 0 9 2 (.live [1, 7] 1) = 37 := by
  refine node p021 p102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 2), (.live [8, 1] 3), (.live [9, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_2 (join p021p102q0n10d1m3u1_2 (join p021p102q0n10d1m2u2_1 (join p021p102q0n10d1m2u3_1 (join p021p102q0n10d1m2u4_1 (join p021p102q0n10d1m2u5_1 (join p021p102q0n10d1m2u6_1 (join p021p102q0n10d1m2u7_1 (join p021p102q0n10d1m3u8_1 (join p021p102q0n10d1m3u9_1 doneSum))))))))))
theorem p021p102q0n8d3m4u6_1 : value p021 p102 0 8 3 (.live [6, 1] 4) = 67 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m1u0_7 (join p021p102q0n9d2m1u1_7 (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) (join (dead p021 p102 0 9 2) doneSum)))))))))
theorem p021p102q0n10d1m2u8_1 : value p021 p102 0 10 1 (.live [8, 1] 2) = 0 :=
  forced_value p021 p102 0 10 1 2 [8, 1] (by decide +kernel)
end Races.Cert
