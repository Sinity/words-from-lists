import Races30.Numeric3Part8
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p102q0n8d3m6u5_4 : value p021 p102 0 8 3 (.live [5, 4] 6) = 420 := by
  refine node p021 p102 (states := [(.live [0, 6] 5), (.live [1, 6] 5), (.live [2, 6] 5), (.live [3, 6] 5), (.live [4, 6] 5), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m5u0_6 (join p021p102q0n9d2m5u1_6 (join p021p102q0n9d2m5u2_6 (join p021p102q0n9d2m5u3_6 (join p021p102q0n9d2m5u4_6 (join p021p102q0n9d2m4u5_6 (join p021p102q0n9d2m4u6_5 (join p021p102q0n9d2m4u7_5 (join p021p102q0n9d2m4u8_5 doneSum)))))))))
theorem p021p102q0n7d4m3u4_5 : value p021 p102 0 7 4 (.live [4, 5] 3) = 7350 := by
  refine node p021 p102 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join p021p102q0n8d3m6u5_4 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m4u0_5 : value p021 p102 0 9 2 (.live [0, 5] 4) = 0 :=
  forced_value p021 p102 0 9 2 4 [0, 5] (by decide +kernel)
theorem p021p102q0n9d2m5u5_4 : value p021 p102 0 9 2 (.live [5, 4] 5) = 65 := by
  refine node p021 p102 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_6 (join p021p102q0n10d1m3u1_6 (join p021p102q0n10d1m3u2_6 (join p021p102q0n10d1m3u3_6 (join p021p102q0n10d1m3u4_6 (join p021p102q0n10d1m3u5_6 (join p021p102q0n10d1m3u6_5 (join p021p102q0n10d1m3u7_5 (join p021p102q0n10d1m3u8_5 (join p021p102q0n10d1m3u9_5 doneSum))))))))))
theorem p021p102q0n9d2m5u6_4 : value p021 p102 0 9 2 (.live [6, 4] 5) = 61 := by
  refine node p021 p102 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_7 (join p021p102q0n10d1m3u1_7 (join p021p102q0n10d1m3u2_7 (join p021p102q0n10d1m3u3_7 (join p021p102q0n10d1m3u4_7 (join p021p102q0n10d1m3u5_7 (join p021p102q0n10d1m3u6_7 (join p021p102q0n10d1m3u7_6 (join p021p102q0n10d1m3u8_6 (join p021p102q0n10d1m3u9_6 doneSum))))))))))
theorem p021p102q0n8d3m6u4_6 : value p021 p102 0 8 3 (.live [4, 6] 6) = 126 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_5 (join p021p102q0n9d2m4u1_5 (join p021p102q0n9d2m4u2_5 (join p021p102q0n9d2m4u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m5u5_4 (join p021p102q0n9d2m5u6_4 (join p021p102q0n9d2m4u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u5_4 : value p021 p102 0 7 4 (.live [5, 4] 3) = 4365 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_6 (join p021p102q0n8d3m6u1_6 (join p021p102q0n8d3m6u2_6 (join p021p102q0n8d3m6u3_6 (join p021p102q0n8d3m6u4_6 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n9d2m5u7_4 : value p021 p102 0 9 2 (.live [7, 4] 5) = 58 := by
  refine node p021 p102 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8] 3), (.live [6, 8] 3), (.live [7, 8] 3), (.live [8, 7] 3), (.live [9, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n10d1m3u0_8 (join p021p102q0n10d1m3u1_8 (join p021p102q0n10d1m3u2_8 (join p021p102q0n10d1m3u3_8 (join p021p102q0n10d1m3u4_8 (join p021p102q0n10d1m3u5_8 (join p021p102q0n10d1m3u6_8 (join p021p102q0n10d1m3u7_8 (join p021p102q0n10d1m3u8_7 (join p021p102q0n10d1m3u9_7 doneSum))))))))))
theorem p021p102q0n8d3m6u4_7 : value p021 p102 0 8 3 (.live [4, 7] 6) = 184 := by
  refine node p021 p102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n9d2m4u0_5 (join p021p102q0n9d2m4u1_5 (join p021p102q0n9d2m4u2_5 (join p021p102q0n9d2m4u3_5 (join p021p102q0n9d2m4u4_5 (join p021p102q0n9d2m5u5_4 (join p021p102q0n9d2m5u6_4 (join p021p102q0n9d2m5u7_4 (join p021p102q0n9d2m4u8_4 doneSum)))))))))
theorem p021p102q0n7d4m3u6_4 : value p021 p102 0 7 4 (.live [6, 4] 3) = 4655 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), (.live [1, 7] 6), (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n8d3m6u0_7 (join p021p102q0n8d3m6u1_7 (join p021p102q0n8d3m6u2_7 (join p021p102q0n8d3m6u3_7 (join p021p102q0n8d3m6u4_7 (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) (join (full p021 p102 0 8 3) doneSum))))))))
theorem p021p102q0n6d5m5u4_0 : value p021 p102 0 6 5 (.live [4, 0] 5) = 36976 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_5 (join p021p102q0n7d4m3u1_5 (join p021p102q0n7d4m3u2_5 (join p021p102q0n7d4m3u3_5 (join p021p102q0n7d4m3u4_5 (join p021p102q0n7d4m3u5_4 (join p021p102q0n7d4m3u6_4 doneSum)))))))
theorem p021p102q0n5d6m6u0_4 : value p021 p102 0 5 6 (.live [0, 4] 6) = 172359 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m4u0_1 (join p021p102q0n6d5m5u1_0 (join p021p102q0n6d5m5u2_0 (join p021p102q0n6d5m5u3_0 (join p021p102q0n6d5m5u4_0 (join p021p102q0n6d5m4u5_0 doneSum))))))
theorem p021p102q0n6d5m5u4_1 : value p021 p102 0 6 5 (.live [4, 1] 5) = 36976 := by
  refine node p021 p102 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n7d4m3u0_5 (join p021p102q0n7d4m3u1_5 (join p021p102q0n7d4m3u2_5 (join p021p102q0n7d4m3u3_5 (join p021p102q0n7d4m3u4_5 (join p021p102q0n7d4m3u5_4 (join p021p102q0n7d4m3u6_4 doneSum)))))))
theorem p021p102q0n5d6m6u1_4 : value p021 p102 0 5 6 (.live [1, 4] 6) = 137593 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q0n6d5m4u0_2 (join p021p102q0n6d5m4u1_2 (join p021p102q0n6d5m5u2_1 (join p021p102q0n6d5m5u3_1 (join p021p102q0n6d5m5u4_1 (join p021p102q0n6d5m4u5_1 doneSum))))))
theorem p021p102q0n4d7m3u3_1 : value p021 p102 0 4 7 (.live [3, 1] 3) = 1307872 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q0n5d6m6u0_4 (join p021p102q0n5d6m6u1_4 (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) (join (full p021 p102 0 5 6) doneSum)))))
theorem p021p102q0n3d8m1u1_0 : value p021 p102 0 3 8 (.live [1, 0] 1) = 4167775 := by
  refine node p021 p102 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p102q0n4d7m2u0_2 (join p021p102q0n4d7m3u1_2 (join p021p102q0n4d7m3u2_1 (join p021p102q0n4d7m3u3_1 doneSum))))
theorem p021p102p102q0r8 : (dpRun 3 p021 p102 p102 8).1 = 4167775 := by
  exact low_end p021 p102 p102 8 (u := [1, 0]) (by decide) (by decide +kernel) p021p102q0n3d8m1u1_0
theorem p021p012q0n7d1m2u0_1 : value p021 p012 0 7 1 (.live [0, 1] 2) = 0 :=
  forced_value p021 p012 0 7 1 2 [0, 1] (by decide +kernel)
theorem p021p012q0n7d1m3u1_0 : value p021 p012 0 7 1 (.live [1, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n7d1m3u2_0 : value p021 p012 0 7 1 (.live [2, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n7d1m3u3_0 : value p021 p012 0 7 1 (.live [3, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n7d1m3u4_0 : value p021 p012 0 7 1 (.live [4, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n7d1m3u5_0 : value p021 p012 0 7 1 (.live [5, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n7d1m3u6_0 : value p021 p012 0 7 1 (.live [6, 0] 3) = 7 := by
  decide +kernel
theorem p021p012q0n6d2m1u0_1 : value p021 p012 0 6 2 (.live [0, 1] 1) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m2u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n5d3m4u0_1 : value p021 p012 0 5 3 (.live [0, 1] 4) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m1u0_1 (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) doneSum))))))
theorem p021p012q0n6d2m1u0_2 : value p021 p012 0 6 2 (.live [0, 2] 1) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m2u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n5d3m4u1_0 : value p021 p012 0 5 3 (.live [1, 0] 4) = 42 := by
  refine node p021 p012 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m1u0_2 (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) doneSum))))))
theorem p021p012q0n6d2m1u0_3 : value p021 p012 0 6 2 (.live [0, 3] 1) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m2u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n5d3m4u2_0 : value p021 p012 0 5 3 (.live [2, 0] 4) = 42 := by
  refine node p021 p012 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m1u0_3 (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) doneSum))))))
theorem p021p012q0n6d2m1u0_4 : value p021 p012 0 6 2 (.live [0, 4] 1) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m2u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n5d3m4u3_0 : value p021 p012 0 5 3 (.live [3, 0] 4) = 42 := by
  refine node p021 p012 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m1u0_4 (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) doneSum))))))
theorem p021p012q0n6d2m1u0_5 : value p021 p012 0 6 2 (.live [0, 5] 1) = 42 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m2u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n5d3m4u4_0 : value p021 p012 0 5 3 (.live [4, 0] 4) = 42 := by
  refine node p021 p012 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m1u0_5 (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) (join (dead p021 p012 0 6 2) doneSum))))))
theorem p021p012q0n4d4m2u0_1 : value p021 p012 0 4 4 (.live [0, 1] 2) = 210 := by
  refine node p021 p012 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q0n5d3m4u0_1 (join p021p012q0n5d3m4u1_0 (join p021p012q0n5d3m4u2_0 (join p021p012q0n5d3m4u3_0 (join p021p012q0n5d3m4u4_0 doneSum)))))
theorem p021p012q0n7d1m3u0_1 : value p021 p012 0 7 1 (.live [0, 1] 3) = 7 := by
  decide +kernel
theorem p021p012q0n6d2m5u0_1 : value p021 p012 0 6 2 (.live [0, 1] 5) = 49 := by
  refine node p021 p012 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n7d1m3u0_1 (join p021p012q0n7d1m3u1_0 (join p021p012q0n7d1m3u2_0 (join p021p012q0n7d1m3u3_0 (join p021p012q0n7d1m3u4_0 (join p021p012q0n7d1m3u5_0 (join p021p012q0n7d1m3u6_0 doneSum)))))))
theorem p021p012q0n6d2m4u1_0 : value p021 p012 0 6 2 (.live [1, 0] 4) = 0 :=
  forced_value p021 p012 0 6 2 4 [1, 0] (by decide +kernel)
theorem p021p012q0n6d2m4u2_0 : value p021 p012 0 6 2 (.live [2, 0] 4) = 0 :=
  forced_value p021 p012 0 6 2 4 [2, 0] (by decide +kernel)
theorem p021p012q0n6d2m4u3_0 : value p021 p012 0 6 2 (.live [3, 0] 4) = 0 :=
  forced_value p021 p012 0 6 2 4 [3, 0] (by decide +kernel)
theorem p021p012q0n6d2m4u4_0 : value p021 p012 0 6 2 (.live [4, 0] 4) = 0 :=
  forced_value p021 p012 0 6 2 4 [4, 0] (by decide +kernel)
theorem p021p012q0n6d2m4u5_0 : value p021 p012 0 6 2 (.live [5, 0] 4) = 0 :=
  forced_value p021 p012 0 6 2 4 [5, 0] (by decide +kernel)
theorem p021p012q0n5d3m6u0_2 : value p021 p012 0 5 3 (.live [0, 2] 6) = 49 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m5u0_1 (join p021p012q0n6d2m4u1_0 (join p021p012q0n6d2m4u2_0 (join p021p012q0n6d2m4u3_0 (join p021p012q0n6d2m4u4_0 (join p021p012q0n6d2m4u5_0 doneSum))))))
theorem p021p012q0n4d4m3u1_0 : value p021 p012 0 4 4 (.live [1, 0] 3) = 1393 := by
  refine node p021 p012 (states := [(.live [0, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q0n5d3m6u0_2 (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) doneSum)))))
theorem p021p012q0n5d3m6u0_3 : value p021 p012 0 5 3 (.live [0, 3] 6) = 49 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m5u0_1 (join p021p012q0n6d2m4u1_0 (join p021p012q0n6d2m4u2_0 (join p021p012q0n6d2m4u3_0 (join p021p012q0n6d2m4u4_0 (join p021p012q0n6d2m4u5_0 doneSum))))))
theorem p021p012q0n4d4m3u2_0 : value p021 p012 0 4 4 (.live [2, 0] 3) = 1393 := by
  refine node p021 p012 (states := [(.live [0, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q0n5d3m6u0_3 (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) doneSum)))))
theorem p021p012q0n5d3m6u0_4 : value p021 p012 0 5 3 (.live [0, 4] 6) = 49 := by
  refine node p021 p012 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p012q0n6d2m5u0_1 (join p021p012q0n6d2m4u1_0 (join p021p012q0n6d2m4u2_0 (join p021p012q0n6d2m4u3_0 (join p021p012q0n6d2m4u4_0 (join p021p012q0n6d2m4u5_0 doneSum))))))
theorem p021p012q0n4d4m3u3_0 : value p021 p012 0 4 4 (.live [3, 0] 3) = 1393 := by
  refine node p021 p012 (states := [(.live [0, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p012q0n5d3m6u0_4 (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) (join (full p021 p012 0 5 3) doneSum)))))
theorem p021p012q0n3d5m1u0_2 : value p021 p012 0 3 5 (.live [0, 2] 1) = 4389 := by
  refine node p021 p012 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p012q0n4d4m2u0_1 (join p021p012q0n4d4m3u1_0 (join p021p012q0n4d4m3u2_0 (join p021p012q0n4d4m3u3_0 doneSum))))
theorem p021p012p021q0r5 : (dpRun 3 p021 p012 p021 5).1 = 4389 := by
  exact low_end p021 p012 p021 5 (u := [0, 2]) (by decide) (by decide +kernel) p021p012q0n3d5m1u0_2
theorem beatp021p012 :
    (dpRun 3 p021 p102 p021 8).2 * (dpRun 3 p021 p012 p012 5).2 <
    (dpRun 3 p021 p102 p102 8).1 * (dpRun 3 p021 p012 p021 5).1 := by
  exact strict p021p102p021q1r8 p021p012p012q1r5 p021p102p102q0r8 p021p012p021q0r5 (by decide)
theorem p021p120q1n4d9m3u0 : value p021 p120 1 4 9 (.live [0] 3) = 259459200 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) doneSum)))))
theorem p021p120q1n4d9m3u1 : value p021 p120 1 4 9 (.live [1] 3) = 259459200 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) doneSum)))))
theorem p021p120q1n6d7m4u0 : value p021 p120 1 6 7 (.live [0] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n8d5m3u0 : value p021 p120 1 8 5 (.live [0] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u0 : value p021 p120 1 10 3 (.live [0] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u0 : value p021 p120 1 11 2 (.live [0] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [0] (by decide +kernel)
theorem p021p120q1n11d2m1u1 : value p021 p120 1 11 2 (.live [1] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [1] (by decide +kernel)
theorem p021p120q1n10d3m4u1_0 : value p021 p120 1 10 3 (.live [1, 0] 4) = 312 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u2 : value p021 p120 1 11 2 (.live [2] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [2] (by decide +kernel)
theorem p021p120q1n10d3m4u2_0 : value p021 p120 1 10 3 (.live [2, 0] 4) = 468 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u3 : value p021 p120 1 11 2 (.live [3] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [3] (by decide +kernel)
theorem p021p120q1n10d3m4u3_0 : value p021 p120 1 10 3 (.live [3, 0] 4) = 624 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u4 : value p021 p120 1 11 2 (.live [4] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [4] (by decide +kernel)
theorem p021p120q1n10d3m4u4_0 : value p021 p120 1 10 3 (.live [4, 0] 4) = 780 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u5 : value p021 p120 1 11 2 (.live [5] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [5] (by decide +kernel)
theorem p021p120q1n10d3m4u5_0 : value p021 p120 1 10 3 (.live [5, 0] 4) = 936 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u6 : value p021 p120 1 11 2 (.live [6] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [6] (by decide +kernel)
theorem p021p120q1n10d3m4u6_0 : value p021 p120 1 10 3 (.live [6, 0] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u7 : value p021 p120 1 11 2 (.live [7] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [7] (by decide +kernel)
theorem p021p120q1n10d3m4u7_0 : value p021 p120 1 10 3 (.live [7, 0] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u8 : value p021 p120 1 11 2 (.live [8] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [8] (by decide +kernel)
theorem p021p120q1n10d3m4u8_0 : value p021 p120 1 10 3 (.live [8, 0] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n11d2m1u9 : value p021 p120 1 11 2 (.live [9] 1) = 156 :=
  forced_value p021 p120 1 11 2 1 [9] (by decide +kernel)
theorem p021p120q1n10d3m4u9_0 : value p021 p120 1 10 3 (.live [9, 0] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u0 : value p021 p120 1 9 4 (.live [0] 6) = 8424 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1_0 (join p021p120q1n10d3m4u2_0 (join p021p120q1n10d3m4u3_0 (join p021p120q1n10d3m4u4_0 (join p021p120q1n10d3m4u5_0 (join p021p120q1n10d3m4u6_0 (join p021p120q1n10d3m4u7_0 (join p021p120q1n10d3m4u8_0 (join p021p120q1n10d3m4u9_0 doneSum))))))))))
theorem p021p120q1n10d3m4u1 : value p021 p120 1 10 3 (.live [1] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u2_1 : value p021 p120 1 10 3 (.live [2, 1] 4) = 468 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u3_1 : value p021 p120 1 10 3 (.live [3, 1] 4) = 624 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u4_1 : value p021 p120 1 10 3 (.live [4, 1] 4) = 780 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u5_1 : value p021 p120 1 10 3 (.live [5, 1] 4) = 936 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u6_1 : value p021 p120 1 10 3 (.live [6, 1] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_1 : value p021 p120 1 10 3 (.live [7, 1] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_1 : value p021 p120 1 10 3 (.live [8, 1] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_1 : value p021 p120 1 10 3 (.live [9, 1] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u1 : value p021 p120 1 9 4 (.live [1] 6) = 8112 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2_1 (join p021p120q1n10d3m4u3_1 (join p021p120q1n10d3m4u4_1 (join p021p120q1n10d3m4u5_1 (join p021p120q1n10d3m4u6_1 (join p021p120q1n10d3m4u7_1 (join p021p120q1n10d3m4u8_1 (join p021p120q1n10d3m4u9_1 doneSum))))))))))
theorem p021p120q1n8d5m3u1_0 : value p021 p120 1 8 5 (.live [1, 0] 3) = 136656 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u2 : value p021 p120 1 10 3 (.live [2] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u3_2 : value p021 p120 1 10 3 (.live [3, 2] 4) = 624 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u4_2 : value p021 p120 1 10 3 (.live [4, 2] 4) = 780 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u5_2 : value p021 p120 1 10 3 (.live [5, 2] 4) = 936 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u6_2 : value p021 p120 1 10 3 (.live [6, 2] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_2 : value p021 p120 1 10 3 (.live [7, 2] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_2 : value p021 p120 1 10 3 (.live [8, 2] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_2 : value p021 p120 1 10 3 (.live [9, 2] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u2 : value p021 p120 1 9 4 (.live [2] 6) = 7644 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3_2 (join p021p120q1n10d3m4u4_2 (join p021p120q1n10d3m4u5_2 (join p021p120q1n10d3m4u6_2 (join p021p120q1n10d3m4u7_2 (join p021p120q1n10d3m4u8_2 (join p021p120q1n10d3m4u9_2 doneSum))))))))))
theorem p021p120q1n8d5m3u2_0 : value p021 p120 1 8 5 (.live [2, 0] 3) = 127140 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u3 : value p021 p120 1 10 3 (.live [3] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u4_3 : value p021 p120 1 10 3 (.live [4, 3] 4) = 780 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u5_3 : value p021 p120 1 10 3 (.live [5, 3] 4) = 936 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u6_3 : value p021 p120 1 10 3 (.live [6, 3] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_3 : value p021 p120 1 10 3 (.live [7, 3] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_3 : value p021 p120 1 10 3 (.live [8, 3] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_3 : value p021 p120 1 10 3 (.live [9, 3] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u3 : value p021 p120 1 9 4 (.live [3] 6) = 7020 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4), (.live [9, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3 (join p021p120q1n10d3m4u4_3 (join p021p120q1n10d3m4u5_3 (join p021p120q1n10d3m4u6_3 (join p021p120q1n10d3m4u7_3 (join p021p120q1n10d3m4u8_3 (join p021p120q1n10d3m4u9_3 doneSum))))))))))
theorem p021p120q1n8d5m3u3_0 : value p021 p120 1 8 5 (.live [3, 0] 3) = 117000 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u4 : value p021 p120 1 10 3 (.live [4] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u5_4 : value p021 p120 1 10 3 (.live [5, 4] 4) = 936 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u6_4 : value p021 p120 1 10 3 (.live [6, 4] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_4 : value p021 p120 1 10 3 (.live [7, 4] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_4 : value p021 p120 1 10 3 (.live [8, 4] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_4 : value p021 p120 1 10 3 (.live [9, 4] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u4 : value p021 p120 1 9 4 (.live [4] 6) = 6240 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4), (.live [9, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3 (join p021p120q1n10d3m4u4 (join p021p120q1n10d3m4u5_4 (join p021p120q1n10d3m4u6_4 (join p021p120q1n10d3m4u7_4 (join p021p120q1n10d3m4u8_4 (join p021p120q1n10d3m4u9_4 doneSum))))))))))
theorem p021p120q1n8d5m3u4_0 : value p021 p120 1 8 5 (.live [4, 0] 3) = 106080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u5 : value p021 p120 1 10 3 (.live [5] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u6_5 : value p021 p120 1 10 3 (.live [6, 5] 4) = 1092 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_5 : value p021 p120 1 10 3 (.live [7, 5] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_5 : value p021 p120 1 10 3 (.live [8, 5] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_5 : value p021 p120 1 10 3 (.live [9, 5] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u5 : value p021 p120 1 9 4 (.live [5] 6) = 5304 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4), (.live [9, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3 (join p021p120q1n10d3m4u4 (join p021p120q1n10d3m4u5 (join p021p120q1n10d3m4u6_5 (join p021p120q1n10d3m4u7_5 (join p021p120q1n10d3m4u8_5 (join p021p120q1n10d3m4u9_5 doneSum))))))))))
theorem p021p120q1n8d5m3u5_0 : value p021 p120 1 8 5 (.live [5, 0] 3) = 94224 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u6 : value p021 p120 1 10 3 (.live [6] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u7_6 : value p021 p120 1 10 3 (.live [7, 6] 4) = 1248 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_6 : value p021 p120 1 10 3 (.live [8, 6] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_6 : value p021 p120 1 10 3 (.live [9, 6] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u6 : value p021 p120 1 9 4 (.live [6] 6) = 4212 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7, 6] 4), (.live [8, 6] 4), (.live [9, 6] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3 (join p021p120q1n10d3m4u4 (join p021p120q1n10d3m4u5 (join p021p120q1n10d3m4u6 (join p021p120q1n10d3m4u7_6 (join p021p120q1n10d3m4u8_6 (join p021p120q1n10d3m4u9_6 doneSum))))))))))
theorem p021p120q1n8d5m3u6_0 : value p021 p120 1 8 5 (.live [6, 0] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n10d3m4u7 : value p021 p120 1 10 3 (.live [7] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u8_7 : value p021 p120 1 10 3 (.live [8, 7] 4) = 1404 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join (dead p021 p120 1 11 2) (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n10d3m4u9_7 : value p021 p120 1 10 3 (.live [9, 7] 4) = 1560 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n11d2m1u0 (join p021p120q1n11d2m1u1 (join p021p120q1n11d2m1u2 (join p021p120q1n11d2m1u3 (join p021p120q1n11d2m1u4 (join p021p120q1n11d2m1u5 (join p021p120q1n11d2m1u6 (join p021p120q1n11d2m1u7 (join p021p120q1n11d2m1u8 (join p021p120q1n11d2m1u9 (join (dead p021 p120 1 11 2) doneSum)))))))))))
theorem p021p120q1n9d4m6u7 : value p021 p120 1 9 4 (.live [7] 6) = 2964 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4), (.live [8, 7] 4), (.live [9, 7] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n10d3m4u0 (join p021p120q1n10d3m4u1 (join p021p120q1n10d3m4u2 (join p021p120q1n10d3m4u3 (join p021p120q1n10d3m4u4 (join p021p120q1n10d3m4u5 (join p021p120q1n10d3m4u6 (join p021p120q1n10d3m4u7 (join p021p120q1n10d3m4u8_7 (join p021p120q1n10d3m4u9_7 doneSum))))))))))
theorem p021p120q1n8d5m3u7_0 : value p021 p120 1 8 5 (.live [7, 0] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u0 : value p021 p120 1 7 6 (.live [0] 1) = 883896 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1_0 (join p021p120q1n8d5m3u2_0 (join p021p120q1n8d5m3u3_0 (join p021p120q1n8d5m3u4_0 (join p021p120q1n8d5m3u5_0 (join p021p120q1n8d5m3u6_0 (join p021p120q1n8d5m3u7_0 doneSum))))))))
theorem p021p120q1n8d5m3u1 : value p021 p120 1 8 5 (.live [1] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u2_1 : value p021 p120 1 8 5 (.live [2, 1] 3) = 127140 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u3_1 : value p021 p120 1 8 5 (.live [3, 1] 3) = 117000 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u4_1 : value p021 p120 1 8 5 (.live [4, 1] 3) = 106080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u5_1 : value p021 p120 1 8 5 (.live [5, 1] 3) = 94224 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u6_1 : value p021 p120 1 8 5 (.live [6, 1] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u7_1 : value p021 p120 1 8 5 (.live [7, 1] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u1 : value p021 p120 1 7 6 (.live [1] 1) = 901680 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1 (join p021p120q1n8d5m3u2_1 (join p021p120q1n8d5m3u3_1 (join p021p120q1n8d5m3u4_1 (join p021p120q1n8d5m3u5_1 (join p021p120q1n8d5m3u6_1 (join p021p120q1n8d5m3u7_1 doneSum))))))))
theorem p021p120q1n6d7m4u1_0 : value p021 p120 1 6 7 (.live [1, 0] 4) = 1785576 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n8d5m3u2 : value p021 p120 1 8 5 (.live [2] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u3_2 : value p021 p120 1 8 5 (.live [3, 2] 3) = 117000 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u4_2 : value p021 p120 1 8 5 (.live [4, 2] 3) = 106080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u5_2 : value p021 p120 1 8 5 (.live [5, 2] 3) = 94224 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u6_2 : value p021 p120 1 8 5 (.live [6, 2] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u7_2 : value p021 p120 1 8 5 (.live [7, 2] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u2 : value p021 p120 1 7 6 (.live [2] 1) = 928980 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1 (join p021p120q1n8d5m3u2 (join p021p120q1n8d5m3u3_2 (join p021p120q1n8d5m3u4_2 (join p021p120q1n8d5m3u5_2 (join p021p120q1n8d5m3u6_2 (join p021p120q1n8d5m3u7_2 doneSum))))))))
theorem p021p120q1n6d7m4u2_0 : value p021 p120 1 6 7 (.live [2, 0] 4) = 2714556 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n8d5m3u3 : value p021 p120 1 8 5 (.live [3] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u4_3 : value p021 p120 1 8 5 (.live [4, 3] 3) = 106080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u5_3 : value p021 p120 1 8 5 (.live [5, 3] 3) = 94224 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u6_3 : value p021 p120 1 8 5 (.live [6, 3] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u7_3 : value p021 p120 1 8 5 (.live [7, 3] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u3 : value p021 p120 1 7 6 (.live [3] 1) = 966420 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1 (join p021p120q1n8d5m3u2 (join p021p120q1n8d5m3u3 (join p021p120q1n8d5m3u4_3 (join p021p120q1n8d5m3u5_3 (join p021p120q1n8d5m3u6_3 (join p021p120q1n8d5m3u7_3 doneSum))))))))
theorem p021p120q1n6d7m4u3_0 : value p021 p120 1 6 7 (.live [3, 0] 4) = 3680976 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n8d5m3u4 : value p021 p120 1 8 5 (.live [4] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u5_4 : value p021 p120 1 8 5 (.live [5, 4] 3) = 94224 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u6_4 : value p021 p120 1 8 5 (.live [6, 4] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
end Races.Cert
