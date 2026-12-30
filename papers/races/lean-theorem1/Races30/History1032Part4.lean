import Races30.History1032Part3
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2103q0n5d6m3u1_3_2 : value p1032 p2103 0 5 6 (.live [1, 3, 2] 3) = 272090 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 4] 6), (.live [3, 1, 4] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n6d5m7u0_2 (join4 p1032p2103q0n6d5m7u1_2 (join4 p1032p2103q0n6d5m6u2_1_4 (join4 p1032p2103q0n6d5m7u3_1_4 (join4 p1032p2103q0n6d5m7u4_1 (join4 p1032p2103q0n6d5m7u5_1 doneSum4))))))
theorem p1032p2103q0n6d5m7u0_3 : value p1032 p2103 0 6 5 (.live [0, 3] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u1_3 : value p1032 p2103 0 6 5 (.live [1, 3] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u2_3 : value p1032 p2103 0 6 5 (.live [2, 3] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u3_2_4 : value p1032 p2103 0 6 5 (.live [3, 2, 4] 7) = 47520 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, (.live [4, 3] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 p1032p2103q0n7d4m14u4_3 (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u4_2 : value p1032 p2103 0 6 5 (.live [4, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u5_2 : value p1032 p2103 0 6 5 (.live [5, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n5d6m3u2_3 : value p1032 p2103 0 5 6 (.live [2, 3] 3) = 324720 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 4] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n6d5m7u0_3 (join4 p1032p2103q0n6d5m7u1_3 (join4 p1032p2103q0n6d5m7u2_3 (join4 p1032p2103q0n6d5m7u3_2_4 (join4 p1032p2103q0n6d5m7u4_2 (join4 p1032p2103q0n6d5m7u5_2 doneSum4))))))
theorem p1032p2103q0n8d3m12u0_2_1 : value p1032 p2103 0 8 3 (.live [0, 2, 1] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [0, 2, 1] (by decide +kernel)
theorem p1032p2103q0n8d3m12u1_2 : value p1032 p2103 0 8 3 (.live [1, 2] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [1, 2] (by decide +kernel)
theorem p1032p2103q0n10d1m7u1_0_4 : value p1032 p2103 0 10 1 (.live [1, 0, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u0_3_2 : value p1032 p2103 0 9 2 (.live [0, 3, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 4] 7), (.live [2, 0, 4] 7), (.live [3, 0, 4] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m7u1_0_4 (join4 p1032p2103q0n10d1m7u2_0_4 (join4 p1032p2103q0n10d1m7u3_0_4 (join4 p1032p2103q0n10d1m7u4_0 (join4 p1032p2103q0n10d1m7u5_0 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u1_3_2 : value p1032 p2103 0 9 2 (.live [1, 3, 2] 11) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 4] 7), (.live [3, 1, 4] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_4 (join4 p1032p2103q0n10d1m7u3_1_4 (join4 p1032p2103q0n10d1m7u4_1 (join4 p1032p2103q0n10d1m7u5_1 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u2_3 : value p1032 p2103 0 9 2 (.live [2, 3] 11) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 4] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3 (join4 p1032p2103q0n10d1m7u1_3 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2_4 (join4 p1032p2103q0n10d1m7u4_2 (join4 p1032p2103q0n10d1m7u5_2 (join4 p1032p2103q0n10d1m7u6_2 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u3_2 : value p1032 p2103 0 9 2 (.live [3, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 3] 7), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4_3 (join4 p1032p2103q0n10d1m7u1_4_3 (join4 p1032p2103q0n10d1m7u2_4_3 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3 (join4 p1032p2103q0n10d1m7u5_3 (join4 p1032p2103q0n10d1m7u6_3 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u4_2 : value p1032 p2103 0 9 2 (.live [4, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 3] 7), (.live [1, 5, 3] 7), (.live [2, 5, 3] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5_3 (join4 p1032p2103q0n10d1m7u1_5_3 (join4 p1032p2103q0n10d1m7u2_5_3 (join4 p1032p2103q0n10d1m7u3_5 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4 (join4 p1032p2103q0n10d1m7u6_4 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u5_2 : value p1032 p2103 0 9 2 (.live [5, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 3] 7), (.live [1, 6, 3] 7), (.live [2, 6, 3] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6_3 (join4 p1032p2103q0n10d1m7u1_6_3 (join4 p1032p2103q0n10d1m7u2_6_3 (join4 p1032p2103q0n10d1m7u3_6 (join4 p1032p2103q0n10d1m7u4_6 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u6_2 : value p1032 p2103 0 9 2 (.live [6, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 3] 7), (.live [1, 7, 3] 7), (.live [2, 7, 3] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_3 (join4 p1032p2103q0n10d1m7u1_7_3 (join4 p1032p2103q0n10d1m7u2_7_3 (join4 p1032p2103q0n10d1m7u3_7 (join4 p1032p2103q0n10d1m7u4_7 (join4 p1032p2103q0n10d1m7u5_7 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u7_2 : value p1032 p2103 0 9 2 (.live [7, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 3] 7), (.live [1, 8, 3] 7), (.live [2, 8, 3] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_3 (join4 p1032p2103q0n10d1m7u1_8_3 (join4 p1032p2103q0n10d1m7u2_8_3 (join4 p1032p2103q0n10d1m7u3_8 (join4 p1032p2103q0n10d1m7u4_8 (join4 p1032p2103q0n10d1m7u5_8 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n9d2m11u8_2 : value p1032 p2103 0 9 2 (.live [8, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 3] 7), (.live [1, 9, 3] 7), (.live [2, 9, 3] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_3 (join4 p1032p2103q0n10d1m7u1_9_3 (join4 p1032p2103q0n10d1m7u2_9_3 (join4 p1032p2103q0n10d1m7u3_9 (join4 p1032p2103q0n10d1m7u4_9 (join4 p1032p2103q0n10d1m7u5_9 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
theorem p1032p2103q0n8d3m13u2_1 : value p1032 p2103 0 8 3 (.live [2, 1] 13) = 944 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 11), (.live [1, 3, 2] 11), (.live [2, 3] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m11u0_3_2 (join4 p1032p2103q0n9d2m11u1_3_2 (join4 p1032p2103q0n9d2m11u2_3 (join4 p1032p2103q0n9d2m11u3_2 (join4 p1032p2103q0n9d2m11u4_2 (join4 p1032p2103q0n9d2m11u5_2 (join4 p1032p2103q0n9d2m11u6_2 (join4 p1032p2103q0n9d2m11u7_2 (join4 p1032p2103q0n9d2m11u8_2 doneSum4)))))))))
theorem p1032p2103q0n10d1m7u1_0_5 : value p1032 p2103 0 10 1 (.live [1, 0, 5] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_0_5 : value p1032 p2103 0 10 1 (.live [2, 0, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_0_5 : value p1032 p2103 0 10 1 (.live [3, 0, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_0_5 : value p1032 p2103 0 10 1 (.live [4, 0, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u0_4_2 : value p1032 p2103 0 9 2 (.live [0, 4, 2] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 5] 7), (.live [2, 0, 5] 7), (.live [3, 0, 5] 7), (.live [4, 0, 5] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m7u1_0_5 (join4 p1032p2103q0n10d1m7u2_0_5 (join4 p1032p2103q0n10d1m7u3_0_5 (join4 p1032p2103q0n10d1m7u4_0_5 (join4 p1032p2103q0n10d1m7u5_0 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u2_1_5 : value p1032 p2103 0 10 1 (.live [2, 1, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_1_5 : value p1032 p2103 0 10 1 (.live [3, 1, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_1_5 : value p1032 p2103 0 10 1 (.live [4, 1, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u1_4_2 : value p1032 p2103 0 9 2 (.live [1, 4, 2] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 5] 7), (.live [3, 1, 5] 7), (.live [4, 1, 5] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_5 (join4 p1032p2103q0n10d1m7u3_1_5 (join4 p1032p2103q0n10d1m7u4_1_5 (join4 p1032p2103q0n10d1m7u5_1 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u3_2_5 : value p1032 p2103 0 10 1 (.live [3, 2, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_2_5 : value p1032 p2103 0 10 1 (.live [4, 2, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u2_4 : value p1032 p2103 0 9 2 (.live [2, 4] 11) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 5] 7), (.live [4, 2, 5] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3 (join4 p1032p2103q0n10d1m7u1_3 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2_5 (join4 p1032p2103q0n10d1m7u4_2_5 (join4 p1032p2103q0n10d1m7u5_2 (join4 p1032p2103q0n10d1m7u6_2 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_4 : value p1032 p2103 0 10 1 (.live [0, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_4 : value p1032 p2103 0 10 1 (.live [1, 4] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_3_5 : value p1032 p2103 0 10 1 (.live [4, 3, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u3_4 : value p1032 p2103 0 9 2 (.live [3, 4] 11) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 5] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4 (join4 p1032p2103q0n10d1m7u1_4 (join4 p1032p2103q0n10d1m7u2_4 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3_5 (join4 p1032p2103q0n10d1m7u5_3 (join4 p1032p2103q0n10d1m7u6_3 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_5_4 : value p1032 p2103 0 10 1 (.live [0, 5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_5_4 : value p1032 p2103 0 10 1 (.live [1, 5, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_5_4 : value p1032 p2103 0 10 1 (.live [2, 5, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_5_4 : value p1032 p2103 0 10 1 (.live [3, 5, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u4_3 : value p1032 p2103 0 9 2 (.live [4, 3] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 4] 7), (.live [1, 5, 4] 7), (.live [2, 5, 4] 7), (.live [3, 5, 4] 7), (.live [4, 5] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5_4 (join4 p1032p2103q0n10d1m7u1_5_4 (join4 p1032p2103q0n10d1m7u2_5_4 (join4 p1032p2103q0n10d1m7u3_5_4 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4 (join4 p1032p2103q0n10d1m7u6_4 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_6_4 : value p1032 p2103 0 10 1 (.live [0, 6, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_6_4 : value p1032 p2103 0 10 1 (.live [1, 6, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_6_4 : value p1032 p2103 0 10 1 (.live [2, 6, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_6_4 : value p1032 p2103 0 10 1 (.live [3, 6, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u5_3 : value p1032 p2103 0 9 2 (.live [5, 3] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 4] 7), (.live [1, 6, 4] 7), (.live [2, 6, 4] 7), (.live [3, 6, 4] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6_4 (join4 p1032p2103q0n10d1m7u1_6_4 (join4 p1032p2103q0n10d1m7u2_6_4 (join4 p1032p2103q0n10d1m7u3_6_4 (join4 p1032p2103q0n10d1m7u4_6 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_7_4 : value p1032 p2103 0 10 1 (.live [0, 7, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_7_4 : value p1032 p2103 0 10 1 (.live [1, 7, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_7_4 : value p1032 p2103 0 10 1 (.live [2, 7, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_7_4 : value p1032 p2103 0 10 1 (.live [3, 7, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u6_3 : value p1032 p2103 0 9 2 (.live [6, 3] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 4] 7), (.live [1, 7, 4] 7), (.live [2, 7, 4] 7), (.live [3, 7, 4] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_4 (join4 p1032p2103q0n10d1m7u1_7_4 (join4 p1032p2103q0n10d1m7u2_7_4 (join4 p1032p2103q0n10d1m7u3_7_4 (join4 p1032p2103q0n10d1m7u4_7 (join4 p1032p2103q0n10d1m7u5_7 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_8_4 : value p1032 p2103 0 10 1 (.live [0, 8, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_8_4 : value p1032 p2103 0 10 1 (.live [1, 8, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_8_4 : value p1032 p2103 0 10 1 (.live [2, 8, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_8_4 : value p1032 p2103 0 10 1 (.live [3, 8, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u7_3 : value p1032 p2103 0 9 2 (.live [7, 3] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 4] 7), (.live [1, 8, 4] 7), (.live [2, 8, 4] 7), (.live [3, 8, 4] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_4 (join4 p1032p2103q0n10d1m7u1_8_4 (join4 p1032p2103q0n10d1m7u2_8_4 (join4 p1032p2103q0n10d1m7u3_8_4 (join4 p1032p2103q0n10d1m7u4_8 (join4 p1032p2103q0n10d1m7u5_8 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_9_4 : value p1032 p2103 0 10 1 (.live [0, 9, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_9_4 : value p1032 p2103 0 10 1 (.live [1, 9, 4] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_9_4 : value p1032 p2103 0 10 1 (.live [2, 9, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_9_4 : value p1032 p2103 0 10 1 (.live [3, 9, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u8_3 : value p1032 p2103 0 9 2 (.live [8, 3] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 4] 7), (.live [1, 9, 4] 7), (.live [2, 9, 4] 7), (.live [3, 9, 4] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_4 (join4 p1032p2103q0n10d1m7u1_9_4 (join4 p1032p2103q0n10d1m7u2_9_4 (join4 p1032p2103q0n10d1m7u3_9_4 (join4 p1032p2103q0n10d1m7u4_9 (join4 p1032p2103q0n10d1m7u5_9 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
theorem p1032p2103q0n8d3m13u3_1 : value p1032 p2103 0 8 3 (.live [3, 1] 13) = 920 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 2] 11), (.live [1, 4, 2] 11), (.live [2, 4] 11), (.live [3, 4] 11), (.live [4, 3] 11), (.live [5, 3] 11), (.live [6, 3] 11), (.live [7, 3] 11), (.live [8, 3] 11)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m11u0_4_2 (join4 p1032p2103q0n9d2m11u1_4_2 (join4 p1032p2103q0n9d2m11u2_4 (join4 p1032p2103q0n9d2m11u3_4 (join4 p1032p2103q0n9d2m11u4_3 (join4 p1032p2103q0n9d2m11u5_3 (join4 p1032p2103q0n9d2m11u6_3 (join4 p1032p2103q0n9d2m11u7_3 (join4 p1032p2103q0n9d2m11u8_3 doneSum4)))))))))
theorem p1032p2103q0n10d1m7u1_0_6 : value p1032 p2103 0 10 1 (.live [1, 0, 6] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_0_6 : value p1032 p2103 0 10 1 (.live [2, 0, 6] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_0_6 : value p1032 p2103 0 10 1 (.live [3, 0, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_0_6 : value p1032 p2103 0 10 1 (.live [4, 0, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_0_6 : value p1032 p2103 0 10 1 (.live [5, 0, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u0_5_2 : value p1032 p2103 0 9 2 (.live [0, 5, 2] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 6] 7), (.live [2, 0, 6] 7), (.live [3, 0, 6] 7), (.live [4, 0, 6] 7), (.live [5, 0, 6] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m7u1_0_6 (join4 p1032p2103q0n10d1m7u2_0_6 (join4 p1032p2103q0n10d1m7u3_0_6 (join4 p1032p2103q0n10d1m7u4_0_6 (join4 p1032p2103q0n10d1m7u5_0_6 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u2_1_6 : value p1032 p2103 0 10 1 (.live [2, 1, 6] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_1_6 : value p1032 p2103 0 10 1 (.live [3, 1, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_1_6 : value p1032 p2103 0 10 1 (.live [4, 1, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_1_6 : value p1032 p2103 0 10 1 (.live [5, 1, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u1_5_2 : value p1032 p2103 0 9 2 (.live [1, 5, 2] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 6] 7), (.live [3, 1, 6] 7), (.live [4, 1, 6] 7), (.live [5, 1, 6] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_6 (join4 p1032p2103q0n10d1m7u3_1_6 (join4 p1032p2103q0n10d1m7u4_1_6 (join4 p1032p2103q0n10d1m7u5_1_6 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u3_2_6 : value p1032 p2103 0 10 1 (.live [3, 2, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_2_6 : value p1032 p2103 0 10 1 (.live [4, 2, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_2_6 : value p1032 p2103 0 10 1 (.live [5, 2, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u2_5 : value p1032 p2103 0 9 2 (.live [2, 5] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 6] 7), (.live [4, 2, 6] 7), (.live [5, 2, 6] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3 (join4 p1032p2103q0n10d1m7u1_3 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2_6 (join4 p1032p2103q0n10d1m7u4_2_6 (join4 p1032p2103q0n10d1m7u5_2_6 (join4 p1032p2103q0n10d1m7u6_2 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u4_3_6 : value p1032 p2103 0 10 1 (.live [4, 3, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_3_6 : value p1032 p2103 0 10 1 (.live [5, 3, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u3_5 : value p1032 p2103 0 9 2 (.live [3, 5] 11) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 6] 7), (.live [5, 3, 6] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4 (join4 p1032p2103q0n10d1m7u1_4 (join4 p1032p2103q0n10d1m7u2_4 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3_6 (join4 p1032p2103q0n10d1m7u5_3_6 (join4 p1032p2103q0n10d1m7u6_3 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_5 : value p1032 p2103 0 10 1 (.live [0, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_5 : value p1032 p2103 0 10 1 (.live [1, 5] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_4_6 : value p1032 p2103 0 10 1 (.live [5, 4, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u4_5 : value p1032 p2103 0 9 2 (.live [4, 5] 11) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 6] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5 (join4 p1032p2103q0n10d1m7u1_5 (join4 p1032p2103q0n10d1m7u2_5 (join4 p1032p2103q0n10d1m7u3_5 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4_6 (join4 p1032p2103q0n10d1m7u6_4 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_6_5 : value p1032 p2103 0 10 1 (.live [0, 6, 5] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_6_5 : value p1032 p2103 0 10 1 (.live [1, 6, 5] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_6_5 : value p1032 p2103 0 10 1 (.live [2, 6, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_6_5 : value p1032 p2103 0 10 1 (.live [3, 6, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_6_5 : value p1032 p2103 0 10 1 (.live [4, 6, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u5_4 : value p1032 p2103 0 9 2 (.live [5, 4] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 5] 7), (.live [1, 6, 5] 7), (.live [2, 6, 5] 7), (.live [3, 6, 5] 7), (.live [4, 6, 5] 7), (.live [5, 6] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6_5 (join4 p1032p2103q0n10d1m7u1_6_5 (join4 p1032p2103q0n10d1m7u2_6_5 (join4 p1032p2103q0n10d1m7u3_6_5 (join4 p1032p2103q0n10d1m7u4_6_5 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_7_5 : value p1032 p2103 0 10 1 (.live [0, 7, 5] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_7_5 : value p1032 p2103 0 10 1 (.live [1, 7, 5] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_7_5 : value p1032 p2103 0 10 1 (.live [2, 7, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_7_5 : value p1032 p2103 0 10 1 (.live [3, 7, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_7_5 : value p1032 p2103 0 10 1 (.live [4, 7, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u6_4 : value p1032 p2103 0 9 2 (.live [6, 4] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 5] 7), (.live [1, 7, 5] 7), (.live [2, 7, 5] 7), (.live [3, 7, 5] 7), (.live [4, 7, 5] 7), (.live [5, 7] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_5 (join4 p1032p2103q0n10d1m7u1_7_5 (join4 p1032p2103q0n10d1m7u2_7_5 (join4 p1032p2103q0n10d1m7u3_7_5 (join4 p1032p2103q0n10d1m7u4_7_5 (join4 p1032p2103q0n10d1m7u5_7 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_8_5 : value p1032 p2103 0 10 1 (.live [0, 8, 5] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_8_5 : value p1032 p2103 0 10 1 (.live [1, 8, 5] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_8_5 : value p1032 p2103 0 10 1 (.live [2, 8, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_8_5 : value p1032 p2103 0 10 1 (.live [3, 8, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_8_5 : value p1032 p2103 0 10 1 (.live [4, 8, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u7_4 : value p1032 p2103 0 9 2 (.live [7, 4] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 5] 7), (.live [1, 8, 5] 7), (.live [2, 8, 5] 7), (.live [3, 8, 5] 7), (.live [4, 8, 5] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_5 (join4 p1032p2103q0n10d1m7u1_8_5 (join4 p1032p2103q0n10d1m7u2_8_5 (join4 p1032p2103q0n10d1m7u3_8_5 (join4 p1032p2103q0n10d1m7u4_8_5 (join4 p1032p2103q0n10d1m7u5_8 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_9_5 : value p1032 p2103 0 10 1 (.live [0, 9, 5] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_9_5 : value p1032 p2103 0 10 1 (.live [1, 9, 5] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_9_5 : value p1032 p2103 0 10 1 (.live [2, 9, 5] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_9_5 : value p1032 p2103 0 10 1 (.live [3, 9, 5] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_9_5 : value p1032 p2103 0 10 1 (.live [4, 9, 5] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u8_4 : value p1032 p2103 0 9 2 (.live [8, 4] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 5] 7), (.live [1, 9, 5] 7), (.live [2, 9, 5] 7), (.live [3, 9, 5] 7), (.live [4, 9, 5] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_5 (join4 p1032p2103q0n10d1m7u1_9_5 (join4 p1032p2103q0n10d1m7u2_9_5 (join4 p1032p2103q0n10d1m7u3_9_5 (join4 p1032p2103q0n10d1m7u4_9_5 (join4 p1032p2103q0n10d1m7u5_9 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
theorem p1032p2103q0n8d3m13u4_1 : value p1032 p2103 0 8 3 (.live [4, 1] 13) = 895 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 2] 11), (.live [1, 5, 2] 11), (.live [2, 5] 11), (.live [3, 5] 11), (.live [4, 5] 11), (.live [5, 4] 11), (.live [6, 4] 11), (.live [7, 4] 11), (.live [8, 4] 11)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m11u0_5_2 (join4 p1032p2103q0n9d2m11u1_5_2 (join4 p1032p2103q0n9d2m11u2_5 (join4 p1032p2103q0n9d2m11u3_5 (join4 p1032p2103q0n9d2m11u4_5 (join4 p1032p2103q0n9d2m11u5_4 (join4 p1032p2103q0n9d2m11u6_4 (join4 p1032p2103q0n9d2m11u7_4 (join4 p1032p2103q0n9d2m11u8_4 doneSum4)))))))))
theorem p1032p2103q0n10d1m7u1_0_7 : value p1032 p2103 0 10 1 (.live [1, 0, 7] 7) = 5 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_0_7 : value p1032 p2103 0 10 1 (.live [2, 0, 7] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_0_7 : value p1032 p2103 0 10 1 (.live [3, 0, 7] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_0_7 : value p1032 p2103 0 10 1 (.live [4, 0, 7] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_0_7 : value p1032 p2103 0 10 1 (.live [5, 0, 7] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_0_7 : value p1032 p2103 0 10 1 (.live [6, 0, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u0_6_2 : value p1032 p2103 0 9 2 (.live [0, 6, 2] 11) = 89 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 7] 7), (.live [2, 0, 7] 7), (.live [3, 0, 7] 7), (.live [4, 0, 7] 7), (.live [5, 0, 7] 7), (.live [6, 0, 7] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m7u1_0_7 (join4 p1032p2103q0n10d1m7u2_0_7 (join4 p1032p2103q0n10d1m7u3_0_7 (join4 p1032p2103q0n10d1m7u4_0_7 (join4 p1032p2103q0n10d1m7u5_0_7 (join4 p1032p2103q0n10d1m7u6_0_7 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u2_1_7 : value p1032 p2103 0 10 1 (.live [2, 1, 7] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_1_7 : value p1032 p2103 0 10 1 (.live [3, 1, 7] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_1_7 : value p1032 p2103 0 10 1 (.live [4, 1, 7] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_1_7 : value p1032 p2103 0 10 1 (.live [5, 1, 7] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_1_7 : value p1032 p2103 0 10 1 (.live [6, 1, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u1_6_2 : value p1032 p2103 0 9 2 (.live [1, 6, 2] 11) = 95 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 7] 7), (.live [3, 1, 7] 7), (.live [4, 1, 7] 7), (.live [5, 1, 7] 7), (.live [6, 1, 7] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_7 (join4 p1032p2103q0n10d1m7u3_1_7 (join4 p1032p2103q0n10d1m7u4_1_7 (join4 p1032p2103q0n10d1m7u5_1_7 (join4 p1032p2103q0n10d1m7u6_1_7 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u3_2_7 : value p1032 p2103 0 10 1 (.live [3, 2, 7] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_2_7 : value p1032 p2103 0 10 1 (.live [4, 2, 7] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_2_7 : value p1032 p2103 0 10 1 (.live [5, 2, 7] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_2_7 : value p1032 p2103 0 10 1 (.live [6, 2, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u2_6 : value p1032 p2103 0 9 2 (.live [2, 6] 11) = 100 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 7] 7), (.live [4, 2, 7] 7), (.live [5, 2, 7] 7), (.live [6, 2, 7] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3 (join4 p1032p2103q0n10d1m7u1_3 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2_7 (join4 p1032p2103q0n10d1m7u4_2_7 (join4 p1032p2103q0n10d1m7u5_2_7 (join4 p1032p2103q0n10d1m7u6_2_7 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u4_3_7 : value p1032 p2103 0 10 1 (.live [4, 3, 7] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_3_7 : value p1032 p2103 0 10 1 (.live [5, 3, 7] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_3_7 : value p1032 p2103 0 10 1 (.live [6, 3, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u3_6 : value p1032 p2103 0 9 2 (.live [3, 6] 11) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 7] 7), (.live [5, 3, 7] 7), (.live [6, 3, 7] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4 (join4 p1032p2103q0n10d1m7u1_4 (join4 p1032p2103q0n10d1m7u2_4 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3_7 (join4 p1032p2103q0n10d1m7u5_3_7 (join4 p1032p2103q0n10d1m7u6_3_7 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u5_4_7 : value p1032 p2103 0 10 1 (.live [5, 4, 7] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_4_7 : value p1032 p2103 0 10 1 (.live [6, 4, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u4_6 : value p1032 p2103 0 9 2 (.live [4, 6] 11) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 7] 7), (.live [6, 4, 7] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5 (join4 p1032p2103q0n10d1m7u1_5 (join4 p1032p2103q0n10d1m7u2_5 (join4 p1032p2103q0n10d1m7u3_5 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4_7 (join4 p1032p2103q0n10d1m7u6_4_7 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_6 : value p1032 p2103 0 10 1 (.live [0, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_6 : value p1032 p2103 0 10 1 (.live [1, 6] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_5_7 : value p1032 p2103 0 10 1 (.live [6, 5, 7] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u5_6 : value p1032 p2103 0 9 2 (.live [5, 6] 11) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5, 7] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6 (join4 p1032p2103q0n10d1m7u1_6 (join4 p1032p2103q0n10d1m7u2_6 (join4 p1032p2103q0n10d1m7u3_6 (join4 p1032p2103q0n10d1m7u4_6 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5_7 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_7_6 : value p1032 p2103 0 10 1 (.live [0, 7, 6] 7) = 5 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_7_6 : value p1032 p2103 0 10 1 (.live [1, 7, 6] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_7_6 : value p1032 p2103 0 10 1 (.live [2, 7, 6] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_7_6 : value p1032 p2103 0 10 1 (.live [3, 7, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_7_6 : value p1032 p2103 0 10 1 (.live [4, 7, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_7_6 : value p1032 p2103 0 10 1 (.live [5, 7, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u6_5 : value p1032 p2103 0 9 2 (.live [6, 5] 11) = 89 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 6] 7), (.live [1, 7, 6] 7), (.live [2, 7, 6] 7), (.live [3, 7, 6] 7), (.live [4, 7, 6] 7), (.live [5, 7, 6] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_6 (join4 p1032p2103q0n10d1m7u1_7_6 (join4 p1032p2103q0n10d1m7u2_7_6 (join4 p1032p2103q0n10d1m7u3_7_6 (join4 p1032p2103q0n10d1m7u4_7_6 (join4 p1032p2103q0n10d1m7u5_7_6 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_8_6 : value p1032 p2103 0 10 1 (.live [0, 8, 6] 7) = 5 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_8_6 : value p1032 p2103 0 10 1 (.live [1, 8, 6] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_8_6 : value p1032 p2103 0 10 1 (.live [2, 8, 6] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_8_6 : value p1032 p2103 0 10 1 (.live [3, 8, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_8_6 : value p1032 p2103 0 10 1 (.live [4, 8, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_8_6 : value p1032 p2103 0 10 1 (.live [5, 8, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u7_5 : value p1032 p2103 0 9 2 (.live [7, 5] 11) = 89 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 6] 7), (.live [1, 8, 6] 7), (.live [2, 8, 6] 7), (.live [3, 8, 6] 7), (.live [4, 8, 6] 7), (.live [5, 8, 6] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_6 (join4 p1032p2103q0n10d1m7u1_8_6 (join4 p1032p2103q0n10d1m7u2_8_6 (join4 p1032p2103q0n10d1m7u3_8_6 (join4 p1032p2103q0n10d1m7u4_8_6 (join4 p1032p2103q0n10d1m7u5_8_6 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_9_6 : value p1032 p2103 0 10 1 (.live [0, 9, 6] 7) = 5 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_9_6 : value p1032 p2103 0 10 1 (.live [1, 9, 6] 7) = 6 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_9_6 : value p1032 p2103 0 10 1 (.live [2, 9, 6] 7) = 7 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_9_6 : value p1032 p2103 0 10 1 (.live [3, 9, 6] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u4_9_6 : value p1032 p2103 0 10 1 (.live [4, 9, 6] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_9_6 : value p1032 p2103 0 10 1 (.live [5, 9, 6] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m11u8_5 : value p1032 p2103 0 9 2 (.live [8, 5] 11) = 89 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 6] 7), (.live [1, 9, 6] 7), (.live [2, 9, 6] 7), (.live [3, 9, 6] 7), (.live [4, 9, 6] 7), (.live [5, 9, 6] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_6 (join4 p1032p2103q0n10d1m7u1_9_6 (join4 p1032p2103q0n10d1m7u2_9_6 (join4 p1032p2103q0n10d1m7u3_9_6 (join4 p1032p2103q0n10d1m7u4_9_6 (join4 p1032p2103q0n10d1m7u5_9_6 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
end Races.Cert
