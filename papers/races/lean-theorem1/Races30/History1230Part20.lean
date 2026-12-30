import Races30.History1230Part19
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p3012q0n8d3m13u7_3 : value p1230 p3012 0 8 3 (.live [7, 3] 13) = 953 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 11), (.live [1, 8] 11), (.live [2, 8] 11), (.live [3, 8] 11), (.live [4, 8, 3] 11), (.live [5, 8, 3] 11), (.live [6, 8, 3] 11), (.live [7, 8, 3] 11), (.live [8, 7] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m11u0_8 (join4 p1230p3012q0n9d2m11u1_8 (join4 p1230p3012q0n9d2m11u2_8 (join4 p1230p3012q0n9d2m11u3_8 (join4 p1230p3012q0n9d2m11u4_8_3 (join4 p1230p3012q0n9d2m11u5_8_3 (join4 p1230p3012q0n9d2m11u6_8_3 (join4 p1230p3012q0n9d2m11u7_8_3 (join4 p1230p3012q0n9d2m11u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m14u3_4_5 : value p1230 p3012 0 7 4 (.live [3, 4, 5] 14) = 1883 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 13), (.live [7, 3] 13)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_4_5 (join4 p1230p3012q0n8d3m12u1_4_5 (join4 p1230p3012q0n8d3m12u2_4_5 (join4 p1230p3012q0n8d3m12u3_4_5 (join4 p1230p3012q0n8d3m12u4_3 (join4 p1230p3012q0n8d3m12u5_3 (join4 p1230p3012q0n8d3m13u6_3 (join4 p1230p3012q0n8d3m13u7_3 doneSum4))))))))
theorem p1230p3012q0n6d5m7u3_4_1 : value p1230 p3012 0 6 5 (.live [3, 4, 1] 7) = 43366 := by
  refine node p1230 p3012 (states := [.full, .full, (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u2_4_5 (join4 p1230p3012q0n7d4m14u3_4_5 (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u4_3 : value p1230 p3012 0 6 5 (.live [4, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u5_3 : value p1230 p3012 0 6 5 (.live [5, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n5d6m3u3_1 : value p1230 p3012 0 5 6 (.live [3, 1] 3) = 314529 := by
  refine node p1230 p3012 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n6d5m7u0_4 (join4 p1230p3012q0n6d5m7u1_4 (join4 p1230p3012q0n6d5m7u2_4_1 (join4 p1230p3012q0n6d5m7u3_4_1 (join4 p1230p3012q0n6d5m7u4_3 (join4 p1230p3012q0n6d5m7u5_3 doneSum4))))))
theorem p1230p3012q0n9d2m3u0_8 : value p1230 p3012 0 9 2 (.live [0, 8] 3) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 9] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_9 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m7u8_0 (join4 p1230p3012q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_2_9 : value p1230 p3012 0 10 1 (.live [1, 2, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 2, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u1_8_0 : value p1230 p3012 0 9 2 (.live [1, 8, 0] 3) = 98 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 9] 7), (.live [1, 2, 9] 6), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_9 (join4 p1230p3012q0n10d1m6u1_2_9 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m7u8_1 (join4 p1230p3012q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_3_9 : value p1230 p3012 0 10 1 (.live [1, 3, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 3, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_3_9 : value p1230 p3012 0 10 1 (.live [2, 3, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 3, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u2_8_0 : value p1230 p3012 0 9 2 (.live [2, 8, 0] 3) = 87 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 9] 7), (.live [1, 3, 9] 6), (.live [2, 3, 9] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_9 (join4 p1230p3012q0n10d1m6u1_3_9 (join4 p1230p3012q0n10d1m6u2_3_9 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_4_9 : value p1230 p3012 0 10 1 (.live [1, 4, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 4, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_4_9 : value p1230 p3012 0 10 1 (.live [2, 4, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 4, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u3_4_9 : value p1230 p3012 0 10 1 (.live [3, 4, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [3, 4, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u3_8_0 : value p1230 p3012 0 9 2 (.live [3, 8, 0] 3) = 76 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 6), (.live [2, 4, 9] 6), (.live [3, 4, 9] 6), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m6u1_4_9 (join4 p1230p3012q0n10d1m6u2_4_9 (join4 p1230p3012q0n10d1m6u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_5_9 : value p1230 p3012 0 10 1 (.live [1, 5, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 5, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_5_9 : value p1230 p3012 0 10 1 (.live [2, 5, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 5, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u3_5_9 : value p1230 p3012 0 10 1 (.live [3, 5, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [3, 5, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u4_5_9 : value p1230 p3012 0 10 1 (.live [4, 5, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 5, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u4_8_0 : value p1230 p3012 0 9 2 (.live [4, 8, 0] 3) = 65 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 6), (.live [2, 5, 9] 6), (.live [3, 5, 9] 6), (.live [4, 5, 9] 6), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m6u1_5_9 (join4 p1230p3012q0n10d1m6u2_5_9 (join4 p1230p3012q0n10d1m6u3_5_9 (join4 p1230p3012q0n10d1m6u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_6_9 : value p1230 p3012 0 10 1 (.live [1, 6, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 6, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_6_9 : value p1230 p3012 0 10 1 (.live [2, 6, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 6, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u3_6_9 : value p1230 p3012 0 10 1 (.live [3, 6, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [3, 6, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u4_6_9 : value p1230 p3012 0 10 1 (.live [4, 6, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 6, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u5_6_9 : value p1230 p3012 0 10 1 (.live [5, 6, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [5, 6, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u5_8_0 : value p1230 p3012 0 9 2 (.live [5, 8, 0] 3) = 54 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 6), (.live [2, 6, 9] 6), (.live [3, 6, 9] 6), (.live [4, 6, 9] 6), (.live [5, 6, 9] 6), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m6u1_6_9 (join4 p1230p3012q0n10d1m6u2_6_9 (join4 p1230p3012q0n10d1m6u3_6_9 (join4 p1230p3012q0n10d1m6u4_6_9 (join4 p1230p3012q0n10d1m6u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_7_9 : value p1230 p3012 0 10 1 (.live [1, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 7, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_7_9 : value p1230 p3012 0 10 1 (.live [2, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 7, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u3_7_9 : value p1230 p3012 0 10 1 (.live [3, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [3, 7, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u4_7_9 : value p1230 p3012 0 10 1 (.live [4, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 7, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u5_7_9 : value p1230 p3012 0 10 1 (.live [5, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [5, 7, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u6_7_9 : value p1230 p3012 0 10 1 (.live [6, 7, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [6, 7, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u6_8_0 : value p1230 p3012 0 9 2 (.live [6, 8, 0] 3) = 43 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 6), (.live [2, 7, 9] 6), (.live [3, 7, 9] 6), (.live [4, 7, 9] 6), (.live [5, 7, 9] 6), (.live [6, 7, 9] 6), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m6u1_7_9 (join4 p1230p3012q0n10d1m6u2_7_9 (join4 p1230p3012q0n10d1m6u3_7_9 (join4 p1230p3012q0n10d1m6u4_7_9 (join4 p1230p3012q0n10d1m6u5_7_9 (join4 p1230p3012q0n10d1m6u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m6u1_8_9 : value p1230 p3012 0 10 1 (.live [1, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [1, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u2_8_9 : value p1230 p3012 0 10 1 (.live [2, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [2, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u3_8_9 : value p1230 p3012 0 10 1 (.live [3, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [3, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u4_8_9 : value p1230 p3012 0 10 1 (.live [4, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u5_8_9 : value p1230 p3012 0 10 1 (.live [5, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [5, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u6_8_9 : value p1230 p3012 0 10 1 (.live [6, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [6, 8, 9] (by decide +kernel)
theorem p1230p3012q0n10d1m6u7_8_9 : value p1230 p3012 0 10 1 (.live [7, 8, 9] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [7, 8, 9] (by decide +kernel)
theorem p1230p3012q0n9d2m3u7_8_0 : value p1230 p3012 0 9 2 (.live [7, 8, 0] 3) = 32 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 6), (.live [2, 8, 9] 6), (.live [3, 8, 9] 6), (.live [4, 8, 9] 6), (.live [5, 8, 9] 6), (.live [6, 8, 9] 6), (.live [7, 8, 9] 6), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m6u1_8_9 (join4 p1230p3012q0n10d1m6u2_8_9 (join4 p1230p3012q0n10d1m6u3_8_9 (join4 p1230p3012q0n10d1m6u4_8_9 (join4 p1230p3012q0n10d1m6u5_8_9 (join4 p1230p3012q0n10d1m6u6_8_9 (join4 p1230p3012q0n10d1m6u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u8_7 : value p1230 p3012 0 9 2 (.live [8, 7] 3) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9, 7] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9 (join4 p1230p3012q0n10d1m7u6_9 (join4 p1230p3012q0n10d1m7u7_9 (join4 p1230p3012q0n10d1m7u8_9_7 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m1u7_0 : value p1230 p3012 0 8 3 (.live [7, 0] 1) = 673 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 3), (.live [1, 8, 0] 3), (.live [2, 8, 0] 3), (.live [3, 8, 0] 3), (.live [4, 8, 0] 3), (.live [5, 8, 0] 3), (.live [6, 8, 0] 3), (.live [7, 8, 0] 3), (.live [8, 7] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_8 (join4 p1230p3012q0n9d2m3u1_8_0 (join4 p1230p3012q0n9d2m3u2_8_0 (join4 p1230p3012q0n9d2m3u3_8_0 (join4 p1230p3012q0n9d2m3u4_8_0 (join4 p1230p3012q0n9d2m3u5_8_0 (join4 p1230p3012q0n9d2m3u6_8_0 (join4 p1230p3012q0n9d2m3u7_8_0 (join4 p1230p3012q0n9d2m3u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u0_1_6 : value p1230 p3012 0 7 4 (.live [0, 1, 6] 8) = 673 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_0 doneSum4))))))))
theorem p1230p3012q0n7d4m8u1_0 : value p1230 p3012 0 7 4 (.live [1, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u2_0 : value p1230 p3012 0 7 4 (.live [2, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u3_0 : value p1230 p3012 0 7 4 (.live [3, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u4_0 : value p1230 p3012 0 7 4 (.live [4, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u5_0 : value p1230 p3012 0 7 4 (.live [5, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_0 : value p1230 p3012 0 7 4 (.live [6, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u0_5 : value p1230 p3012 0 6 5 (.live [0, 5] 4) = 673 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 6] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_1_6 (join4 p1230p3012q0n7d4m8u1_0 (join4 p1230p3012q0n7d4m8u2_0 (join4 p1230p3012q0n7d4m8u3_0 (join4 p1230p3012q0n7d4m8u4_0 (join4 p1230p3012q0n7d4m8u5_0 (join4 p1230p3012q0n7d4m8u6_0 doneSum4)))))))
theorem p1230p3012q0n7d4m8u0_2_6 : value p1230 p3012 0 7 4 (.live [0, 2, 6] 8) = 673 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_0 doneSum4))))))))
theorem p1230p3012q0n9d2m3u1_8 : value p1230 p3012 0 9 2 (.live [1, 8] 3) = 108 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 9] 7), (.live [1, 2, 9] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_9 (join4 p1230p3012q0n10d1m7u1_2_9 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m7u8_1 (join4 p1230p3012q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u2_8_1 : value p1230 p3012 0 9 2 (.live [2, 8, 1] 3) = 97 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 9] 7), (.live [1, 3, 9] 7), (.live [2, 3, 9] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_9 (join4 p1230p3012q0n10d1m7u1_3_9 (join4 p1230p3012q0n10d1m6u2_3_9 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u3_8_1 : value p1230 p3012 0 9 2 (.live [3, 8, 1] 3) = 86 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 7), (.live [2, 4, 9] 6), (.live [3, 4, 9] 6), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m7u1_4_9 (join4 p1230p3012q0n10d1m6u2_4_9 (join4 p1230p3012q0n10d1m6u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u4_8_1 : value p1230 p3012 0 9 2 (.live [4, 8, 1] 3) = 75 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 6), (.live [3, 5, 9] 6), (.live [4, 5, 9] 6), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m6u2_5_9 (join4 p1230p3012q0n10d1m6u3_5_9 (join4 p1230p3012q0n10d1m6u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u5_8_1 : value p1230 p3012 0 9 2 (.live [5, 8, 1] 3) = 64 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 6), (.live [3, 6, 9] 6), (.live [4, 6, 9] 6), (.live [5, 6, 9] 6), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m6u2_6_9 (join4 p1230p3012q0n10d1m6u3_6_9 (join4 p1230p3012q0n10d1m6u4_6_9 (join4 p1230p3012q0n10d1m6u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u6_8_1 : value p1230 p3012 0 9 2 (.live [6, 8, 1] 3) = 53 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 6), (.live [3, 7, 9] 6), (.live [4, 7, 9] 6), (.live [5, 7, 9] 6), (.live [6, 7, 9] 6), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m6u2_7_9 (join4 p1230p3012q0n10d1m6u3_7_9 (join4 p1230p3012q0n10d1m6u4_7_9 (join4 p1230p3012q0n10d1m6u5_7_9 (join4 p1230p3012q0n10d1m6u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u7_8_1 : value p1230 p3012 0 9 2 (.live [7, 8, 1] 3) = 42 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 6), (.live [3, 8, 9] 6), (.live [4, 8, 9] 6), (.live [5, 8, 9] 6), (.live [6, 8, 9] 6), (.live [7, 8, 9] 6), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m6u2_8_9 (join4 p1230p3012q0n10d1m6u3_8_9 (join4 p1230p3012q0n10d1m6u4_8_9 (join4 p1230p3012q0n10d1m6u5_8_9 (join4 p1230p3012q0n10d1m6u6_8_9 (join4 p1230p3012q0n10d1m6u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n8d3m1u7_1 : value p1230 p3012 0 8 3 (.live [7, 1] 1) = 743 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8, 1] 3), (.live [3, 8, 1] 3), (.live [4, 8, 1] 3), (.live [5, 8, 1] 3), (.live [6, 8, 1] 3), (.live [7, 8, 1] 3), (.live [8, 7] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_8 (join4 p1230p3012q0n9d2m3u1_8 (join4 p1230p3012q0n9d2m3u2_8_1 (join4 p1230p3012q0n9d2m3u3_8_1 (join4 p1230p3012q0n9d2m3u4_8_1 (join4 p1230p3012q0n9d2m3u5_8_1 (join4 p1230p3012q0n9d2m3u6_8_1 (join4 p1230p3012q0n9d2m3u7_8_1 (join4 p1230p3012q0n9d2m3u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u1_2_6 : value p1230 p3012 0 7 4 (.live [1, 2, 6] 8) = 743 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_1 doneSum4))))))))
theorem p1230p3012q0n7d4m8u2_1 : value p1230 p3012 0 7 4 (.live [2, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u3_1 : value p1230 p3012 0 7 4 (.live [3, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u4_1 : value p1230 p3012 0 7 4 (.live [4, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u5_1 : value p1230 p3012 0 7 4 (.live [5, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_1 : value p1230 p3012 0 7 4 (.live [6, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u1_5 : value p1230 p3012 0 6 5 (.live [1, 5] 4) = 1416 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_2_6 (join4 p1230p3012q0n7d4m8u1_2_6 (join4 p1230p3012q0n7d4m8u2_1 (join4 p1230p3012q0n7d4m8u3_1 (join4 p1230p3012q0n7d4m8u4_1 (join4 p1230p3012q0n7d4m8u5_1 (join4 p1230p3012q0n7d4m8u6_1 doneSum4)))))))
theorem p1230p3012q0n7d4m8u0_3_6 : value p1230 p3012 0 7 4 (.live [0, 3, 6] 8) = 673 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_0 doneSum4))))))))
theorem p1230p3012q0n7d4m8u1_3_6 : value p1230 p3012 0 7 4 (.live [1, 3, 6] 8) = 743 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_1 doneSum4))))))))
theorem p1230p3012q0n9d2m3u2_8 : value p1230 p3012 0 9 2 (.live [2, 8] 3) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 9] 7), (.live [1, 3, 9] 7), (.live [2, 3, 9] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_9 (join4 p1230p3012q0n10d1m7u1_3_9 (join4 p1230p3012q0n10d1m7u2_3_9 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u3_8_2 : value p1230 p3012 0 9 2 (.live [3, 8, 2] 3) = 96 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 7), (.live [2, 4, 9] 7), (.live [3, 4, 9] 6), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m7u1_4_9 (join4 p1230p3012q0n10d1m7u2_4_9 (join4 p1230p3012q0n10d1m6u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u4_8_2 : value p1230 p3012 0 9 2 (.live [4, 8, 2] 3) = 85 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 7), (.live [3, 5, 9] 6), (.live [4, 5, 9] 6), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m7u2_5_9 (join4 p1230p3012q0n10d1m6u3_5_9 (join4 p1230p3012q0n10d1m6u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u5_8_2 : value p1230 p3012 0 9 2 (.live [5, 8, 2] 3) = 74 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 7), (.live [3, 6, 9] 6), (.live [4, 6, 9] 6), (.live [5, 6, 9] 6), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m7u2_6_9 (join4 p1230p3012q0n10d1m6u3_6_9 (join4 p1230p3012q0n10d1m6u4_6_9 (join4 p1230p3012q0n10d1m6u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u6_8_2 : value p1230 p3012 0 9 2 (.live [6, 8, 2] 3) = 63 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 7), (.live [3, 7, 9] 6), (.live [4, 7, 9] 6), (.live [5, 7, 9] 6), (.live [6, 7, 9] 6), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m7u2_7_9 (join4 p1230p3012q0n10d1m6u3_7_9 (join4 p1230p3012q0n10d1m6u4_7_9 (join4 p1230p3012q0n10d1m6u5_7_9 (join4 p1230p3012q0n10d1m6u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u7_8_2 : value p1230 p3012 0 9 2 (.live [7, 8, 2] 3) = 52 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 7), (.live [3, 8, 9] 6), (.live [4, 8, 9] 6), (.live [5, 8, 9] 6), (.live [6, 8, 9] 6), (.live [7, 8, 9] 6), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m7u2_8_9 (join4 p1230p3012q0n10d1m6u3_8_9 (join4 p1230p3012q0n10d1m6u4_8_9 (join4 p1230p3012q0n10d1m6u5_8_9 (join4 p1230p3012q0n10d1m6u6_8_9 (join4 p1230p3012q0n10d1m6u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n8d3m1u7_2 : value p1230 p3012 0 8 3 (.live [7, 2] 1) = 803 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8, 2] 3), (.live [4, 8, 2] 3), (.live [5, 8, 2] 3), (.live [6, 8, 2] 3), (.live [7, 8, 2] 3), (.live [8, 7] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_8 (join4 p1230p3012q0n9d2m3u1_8 (join4 p1230p3012q0n9d2m3u2_8 (join4 p1230p3012q0n9d2m3u3_8_2 (join4 p1230p3012q0n9d2m3u4_8_2 (join4 p1230p3012q0n9d2m3u5_8_2 (join4 p1230p3012q0n9d2m3u6_8_2 (join4 p1230p3012q0n9d2m3u7_8_2 (join4 p1230p3012q0n9d2m3u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u2_3_6 : value p1230 p3012 0 7 4 (.live [2, 3, 6] 8) = 803 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_2 doneSum4))))))))
theorem p1230p3012q0n7d4m8u3_2 : value p1230 p3012 0 7 4 (.live [3, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u4_2 : value p1230 p3012 0 7 4 (.live [4, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u5_2 : value p1230 p3012 0 7 4 (.live [5, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_2 : value p1230 p3012 0 7 4 (.live [6, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u2_5_1 : value p1230 p3012 0 6 5 (.live [2, 5, 1] 4) = 2219 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_3_6 (join4 p1230p3012q0n7d4m8u1_3_6 (join4 p1230p3012q0n7d4m8u2_3_6 (join4 p1230p3012q0n7d4m8u3_2 (join4 p1230p3012q0n7d4m8u4_2 (join4 p1230p3012q0n7d4m8u5_2 (join4 p1230p3012q0n7d4m8u6_2 doneSum4)))))))
theorem p1230p3012q0n7d4m8u0_4_6 : value p1230 p3012 0 7 4 (.live [0, 4, 6] 8) = 673 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_0 doneSum4))))))))
theorem p1230p3012q0n7d4m8u1_4_6 : value p1230 p3012 0 7 4 (.live [1, 4, 6] 8) = 743 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_1 doneSum4))))))))
theorem p1230p3012q0n7d4m8u2_4_6 : value p1230 p3012 0 7 4 (.live [2, 4, 6] 8) = 803 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_2 doneSum4))))))))
theorem p1230p3012q0n9d2m3u3_8 : value p1230 p3012 0 9 2 (.live [3, 8] 3) = 106 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 7), (.live [2, 4, 9] 7), (.live [3, 4, 9] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m7u1_4_9 (join4 p1230p3012q0n10d1m7u2_4_9 (join4 p1230p3012q0n10d1m7u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u4_8_3 : value p1230 p3012 0 9 2 (.live [4, 8, 3] 3) = 95 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 7), (.live [3, 5, 9] 7), (.live [4, 5, 9] 6), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m7u2_5_9 (join4 p1230p3012q0n10d1m7u3_5_9 (join4 p1230p3012q0n10d1m6u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u5_8_3 : value p1230 p3012 0 9 2 (.live [5, 8, 3] 3) = 84 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 7), (.live [3, 6, 9] 7), (.live [4, 6, 9] 6), (.live [5, 6, 9] 6), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m7u2_6_9 (join4 p1230p3012q0n10d1m7u3_6_9 (join4 p1230p3012q0n10d1m6u4_6_9 (join4 p1230p3012q0n10d1m6u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u6_8_3 : value p1230 p3012 0 9 2 (.live [6, 8, 3] 3) = 73 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 7), (.live [3, 7, 9] 7), (.live [4, 7, 9] 6), (.live [5, 7, 9] 6), (.live [6, 7, 9] 6), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m7u2_7_9 (join4 p1230p3012q0n10d1m7u3_7_9 (join4 p1230p3012q0n10d1m6u4_7_9 (join4 p1230p3012q0n10d1m6u5_7_9 (join4 p1230p3012q0n10d1m6u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u7_8_3 : value p1230 p3012 0 9 2 (.live [7, 8, 3] 3) = 62 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 7), (.live [3, 8, 9] 7), (.live [4, 8, 9] 6), (.live [5, 8, 9] 6), (.live [6, 8, 9] 6), (.live [7, 8, 9] 6), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m7u2_8_9 (join4 p1230p3012q0n10d1m7u3_8_9 (join4 p1230p3012q0n10d1m6u4_8_9 (join4 p1230p3012q0n10d1m6u5_8_9 (join4 p1230p3012q0n10d1m6u6_8_9 (join4 p1230p3012q0n10d1m6u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n8d3m1u7_3 : value p1230 p3012 0 8 3 (.live [7, 3] 1) = 853 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8, 3] 3), (.live [5, 8, 3] 3), (.live [6, 8, 3] 3), (.live [7, 8, 3] 3), (.live [8, 7] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_8 (join4 p1230p3012q0n9d2m3u1_8 (join4 p1230p3012q0n9d2m3u2_8 (join4 p1230p3012q0n9d2m3u3_8 (join4 p1230p3012q0n9d2m3u4_8_3 (join4 p1230p3012q0n9d2m3u5_8_3 (join4 p1230p3012q0n9d2m3u6_8_3 (join4 p1230p3012q0n9d2m3u7_8_3 (join4 p1230p3012q0n9d2m3u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u3_4_6 : value p1230 p3012 0 7 4 (.live [3, 4, 6] 8) = 853 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_3 doneSum4))))))))
theorem p1230p3012q0n7d4m8u4_3 : value p1230 p3012 0 7 4 (.live [4, 3] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u5_3 : value p1230 p3012 0 7 4 (.live [5, 3] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_3 : value p1230 p3012 0 7 4 (.live [6, 3] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u3_5_1 : value p1230 p3012 0 6 5 (.live [3, 5, 1] 4) = 3072 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_4_6 (join4 p1230p3012q0n7d4m8u1_4_6 (join4 p1230p3012q0n7d4m8u2_4_6 (join4 p1230p3012q0n7d4m8u3_4_6 (join4 p1230p3012q0n7d4m8u4_3 (join4 p1230p3012q0n7d4m8u5_3 (join4 p1230p3012q0n7d4m8u6_3 doneSum4)))))))
theorem p1230p3012q0n7d4m8u0_5_6 : value p1230 p3012 0 7 4 (.live [0, 5, 6] 8) = 673 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_0 doneSum4))))))))
theorem p1230p3012q0n7d4m8u1_5_6 : value p1230 p3012 0 7 4 (.live [1, 5, 6] 8) = 743 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_1 doneSum4))))))))
theorem p1230p3012q0n7d4m8u2_5_6 : value p1230 p3012 0 7 4 (.live [2, 5, 6] 8) = 803 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_2 doneSum4))))))))
theorem p1230p3012q0n7d4m8u3_5_6 : value p1230 p3012 0 7 4 (.live [3, 5, 6] 8) = 853 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_3 doneSum4))))))))
theorem p1230p3012q0n9d2m3u4_8 : value p1230 p3012 0 9 2 (.live [4, 8] 3) = 105 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 7), (.live [3, 5, 9] 7), (.live [4, 5, 9] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m7u2_5_9 (join4 p1230p3012q0n10d1m7u3_5_9 (join4 p1230p3012q0n10d1m7u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u5_8_4 : value p1230 p3012 0 9 2 (.live [5, 8, 4] 3) = 94 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 7), (.live [3, 6, 9] 7), (.live [4, 6, 9] 7), (.live [5, 6, 9] 6), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m7u2_6_9 (join4 p1230p3012q0n10d1m7u3_6_9 (join4 p1230p3012q0n10d1m7u4_6_9 (join4 p1230p3012q0n10d1m6u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u6_8_4 : value p1230 p3012 0 9 2 (.live [6, 8, 4] 3) = 83 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 7), (.live [3, 7, 9] 7), (.live [4, 7, 9] 7), (.live [5, 7, 9] 6), (.live [6, 7, 9] 6), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m7u2_7_9 (join4 p1230p3012q0n10d1m7u3_7_9 (join4 p1230p3012q0n10d1m7u4_7_9 (join4 p1230p3012q0n10d1m6u5_7_9 (join4 p1230p3012q0n10d1m6u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u7_8_4 : value p1230 p3012 0 9 2 (.live [7, 8, 4] 3) = 72 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 7), (.live [3, 8, 9] 7), (.live [4, 8, 9] 7), (.live [5, 8, 9] 6), (.live [6, 8, 9] 6), (.live [7, 8, 9] 6), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m7u2_8_9 (join4 p1230p3012q0n10d1m7u3_8_9 (join4 p1230p3012q0n10d1m7u4_8_9 (join4 p1230p3012q0n10d1m6u5_8_9 (join4 p1230p3012q0n10d1m6u6_8_9 (join4 p1230p3012q0n10d1m6u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n8d3m1u7_4 : value p1230 p3012 0 8 3 (.live [7, 4] 1) = 893 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 3), (.live [1, 8] 3), (.live [2, 8] 3), (.live [3, 8] 3), (.live [4, 8] 3), (.live [5, 8, 4] 3), (.live [6, 8, 4] 3), (.live [7, 8, 4] 3), (.live [8, 7] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_8 (join4 p1230p3012q0n9d2m3u1_8 (join4 p1230p3012q0n9d2m3u2_8 (join4 p1230p3012q0n9d2m3u3_8 (join4 p1230p3012q0n9d2m3u4_8 (join4 p1230p3012q0n9d2m3u5_8_4 (join4 p1230p3012q0n9d2m3u6_8_4 (join4 p1230p3012q0n9d2m3u7_8_4 (join4 p1230p3012q0n9d2m3u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u4_5_6 : value p1230 p3012 0 7 4 (.live [4, 5, 6] 8) = 893 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 4] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u7_4 doneSum4))))))))
theorem p1230p3012q0n7d4m8u5_4 : value p1230 p3012 0 7 4 (.live [5, 4] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_4 : value p1230 p3012 0 7 4 (.live [6, 4] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u4_5_1 : value p1230 p3012 0 6 5 (.live [4, 5, 1] 4) = 3965 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_5_6 (join4 p1230p3012q0n7d4m8u1_5_6 (join4 p1230p3012q0n7d4m8u2_5_6 (join4 p1230p3012q0n7d4m8u3_5_6 (join4 p1230p3012q0n7d4m8u4_5_6 (join4 p1230p3012q0n7d4m8u5_4 (join4 p1230p3012q0n7d4m8u6_4 doneSum4)))))))
theorem p1230p3012q0n7d4m8u0_6 : value p1230 p3012 0 7 4 (.live [0, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u1_6 : value p1230 p3012 0 7 4 (.live [1, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u2_6 : value p1230 p3012 0 7 4 (.live [2, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u3_6 : value p1230 p3012 0 7 4 (.live [3, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u4_6 : value p1230 p3012 0 7 4 (.live [4, 6] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n9d2m2u8_5 : value p1230 p3012 0 9 2 (.live [8, 5] 2) = 0 :=
  forced_value p1230 p3012 0 9 2 2 [8, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m1u5_6_7 : value p1230 p3012 0 8 3 (.live [5, 6, 7] 1) = 681 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 3), (.live [1, 6, 7] 3), (.live [2, 6, 7] 3), (.live [3, 6, 7] 3), (.live [4, 6, 7] 3), (.live [5, 6, 7] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 2)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_6_7 (join4 p1230p3012q0n9d2m3u1_6_7 (join4 p1230p3012q0n9d2m3u2_6_7 (join4 p1230p3012q0n9d2m3u3_6_7 (join4 p1230p3012q0n9d2m3u4_6_7 (join4 p1230p3012q0n9d2m3u5_6_7 (join4 p1230p3012q0n9d2m3u6_5 (join4 p1230p3012q0n9d2m3u7_5 (join4 p1230p3012q0n9d2m2u8_5 doneSum4)))))))))
theorem p1230p3012q0n7d4m8u5_6_4 : value p1230 p3012 0 7 4 (.live [5, 6, 4] 8) = 681 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 p1230p3012q0n8d3m1u5_6_7 (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n7d4m8u6_5 : value p1230 p3012 0 7 4 (.live [6, 5] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) (join4 (dead p1230 p3012 0 8 3) doneSum4))))))))
theorem p1230p3012q0n6d5m4u5_4 : value p1230 p3012 0 6 5 (.live [5, 4] 4) = 681 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6, 4] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m8u0_6 (join4 p1230p3012q0n7d4m8u1_6 (join4 p1230p3012q0n7d4m8u2_6 (join4 p1230p3012q0n7d4m8u3_6 (join4 p1230p3012q0n7d4m8u4_6 (join4 p1230p3012q0n7d4m8u5_6_4 (join4 p1230p3012q0n7d4m8u6_5 doneSum4)))))))
theorem p1230p3012q0n5d6m2u4_1 : value p1230 p3012 0 5 6 (.live [4, 1] 2) = 12026 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5, 1] 4), (.live [3, 5, 1] 4), (.live [4, 5, 1] 4), (.live [5, 4] 4)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n6d5m4u0_5 (join4 p1230p3012q0n6d5m4u1_5 (join4 p1230p3012q0n6d5m4u2_5_1 (join4 p1230p3012q0n6d5m4u3_5_1 (join4 p1230p3012q0n6d5m4u4_5_1 (join4 p1230p3012q0n6d5m4u5_4 doneSum4))))))
theorem p1230p3012q0n4d7m1u1_2_3 : value p1230 p3012 0 4 7 (.live [1, 2, 3] 1) = 1058092 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 2)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n5d6m3u0_2_3 (join4 p1230p3012q0n5d6m3u1_2_3 (join4 p1230p3012q0n5d6m3u2_1 (join4 p1230p3012q0n5d6m3u3_1 (join4 p1230p3012q0n5d6m2u4_1 doneSum4)))))
theorem p1230p3012p1230q0r7 : (dpRun 4 p1230 p3012 p1230 7).1 = 1058092 := by
  exact low_end p1230 p3012 p1230 7 (u := [1, 2, 3]) (by decide) (by decide +kernel) p1230p3012q0n4d7m1u1_2_3
theorem beatp1230p3012 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p3012 p3012 7).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p3012 p1230 7).1 := by
  exact strict p1230p1023p1230q1r6 p1230p3012p3012q1r7 p1230p1023p1023q0r6 p1230p3012p1230q0r7 (by decide)
theorem p1230p3021q1n4d3m1u3_0 : value p1230 p3021 1 4 3 (.live [3, 0] 1) = 210 :=
  forced_value p1230 p3021 1 4 3 1 [3, 0] (by decide +kernel)
theorem p1230p3021p3021q1r3 : (dpRun 4 p1230 p3021 p3021 3).2 = 210 := by
  exact high_end p1230 p3021 p3021 3 (u := [3, 0]) (by decide) (by decide +kernel) p1230p3021q1n4d3m1u3_0
theorem p1230p3021q0n6d1m7u0 : value p1230 p3021 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u1_0 : value p1230 p3021 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u2_0 : value p1230 p3021 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u3_0 : value p1230 p3021 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u4_0 : value p1230 p3021 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u5_0 : value p1230 p3021 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n5d2m3u0 : value p1230 p3021 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p3021 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3021q0n6d1m7u0 (join4 p1230p3021q0n6d1m7u1_0 (join4 p1230p3021q0n6d1m7u2_0 (join4 p1230p3021q0n6d1m7u3_0 (join4 p1230p3021q0n6d1m7u4_0 (join4 p1230p3021q0n6d1m7u5_0 doneSum4))))))
theorem p1230p3021q0n6d1m7u1 : value p1230 p3021 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u2_1 : value p1230 p3021 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u3_1 : value p1230 p3021 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u4_1 : value p1230 p3021 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u5_1 : value p1230 p3021 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n5d2m3u1 : value p1230 p3021 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3021q0n6d1m7u0 (join4 p1230p3021q0n6d1m7u1 (join4 p1230p3021q0n6d1m7u2_1 (join4 p1230p3021q0n6d1m7u3_1 (join4 p1230p3021q0n6d1m7u4_1 (join4 p1230p3021q0n6d1m7u5_1 doneSum4))))))
theorem p1230p3021q0n6d1m7u0_3_2 : value p1230 p3021 0 6 1 (.live [0, 3, 2] 7) = 4 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u1_3_2 : value p1230 p3021 0 6 1 (.live [1, 3, 2] 7) = 4 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u2_3_1 : value p1230 p3021 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u3_2 : value p1230 p3021 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u4_2 : value p1230 p3021 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u5_2 : value p1230 p3021 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n5d2m3u2_1 : value p1230 p3021 0 5 2 (.live [2, 1] 3) = 35 := by
  refine node p1230 p3021 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3021q0n6d1m7u0_3_2 (join4 p1230p3021q0n6d1m7u1_3_2 (join4 p1230p3021q0n6d1m7u2_3_1 (join4 p1230p3021q0n6d1m7u3_2 (join4 p1230p3021q0n6d1m7u4_2 (join4 p1230p3021q0n6d1m7u5_2 doneSum4))))))
theorem p1230p3021q0n6d1m7u0_4_2 : value p1230 p3021 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u1_4_2 : value p1230 p3021 0 6 1 (.live [1, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u2_4_1 : value p1230 p3021 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u3_4_1 : value p1230 p3021 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u4_3 : value p1230 p3021 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u5_3 : value p1230 p3021 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n5d2m3u3_1 : value p1230 p3021 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1230 p3021 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3021q0n6d1m7u0_4_2 (join4 p1230p3021q0n6d1m7u1_4_2 (join4 p1230p3021q0n6d1m7u2_4_1 (join4 p1230p3021q0n6d1m7u3_4_1 (join4 p1230p3021q0n6d1m7u4_3 (join4 p1230p3021q0n6d1m7u5_3 doneSum4))))))
theorem p1230p3021q0n6d1m7u0_5_2 : value p1230 p3021 0 6 1 (.live [0, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u1_5_2 : value p1230 p3021 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u2_5_1 : value p1230 p3021 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u3_5_1 : value p1230 p3021 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u4_5_1 : value p1230 p3021 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p3021q0n6d1m7u5_4 : value p1230 p3021 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p3021q0n5d2m3u4_1 : value p1230 p3021 0 5 2 (.live [4, 1] 3) = 34 := by
  refine node p1230 p3021 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3021q0n6d1m7u0_5_2 (join4 p1230p3021q0n6d1m7u1_5_2 (join4 p1230p3021q0n6d1m7u2_5_1 (join4 p1230p3021q0n6d1m7u3_5_1 (join4 p1230p3021q0n6d1m7u4_5_1 (join4 p1230p3021q0n6d1m7u5_4 doneSum4))))))
end Races.Cert
