import Races30.History1230Part17
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p3012q0n10d1m6u8_4 : value p1230 p3012 0 10 1 (.live [8, 4] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [8, 4] (by decide +kernel)
theorem p1230p3012q0n10d1m6u9_4 : value p1230 p3012 0 10 1 (.live [9, 4] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [9, 4] (by decide +kernel)
theorem p1230p3012q0n9d2m3u4_5_6 : value p1230 p3012 0 9 2 (.live [4, 5, 6] 3) = 57 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 7), (.live [1, 5, 6] 7), (.live [2, 5, 6] 7), (.live [3, 5, 6] 7), (.live [4, 5, 6] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 6), (.live [8, 4] 6), (.live [9, 4] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_6 (join4 p1230p3012q0n10d1m7u1_5_6 (join4 p1230p3012q0n10d1m7u2_5_6 (join4 p1230p3012q0n10d1m7u3_5_6 (join4 p1230p3012q0n10d1m7u4_5_6 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m6u7_4 (join4 p1230p3012q0n10d1m6u8_4 (join4 p1230p3012q0n10d1m6u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u4_6 : value p1230 p3012 0 10 1 (.live [4, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_6_4 : value p1230 p3012 0 10 1 (.live [5, 6, 4] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u5_4 : value p1230 p3012 0 9 2 (.live [5, 4] 3) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6, 4] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6 (join4 p1230p3012q0n10d1m7u1_6 (join4 p1230p3012q0n10d1m7u2_6 (join4 p1230p3012q0n10d1m7u3_6 (join4 p1230p3012q0n10d1m7u4_6 (join4 p1230p3012q0n10d1m7u5_6_4 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u4_7 : value p1230 p3012 0 10 1 (.live [4, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_7_4 : value p1230 p3012 0 10 1 (.live [5, 7, 4] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_7_4 : value p1230 p3012 0 10 1 (.live [6, 7, 4] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u6_4 : value p1230 p3012 0 9 2 (.live [6, 4] 3) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7, 4] 7), (.live [6, 7, 4] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7 (join4 p1230p3012q0n10d1m7u1_7 (join4 p1230p3012q0n10d1m7u2_7 (join4 p1230p3012q0n10d1m7u3_7 (join4 p1230p3012q0n10d1m7u4_7 (join4 p1230p3012q0n10d1m7u5_7_4 (join4 p1230p3012q0n10d1m7u6_7_4 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u4_8 : value p1230 p3012 0 10 1 (.live [4, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_8_4 : value p1230 p3012 0 10 1 (.live [5, 8, 4] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_8_4 : value p1230 p3012 0 10 1 (.live [6, 8, 4] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_8_4 : value p1230 p3012 0 10 1 (.live [7, 8, 4] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u7_4 : value p1230 p3012 0 9 2 (.live [7, 4] 3) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8, 4] 7), (.live [6, 8, 4] 7), (.live [7, 8, 4] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8 (join4 p1230p3012q0n10d1m7u1_8 (join4 p1230p3012q0n10d1m7u2_8 (join4 p1230p3012q0n10d1m7u3_8 (join4 p1230p3012q0n10d1m7u4_8 (join4 p1230p3012q0n10d1m7u5_8_4 (join4 p1230p3012q0n10d1m7u6_8_4 (join4 p1230p3012q0n10d1m7u7_8_4 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u4_9 : value p1230 p3012 0 10 1 (.live [4, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_9_4 : value p1230 p3012 0 10 1 (.live [5, 9, 4] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_9_4 : value p1230 p3012 0 10 1 (.live [6, 9, 4] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_9_4 : value p1230 p3012 0 10 1 (.live [7, 9, 4] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_9_4 : value p1230 p3012 0 10 1 (.live [8, 9, 4] 7) = 7 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u8_4 : value p1230 p3012 0 9 2 (.live [8, 4] 3) = 100 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9, 4] 7), (.live [6, 9, 4] 7), (.live [7, 9, 4] 7), (.live [8, 9, 4] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9_4 (join4 p1230p3012q0n10d1m7u6_9_4 (join4 p1230p3012q0n10d1m7u7_9_4 (join4 p1230p3012q0n10d1m7u8_9_4 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u4_5_6 : value p1230 p3012 0 8 3 (.live [4, 5, 6] 9) = 745 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 3), (.live [1, 5, 6] 3), (.live [2, 5, 6] 3), (.live [3, 5, 6] 3), (.live [4, 5, 6] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_5_6 (join4 p1230p3012q0n9d2m3u1_5_6 (join4 p1230p3012q0n9d2m3u2_5_6 (join4 p1230p3012q0n9d2m3u3_5_6 (join4 p1230p3012q0n9d2m3u4_5_6 (join4 p1230p3012q0n9d2m3u5_4 (join4 p1230p3012q0n9d2m3u6_4 (join4 p1230p3012q0n9d2m3u7_4 (join4 p1230p3012q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p3012q0n8d3m8u5_4 : value p1230 p3012 0 8 3 (.live [5, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [5, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m8u6_4 : value p1230 p3012 0 8 3 (.live [6, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [6, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m8u7_4 : value p1230 p3012 0 8 3 (.live [7, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [7, 4] (by decide +kernel)
theorem p1230p3012q0n7d4m12u4_5_0 : value p1230 p3012 0 7 4 (.live [4, 5, 0] 12) = 3136 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 9), (.live [2, 5, 6] 9), (.live [3, 5, 6] 9), (.live [4, 5, 6] 9), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_5_6 (join4 p1230p3012q0n8d3m9u1_5_6 (join4 p1230p3012q0n8d3m9u2_5_6 (join4 p1230p3012q0n8d3m9u3_5_6 (join4 p1230p3012q0n8d3m9u4_5_6 (join4 p1230p3012q0n8d3m8u5_4 (join4 p1230p3012q0n8d3m8u6_4 (join4 p1230p3012q0n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_6 : value p1230 p3012 0 8 3 (.live [0, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u1_6 : value p1230 p3012 0 8 3 (.live [1, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u2_6 : value p1230 p3012 0 8 3 (.live [2, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [2, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u3_6 : value p1230 p3012 0 8 3 (.live [3, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [3, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u4_6 : value p1230 p3012 0 8 3 (.live [4, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [4, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u5_6_4 : value p1230 p3012 0 8 3 (.live [5, 6, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [5, 6, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m8u6_5 : value p1230 p3012 0 8 3 (.live [6, 5] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [6, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m8u7_5 : value p1230 p3012 0 8 3 (.live [7, 5] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [7, 5] (by decide +kernel)
theorem p1230p3012q0n7d4m12u5_4 : value p1230 p3012 0 7 4 (.live [5, 4] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6, 4] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_6 (join4 p1230p3012q0n8d3m8u1_6 (join4 p1230p3012q0n8d3m8u2_6 (join4 p1230p3012q0n8d3m8u3_6 (join4 p1230p3012q0n8d3m8u4_6 (join4 p1230p3012q0n8d3m8u5_6_4 (join4 p1230p3012q0n8d3m8u6_5 (join4 p1230p3012q0n8d3m8u7_5 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_7 : value p1230 p3012 0 8 3 (.live [0, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u1_7 : value p1230 p3012 0 8 3 (.live [1, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u2_7 : value p1230 p3012 0 8 3 (.live [2, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [2, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u3_7 : value p1230 p3012 0 8 3 (.live [3, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [3, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u4_7 : value p1230 p3012 0 8 3 (.live [4, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [4, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u5_7_4 : value p1230 p3012 0 8 3 (.live [5, 7, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [5, 7, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m8u6_7_4 : value p1230 p3012 0 8 3 (.live [6, 7, 4] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [6, 7, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m8u7_6 : value p1230 p3012 0 8 3 (.live [7, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [7, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m12u6_4 : value p1230 p3012 0 7 4 (.live [6, 4] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7, 4] 8), (.live [6, 7, 4] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_7 (join4 p1230p3012q0n8d3m8u1_7 (join4 p1230p3012q0n8d3m8u2_7 (join4 p1230p3012q0n8d3m8u3_7 (join4 p1230p3012q0n8d3m8u4_7 (join4 p1230p3012q0n8d3m8u5_7_4 (join4 p1230p3012q0n8d3m8u6_7_4 (join4 p1230p3012q0n8d3m8u7_6 doneSum4))))))))
theorem p1230p3012q0n6d5m6u4_0 : value p1230 p3012 0 6 5 (.live [4, 0] 6) = 7689 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 12), (.live [1, 5, 0] 12), (.live [2, 5, 0] 12), (.live [3, 5, 0] 12), (.live [4, 5, 0] 12), (.live [5, 4] 12), (.live [6, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m12u0_5 (join4 p1230p3012q0n7d4m12u1_5_0 (join4 p1230p3012q0n7d4m12u2_5_0 (join4 p1230p3012q0n7d4m12u3_5_0 (join4 p1230p3012q0n7d4m12u4_5_0 (join4 p1230p3012q0n7d4m12u5_4 (join4 p1230p3012q0n7d4m12u6_4 doneSum4)))))))
theorem p1230p3012q0n8d3m8u0_1_7 : value p1230 p3012 0 8 3 (.live [0, 1, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 1, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u0_6 : value p1230 p3012 0 7 4 (.live [0, 6] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 7] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_1_7 (join4 p1230p3012q0n8d3m8u1_0 (join4 p1230p3012q0n8d3m8u2_0 (join4 p1230p3012q0n8d3m8u3_0 (join4 p1230p3012q0n8d3m8u4_0 (join4 p1230p3012q0n8d3m8u5_0 (join4 p1230p3012q0n8d3m8u6_0 (join4 p1230p3012q0n8d3m8u7_0 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_2_7 : value p1230 p3012 0 8 3 (.live [0, 2, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 2, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m9u1_2_7 : value p1230 p3012 0 8 3 (.live [1, 2, 7] 9) = 753 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_3 (join4 p1230p3012q0n9d2m3u1_2_3 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n7d4m12u1_6_0 : value p1230 p3012 0 7 4 (.live [1, 6, 0] 12) = 753 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 7] 8), (.live [1, 2, 7] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_2_7 (join4 p1230p3012q0n8d3m9u1_2_7 (join4 p1230p3012q0n8d3m8u2_1 (join4 p1230p3012q0n8d3m8u3_1 (join4 p1230p3012q0n8d3m8u4_1 (join4 p1230p3012q0n8d3m8u5_1 (join4 p1230p3012q0n8d3m8u6_1 (join4 p1230p3012q0n8d3m8u7_1 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_3_7 : value p1230 p3012 0 8 3 (.live [0, 3, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 3, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m9u1_3_7 : value p1230 p3012 0 8 3 (.live [1, 3, 7] 9) = 775 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 4] 3), (.live [1, 2, 4] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_4 (join4 p1230p3012q0n9d2m3u1_2_4 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u2_3_7 : value p1230 p3012 0 8 3 (.live [2, 3, 7] 9) = 733 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 3), (.live [1, 3, 4] 3), (.live [2, 3, 4] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_3_4 (join4 p1230p3012q0n9d2m3u1_3_4 (join4 p1230p3012q0n9d2m3u2_3_4 (join4 p1230p3012q0n9d2m3u3_2 (join4 p1230p3012q0n9d2m3u4_2 (join4 p1230p3012q0n9d2m3u5_2 (join4 p1230p3012q0n9d2m3u6_2 (join4 p1230p3012q0n9d2m3u7_2 (join4 p1230p3012q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p3012q0n7d4m12u2_6_0 : value p1230 p3012 0 7 4 (.live [2, 6, 0] 12) = 1508 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 7] 8), (.live [1, 3, 7] 9), (.live [2, 3, 7] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_3_7 (join4 p1230p3012q0n8d3m9u1_3_7 (join4 p1230p3012q0n8d3m9u2_3_7 (join4 p1230p3012q0n8d3m8u3_2 (join4 p1230p3012q0n8d3m8u4_2 (join4 p1230p3012q0n8d3m8u5_2 (join4 p1230p3012q0n8d3m8u6_2 (join4 p1230p3012q0n8d3m8u7_2 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_4_7 : value p1230 p3012 0 8 3 (.live [0, 4, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 4, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m9u1_4_7 : value p1230 p3012 0 8 3 (.live [1, 4, 7] 9) = 797 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 5] 3), (.live [1, 2, 5] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_5 (join4 p1230p3012q0n9d2m3u1_2_5 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u2_4_7 : value p1230 p3012 0 8 3 (.live [2, 4, 7] 9) = 766 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 3), (.live [1, 3, 5] 3), (.live [2, 3, 5] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_3_5 (join4 p1230p3012q0n9d2m3u1_3_5 (join4 p1230p3012q0n9d2m3u2_3_5 (join4 p1230p3012q0n9d2m3u3_2 (join4 p1230p3012q0n9d2m3u4_2 (join4 p1230p3012q0n9d2m3u5_2 (join4 p1230p3012q0n9d2m3u6_2 (join4 p1230p3012q0n9d2m3u7_2 (join4 p1230p3012q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u3_4_7 : value p1230 p3012 0 8 3 (.live [3, 4, 7] 9) = 729 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 3), (.live [1, 4, 5] 3), (.live [2, 4, 5] 3), (.live [3, 4, 5] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_4_5 (join4 p1230p3012q0n9d2m3u1_4_5 (join4 p1230p3012q0n9d2m3u2_4_5 (join4 p1230p3012q0n9d2m3u3_4_5 (join4 p1230p3012q0n9d2m3u4_3 (join4 p1230p3012q0n9d2m3u5_3 (join4 p1230p3012q0n9d2m3u6_3 (join4 p1230p3012q0n9d2m3u7_3 (join4 p1230p3012q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p3012q0n7d4m12u3_6_0 : value p1230 p3012 0 7 4 (.live [3, 6, 0] 12) = 2292 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 7] 8), (.live [1, 4, 7] 9), (.live [2, 4, 7] 9), (.live [3, 4, 7] 9), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_4_7 (join4 p1230p3012q0n8d3m9u1_4_7 (join4 p1230p3012q0n8d3m9u2_4_7 (join4 p1230p3012q0n8d3m9u3_4_7 (join4 p1230p3012q0n8d3m8u4_3 (join4 p1230p3012q0n8d3m8u5_3 (join4 p1230p3012q0n8d3m8u6_3 (join4 p1230p3012q0n8d3m8u7_3 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_5_7 : value p1230 p3012 0 8 3 (.live [0, 5, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 5, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m9u1_5_7 : value p1230 p3012 0 8 3 (.live [1, 5, 7] 9) = 819 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 6] 3), (.live [1, 2, 6] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_6 (join4 p1230p3012q0n9d2m3u1_2_6 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u2_5_7 : value p1230 p3012 0 8 3 (.live [2, 5, 7] 9) = 799 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 6] 3), (.live [1, 3, 6] 3), (.live [2, 3, 6] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_3_6 (join4 p1230p3012q0n9d2m3u1_3_6 (join4 p1230p3012q0n9d2m3u2_3_6 (join4 p1230p3012q0n9d2m3u3_2 (join4 p1230p3012q0n9d2m3u4_2 (join4 p1230p3012q0n9d2m3u5_2 (join4 p1230p3012q0n9d2m3u6_2 (join4 p1230p3012q0n9d2m3u7_2 (join4 p1230p3012q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u3_5_7 : value p1230 p3012 0 8 3 (.live [3, 5, 7] 9) = 773 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 6] 3), (.live [1, 4, 6] 3), (.live [2, 4, 6] 3), (.live [3, 4, 6] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_4_6 (join4 p1230p3012q0n9d2m3u1_4_6 (join4 p1230p3012q0n9d2m3u2_4_6 (join4 p1230p3012q0n9d2m3u3_4_6 (join4 p1230p3012q0n9d2m3u4_3 (join4 p1230p3012q0n9d2m3u5_3 (join4 p1230p3012q0n9d2m3u6_3 (join4 p1230p3012q0n9d2m3u7_3 (join4 p1230p3012q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p3012q0n8d3m9u4_5_7 : value p1230 p3012 0 8 3 (.live [4, 5, 7] 9) = 745 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 3), (.live [1, 5, 6] 3), (.live [2, 5, 6] 3), (.live [3, 5, 6] 3), (.live [4, 5, 6] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_5_6 (join4 p1230p3012q0n9d2m3u1_5_6 (join4 p1230p3012q0n9d2m3u2_5_6 (join4 p1230p3012q0n9d2m3u3_5_6 (join4 p1230p3012q0n9d2m3u4_5_6 (join4 p1230p3012q0n9d2m3u5_4 (join4 p1230p3012q0n9d2m3u6_4 (join4 p1230p3012q0n9d2m3u7_4 (join4 p1230p3012q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p3012q0n7d4m12u4_6_0 : value p1230 p3012 0 7 4 (.live [4, 6, 0] 12) = 3136 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 7] 8), (.live [1, 5, 7] 9), (.live [2, 5, 7] 9), (.live [3, 5, 7] 9), (.live [4, 5, 7] 9), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_5_7 (join4 p1230p3012q0n8d3m9u1_5_7 (join4 p1230p3012q0n8d3m9u2_5_7 (join4 p1230p3012q0n8d3m9u3_5_7 (join4 p1230p3012q0n8d3m9u4_5_7 (join4 p1230p3012q0n8d3m8u5_4 (join4 p1230p3012q0n8d3m8u6_4 (join4 p1230p3012q0n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_6_7 : value p1230 p3012 0 8 3 (.live [0, 6, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 6, 7] (by decide +kernel)
theorem p1230p3012q0n10d1m7u7_0 : value p1230 p3012 0 10 1 (.live [7, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u0_2_7 : value p1230 p3012 0 9 2 (.live [0, 2, 7] 3) = 81 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_3 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u7_1 : value p1230 p3012 0 10 1 (.live [7, 1] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u1_2_7 : value p1230 p3012 0 9 2 (.live [1, 2, 7] 3) = 74 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_3 (join4 p1230p3012q0n10d1m7u1_2_3 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u1_6_7 : value p1230 p3012 0 8 3 (.live [1, 6, 7] 9) = 841 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 7] 3), (.live [1, 2, 7] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_7 (join4 p1230p3012q0n9d2m3u1_2_7 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n9d2m3u0_3_7 : value p1230 p3012 0 9 2 (.live [0, 3, 7] 3) = 82 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_4 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u1_3_7 : value p1230 p3012 0 9 2 (.live [1, 3, 7] 3) = 76 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_4 (join4 p1230p3012q0n10d1m7u1_2_4 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u2_3_7 : value p1230 p3012 0 9 2 (.live [2, 3, 7] 3) = 70 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 7), (.live [2, 3, 4] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 6), (.live [9, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_4 (join4 p1230p3012q0n10d1m7u1_3_4 (join4 p1230p3012q0n10d1m7u2_3_4 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m6u8_2 (join4 p1230p3012q0n10d1m6u9_2 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u2_6_7 : value p1230 p3012 0 8 3 (.live [2, 6, 7] 9) = 832 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 7] 3), (.live [1, 3, 7] 3), (.live [2, 3, 7] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_3_7 (join4 p1230p3012q0n9d2m3u1_3_7 (join4 p1230p3012q0n9d2m3u2_3_7 (join4 p1230p3012q0n9d2m3u3_2 (join4 p1230p3012q0n9d2m3u4_2 (join4 p1230p3012q0n9d2m3u5_2 (join4 p1230p3012q0n9d2m3u6_2 (join4 p1230p3012q0n9d2m3u7_2 (join4 p1230p3012q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p3012q0n9d2m3u0_4_7 : value p1230 p3012 0 9 2 (.live [0, 4, 7] 3) = 83 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 5] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_5 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u1_4_7 : value p1230 p3012 0 9 2 (.live [1, 4, 7] 3) = 78 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_5 (join4 p1230p3012q0n10d1m7u1_2_5 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u2_4_7 : value p1230 p3012 0 9 2 (.live [2, 4, 7] 3) = 73 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 6), (.live [9, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_5 (join4 p1230p3012q0n10d1m7u1_3_5 (join4 p1230p3012q0n10d1m7u2_3_5 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m6u8_2 (join4 p1230p3012q0n10d1m6u9_2 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u3_4_7 : value p1230 p3012 0 9 2 (.live [3, 4, 7] 3) = 68 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 6), (.live [9, 3] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_5 (join4 p1230p3012q0n10d1m7u1_4_5 (join4 p1230p3012q0n10d1m7u2_4_5 (join4 p1230p3012q0n10d1m7u3_4_5 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m6u8_3 (join4 p1230p3012q0n10d1m6u9_3 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u3_6_7 : value p1230 p3012 0 8 3 (.live [3, 6, 7] 9) = 817 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 7] 3), (.live [1, 4, 7] 3), (.live [2, 4, 7] 3), (.live [3, 4, 7] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_4_7 (join4 p1230p3012q0n9d2m3u1_4_7 (join4 p1230p3012q0n9d2m3u2_4_7 (join4 p1230p3012q0n9d2m3u3_4_7 (join4 p1230p3012q0n9d2m3u4_3 (join4 p1230p3012q0n9d2m3u5_3 (join4 p1230p3012q0n9d2m3u6_3 (join4 p1230p3012q0n9d2m3u7_3 (join4 p1230p3012q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p3012q0n9d2m3u0_5_7 : value p1230 p3012 0 9 2 (.live [0, 5, 7] 3) = 84 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 6] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_6 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u1_5_7 : value p1230 p3012 0 9 2 (.live [1, 5, 7] 3) = 80 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 6] 7), (.live [1, 2, 6] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_6 (join4 p1230p3012q0n10d1m7u1_2_6 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u2_5_7 : value p1230 p3012 0 9 2 (.live [2, 5, 7] 3) = 76 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 6] 7), (.live [1, 3, 6] 7), (.live [2, 3, 6] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 6), (.live [9, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_6 (join4 p1230p3012q0n10d1m7u1_3_6 (join4 p1230p3012q0n10d1m7u2_3_6 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m6u8_2 (join4 p1230p3012q0n10d1m6u9_2 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u3_5_7 : value p1230 p3012 0 9 2 (.live [3, 5, 7] 3) = 72 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 6] 7), (.live [1, 4, 6] 7), (.live [2, 4, 6] 7), (.live [3, 4, 6] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 6), (.live [9, 3] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_6 (join4 p1230p3012q0n10d1m7u1_4_6 (join4 p1230p3012q0n10d1m7u2_4_6 (join4 p1230p3012q0n10d1m7u3_4_6 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m6u8_3 (join4 p1230p3012q0n10d1m6u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m3u4_5_7 : value p1230 p3012 0 9 2 (.live [4, 5, 7] 3) = 68 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 7), (.live [1, 5, 6] 7), (.live [2, 5, 6] 7), (.live [3, 5, 6] 7), (.live [4, 5, 6] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 6), (.live [9, 4] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_6 (join4 p1230p3012q0n10d1m7u1_5_6 (join4 p1230p3012q0n10d1m7u2_5_6 (join4 p1230p3012q0n10d1m7u3_5_6 (join4 p1230p3012q0n10d1m7u4_5_6 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m6u8_4 (join4 p1230p3012q0n10d1m6u9_4 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u4_6_7 : value p1230 p3012 0 8 3 (.live [4, 6, 7] 9) = 800 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 7] 3), (.live [1, 5, 7] 3), (.live [2, 5, 7] 3), (.live [3, 5, 7] 3), (.live [4, 5, 7] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_5_7 (join4 p1230p3012q0n9d2m3u1_5_7 (join4 p1230p3012q0n9d2m3u2_5_7 (join4 p1230p3012q0n9d2m3u3_5_7 (join4 p1230p3012q0n9d2m3u4_5_7 (join4 p1230p3012q0n9d2m3u5_4 (join4 p1230p3012q0n9d2m3u6_4 (join4 p1230p3012q0n9d2m3u7_4 (join4 p1230p3012q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p3012q0n10d1m7u0_1_7 : value p1230 p3012 0 10 1 (.live [0, 1, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u0_6_7 : value p1230 p3012 0 9 2 (.live [0, 6, 7] 3) = 85 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 7] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_7 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_2_7 : value p1230 p3012 0 10 1 (.live [0, 2, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_2_7 : value p1230 p3012 0 10 1 (.live [1, 2, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u1_6_7 : value p1230 p3012 0 9 2 (.live [1, 6, 7] 3) = 82 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 7] 7), (.live [1, 2, 7] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_7 (join4 p1230p3012q0n10d1m7u1_2_7 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_3_7 : value p1230 p3012 0 10 1 (.live [0, 3, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_3_7 : value p1230 p3012 0 10 1 (.live [1, 3, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_3_7 : value p1230 p3012 0 10 1 (.live [2, 3, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u2_6_7 : value p1230 p3012 0 9 2 (.live [2, 6, 7] 3) = 79 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 7] 7), (.live [1, 3, 7] 7), (.live [2, 3, 7] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 6), (.live [9, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_7 (join4 p1230p3012q0n10d1m7u1_3_7 (join4 p1230p3012q0n10d1m7u2_3_7 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m6u8_2 (join4 p1230p3012q0n10d1m6u9_2 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_4_7 : value p1230 p3012 0 10 1 (.live [0, 4, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_4_7 : value p1230 p3012 0 10 1 (.live [1, 4, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_4_7 : value p1230 p3012 0 10 1 (.live [2, 4, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_4_7 : value p1230 p3012 0 10 1 (.live [3, 4, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u3_6_7 : value p1230 p3012 0 9 2 (.live [3, 6, 7] 3) = 76 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 7] 7), (.live [1, 4, 7] 7), (.live [2, 4, 7] 7), (.live [3, 4, 7] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 6), (.live [9, 3] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_7 (join4 p1230p3012q0n10d1m7u1_4_7 (join4 p1230p3012q0n10d1m7u2_4_7 (join4 p1230p3012q0n10d1m7u3_4_7 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m6u8_3 (join4 p1230p3012q0n10d1m6u9_3 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_5_7 : value p1230 p3012 0 10 1 (.live [0, 5, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_5_7 : value p1230 p3012 0 10 1 (.live [1, 5, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_5_7 : value p1230 p3012 0 10 1 (.live [2, 5, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_5_7 : value p1230 p3012 0 10 1 (.live [3, 5, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_5_7 : value p1230 p3012 0 10 1 (.live [4, 5, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u4_6_7 : value p1230 p3012 0 9 2 (.live [4, 6, 7] 3) = 73 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 7] 7), (.live [1, 5, 7] 7), (.live [2, 5, 7] 7), (.live [3, 5, 7] 7), (.live [4, 5, 7] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 6), (.live [9, 4] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_7 (join4 p1230p3012q0n10d1m7u1_5_7 (join4 p1230p3012q0n10d1m7u2_5_7 (join4 p1230p3012q0n10d1m7u3_5_7 (join4 p1230p3012q0n10d1m7u4_5_7 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m6u8_4 (join4 p1230p3012q0n10d1m6u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_6_7 : value p1230 p3012 0 10 1 (.live [0, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_6_7 : value p1230 p3012 0 10 1 (.live [1, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_6_7 : value p1230 p3012 0 10 1 (.live [2, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_6_7 : value p1230 p3012 0 10 1 (.live [3, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_6_7 : value p1230 p3012 0 10 1 (.live [4, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_6_7 : value p1230 p3012 0 10 1 (.live [5, 6, 7] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m6u8_5 : value p1230 p3012 0 10 1 (.live [8, 5] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [8, 5] (by decide +kernel)
theorem p1230p3012q0n10d1m6u9_5 : value p1230 p3012 0 10 1 (.live [9, 5] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [9, 5] (by decide +kernel)
theorem p1230p3012q0n9d2m3u5_6_7 : value p1230 p3012 0 9 2 (.live [5, 6, 7] 3) = 70 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 7), (.live [1, 6, 7] 7), (.live [2, 6, 7] 7), (.live [3, 6, 7] 7), (.live [4, 6, 7] 7), (.live [5, 6, 7] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 6), (.live [9, 5] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_7 (join4 p1230p3012q0n10d1m7u1_6_7 (join4 p1230p3012q0n10d1m7u2_6_7 (join4 p1230p3012q0n10d1m7u3_6_7 (join4 p1230p3012q0n10d1m7u4_6_7 (join4 p1230p3012q0n10d1m7u5_6_7 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m6u8_5 (join4 p1230p3012q0n10d1m6u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u5_7 : value p1230 p3012 0 10 1 (.live [5, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_7_5 : value p1230 p3012 0 10 1 (.live [6, 7, 5] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u6_5 : value p1230 p3012 0 9 2 (.live [6, 5] 3) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7, 5] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7 (join4 p1230p3012q0n10d1m7u1_7 (join4 p1230p3012q0n10d1m7u2_7 (join4 p1230p3012q0n10d1m7u3_7 (join4 p1230p3012q0n10d1m7u4_7 (join4 p1230p3012q0n10d1m7u5_7 (join4 p1230p3012q0n10d1m7u6_7_5 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u5_8 : value p1230 p3012 0 10 1 (.live [5, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_8_5 : value p1230 p3012 0 10 1 (.live [6, 8, 5] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_8_5 : value p1230 p3012 0 10 1 (.live [7, 8, 5] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u7_5 : value p1230 p3012 0 9 2 (.live [7, 5] 3) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8, 5] 7), (.live [7, 8, 5] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8 (join4 p1230p3012q0n10d1m7u1_8 (join4 p1230p3012q0n10d1m7u2_8 (join4 p1230p3012q0n10d1m7u3_8 (join4 p1230p3012q0n10d1m7u4_8 (join4 p1230p3012q0n10d1m7u5_8 (join4 p1230p3012q0n10d1m7u6_8_5 (join4 p1230p3012q0n10d1m7u7_8_5 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u5_9 : value p1230 p3012 0 10 1 (.live [5, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_9_5 : value p1230 p3012 0 10 1 (.live [6, 9, 5] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_9_5 : value p1230 p3012 0 10 1 (.live [7, 9, 5] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_9_5 : value p1230 p3012 0 10 1 (.live [8, 9, 5] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u8_5 : value p1230 p3012 0 9 2 (.live [8, 5] 3) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9, 5] 7), (.live [7, 9, 5] 7), (.live [8, 9, 5] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9 (join4 p1230p3012q0n10d1m7u6_9_5 (join4 p1230p3012q0n10d1m7u7_9_5 (join4 p1230p3012q0n10d1m7u8_9_5 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u5_6_7 : value p1230 p3012 0 8 3 (.live [5, 6, 7] 9) = 785 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 3), (.live [1, 6, 7] 3), (.live [2, 6, 7] 3), (.live [3, 6, 7] 3), (.live [4, 6, 7] 3), (.live [5, 6, 7] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_6_7 (join4 p1230p3012q0n9d2m3u1_6_7 (join4 p1230p3012q0n9d2m3u2_6_7 (join4 p1230p3012q0n9d2m3u3_6_7 (join4 p1230p3012q0n9d2m3u4_6_7 (join4 p1230p3012q0n9d2m3u5_6_7 (join4 p1230p3012q0n9d2m3u6_5 (join4 p1230p3012q0n9d2m3u7_5 (join4 p1230p3012q0n9d2m3u8_5 doneSum4)))))))))
theorem p1230p3012q0n7d4m12u5_6_0 : value p1230 p3012 0 7 4 (.live [5, 6, 0] 12) = 4075 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 8), (.live [1, 6, 7] 9), (.live [2, 6, 7] 9), (.live [3, 6, 7] 9), (.live [4, 6, 7] 9), (.live [5, 6, 7] 9), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_6_7 (join4 p1230p3012q0n8d3m9u1_6_7 (join4 p1230p3012q0n8d3m9u2_6_7 (join4 p1230p3012q0n8d3m9u3_6_7 (join4 p1230p3012q0n8d3m9u4_6_7 (join4 p1230p3012q0n8d3m9u5_6_7 (join4 p1230p3012q0n8d3m8u6_5 (join4 p1230p3012q0n8d3m8u7_5 doneSum4))))))))
theorem p1230p3012q0n8d3m8u5_7 : value p1230 p3012 0 8 3 (.live [5, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [5, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m8u6_7_5 : value p1230 p3012 0 8 3 (.live [6, 7, 5] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [6, 7, 5] (by decide +kernel)
theorem p1230p3012q0n7d4m12u6_5 : value p1230 p3012 0 7 4 (.live [6, 5] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7, 5] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_7 (join4 p1230p3012q0n8d3m8u1_7 (join4 p1230p3012q0n8d3m8u2_7 (join4 p1230p3012q0n8d3m8u3_7 (join4 p1230p3012q0n8d3m8u4_7 (join4 p1230p3012q0n8d3m8u5_7 (join4 p1230p3012q0n8d3m8u6_7_5 (join4 p1230p3012q0n8d3m8u7_6 doneSum4))))))))
theorem p1230p3012q0n6d5m6u5_0 : value p1230 p3012 0 6 5 (.live [5, 0] 6) = 11764 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 12), (.live [1, 6, 0] 12), (.live [2, 6, 0] 12), (.live [3, 6, 0] 12), (.live [4, 6, 0] 12), (.live [5, 6, 0] 12), (.live [6, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m12u0_6 (join4 p1230p3012q0n7d4m12u1_6_0 (join4 p1230p3012q0n7d4m12u2_6_0 (join4 p1230p3012q0n7d4m12u3_6_0 (join4 p1230p3012q0n7d4m12u4_6_0 (join4 p1230p3012q0n7d4m12u5_6_0 (join4 p1230p3012q0n7d4m12u6_5 doneSum4)))))))
theorem p1230p3012q0n5d6m3u0_2_3 : value p1230 p3012 0 5 6 (.live [0, 2, 3] 3) = 217453 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 6), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n6d5m7u0_1_3 (join4 p1230p3012q0n6d5m7u1_0 (join4 p1230p3012q0n6d5m7u2_0 (join4 p1230p3012q0n6d5m7u3_0 (join4 p1230p3012q0n6d5m6u4_0 (join4 p1230p3012q0n6d5m6u5_0 doneSum4))))))
theorem p1230p3012q0n6d5m7u0_2_3 : value p1230 p3012 0 6 5 (.live [0, 2, 3] 7) = 31680 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u4_0 (join4 p1230p3012q0n7d4m14u5_0 (join4 p1230p3012q0n7d4m14u6_0 doneSum4)))))))
theorem p1230p3012q0n8d3m12u1_5 : value p1230 p3012 0 8 3 (.live [1, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_5_1 : value p1230 p3012 0 8 3 (.live [2, 5, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 5, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_5_1 : value p1230 p3012 0 8 3 (.live [3, 5, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 5, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_5_1 : value p1230 p3012 0 8 3 (.live [4, 5, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 5, 1] (by decide +kernel)
theorem p1230p3012q0n7d4m14u4_1 : value p1230 p3012 0 7 4 (.live [4, 1] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 12), (.live [1, 5] 12), (.live [2, 5, 1] 12), (.live [3, 5, 1] 12), (.live [4, 5, 1] 12), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_5 (join4 p1230p3012q0n8d3m12u1_5 (join4 p1230p3012q0n8d3m12u2_5_1 (join4 p1230p3012q0n8d3m12u3_5_1 (join4 p1230p3012q0n8d3m12u4_5_1 (join4 p1230p3012q0n8d3m12u5_4 (join4 p1230p3012q0n8d3m12u6_4 (join4 p1230p3012q0n8d3m12u7_4 doneSum4))))))))
theorem p1230p3012q0n8d3m12u1_6 : value p1230 p3012 0 8 3 (.live [1, 6] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_6_1 : value p1230 p3012 0 8 3 (.live [2, 6, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 6, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_6_1 : value p1230 p3012 0 8 3 (.live [3, 6, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 6, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_6_1 : value p1230 p3012 0 8 3 (.live [4, 6, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 6, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_6_1 : value p1230 p3012 0 8 3 (.live [5, 6, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 6, 1] (by decide +kernel)
theorem p1230p3012q0n7d4m14u5_1 : value p1230 p3012 0 7 4 (.live [5, 1] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 12), (.live [1, 6] 12), (.live [2, 6, 1] 12), (.live [3, 6, 1] 12), (.live [4, 6, 1] 12), (.live [5, 6, 1] 12), (.live [6, 5] 12), (.live [7, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_6 (join4 p1230p3012q0n8d3m12u1_6 (join4 p1230p3012q0n8d3m12u2_6_1 (join4 p1230p3012q0n8d3m12u3_6_1 (join4 p1230p3012q0n8d3m12u4_6_1 (join4 p1230p3012q0n8d3m12u5_6_1 (join4 p1230p3012q0n8d3m12u6_5 (join4 p1230p3012q0n8d3m12u7_5 doneSum4))))))))
theorem p1230p3012q0n8d3m12u1_7 : value p1230 p3012 0 8 3 (.live [1, 7] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_7_1 : value p1230 p3012 0 8 3 (.live [2, 7, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 7, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_7_1 : value p1230 p3012 0 8 3 (.live [3, 7, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 7, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_7_1 : value p1230 p3012 0 8 3 (.live [4, 7, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 7, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_7_1 : value p1230 p3012 0 8 3 (.live [5, 7, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 7, 1] (by decide +kernel)
theorem p1230p3012q0n8d3m12u6_7_1 : value p1230 p3012 0 8 3 (.live [6, 7, 1] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [6, 7, 1] (by decide +kernel)
theorem p1230p3012q0n7d4m14u6_1 : value p1230 p3012 0 7 4 (.live [6, 1] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 12), (.live [1, 7] 12), (.live [2, 7, 1] 12), (.live [3, 7, 1] 12), (.live [4, 7, 1] 12), (.live [5, 7, 1] 12), (.live [6, 7, 1] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_7 (join4 p1230p3012q0n8d3m12u1_7 (join4 p1230p3012q0n8d3m12u2_7_1 (join4 p1230p3012q0n8d3m12u3_7_1 (join4 p1230p3012q0n8d3m12u4_7_1 (join4 p1230p3012q0n8d3m12u5_7_1 (join4 p1230p3012q0n8d3m12u6_7_1 (join4 p1230p3012q0n8d3m12u7_6 doneSum4))))))))
theorem p1230p3012q0n6d5m7u1_2_3 : value p1230 p3012 0 6 5 (.live [1, 2, 3] 7) = 31680 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, (.live [4, 1] 14), (.live [5, 1] 14), (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u4_1 (join4 p1230p3012q0n7d4m14u5_1 (join4 p1230p3012q0n7d4m14u6_1 doneSum4)))))))
theorem p1230p3012q0n6d5m7u2_1 : value p1230 p3012 0 6 5 (.live [2, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u3_1 : value p1230 p3012 0 6 5 (.live [3, 1] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n8d3m8u1_2_6 : value p1230 p3012 0 8 3 (.live [1, 2, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 2, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m12u1_5 : value p1230 p3012 0 7 4 (.live [1, 5] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_2_6 (join4 p1230p3012q0n8d3m8u1_2_6 (join4 p1230p3012q0n8d3m8u2_1 (join4 p1230p3012q0n8d3m8u3_1 (join4 p1230p3012q0n8d3m8u4_1 (join4 p1230p3012q0n8d3m8u5_1 (join4 p1230p3012q0n8d3m8u6_1 (join4 p1230p3012q0n8d3m8u7_1 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_3_6 : value p1230 p3012 0 8 3 (.live [1, 3, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 3, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m12u2_5_1 : value p1230 p3012 0 7 4 (.live [2, 5, 1] 12) = 733 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_3_6 (join4 p1230p3012q0n8d3m8u1_3_6 (join4 p1230p3012q0n8d3m9u2_3_6 (join4 p1230p3012q0n8d3m8u3_2 (join4 p1230p3012q0n8d3m8u4_2 (join4 p1230p3012q0n8d3m8u5_2 (join4 p1230p3012q0n8d3m8u6_2 (join4 p1230p3012q0n8d3m8u7_2 doneSum4))))))))
end Races.Cert
