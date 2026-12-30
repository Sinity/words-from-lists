import Races30.History1032Part2
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2103q0n10d1m7u4_9 : value p1032 p2103 0 10 1 (.live [4, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u5_9 : value p1032 p2103 0 10 1 (.live [5, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u6_9 : value p1032 p2103 0 10 1 (.live [6, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u7_9 : value p1032 p2103 0 10 1 (.live [7, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u8_9 : value p1032 p2103 0 10 1 (.live [8, 9] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u9_8 : value p1032 p2103 0 10 1 (.live [9, 8] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u8_1 : value p1032 p2103 0 9 2 (.live [8, 1] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 2] 7), (.live [1, 9, 2] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_2 (join4 p1032p2103q0n10d1m7u1_9_2 (join4 p1032p2103q0n10d1m7u2_9 (join4 p1032p2103q0n10d1m7u3_9 (join4 p1032p2103q0n10d1m7u4_9 (join4 p1032p2103q0n10d1m7u5_9 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
theorem p1032p2103q0n8d3m9u1_0_3 : value p1032 p2103 0 8 3 (.live [1, 0, 3] 9) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m3u0_2_1 (join4 p1032p2103q0n9d2m3u1_2 (join4 p1032p2103q0n9d2m3u2_1 (join4 p1032p2103q0n9d2m3u3_1 (join4 p1032p2103q0n9d2m3u4_1 (join4 p1032p2103q0n9d2m3u5_1 (join4 p1032p2103q0n9d2m3u6_1 (join4 p1032p2103q0n9d2m3u7_1 (join4 p1032p2103q0n9d2m3u8_1 doneSum4)))))))))
theorem p1032p2103q0n8d3m8u2_0_3 : value p1032 p2103 0 8 3 (.live [2, 0, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 0, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_0 : value p1032 p2103 0 8 3 (.live [3, 0] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 0] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_0 : value p1032 p2103 0 8 3 (.live [4, 0] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 0] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_0 : value p1032 p2103 0 8 3 (.live [5, 0] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 0] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_0 : value p1032 p2103 0 8 3 (.live [6, 0] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 0] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_0 : value p1032 p2103 0 8 3 (.live [7, 0] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 0] (by decide +kernel)
theorem p1032p2103q0n7d4m12u0_2_1 : value p1032 p2103 0 7 4 (.live [0, 2, 1] 12) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 3] 9), (.live [2, 0, 3] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_1 (join4 p1032p2103q0n8d3m9u1_0_3 (join4 p1032p2103q0n8d3m8u2_0_3 (join4 p1032p2103q0n8d3m8u3_0 (join4 p1032p2103q0n8d3m8u4_0 (join4 p1032p2103q0n8d3m8u5_0 (join4 p1032p2103q0n8d3m8u6_0 (join4 p1032p2103q0n8d3m8u7_0 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_2 : value p1032 p2103 0 8 3 (.live [0, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_2 : value p1032 p2103 0 8 3 (.live [1, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_1_3 : value p1032 p2103 0 8 3 (.live [2, 1, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 1, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_1 : value p1032 p2103 0 8 3 (.live [3, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 1] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_1 : value p1032 p2103 0 8 3 (.live [4, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 1] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_1 : value p1032 p2103 0 8 3 (.live [5, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 1] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_1 : value p1032 p2103 0 8 3 (.live [6, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 1] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_1 : value p1032 p2103 0 8 3 (.live [7, 1] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 1] (by decide +kernel)
theorem p1032p2103q0n7d4m12u1_2 : value p1032 p2103 0 7 4 (.live [1, 2] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 3] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_2 (join4 p1032p2103q0n8d3m8u1_2 (join4 p1032p2103q0n8d3m8u2_1_3 (join4 p1032p2103q0n8d3m8u3_1 (join4 p1032p2103q0n8d3m8u4_1 (join4 p1032p2103q0n8d3m8u5_1 (join4 p1032p2103q0n8d3m8u6_1 (join4 p1032p2103q0n8d3m8u7_1 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_3_2 : value p1032 p2103 0 8 3 (.live [0, 3, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 3, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_3_2 : value p1032 p2103 0 8 3 (.live [1, 3, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 3, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_3 : value p1032 p2103 0 8 3 (.live [2, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_2 : value p1032 p2103 0 8 3 (.live [3, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_2 : value p1032 p2103 0 8 3 (.live [4, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_2 : value p1032 p2103 0 8 3 (.live [5, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_2 : value p1032 p2103 0 8 3 (.live [6, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_2 : value p1032 p2103 0 8 3 (.live [7, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 2] (by decide +kernel)
theorem p1032p2103q0n7d4m12u2_1 : value p1032 p2103 0 7 4 (.live [2, 1] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_3_2 (join4 p1032p2103q0n8d3m8u1_3_2 (join4 p1032p2103q0n8d3m8u2_3 (join4 p1032p2103q0n8d3m8u3_2 (join4 p1032p2103q0n8d3m8u4_2 (join4 p1032p2103q0n8d3m8u5_2 (join4 p1032p2103q0n8d3m8u6_2 (join4 p1032p2103q0n8d3m8u7_2 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_4_2 : value p1032 p2103 0 8 3 (.live [0, 4, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 4, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_4_2 : value p1032 p2103 0 8 3 (.live [1, 4, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 4, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_4 : value p1032 p2103 0 8 3 (.live [2, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_4 : value p1032 p2103 0 8 3 (.live [3, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_3 : value p1032 p2103 0 8 3 (.live [4, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_3 : value p1032 p2103 0 8 3 (.live [5, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_3 : value p1032 p2103 0 8 3 (.live [6, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_3 : value p1032 p2103 0 8 3 (.live [7, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 3] (by decide +kernel)
theorem p1032p2103q0n7d4m12u3_1 : value p1032 p2103 0 7 4 (.live [3, 1] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_4_2 (join4 p1032p2103q0n8d3m8u1_4_2 (join4 p1032p2103q0n8d3m8u2_4 (join4 p1032p2103q0n8d3m8u3_4 (join4 p1032p2103q0n8d3m8u4_3 (join4 p1032p2103q0n8d3m8u5_3 (join4 p1032p2103q0n8d3m8u6_3 (join4 p1032p2103q0n8d3m8u7_3 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_5_2 : value p1032 p2103 0 8 3 (.live [0, 5, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 5, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_5_2 : value p1032 p2103 0 8 3 (.live [1, 5, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 5, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_5 : value p1032 p2103 0 8 3 (.live [2, 5] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 5] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_5 : value p1032 p2103 0 8 3 (.live [3, 5] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 5] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_5 : value p1032 p2103 0 8 3 (.live [4, 5] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 5] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_4 : value p1032 p2103 0 8 3 (.live [5, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_4 : value p1032 p2103 0 8 3 (.live [6, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_4 : value p1032 p2103 0 8 3 (.live [7, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 4] (by decide +kernel)
theorem p1032p2103q0n7d4m12u4_1 : value p1032 p2103 0 7 4 (.live [4, 1] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_5_2 (join4 p1032p2103q0n8d3m8u1_5_2 (join4 p1032p2103q0n8d3m8u2_5 (join4 p1032p2103q0n8d3m8u3_5 (join4 p1032p2103q0n8d3m8u4_5 (join4 p1032p2103q0n8d3m8u5_4 (join4 p1032p2103q0n8d3m8u6_4 (join4 p1032p2103q0n8d3m8u7_4 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_6_2 : value p1032 p2103 0 8 3 (.live [0, 6, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 6, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_6_2 : value p1032 p2103 0 8 3 (.live [1, 6, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 6, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_6 : value p1032 p2103 0 8 3 (.live [2, 6] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 6] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_6 : value p1032 p2103 0 8 3 (.live [3, 6] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 6] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_6 : value p1032 p2103 0 8 3 (.live [4, 6] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 6] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_6 : value p1032 p2103 0 8 3 (.live [5, 6] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 6] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_5 : value p1032 p2103 0 8 3 (.live [6, 5] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 5] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_5 : value p1032 p2103 0 8 3 (.live [7, 5] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 5] (by decide +kernel)
theorem p1032p2103q0n7d4m12u5_1 : value p1032 p2103 0 7 4 (.live [5, 1] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_6_2 (join4 p1032p2103q0n8d3m8u1_6_2 (join4 p1032p2103q0n8d3m8u2_6 (join4 p1032p2103q0n8d3m8u3_6 (join4 p1032p2103q0n8d3m8u4_6 (join4 p1032p2103q0n8d3m8u5_6 (join4 p1032p2103q0n8d3m8u6_5 (join4 p1032p2103q0n8d3m8u7_5 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_7_2 : value p1032 p2103 0 8 3 (.live [0, 7, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 7, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_7_2 : value p1032 p2103 0 8 3 (.live [1, 7, 2] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 7, 2] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_7 : value p1032 p2103 0 8 3 (.live [2, 7] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 7] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_7 : value p1032 p2103 0 8 3 (.live [3, 7] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 7] (by decide +kernel)
theorem p1032p2103q0n8d3m8u4_7 : value p1032 p2103 0 8 3 (.live [4, 7] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [4, 7] (by decide +kernel)
theorem p1032p2103q0n8d3m8u5_7 : value p1032 p2103 0 8 3 (.live [5, 7] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [5, 7] (by decide +kernel)
theorem p1032p2103q0n8d3m8u6_7 : value p1032 p2103 0 8 3 (.live [6, 7] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [6, 7] (by decide +kernel)
theorem p1032p2103q0n8d3m8u7_6 : value p1032 p2103 0 8 3 (.live [7, 6] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [7, 6] (by decide +kernel)
theorem p1032p2103q0n7d4m12u6_1 : value p1032 p2103 0 7 4 (.live [6, 1] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_7_2 (join4 p1032p2103q0n8d3m8u1_7_2 (join4 p1032p2103q0n8d3m8u2_7 (join4 p1032p2103q0n8d3m8u3_7 (join4 p1032p2103q0n8d3m8u4_7 (join4 p1032p2103q0n8d3m8u5_7 (join4 p1032p2103q0n8d3m8u6_7 (join4 p1032p2103q0n8d3m8u7_6 doneSum4))))))))
theorem p1032p2103q0n6d5m6u1_0_4 : value p1032 p2103 0 6 5 (.live [1, 0, 4] 6) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 12), (.live [1, 2] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n7d4m12u0_2_1 (join4 p1032p2103q0n7d4m12u1_2 (join4 p1032p2103q0n7d4m12u2_1 (join4 p1032p2103q0n7d4m12u3_1 (join4 p1032p2103q0n7d4m12u4_1 (join4 p1032p2103q0n7d4m12u5_1 (join4 p1032p2103q0n7d4m12u6_1 doneSum4)))))))
theorem p1032p2103q0n8d3m9u1_0_4 : value p1032 p2103 0 8 3 (.live [1, 0, 4] 9) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m3u0_2_1 (join4 p1032p2103q0n9d2m3u1_2 (join4 p1032p2103q0n9d2m3u2_1 (join4 p1032p2103q0n9d2m3u3_1 (join4 p1032p2103q0n9d2m3u4_1 (join4 p1032p2103q0n9d2m3u5_1 (join4 p1032p2103q0n9d2m3u6_1 (join4 p1032p2103q0n9d2m3u7_1 (join4 p1032p2103q0n9d2m3u8_1 doneSum4)))))))))
theorem p1032p2103q0n8d3m8u2_0_4 : value p1032 p2103 0 8 3 (.live [2, 0, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 0, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_0_4 : value p1032 p2103 0 8 3 (.live [3, 0, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 0, 4] (by decide +kernel)
theorem p1032p2103q0n7d4m12u0_3_1 : value p1032 p2103 0 7 4 (.live [0, 3, 1] 12) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 9), (.live [2, 0, 4] 8), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_1 (join4 p1032p2103q0n8d3m9u1_0_4 (join4 p1032p2103q0n8d3m8u2_0_4 (join4 p1032p2103q0n8d3m8u3_0_4 (join4 p1032p2103q0n8d3m8u4_0 (join4 p1032p2103q0n8d3m8u5_0 (join4 p1032p2103q0n8d3m8u6_0 (join4 p1032p2103q0n8d3m8u7_0 doneSum4))))))))
theorem p1032p2103q0n8d3m8u2_1_4 : value p1032 p2103 0 8 3 (.live [2, 1, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 1, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_1_4 : value p1032 p2103 0 8 3 (.live [3, 1, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 1, 4] (by decide +kernel)
theorem p1032p2103q0n7d4m12u1_3 : value p1032 p2103 0 7 4 (.live [1, 3] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 8), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_2 (join4 p1032p2103q0n8d3m8u1_2 (join4 p1032p2103q0n8d3m8u2_1_4 (join4 p1032p2103q0n8d3m8u3_1_4 (join4 p1032p2103q0n8d3m8u4_1 (join4 p1032p2103q0n8d3m8u5_1 (join4 p1032p2103q0n8d3m8u6_1 (join4 p1032p2103q0n8d3m8u7_1 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_3 : value p1032 p2103 0 8 3 (.live [0, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_3 : value p1032 p2103 0 8 3 (.live [1, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u3_2_4 : value p1032 p2103 0 8 3 (.live [3, 2, 4] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [3, 2, 4] (by decide +kernel)
theorem p1032p2103q0n7d4m12u2_3 : value p1032 p2103 0 7 4 (.live [2, 3] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 4] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_3 (join4 p1032p2103q0n8d3m8u1_3 (join4 p1032p2103q0n8d3m8u2_3 (join4 p1032p2103q0n8d3m8u3_2_4 (join4 p1032p2103q0n8d3m8u4_2 (join4 p1032p2103q0n8d3m8u5_2 (join4 p1032p2103q0n8d3m8u6_2 (join4 p1032p2103q0n8d3m8u7_2 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_4_3 : value p1032 p2103 0 8 3 (.live [0, 4, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 4, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_4_3 : value p1032 p2103 0 8 3 (.live [1, 4, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 4, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_4_3 : value p1032 p2103 0 8 3 (.live [2, 4, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 4, 3] (by decide +kernel)
theorem p1032p2103q0n7d4m12u3_2 : value p1032 p2103 0 7 4 (.live [3, 2] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_4_3 (join4 p1032p2103q0n8d3m8u1_4_3 (join4 p1032p2103q0n8d3m8u2_4_3 (join4 p1032p2103q0n8d3m8u3_4 (join4 p1032p2103q0n8d3m8u4_3 (join4 p1032p2103q0n8d3m8u5_3 (join4 p1032p2103q0n8d3m8u6_3 (join4 p1032p2103q0n8d3m8u7_3 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_5_3 : value p1032 p2103 0 8 3 (.live [0, 5, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 5, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_5_3 : value p1032 p2103 0 8 3 (.live [1, 5, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 5, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_5_3 : value p1032 p2103 0 8 3 (.live [2, 5, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 5, 3] (by decide +kernel)
theorem p1032p2103q0n7d4m12u4_2 : value p1032 p2103 0 7 4 (.live [4, 2] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_5_3 (join4 p1032p2103q0n8d3m8u1_5_3 (join4 p1032p2103q0n8d3m8u2_5_3 (join4 p1032p2103q0n8d3m8u3_5 (join4 p1032p2103q0n8d3m8u4_5 (join4 p1032p2103q0n8d3m8u5_4 (join4 p1032p2103q0n8d3m8u6_4 (join4 p1032p2103q0n8d3m8u7_4 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_6_3 : value p1032 p2103 0 8 3 (.live [0, 6, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 6, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_6_3 : value p1032 p2103 0 8 3 (.live [1, 6, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 6, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_6_3 : value p1032 p2103 0 8 3 (.live [2, 6, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 6, 3] (by decide +kernel)
theorem p1032p2103q0n7d4m12u5_2 : value p1032 p2103 0 7 4 (.live [5, 2] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_6_3 (join4 p1032p2103q0n8d3m8u1_6_3 (join4 p1032p2103q0n8d3m8u2_6_3 (join4 p1032p2103q0n8d3m8u3_6 (join4 p1032p2103q0n8d3m8u4_6 (join4 p1032p2103q0n8d3m8u5_6 (join4 p1032p2103q0n8d3m8u6_5 (join4 p1032p2103q0n8d3m8u7_5 doneSum4))))))))
theorem p1032p2103q0n8d3m8u0_7_3 : value p1032 p2103 0 8 3 (.live [0, 7, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [0, 7, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u1_7_3 : value p1032 p2103 0 8 3 (.live [1, 7, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [1, 7, 3] (by decide +kernel)
theorem p1032p2103q0n8d3m8u2_7_3 : value p1032 p2103 0 8 3 (.live [2, 7, 3] 8) = 0 :=
  forced_value p1032 p2103 0 8 3 8 [2, 7, 3] (by decide +kernel)
theorem p1032p2103q0n7d4m12u6_2 : value p1032 p2103 0 7 4 (.live [6, 2] 12) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_7_3 (join4 p1032p2103q0n8d3m8u1_7_3 (join4 p1032p2103q0n8d3m8u2_7_3 (join4 p1032p2103q0n8d3m8u3_7 (join4 p1032p2103q0n8d3m8u4_7 (join4 p1032p2103q0n8d3m8u5_7 (join4 p1032p2103q0n8d3m8u6_7 (join4 p1032p2103q0n8d3m8u7_6 doneSum4))))))))
theorem p1032p2103q0n6d5m6u2_0_4 : value p1032 p2103 0 6 5 (.live [2, 0, 4] 6) = 956 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 1] 12), (.live [1, 3] 12), (.live [2, 3] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n7d4m12u0_3_1 (join4 p1032p2103q0n7d4m12u1_3 (join4 p1032p2103q0n7d4m12u2_3 (join4 p1032p2103q0n7d4m12u3_2 (join4 p1032p2103q0n7d4m12u4_2 (join4 p1032p2103q0n7d4m12u5_2 (join4 p1032p2103q0n7d4m12u6_2 doneSum4)))))))
theorem p1032p2103q0n8d3m12u0_5_4 : value p1032 p2103 0 8 3 (.live [0, 5, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [0, 5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u1_5_4 : value p1032 p2103 0 8 3 (.live [1, 5, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [1, 5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u2_5_4 : value p1032 p2103 0 8 3 (.live [2, 5, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [2, 5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u3_5_4 : value p1032 p2103 0 8 3 (.live [3, 5, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [3, 5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u4_5 : value p1032 p2103 0 8 3 (.live [4, 5] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [4, 5] (by decide +kernel)
theorem p1032p2103q0n8d3m12u5_4 : value p1032 p2103 0 8 3 (.live [5, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [5, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u6_4 : value p1032 p2103 0 8 3 (.live [6, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [6, 4] (by decide +kernel)
theorem p1032p2103q0n8d3m12u7_4 : value p1032 p2103 0 8 3 (.live [7, 4] 12) = 0 :=
  forced_value p1032 p2103 0 8 3 12 [7, 4] (by decide +kernel)
theorem p1032p2103q0n7d4m14u4_3 : value p1032 p2103 0 7 4 (.live [4, 3] 14) = 0 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 4] 12), (.live [1, 5, 4] 12), (.live [2, 5, 4] 12), (.live [3, 5, 4] 12), (.live [4, 5] 12), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m12u0_5_4 (join4 p1032p2103q0n8d3m12u1_5_4 (join4 p1032p2103q0n8d3m12u2_5_4 (join4 p1032p2103q0n8d3m12u3_5_4 (join4 p1032p2103q0n8d3m12u4_5 (join4 p1032p2103q0n8d3m12u5_4 (join4 p1032p2103q0n8d3m12u6_4 (join4 p1032p2103q0n8d3m12u7_4 doneSum4))))))))
theorem p1032p2103q0n6d5m7u3_0_4 : value p1032 p2103 0 6 5 (.live [3, 0, 4] 7) = 47520 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, (.live [4, 3] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 p1032p2103q0n7d4m14u4_3 (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u4_0 : value p1032 p2103 0 6 5 (.live [4, 0] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u5_0 : value p1032 p2103 0 6 5 (.live [5, 0] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n5d6m3u0_3_2 : value p1032 p2103 0 5 6 (.live [0, 3, 2] 3) = 215752 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 4] 6), (.live [2, 0, 4] 6), (.live [3, 0, 4] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n6d5m7u0_1 (join4 p1032p2103q0n6d5m6u1_0_4 (join4 p1032p2103q0n6d5m6u2_0_4 (join4 p1032p2103q0n6d5m7u3_0_4 (join4 p1032p2103q0n6d5m7u4_0 (join4 p1032p2103q0n6d5m7u5_0 doneSum4))))))
theorem p1032p2103q0n6d5m7u0_2 : value p1032 p2103 0 6 5 (.live [0, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u1_2 : value p1032 p2103 0 6 5 (.live [1, 2] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n10d1m6u1_0_4 : value p1032 p2103 0 10 1 (.live [1, 0, 4] 6) = 0 :=
  forced_value p1032 p2103 0 10 1 6 [1, 0, 4] (by decide +kernel)
theorem p1032p2103q0n10d1m7u2_0_4 : value p1032 p2103 0 10 1 (.live [2, 0, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_0_4 : value p1032 p2103 0 10 1 (.live [3, 0, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u0_3_1 : value p1032 p2103 0 9 2 (.live [0, 3, 1] 3) = 96 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 4] 6), (.live [2, 0, 4] 7), (.live [3, 0, 4] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m6u1_0_4 (join4 p1032p2103q0n10d1m7u2_0_4 (join4 p1032p2103q0n10d1m7u3_0_4 (join4 p1032p2103q0n10d1m7u4_0 (join4 p1032p2103q0n10d1m7u5_0 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u2_1_4 : value p1032 p2103 0 10 1 (.live [2, 1, 4] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_1_4 : value p1032 p2103 0 10 1 (.live [3, 1, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u1_3 : value p1032 p2103 0 9 2 (.live [1, 3] 3) = 107 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 4] 7), (.live [3, 1, 4] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m7u2_1_4 (join4 p1032p2103q0n10d1m7u3_1_4 (join4 p1032p2103q0n10d1m7u4_1 (join4 p1032p2103q0n10d1m7u5_1 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_3 : value p1032 p2103 0 10 1 (.live [0, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_3 : value p1032 p2103 0 10 1 (.live [1, 3] 7) = 11 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u3_2_4 : value p1032 p2103 0 10 1 (.live [3, 2, 4] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u2_3 : value p1032 p2103 0 9 2 (.live [2, 3] 3) = 109 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 4] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_3 (join4 p1032p2103q0n10d1m7u1_3 (join4 p1032p2103q0n10d1m7u2_3 (join4 p1032p2103q0n10d1m7u3_2_4 (join4 p1032p2103q0n10d1m7u4_2 (join4 p1032p2103q0n10d1m7u5_2 (join4 p1032p2103q0n10d1m7u6_2 (join4 p1032p2103q0n10d1m7u7_2 (join4 p1032p2103q0n10d1m7u8_2 (join4 p1032p2103q0n10d1m7u9_2 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_4_3 : value p1032 p2103 0 10 1 (.live [0, 4, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_4_3 : value p1032 p2103 0 10 1 (.live [1, 4, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_4_3 : value p1032 p2103 0 10 1 (.live [2, 4, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u3_2 : value p1032 p2103 0 9 2 (.live [3, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 3] 7), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_4_3 (join4 p1032p2103q0n10d1m7u1_4_3 (join4 p1032p2103q0n10d1m7u2_4_3 (join4 p1032p2103q0n10d1m7u3_4 (join4 p1032p2103q0n10d1m7u4_3 (join4 p1032p2103q0n10d1m7u5_3 (join4 p1032p2103q0n10d1m7u6_3 (join4 p1032p2103q0n10d1m7u7_3 (join4 p1032p2103q0n10d1m7u8_3 (join4 p1032p2103q0n10d1m7u9_3 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_5_3 : value p1032 p2103 0 10 1 (.live [0, 5, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_5_3 : value p1032 p2103 0 10 1 (.live [1, 5, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_5_3 : value p1032 p2103 0 10 1 (.live [2, 5, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u4_2 : value p1032 p2103 0 9 2 (.live [4, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 3] 7), (.live [1, 5, 3] 7), (.live [2, 5, 3] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_5_3 (join4 p1032p2103q0n10d1m7u1_5_3 (join4 p1032p2103q0n10d1m7u2_5_3 (join4 p1032p2103q0n10d1m7u3_5 (join4 p1032p2103q0n10d1m7u4_5 (join4 p1032p2103q0n10d1m7u5_4 (join4 p1032p2103q0n10d1m7u6_4 (join4 p1032p2103q0n10d1m7u7_4 (join4 p1032p2103q0n10d1m7u8_4 (join4 p1032p2103q0n10d1m7u9_4 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_6_3 : value p1032 p2103 0 10 1 (.live [0, 6, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_6_3 : value p1032 p2103 0 10 1 (.live [1, 6, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_6_3 : value p1032 p2103 0 10 1 (.live [2, 6, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u5_2 : value p1032 p2103 0 9 2 (.live [5, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 3] 7), (.live [1, 6, 3] 7), (.live [2, 6, 3] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_6_3 (join4 p1032p2103q0n10d1m7u1_6_3 (join4 p1032p2103q0n10d1m7u2_6_3 (join4 p1032p2103q0n10d1m7u3_6 (join4 p1032p2103q0n10d1m7u4_6 (join4 p1032p2103q0n10d1m7u5_6 (join4 p1032p2103q0n10d1m7u6_5 (join4 p1032p2103q0n10d1m7u7_5 (join4 p1032p2103q0n10d1m7u8_5 (join4 p1032p2103q0n10d1m7u9_5 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_7_3 : value p1032 p2103 0 10 1 (.live [0, 7, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_7_3 : value p1032 p2103 0 10 1 (.live [1, 7, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_7_3 : value p1032 p2103 0 10 1 (.live [2, 7, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u6_2 : value p1032 p2103 0 9 2 (.live [6, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 3] 7), (.live [1, 7, 3] 7), (.live [2, 7, 3] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_7_3 (join4 p1032p2103q0n10d1m7u1_7_3 (join4 p1032p2103q0n10d1m7u2_7_3 (join4 p1032p2103q0n10d1m7u3_7 (join4 p1032p2103q0n10d1m7u4_7 (join4 p1032p2103q0n10d1m7u5_7 (join4 p1032p2103q0n10d1m7u6_7 (join4 p1032p2103q0n10d1m7u7_6 (join4 p1032p2103q0n10d1m7u8_6 (join4 p1032p2103q0n10d1m7u9_6 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_8_3 : value p1032 p2103 0 10 1 (.live [0, 8, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_8_3 : value p1032 p2103 0 10 1 (.live [1, 8, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_8_3 : value p1032 p2103 0 10 1 (.live [2, 8, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u7_2 : value p1032 p2103 0 9 2 (.live [7, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 8, 3] 7), (.live [1, 8, 3] 7), (.live [2, 8, 3] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_8_3 (join4 p1032p2103q0n10d1m7u1_8_3 (join4 p1032p2103q0n10d1m7u2_8_3 (join4 p1032p2103q0n10d1m7u3_8 (join4 p1032p2103q0n10d1m7u4_8 (join4 p1032p2103q0n10d1m7u5_8 (join4 p1032p2103q0n10d1m7u6_8 (join4 p1032p2103q0n10d1m7u7_8 (join4 p1032p2103q0n10d1m7u8_7 (join4 p1032p2103q0n10d1m7u9_7 doneSum4))))))))))
theorem p1032p2103q0n10d1m7u0_9_3 : value p1032 p2103 0 10 1 (.live [0, 9, 3] 7) = 8 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u1_9_3 : value p1032 p2103 0 10 1 (.live [1, 9, 3] 7) = 9 := by
  decide +kernel
theorem p1032p2103q0n10d1m7u2_9_3 : value p1032 p2103 0 10 1 (.live [2, 9, 3] 7) = 10 := by
  decide +kernel
theorem p1032p2103q0n9d2m3u8_2 : value p1032 p2103 0 9 2 (.live [8, 2] 3) = 104 := by
  refine node p1032 p2103 (states := [(.live [0, 9, 3] 7), (.live [1, 9, 3] 7), (.live [2, 9, 3] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_9_3 (join4 p1032p2103q0n10d1m7u1_9_3 (join4 p1032p2103q0n10d1m7u2_9_3 (join4 p1032p2103q0n10d1m7u3_9 (join4 p1032p2103q0n10d1m7u4_9 (join4 p1032p2103q0n10d1m7u5_9 (join4 p1032p2103q0n10d1m7u6_9 (join4 p1032p2103q0n10d1m7u7_9 (join4 p1032p2103q0n10d1m7u8_9 (join4 p1032p2103q0n10d1m7u9_8 doneSum4))))))))))
theorem p1032p2103q0n8d3m9u2_0_4 : value p1032 p2103 0 8 3 (.live [2, 0, 4] 9) = 936 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 1] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m3u0_3_1 (join4 p1032p2103q0n9d2m3u1_3 (join4 p1032p2103q0n9d2m3u2_3 (join4 p1032p2103q0n9d2m3u3_2 (join4 p1032p2103q0n9d2m3u4_2 (join4 p1032p2103q0n9d2m3u5_2 (join4 p1032p2103q0n9d2m3u6_2 (join4 p1032p2103q0n9d2m3u7_2 (join4 p1032p2103q0n9d2m3u8_2 doneSum4)))))))))
theorem p1032p2103q0n7d4m12u0_3_2 : value p1032 p2103 0 7 4 (.live [0, 3, 2] 12) = 1892 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 9), (.live [2, 0, 4] 9), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_1 (join4 p1032p2103q0n8d3m9u1_0_4 (join4 p1032p2103q0n8d3m9u2_0_4 (join4 p1032p2103q0n8d3m8u3_0_4 (join4 p1032p2103q0n8d3m8u4_0 (join4 p1032p2103q0n8d3m8u5_0 (join4 p1032p2103q0n8d3m8u6_0 (join4 p1032p2103q0n8d3m8u7_0 doneSum4))))))))
theorem p1032p2103q0n10d1m6u2_0_4 : value p1032 p2103 0 10 1 (.live [2, 0, 4] 6) = 0 :=
  forced_value p1032 p2103 0 10 1 6 [2, 0, 4] (by decide +kernel)
theorem p1032p2103q0n9d2m3u0_3_2 : value p1032 p2103 0 9 2 (.live [0, 3, 2] 3) = 87 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 4] 6), (.live [2, 0, 4] 6), (.live [3, 0, 4] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_1 (join4 p1032p2103q0n10d1m6u1_0_4 (join4 p1032p2103q0n10d1m6u2_0_4 (join4 p1032p2103q0n10d1m7u3_0_4 (join4 p1032p2103q0n10d1m7u4_0 (join4 p1032p2103q0n10d1m7u5_0 (join4 p1032p2103q0n10d1m7u6_0 (join4 p1032p2103q0n10d1m7u7_0 (join4 p1032p2103q0n10d1m7u8_0 (join4 p1032p2103q0n10d1m7u9_0 doneSum4))))))))))
theorem p1032p2103q0n10d1m6u2_1_4 : value p1032 p2103 0 10 1 (.live [2, 1, 4] 6) = 0 :=
  forced_value p1032 p2103 0 10 1 6 [2, 1, 4] (by decide +kernel)
theorem p1032p2103q0n9d2m3u1_3_2 : value p1032 p2103 0 9 2 (.live [1, 3, 2] 3) = 98 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 4] 6), (.live [3, 1, 4] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n10d1m7u0_2 (join4 p1032p2103q0n10d1m7u1_2 (join4 p1032p2103q0n10d1m6u2_1_4 (join4 p1032p2103q0n10d1m7u3_1_4 (join4 p1032p2103q0n10d1m7u4_1 (join4 p1032p2103q0n10d1m7u5_1 (join4 p1032p2103q0n10d1m7u6_1 (join4 p1032p2103q0n10d1m7u7_1 (join4 p1032p2103q0n10d1m7u8_1 (join4 p1032p2103q0n10d1m7u9_1 doneSum4))))))))))
theorem p1032p2103q0n8d3m9u2_1_4 : value p1032 p2103 0 8 3 (.live [2, 1, 4] 9) = 918 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 3), (.live [1, 3, 2] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n9d2m3u0_3_2 (join4 p1032p2103q0n9d2m3u1_3_2 (join4 p1032p2103q0n9d2m3u2_3 (join4 p1032p2103q0n9d2m3u3_2 (join4 p1032p2103q0n9d2m3u4_2 (join4 p1032p2103q0n9d2m3u5_2 (join4 p1032p2103q0n9d2m3u6_2 (join4 p1032p2103q0n9d2m3u7_2 (join4 p1032p2103q0n9d2m3u8_2 doneSum4)))))))))
theorem p1032p2103q0n7d4m12u1_3_2 : value p1032 p2103 0 7 4 (.live [1, 3, 2] 12) = 918 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 9), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n8d3m8u0_2 (join4 p1032p2103q0n8d3m8u1_2 (join4 p1032p2103q0n8d3m9u2_1_4 (join4 p1032p2103q0n8d3m8u3_1_4 (join4 p1032p2103q0n8d3m8u4_1 (join4 p1032p2103q0n8d3m8u5_1 (join4 p1032p2103q0n8d3m8u6_1 (join4 p1032p2103q0n8d3m8u7_1 doneSum4))))))))
theorem p1032p2103q0n6d5m6u2_1_4 : value p1032 p2103 0 6 5 (.live [2, 1, 4] 6) = 2810 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 12), (.live [1, 3, 2] 12), (.live [2, 3] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q0n7d4m12u0_3_2 (join4 p1032p2103q0n7d4m12u1_3_2 (join4 p1032p2103q0n7d4m12u2_3 (join4 p1032p2103q0n7d4m12u3_2 (join4 p1032p2103q0n7d4m12u4_2 (join4 p1032p2103q0n7d4m12u5_2 (join4 p1032p2103q0n7d4m12u6_2 doneSum4)))))))
theorem p1032p2103q0n6d5m7u3_1_4 : value p1032 p2103 0 6 5 (.live [3, 1, 4] 7) = 47520 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, (.live [4, 3] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 p1032p2103q0n7d4m14u4_3 (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u4_1 : value p1032 p2103 0 6 5 (.live [4, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
theorem p1032p2103q0n6d5m7u5_1 : value p1032 p2103 0 6 5 (.live [5, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) (join4 (full p1032 p2103 0 7 4) doneSum4)))))))
end Races.Cert
