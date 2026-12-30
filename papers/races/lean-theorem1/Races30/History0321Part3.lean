import Races30.History0321Part2
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1032q0n10d1m7u8_4_0 : value p0321 p1032 0 10 1 (.live [8, 4, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_4_0 : value p0321 p1032 0 10 1 (.live [9, 4, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n9d2m3u4_0 : value p0321 p1032 0 9 2 (.live [4, 0] 3) = 104 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7), (.live [6, 4, 0] 7), (.live [7, 4, 0] 7), (.live [8, 4, 0] 7), (.live [9, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_5_1 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5_4_0 (join4 p0321p1032q0n10d1m7u6_4_0 (join4 p0321p1032q0n10d1m7u7_4_0 (join4 p0321p1032q0n10d1m7u8_4_0 (join4 p0321p1032q0n10d1m7u9_4_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_6_1 : value p0321 p1032 0 10 1 (.live [0, 6, 1] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u6_5_0 : value p0321 p1032 0 10 1 (.live [6, 5, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_5_0 : value p0321 p1032 0 10 1 (.live [7, 5, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_5_0 : value p0321 p1032 0 10 1 (.live [8, 5, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_5_0 : value p0321 p1032 0 10 1 (.live [9, 5, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n9d2m3u5_0 : value p0321 p1032 0 9 2 (.live [5, 0] 3) = 105 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6, 5, 0] 7), (.live [7, 5, 0] 7), (.live [8, 5, 0] 7), (.live [9, 5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_6_1 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6_5_0 (join4 p0321p1032q0n10d1m7u7_5_0 (join4 p0321p1032q0n10d1m7u8_5_0 (join4 p0321p1032q0n10d1m7u9_5_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_7_1 : value p0321 p1032 0 10 1 (.live [0, 7, 1] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_6_0 : value p0321 p1032 0 10 1 (.live [7, 6, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_6_0 : value p0321 p1032 0 10 1 (.live [8, 6, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_6_0 : value p0321 p1032 0 10 1 (.live [9, 6, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n9d2m3u6_0 : value p0321 p1032 0 9 2 (.live [6, 0] 3) = 106 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7, 6, 0] 7), (.live [8, 6, 0] 7), (.live [9, 6, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_7_1 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7_6_0 (join4 p0321p1032q0n10d1m7u8_6_0 (join4 p0321p1032q0n10d1m7u9_6_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_8_1 : value p0321 p1032 0 10 1 (.live [0, 8, 1] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_7_0 : value p0321 p1032 0 10 1 (.live [8, 7, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_7_0 : value p0321 p1032 0 10 1 (.live [9, 7, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n9d2m3u7_0 : value p0321 p1032 0 9 2 (.live [7, 0] 3) = 107 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8, 7, 0] 7), (.live [9, 7, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_8_1 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8_7_0 (join4 p0321p1032q0n10d1m7u9_7_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_9_1 : value p0321 p1032 0 10 1 (.live [0, 9, 1] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_8_0 : value p0321 p1032 0 10 1 (.live [9, 8, 0] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n9d2m3u8_0 : value p0321 p1032 0 9 2 (.live [8, 0] 3) = 108 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8] 7), (.live [9, 8, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_9_1 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8 (join4 p0321p1032q0n10d1m7u9_8_0 doneSum4))))))))))
theorem p0321p1032q0n8d3m9u0_3_2 : value p0321 p1032 0 8 3 (.live [0, 3, 2] 9) = 946 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m3u0 (join4 p0321p1032q0n9d2m3u1_0 (join4 p0321p1032q0n9d2m3u2_0 (join4 p0321p1032q0n9d2m3u3_0 (join4 p0321p1032q0n9d2m3u4_0 (join4 p0321p1032q0n9d2m3u5_0 (join4 p0321p1032q0n9d2m3u6_0 (join4 p0321p1032q0n9d2m3u7_0 (join4 p0321p1032q0n9d2m3u8_0 doneSum4)))))))))
theorem p0321p1032q0n8d3m8u1_3_2 : value p0321 p1032 0 8 3 (.live [1, 3, 2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 3, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u2 : value p0321 p1032 0 8 3 (.live [2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u3_2_1 : value p0321 p1032 0 8 3 (.live [3, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [3, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4_2_1 : value p0321 p1032 0 8 3 (.live [4, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_2_1 : value p0321 p1032 0 8 3 (.live [5, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_2_1 : value p0321 p1032 0 8 3 (.live [6, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_2_1 : value p0321 p1032 0 8 3 (.live [7, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 2, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m12u2_1_0 : value p0321 p1032 0 7 4 (.live [2, 1, 0] 12) = 946 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 2] 9), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8), (.live [7, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m9u0_3_2 (join4 p0321p1032q0n8d3m8u1_3_2 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3_2_1 (join4 p0321p1032q0n8d3m8u4_2_1 (join4 p0321p1032q0n8d3m8u5_2_1 (join4 p0321p1032q0n8d3m8u6_2_1 (join4 p0321p1032q0n8d3m8u7_2_1 doneSum4))))))))
theorem p0321p1032q0n8d3m9u0_4_2 : value p0321 p1032 0 8 3 (.live [0, 4, 2] 9) = 946 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m3u0 (join4 p0321p1032q0n9d2m3u1_0 (join4 p0321p1032q0n9d2m3u2_0 (join4 p0321p1032q0n9d2m3u3_0 (join4 p0321p1032q0n9d2m3u4_0 (join4 p0321p1032q0n9d2m3u5_0 (join4 p0321p1032q0n9d2m3u6_0 (join4 p0321p1032q0n9d2m3u7_0 (join4 p0321p1032q0n9d2m3u8_0 doneSum4)))))))))
theorem p0321p1032q0n8d3m8u1_4_2 : value p0321 p1032 0 8 3 (.live [1, 4, 2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 4, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u3 : value p0321 p1032 0 8 3 (.live [3] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [3] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4_3_1 : value p0321 p1032 0 8 3 (.live [4, 3, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4, 3, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_3_1 : value p0321 p1032 0 8 3 (.live [5, 3, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 3, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_3_1 : value p0321 p1032 0 8 3 (.live [6, 3, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 3, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_3_1 : value p0321 p1032 0 8 3 (.live [7, 3, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 3, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m12u3_1_0 : value p0321 p1032 0 7 4 (.live [3, 1, 0] 12) = 946 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 2] 9), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8), (.live [7, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m9u0_4_2 (join4 p0321p1032q0n8d3m8u1_4_2 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4_3_1 (join4 p0321p1032q0n8d3m8u5_3_1 (join4 p0321p1032q0n8d3m8u6_3_1 (join4 p0321p1032q0n8d3m8u7_3_1 doneSum4))))))))
theorem p0321p1032q0n8d3m9u0_5_2 : value p0321 p1032 0 8 3 (.live [0, 5, 2] 9) = 946 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m3u0 (join4 p0321p1032q0n9d2m3u1_0 (join4 p0321p1032q0n9d2m3u2_0 (join4 p0321p1032q0n9d2m3u3_0 (join4 p0321p1032q0n9d2m3u4_0 (join4 p0321p1032q0n9d2m3u5_0 (join4 p0321p1032q0n9d2m3u6_0 (join4 p0321p1032q0n9d2m3u7_0 (join4 p0321p1032q0n9d2m3u8_0 doneSum4)))))))))
theorem p0321p1032q0n8d3m8u1_5_2 : value p0321 p1032 0 8 3 (.live [1, 5, 2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 5, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4 : value p0321 p1032 0 8 3 (.live [4] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_4_1 : value p0321 p1032 0 8 3 (.live [5, 4, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 4, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_4_1 : value p0321 p1032 0 8 3 (.live [6, 4, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 4, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_4_1 : value p0321 p1032 0 8 3 (.live [7, 4, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 4, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m12u4_1_0 : value p0321 p1032 0 7 4 (.live [4, 1, 0] 12) = 946 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 9), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8), (.live [7, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m9u0_5_2 (join4 p0321p1032q0n8d3m8u1_5_2 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5_4_1 (join4 p0321p1032q0n8d3m8u6_4_1 (join4 p0321p1032q0n8d3m8u7_4_1 doneSum4))))))))
theorem p0321p1032q0n8d3m9u0_6_2 : value p0321 p1032 0 8 3 (.live [0, 6, 2] 9) = 946 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m3u0 (join4 p0321p1032q0n9d2m3u1_0 (join4 p0321p1032q0n9d2m3u2_0 (join4 p0321p1032q0n9d2m3u3_0 (join4 p0321p1032q0n9d2m3u4_0 (join4 p0321p1032q0n9d2m3u5_0 (join4 p0321p1032q0n9d2m3u6_0 (join4 p0321p1032q0n9d2m3u7_0 (join4 p0321p1032q0n9d2m3u8_0 doneSum4)))))))))
theorem p0321p1032q0n8d3m8u1_6_2 : value p0321 p1032 0 8 3 (.live [1, 6, 2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 6, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5 : value p0321 p1032 0 8 3 (.live [5] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_5_1 : value p0321 p1032 0 8 3 (.live [6, 5, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 5, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_5_1 : value p0321 p1032 0 8 3 (.live [7, 5, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 5, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m12u5_1_0 : value p0321 p1032 0 7 4 (.live [5, 1, 0] 12) = 946 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 2] 9), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8), (.live [7, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m9u0_6_2 (join4 p0321p1032q0n8d3m8u1_6_2 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5 (join4 p0321p1032q0n8d3m8u6_5_1 (join4 p0321p1032q0n8d3m8u7_5_1 doneSum4))))))))
theorem p0321p1032q0n8d3m9u0_7_2 : value p0321 p1032 0 8 3 (.live [0, 7, 2] 9) = 946 := by
  refine node p0321 p1032 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m3u0 (join4 p0321p1032q0n9d2m3u1_0 (join4 p0321p1032q0n9d2m3u2_0 (join4 p0321p1032q0n9d2m3u3_0 (join4 p0321p1032q0n9d2m3u4_0 (join4 p0321p1032q0n9d2m3u5_0 (join4 p0321p1032q0n9d2m3u6_0 (join4 p0321p1032q0n9d2m3u7_0 (join4 p0321p1032q0n9d2m3u8_0 doneSum4)))))))))
theorem p0321p1032q0n8d3m8u1_7_2 : value p0321 p1032 0 8 3 (.live [1, 7, 2] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 7, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6 : value p0321 p1032 0 8 3 (.live [6] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_6_1 : value p0321 p1032 0 8 3 (.live [7, 6, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 6, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m12u6_1_0 : value p0321 p1032 0 7 4 (.live [6, 1, 0] 12) = 946 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 2] 9), (.live [1, 7, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m9u0_7_2 (join4 p0321p1032q0n8d3m8u1_7_2 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5 (join4 p0321p1032q0n8d3m8u6 (join4 p0321p1032q0n8d3m8u7_6_1 doneSum4))))))))
theorem p0321p1032q0n6d5m6u1_0 : value p0321 p1032 0 6 5 (.live [1, 0] 6) = 5569 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 12), (.live [1] 12), (.live [2, 1, 0] 12), (.live [3, 1, 0] 12), (.live [4, 1, 0] 12), (.live [5, 1, 0] 12), (.live [6, 1, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m12u0_2_1 (join4 p0321p1032q0n7d4m12u1 (join4 p0321p1032q0n7d4m12u2_1_0 (join4 p0321p1032q0n7d4m12u3_1_0 (join4 p0321p1032q0n7d4m12u4_1_0 (join4 p0321p1032q0n7d4m12u5_1_0 (join4 p0321p1032q0n7d4m12u6_1_0 doneSum4)))))))
theorem p0321p1032q0n6d5m7u2_0 : value p0321 p1032 0 6 5 (.live [2, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u3_0 : value p0321 p1032 0 6 5 (.live [3, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u4_0 : value p0321 p1032 0 6 5 (.live [4, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u5_0 : value p0321 p1032 0 6 5 (.live [5, 0] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n5d6m3u0_2_1 : value p0321 p1032 0 5 6 (.live [0, 2, 1] 3) = 282769 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n6d5m7u0 (join4 p0321p1032q0n6d5m6u1_0 (join4 p0321p1032q0n6d5m7u2_0 (join4 p0321p1032q0n6d5m7u3_0 (join4 p0321p1032q0n6d5m7u4_0 (join4 p0321p1032q0n6d5m7u5_0 doneSum4))))))
theorem p0321p1032q0n6d5m7u1 : value p0321 p1032 0 6 5 (.live [1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u2_1 : value p0321 p1032 0 6 5 (.live [2, 1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u3_1 : value p0321 p1032 0 6 5 (.live [3, 1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u4_1 : value p0321 p1032 0 6 5 (.live [4, 1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u5_1 : value p0321 p1032 0 6 5 (.live [5, 1] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n5d6m3u1 : value p0321 p1032 0 5 6 (.live [1] 3) = 332640 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n6d5m7u0 (join4 p0321p1032q0n6d5m7u1 (join4 p0321p1032q0n6d5m7u2_1 (join4 p0321p1032q0n6d5m7u3_1 (join4 p0321p1032q0n6d5m7u4_1 (join4 p0321p1032q0n6d5m7u5_1 doneSum4))))))
theorem p0321p1032q0n8d3m8u1_0 : value p0321 p1032 0 8 3 (.live [1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [1, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u0 : value p0321 p1032 0 7 4 (.live [0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0 (join4 p0321p1032q0n8d3m8u1_0 (join4 p0321p1032q0n8d3m8u2_0 (join4 p0321p1032q0n8d3m8u3_0 (join4 p0321p1032q0n8d3m8u4_0 (join4 p0321p1032q0n8d3m8u5_0 (join4 p0321p1032q0n8d3m8u6_0 (join4 p0321p1032q0n8d3m8u7_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_2_1 : value p0321 p1032 0 8 3 (.live [0, 2, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u2_1_0 : value p0321 p1032 0 8 3 (.live [2, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [2, 1, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u3_1_0 : value p0321 p1032 0 8 3 (.live [3, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [3, 1, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4_1_0 : value p0321 p1032 0 8 3 (.live [4, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4, 1, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_1_0 : value p0321 p1032 0 8 3 (.live [5, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 1, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_1_0 : value p0321 p1032 0 8 3 (.live [6, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 1, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_1_0 : value p0321 p1032 0 8 3 (.live [7, 1, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 1, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u1_0 : value p0321 p1032 0 7 4 (.live [1, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8), (.live [7, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_2_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2_1_0 (join4 p0321p1032q0n8d3m8u3_1_0 (join4 p0321p1032q0n8d3m8u4_1_0 (join4 p0321p1032q0n8d3m8u5_1_0 (join4 p0321p1032q0n8d3m8u6_1_0 (join4 p0321p1032q0n8d3m8u7_1_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_3_1 : value p0321 p1032 0 8 3 (.live [0, 3, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 3, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u3_2_0 : value p0321 p1032 0 8 3 (.live [3, 2, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [3, 2, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4_2_0 : value p0321 p1032 0 8 3 (.live [4, 2, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4, 2, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_2_0 : value p0321 p1032 0 8 3 (.live [5, 2, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 2, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_2_0 : value p0321 p1032 0 8 3 (.live [6, 2, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 2, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_2_0 : value p0321 p1032 0 8 3 (.live [7, 2, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 2, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u2_0 : value p0321 p1032 0 7 4 (.live [2, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8), (.live [7, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_3_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3_2_0 (join4 p0321p1032q0n8d3m8u4_2_0 (join4 p0321p1032q0n8d3m8u5_2_0 (join4 p0321p1032q0n8d3m8u6_2_0 (join4 p0321p1032q0n8d3m8u7_2_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_4_1 : value p0321 p1032 0 8 3 (.live [0, 4, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 4, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u4_3_0 : value p0321 p1032 0 8 3 (.live [4, 3, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [4, 3, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_3_0 : value p0321 p1032 0 8 3 (.live [5, 3, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 3, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_3_0 : value p0321 p1032 0 8 3 (.live [6, 3, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 3, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_3_0 : value p0321 p1032 0 8 3 (.live [7, 3, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 3, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u3_0 : value p0321 p1032 0 7 4 (.live [3, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8), (.live [7, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_4_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4_3_0 (join4 p0321p1032q0n8d3m8u5_3_0 (join4 p0321p1032q0n8d3m8u6_3_0 (join4 p0321p1032q0n8d3m8u7_3_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_5_1 : value p0321 p1032 0 8 3 (.live [0, 5, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 5, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u5_4_0 : value p0321 p1032 0 8 3 (.live [5, 4, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [5, 4, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_4_0 : value p0321 p1032 0 8 3 (.live [6, 4, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 4, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_4_0 : value p0321 p1032 0 8 3 (.live [7, 4, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 4, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u4_0 : value p0321 p1032 0 7 4 (.live [4, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8), (.live [7, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_5_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5_4_0 (join4 p0321p1032q0n8d3m8u6_4_0 (join4 p0321p1032q0n8d3m8u7_4_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_6_1 : value p0321 p1032 0 8 3 (.live [0, 6, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 6, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u6_5_0 : value p0321 p1032 0 8 3 (.live [6, 5, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [6, 5, 0] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_5_0 : value p0321 p1032 0 8 3 (.live [7, 5, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 5, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u5_0 : value p0321 p1032 0 7 4 (.live [5, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_6_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5 (join4 p0321p1032q0n8d3m8u6_5_0 (join4 p0321p1032q0n8d3m8u7_5_0 doneSum4))))))))
theorem p0321p1032q0n8d3m8u0_7_1 : value p0321 p1032 0 8 3 (.live [0, 7, 1] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [0, 7, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m8u7_6_0 : value p0321 p1032 0 8 3 (.live [7, 6, 0] 8) = 0 :=
  forced_value p0321 p1032 0 8 3 8 [7, 6, 0] (by decide +kernel)
theorem p0321p1032q0n7d4m12u6_0 : value p0321 p1032 0 7 4 (.live [6, 0] 12) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m8u0_7_1 (join4 p0321p1032q0n8d3m8u1 (join4 p0321p1032q0n8d3m8u2 (join4 p0321p1032q0n8d3m8u3 (join4 p0321p1032q0n8d3m8u4 (join4 p0321p1032q0n8d3m8u5 (join4 p0321p1032q0n8d3m8u6 (join4 p0321p1032q0n8d3m8u7_6_0 doneSum4))))))))
theorem p0321p1032q0n6d5m6u0_3_2 : value p0321 p1032 0 6 5 (.live [0, 3, 2] 6) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m12u0 (join4 p0321p1032q0n7d4m12u1_0 (join4 p0321p1032q0n7d4m12u2_0 (join4 p0321p1032q0n7d4m12u3_0 (join4 p0321p1032q0n7d4m12u4_0 (join4 p0321p1032q0n7d4m12u5_0 (join4 p0321p1032q0n7d4m12u6_0 doneSum4)))))))
theorem p0321p1032q0n8d3m12u0_3_2 : value p0321 p1032 0 8 3 (.live [0, 3, 2] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [0, 3, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m12u1_3_2 : value p0321 p1032 0 8 3 (.live [1, 3, 2] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [1, 3, 2] (by decide +kernel)
theorem p0321p1032q0n8d3m12u2 : value p0321 p1032 0 8 3 (.live [2] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [2] (by decide +kernel)
theorem p0321p1032q0n8d3m12u3_2_1 : value p0321 p1032 0 8 3 (.live [3, 2, 1] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [3, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m12u4_2_1 : value p0321 p1032 0 8 3 (.live [4, 2, 1] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [4, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m12u5_2_1 : value p0321 p1032 0 8 3 (.live [5, 2, 1] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [5, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m12u6_2_1 : value p0321 p1032 0 8 3 (.live [6, 2, 1] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [6, 2, 1] (by decide +kernel)
theorem p0321p1032q0n8d3m12u7_2_1 : value p0321 p1032 0 8 3 (.live [7, 2, 1] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [7, 2, 1] (by decide +kernel)
theorem p0321p1032q0n7d4m14u2_1 : value p0321 p1032 0 7 4 (.live [2, 1] 14) = 0 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 2] 12), (.live [1, 3, 2] 12), (.live [2] 12), (.live [3, 2, 1] 12), (.live [4, 2, 1] 12), (.live [5, 2, 1] 12), (.live [6, 2, 1] 12), (.live [7, 2, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0_3_2 (join4 p0321p1032q0n8d3m12u1_3_2 (join4 p0321p1032q0n8d3m12u2 (join4 p0321p1032q0n8d3m12u3_2_1 (join4 p0321p1032q0n8d3m12u4_2_1 (join4 p0321p1032q0n8d3m12u5_2_1 (join4 p0321p1032q0n8d3m12u6_2_1 (join4 p0321p1032q0n8d3m12u7_2_1 doneSum4))))))))
theorem p0321p1032q0n6d5m7u1_3_2 : value p0321 p1032 0 6 5 (.live [1, 3, 2] 7) = 47520 := by
  refine node p0321 p1032 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 p0321p1032q0n7d4m14u2_1 (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u2 : value p0321 p1032 0 6 5 (.live [2] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n8d3m12u0 : value p0321 p1032 0 8 3 (.live [0] 12) = 0 :=
  forced_value p0321 p1032 0 8 3 12 [0] (by decide +kernel)
theorem p0321p1032q0n9d2m11u0_2_1 : value p0321 p1032 0 9 2 (.live [0, 2, 1] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1_0 (join4 p0321p1032q0n10d1m7u2_0 (join4 p0321p1032q0n10d1m7u3_0 (join4 p0321p1032q0n10d1m7u4_0 (join4 p0321p1032q0n10d1m7u5_0 (join4 p0321p1032q0n10d1m7u6_0 (join4 p0321p1032q0n10d1m7u7_0 (join4 p0321p1032q0n10d1m7u8_0 (join4 p0321p1032q0n10d1m7u9_0 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u1 : value p0321 p1032 0 9 2 (.live [1] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2_1 (join4 p0321p1032q0n10d1m7u3_1 (join4 p0321p1032q0n10d1m7u4_1 (join4 p0321p1032q0n10d1m7u5_1 (join4 p0321p1032q0n10d1m7u6_1 (join4 p0321p1032q0n10d1m7u7_1 (join4 p0321p1032q0n10d1m7u8_1 (join4 p0321p1032q0n10d1m7u9_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_3_2 : value p0321 p1032 0 10 1 (.live [0, 3, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u2_1_0 : value p0321 p1032 0 9 2 (.live [2, 1, 0] 11) = 93 := by
  refine node p0321 p1032 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7), (.live [6, 2, 1] 7), (.live [7, 2, 1] 7), (.live [8, 2, 1] 7), (.live [9, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_3_2 (join4 p0321p1032q0n10d1m7u1_3_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3_2_1 (join4 p0321p1032q0n10d1m7u4_2_1 (join4 p0321p1032q0n10d1m7u5_2_1 (join4 p0321p1032q0n10d1m7u6_2_1 (join4 p0321p1032q0n10d1m7u7_2_1 (join4 p0321p1032q0n10d1m7u8_2_1 (join4 p0321p1032q0n10d1m7u9_2_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_4_2 : value p0321 p1032 0 10 1 (.live [0, 4, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u3_1_0 : value p0321 p1032 0 9 2 (.live [3, 1, 0] 11) = 95 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7), (.live [6, 3, 1] 7), (.live [7, 3, 1] 7), (.live [8, 3, 1] 7), (.live [9, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_4_2 (join4 p0321p1032q0n10d1m7u1_4_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4_3_1 (join4 p0321p1032q0n10d1m7u5_3_1 (join4 p0321p1032q0n10d1m7u6_3_1 (join4 p0321p1032q0n10d1m7u7_3_1 (join4 p0321p1032q0n10d1m7u8_3_1 (join4 p0321p1032q0n10d1m7u9_3_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_5_2 : value p0321 p1032 0 10 1 (.live [0, 5, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u4_1_0 : value p0321 p1032 0 9 2 (.live [4, 1, 0] 11) = 97 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 1] 7), (.live [6, 4, 1] 7), (.live [7, 4, 1] 7), (.live [8, 4, 1] 7), (.live [9, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_5_2 (join4 p0321p1032q0n10d1m7u1_5_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5_4_1 (join4 p0321p1032q0n10d1m7u6_4_1 (join4 p0321p1032q0n10d1m7u7_4_1 (join4 p0321p1032q0n10d1m7u8_4_1 (join4 p0321p1032q0n10d1m7u9_4_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_6_2 : value p0321 p1032 0 10 1 (.live [0, 6, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u5_1_0 : value p0321 p1032 0 9 2 (.live [5, 1, 0] 11) = 99 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 2] 7), (.live [1, 6, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6, 5, 1] 7), (.live [7, 5, 1] 7), (.live [8, 5, 1] 7), (.live [9, 5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_6_2 (join4 p0321p1032q0n10d1m7u1_6_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6_5_1 (join4 p0321p1032q0n10d1m7u7_5_1 (join4 p0321p1032q0n10d1m7u8_5_1 (join4 p0321p1032q0n10d1m7u9_5_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_7_2 : value p0321 p1032 0 10 1 (.live [0, 7, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u6_1_0 : value p0321 p1032 0 9 2 (.live [6, 1, 0] 11) = 101 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 2] 7), (.live [1, 7, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7, 6, 1] 7), (.live [8, 6, 1] 7), (.live [9, 6, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_7_2 (join4 p0321p1032q0n10d1m7u1_7_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7_6_1 (join4 p0321p1032q0n10d1m7u8_6_1 (join4 p0321p1032q0n10d1m7u9_6_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_8_2 : value p0321 p1032 0 10 1 (.live [0, 8, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u7_1_0 : value p0321 p1032 0 9 2 (.live [7, 1, 0] 11) = 103 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 2] 7), (.live [1, 8, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8, 7, 1] 7), (.live [9, 7, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_8_2 (join4 p0321p1032q0n10d1m7u1_8_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8_7_1 (join4 p0321p1032q0n10d1m7u9_7_1 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_9_2 : value p0321 p1032 0 10 1 (.live [0, 9, 2] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u8_1_0 : value p0321 p1032 0 9 2 (.live [8, 1, 0] 11) = 105 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 2] 7), (.live [1, 9, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8] 7), (.live [9, 8, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_9_2 (join4 p0321p1032q0n10d1m7u1_9_2 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8 (join4 p0321p1032q0n10d1m7u9_8_1 doneSum4))))))))))
theorem p0321p1032q0n8d3m13u1_0 : value p0321 p1032 0 8 3 (.live [1, 0] 13) = 913 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 11), (.live [1] 11), (.live [2, 1, 0] 11), (.live [3, 1, 0] 11), (.live [4, 1, 0] 11), (.live [5, 1, 0] 11), (.live [6, 1, 0] 11), (.live [7, 1, 0] 11), (.live [8, 1, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m11u0_2_1 (join4 p0321p1032q0n9d2m11u1 (join4 p0321p1032q0n9d2m11u2_1_0 (join4 p0321p1032q0n9d2m11u3_1_0 (join4 p0321p1032q0n9d2m11u4_1_0 (join4 p0321p1032q0n9d2m11u5_1_0 (join4 p0321p1032q0n9d2m11u6_1_0 (join4 p0321p1032q0n9d2m11u7_1_0 (join4 p0321p1032q0n9d2m11u8_1_0 doneSum4)))))))))
theorem p0321p1032q0n9d2m11u0_3_1 : value p0321 p1032 0 9 2 (.live [0, 3, 1] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1_0 (join4 p0321p1032q0n10d1m7u2_0 (join4 p0321p1032q0n10d1m7u3_0 (join4 p0321p1032q0n10d1m7u4_0 (join4 p0321p1032q0n10d1m7u5_0 (join4 p0321p1032q0n10d1m7u6_0 (join4 p0321p1032q0n10d1m7u7_0 (join4 p0321p1032q0n10d1m7u8_0 (join4 p0321p1032q0n10d1m7u9_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u3_2 : value p0321 p1032 0 10 1 (.live [3, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u4_2 : value p0321 p1032 0 10 1 (.live [4, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_2 : value p0321 p1032 0 10 1 (.live [5, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u6_2 : value p0321 p1032 0 10 1 (.live [6, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_2 : value p0321 p1032 0 10 1 (.live [7, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_2 : value p0321 p1032 0 10 1 (.live [8, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_2 : value p0321 p1032 0 10 1 (.live [9, 2] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u2 : value p0321 p1032 0 9 2 (.live [2] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3_2 (join4 p0321p1032q0n10d1m7u4_2 (join4 p0321p1032q0n10d1m7u5_2 (join4 p0321p1032q0n10d1m7u6_2 (join4 p0321p1032q0n10d1m7u7_2 (join4 p0321p1032q0n10d1m7u8_2 (join4 p0321p1032q0n10d1m7u9_2 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_4_3 : value p0321 p1032 0 10 1 (.live [0, 4, 3] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u1_4_3 : value p0321 p1032 0 10 1 (.live [1, 4, 3] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u2_4_3 : value p0321 p1032 0 10 1 (.live [2, 4, 3] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u4_3_2 : value p0321 p1032 0 10 1 (.live [4, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_3_2 : value p0321 p1032 0 10 1 (.live [5, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u6_3_2 : value p0321 p1032 0 10 1 (.live [6, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_3_2 : value p0321 p1032 0 10 1 (.live [7, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_3_2 : value p0321 p1032 0 10 1 (.live [8, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_3_2 : value p0321 p1032 0 10 1 (.live [9, 3, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u3_2_0 : value p0321 p1032 0 9 2 (.live [3, 2, 0] 11) = 86 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 3] 7), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3] 7), (.live [4, 3, 2] 7), (.live [5, 3, 2] 7), (.live [6, 3, 2] 7), (.live [7, 3, 2] 7), (.live [8, 3, 2] 7), (.live [9, 3, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_4_3 (join4 p0321p1032q0n10d1m7u1_4_3 (join4 p0321p1032q0n10d1m7u2_4_3 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4_3_2 (join4 p0321p1032q0n10d1m7u5_3_2 (join4 p0321p1032q0n10d1m7u6_3_2 (join4 p0321p1032q0n10d1m7u7_3_2 (join4 p0321p1032q0n10d1m7u8_3_2 (join4 p0321p1032q0n10d1m7u9_3_2 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_5_3 : value p0321 p1032 0 10 1 (.live [0, 5, 3] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u1_5_3 : value p0321 p1032 0 10 1 (.live [1, 5, 3] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u2_5_3 : value p0321 p1032 0 10 1 (.live [2, 5, 3] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_4_2 : value p0321 p1032 0 10 1 (.live [5, 4, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u6_4_2 : value p0321 p1032 0 10 1 (.live [6, 4, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_4_2 : value p0321 p1032 0 10 1 (.live [7, 4, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_4_2 : value p0321 p1032 0 10 1 (.live [8, 4, 2] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_4_2 : value p0321 p1032 0 10 1 (.live [9, 4, 2] 7) = 8 := by
  decide +kernel
end Races.Cert
