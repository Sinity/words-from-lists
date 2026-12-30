import Races30.History0321Part5
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1203q1n8d1m8u6_0 : value p0321 p1203 1 8 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_0 : value p0321 p1203 1 8 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u0_3 : value p0321 p1203 1 7 2 (.live [0, 3] 12) = 6 := by
  refine node p0321 p1203 (states := [(.live [0, 1] 8), (.live [1, 0, 4] 8), (.live [2, 0, 4] 8), (.live [3, 0, 4] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_1 (join4 p0321p1203q1n8d1m8u1_0_4 (join4 p0321p1203q1n8d1m8u2_0_4 (join4 p0321p1203q1n8d1m8u3_0_4 (join4 p0321p1203q1n8d1m8u4_0 (join4 p0321p1203q1n8d1m8u5_0 (join4 p0321p1203q1n8d1m8u6_0 (join4 p0321p1203q1n8d1m8u7_0 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_2 : value p0321 p1203 1 8 1 (.live [0, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_2 : value p0321 p1203 1 8 1 (.live [1, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_1_4 : value p0321 p1203 1 8 1 (.live [2, 1, 4] 8) = 1 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_1_4 : value p0321 p1203 1 8 1 (.live [3, 1, 4] 8) = 2 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_1 : value p0321 p1203 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_1 : value p0321 p1203 1 8 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_1 : value p0321 p1203 1 8 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_1 : value p0321 p1203 1 8 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u1_3 : value p0321 p1203 1 7 2 (.live [1, 3] 12) = 3 := by
  refine node p0321 p1203 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 4] 8), (.live [3, 1, 4] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_2 (join4 p0321p1203q1n8d1m8u1_2 (join4 p0321p1203q1n8d1m8u2_1_4 (join4 p0321p1203q1n8d1m8u3_1_4 (join4 p0321p1203q1n8d1m8u4_1 (join4 p0321p1203q1n8d1m8u5_1 (join4 p0321p1203q1n8d1m8u6_1 (join4 p0321p1203q1n8d1m8u7_1 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_3 : value p0321 p1203 1 8 1 (.live [0, 3] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_3 : value p0321 p1203 1 8 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_3 : value p0321 p1203 1 8 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_2_4 : value p0321 p1203 1 8 1 (.live [3, 2, 4] 8) = 1 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_2 : value p0321 p1203 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_2 : value p0321 p1203 1 8 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_2 : value p0321 p1203 1 8 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_2 : value p0321 p1203 1 8 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u2_3 : value p0321 p1203 1 7 2 (.live [2, 3] 12) = 1 := by
  refine node p0321 p1203 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 4] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_3 (join4 p0321p1203q1n8d1m8u1_3 (join4 p0321p1203q1n8d1m8u2_3 (join4 p0321p1203q1n8d1m8u3_2_4 (join4 p0321p1203q1n8d1m8u4_2 (join4 p0321p1203q1n8d1m8u5_2 (join4 p0321p1203q1n8d1m8u6_2 (join4 p0321p1203q1n8d1m8u7_2 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_4 : value p0321 p1203 1 8 1 (.live [0, 4] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_4 : value p0321 p1203 1 8 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_4 : value p0321 p1203 1 8 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m9u3_4 : value p0321 p1203 1 8 1 (.live [3, 4] 9) = 9 :=
  forced_value p0321 p1203 1 8 1 9 [3, 4] (by decide +kernel)
theorem p0321p1203q1n8d1m8u4_3_2 : value p0321 p1203 1 8 1 (.live [4, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_3_2 : value p0321 p1203 1 8 1 (.live [5, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_3_2 : value p0321 p1203 1 8 1 (.live [6, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_3_2 : value p0321 p1203 1 8 1 (.live [7, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u3_2_4 : value p0321 p1203 1 7 2 (.live [3, 2, 4] 12) = 21 := by
  refine node p0321 p1203 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 9), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_4 (join4 p0321p1203q1n8d1m8u1_4 (join4 p0321p1203q1n8d1m8u2_4 (join4 p0321p1203q1n8d1m9u3_4 (join4 p0321p1203q1n8d1m8u4_3_2 (join4 p0321p1203q1n8d1m8u5_3_2 (join4 p0321p1203q1n8d1m8u6_3_2 (join4 p0321p1203q1n8d1m8u7_3_2 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_5 : value p0321 p1203 1 8 1 (.live [0, 5] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_5 : value p0321 p1203 1 8 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_5 : value p0321 p1203 1 8 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_5 : value p0321 p1203 1 8 1 (.live [3, 5] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_5 : value p0321 p1203 1 8 1 (.live [4, 5] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_4_2 : value p0321 p1203 1 8 1 (.live [5, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_4_2 : value p0321 p1203 1 8 1 (.live [6, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_4_2 : value p0321 p1203 1 8 1 (.live [7, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u4_2 : value p0321 p1203 1 7 2 (.live [4, 2] 12) = 9 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_5 (join4 p0321p1203q1n8d1m8u1_5 (join4 p0321p1203q1n8d1m8u2_5 (join4 p0321p1203q1n8d1m8u3_5 (join4 p0321p1203q1n8d1m8u4_5 (join4 p0321p1203q1n8d1m8u5_4_2 (join4 p0321p1203q1n8d1m8u6_4_2 (join4 p0321p1203q1n8d1m8u7_4_2 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_6 : value p0321 p1203 1 8 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_6 : value p0321 p1203 1 8 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_6 : value p0321 p1203 1 8 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_6 : value p0321 p1203 1 8 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_6 : value p0321 p1203 1 8 1 (.live [4, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_6 : value p0321 p1203 1 8 1 (.live [5, 6] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_5_2 : value p0321 p1203 1 8 1 (.live [6, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_5_2 : value p0321 p1203 1 8 1 (.live [7, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u5_2 : value p0321 p1203 1 7 2 (.live [5, 2] 12) = 6 := by
  refine node p0321 p1203 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_6 (join4 p0321p1203q1n8d1m8u1_6 (join4 p0321p1203q1n8d1m8u2_6 (join4 p0321p1203q1n8d1m8u3_6 (join4 p0321p1203q1n8d1m8u4_6 (join4 p0321p1203q1n8d1m8u5_6 (join4 p0321p1203q1n8d1m8u6_5_2 (join4 p0321p1203q1n8d1m8u7_5_2 doneSum4))))))))
theorem p0321p1203q1n8d1m8u0_7 : value p0321 p1203 1 8 1 (.live [0, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_7 : value p0321 p1203 1 8 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_7 : value p0321 p1203 1 8 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_7 : value p0321 p1203 1 8 1 (.live [3, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_7 : value p0321 p1203 1 8 1 (.live [4, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_7 : value p0321 p1203 1 8 1 (.live [5, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u6_7 : value p0321 p1203 1 8 1 (.live [6, 7] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u7_6_2 : value p0321 p1203 1 8 1 (.live [7, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n7d2m12u6_2 : value p0321 p1203 1 7 2 (.live [6, 2] 12) = 3 := by
  refine node p0321 p1203 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n8d1m8u0_7 (join4 p0321p1203q1n8d1m8u1_7 (join4 p0321p1203q1n8d1m8u2_7 (join4 p0321p1203q1n8d1m8u3_7 (join4 p0321p1203q1n8d1m8u4_7 (join4 p0321p1203q1n8d1m8u5_7 (join4 p0321p1203q1n8d1m8u6_7 (join4 p0321p1203q1n8d1m8u7_6_2 doneSum4))))))))
theorem p0321p1203q1n6d3m6u2_3 : value p0321 p1203 1 6 3 (.live [2, 3] 6) = 49 := by
  refine node p0321 p1203 (states := [(.live [0, 3] 12), (.live [1, 3] 12), (.live [2, 3] 12), (.live [3, 2, 4] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n7d2m12u0_3 (join4 p0321p1203q1n7d2m12u1_3 (join4 p0321p1203q1n7d2m12u2_3 (join4 p0321p1203q1n7d2m12u3_2_4 (join4 p0321p1203q1n7d2m12u4_2 (join4 p0321p1203q1n7d2m12u5_2 (join4 p0321p1203q1n7d2m12u6_2 doneSum4)))))))
theorem p0321p1203q1n6d3m7u3_2_1 : value p0321 p1203 1 6 3 (.live [3, 2, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [3, 2, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u4_2_1 : value p0321 p1203 1 6 3 (.live [4, 2, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [4, 2, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u5_2_1 : value p0321 p1203 1 6 3 (.live [5, 2, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [5, 2, 1] (by decide +kernel)
theorem p0321p1203q1n5d4m3u2_1_3 : value p0321 p1203 1 5 4 (.live [2, 1, 3] 3) = 2569 := by
  refine node p0321 p1203 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n6d3m7u0_3 (join4 p0321p1203q1n6d3m7u1_3 (join4 p0321p1203q1n6d3m6u2_3 (join4 p0321p1203q1n6d3m7u3_2_1 (join4 p0321p1203q1n6d3m7u4_2_1 (join4 p0321p1203q1n6d3m7u5_2_1 doneSum4))))))
theorem p0321p1203q1n6d3m7u0_4 : value p0321 p1203 1 6 3 (.live [0, 4] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [0, 4] (by decide +kernel)
theorem p0321p1203q1n6d3m7u1_4 : value p0321 p1203 1 6 3 (.live [1, 4] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [1, 4] (by decide +kernel)
theorem p0321p1203q1n6d3m7u2_4 : value p0321 p1203 1 6 3 (.live [2, 4] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [2, 4] (by decide +kernel)
theorem p0321p1203q1n6d3m7u3_4 : value p0321 p1203 1 6 3 (.live [3, 4] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [3, 4] (by decide +kernel)
theorem p0321p1203q1n6d3m7u4_3_1 : value p0321 p1203 1 6 3 (.live [4, 3, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [4, 3, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u5_3_1 : value p0321 p1203 1 6 3 (.live [5, 3, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [5, 3, 1] (by decide +kernel)
theorem p0321p1203q1n5d4m3u3_1 : value p0321 p1203 1 5 4 (.live [3, 1] 3) = 3024 := by
  refine node p0321 p1203 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n6d3m7u0_4 (join4 p0321p1203q1n6d3m7u1_4 (join4 p0321p1203q1n6d3m7u2_4 (join4 p0321p1203q1n6d3m7u3_4 (join4 p0321p1203q1n6d3m7u4_3_1 (join4 p0321p1203q1n6d3m7u5_3_1 doneSum4))))))
theorem p0321p1203q1n6d3m7u0_5 : value p0321 p1203 1 6 3 (.live [0, 5] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [0, 5] (by decide +kernel)
theorem p0321p1203q1n6d3m7u1_5 : value p0321 p1203 1 6 3 (.live [1, 5] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [1, 5] (by decide +kernel)
theorem p0321p1203q1n6d3m7u2_5 : value p0321 p1203 1 6 3 (.live [2, 5] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [2, 5] (by decide +kernel)
theorem p0321p1203q1n6d3m7u3_5 : value p0321 p1203 1 6 3 (.live [3, 5] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [3, 5] (by decide +kernel)
theorem p0321p1203q1n6d3m7u4_5 : value p0321 p1203 1 6 3 (.live [4, 5] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [4, 5] (by decide +kernel)
theorem p0321p1203q1n6d3m7u5_4_1 : value p0321 p1203 1 6 3 (.live [5, 4, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [5, 4, 1] (by decide +kernel)
theorem p0321p1203q1n5d4m3u4_1 : value p0321 p1203 1 5 4 (.live [4, 1] 3) = 3024 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n6d3m7u0_5 (join4 p0321p1203q1n6d3m7u1_5 (join4 p0321p1203q1n6d3m7u2_5 (join4 p0321p1203q1n6d3m7u3_5 (join4 p0321p1203q1n6d3m7u4_5 (join4 p0321p1203q1n6d3m7u5_4_1 doneSum4))))))
theorem p0321p1203q1n4d5m1u1_2 : value p0321 p1203 1 4 5 (.live [1, 2] 1) = 14665 := by
  refine node p0321 p1203 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n5d4m3u0_2 (join4 p0321p1203q1n5d4m3u1_2 (join4 p0321p1203q1n5d4m3u2_1_3 (join4 p0321p1203q1n5d4m3u3_1 (join4 p0321p1203q1n5d4m3u4_1 doneSum4)))))
theorem p0321p1203p1203q1r5 : (dpRun 4 p0321 p1203 p1203 5).2 = 14665 := by
  exact high_end p0321 p1203 p1203 5 (u := [1, 2]) (by decide) (by decide +kernel) p0321p1203q1n4d5m1u1_2
theorem p0321p1203q0n6d3m7u0_1 : value p0321 p1203 0 6 3 (.live [0, 1] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n7d2m14u1_2 : value p0321 p1203 0 7 2 (.live [1, 2] 14) = 0 :=
  forced_value p0321 p1203 0 7 2 14 [1, 2] (by decide +kernel)
theorem p0321p1203q0n6d3m7u1_0_2 : value p0321 p1203 0 6 3 (.live [1, 0, 2] 7) = 432 := by
  refine node p0321 p1203 (states := [.full, (.live [1, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 p0321p1203q0n7d2m14u1_2 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u2_0 : value p0321 p1203 0 6 3 (.live [2, 0] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u3_0 : value p0321 p1203 0 6 3 (.live [3, 0] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u4_0 : value p0321 p1203 0 6 3 (.live [4, 0] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u5_0 : value p0321 p1203 0 6 3 (.live [5, 0] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n5d4m3u0_1 : value p0321 p1203 0 5 4 (.live [0, 1] 3) = 2952 := by
  refine node p0321 p1203 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n6d3m7u0_1 (join4 p0321p1203q0n6d3m7u1_0_2 (join4 p0321p1203q0n6d3m7u2_0 (join4 p0321p1203q0n6d3m7u3_0 (join4 p0321p1203q0n6d3m7u4_0 (join4 p0321p1203q0n6d3m7u5_0 doneSum4))))))
theorem p0321p1203q0n6d3m7u0_2 : value p0321 p1203 0 6 3 (.live [0, 2] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m6u1_2 : value p0321 p1203 0 6 3 (.live [1, 2] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [1, 2] (by decide +kernel)
theorem p0321p1203q0n7d2m14u0_3 : value p0321 p1203 0 7 2 (.live [0, 3] 14) = 0 :=
  forced_value p0321 p1203 0 7 2 14 [0, 3] (by decide +kernel)
theorem p0321p1203q0n6d3m7u2_1_0 : value p0321 p1203 0 6 3 (.live [2, 1, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_3 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n7d2m14u0_4 : value p0321 p1203 0 7 2 (.live [0, 4] 14) = 0 :=
  forced_value p0321 p1203 0 7 2 14 [0, 4] (by decide +kernel)
theorem p0321p1203q0n6d3m7u3_1_0 : value p0321 p1203 0 6 3 (.live [3, 1, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_4 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n7d2m14u0_5 : value p0321 p1203 0 7 2 (.live [0, 5] 14) = 0 :=
  forced_value p0321 p1203 0 7 2 14 [0, 5] (by decide +kernel)
theorem p0321p1203q0n6d3m7u4_1_0 : value p0321 p1203 0 6 3 (.live [4, 1, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_5 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n7d2m14u0_6 : value p0321 p1203 0 7 2 (.live [0, 6] 14) = 0 :=
  forced_value p0321 p1203 0 7 2 14 [0, 6] (by decide +kernel)
theorem p0321p1203q0n6d3m7u5_1_0 : value p0321 p1203 0 6 3 (.live [5, 1, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_6 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n5d4m3u1_0_4 : value p0321 p1203 0 5 4 (.live [1, 0, 4] 3) = 2232 := by
  refine node p0321 p1203 (states := [(.live [0, 2] 7), (.live [1, 2] 6), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n6d3m7u0_2 (join4 p0321p1203q0n6d3m6u1_2 (join4 p0321p1203q0n6d3m7u2_1_0 (join4 p0321p1203q0n6d3m7u3_1_0 (join4 p0321p1203q0n6d3m7u4_1_0 (join4 p0321p1203q0n6d3m7u5_1_0 doneSum4))))))
theorem p0321p1203q0n6d3m7u0_3 : value p0321 p1203 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m6u1_3 : value p0321 p1203 0 6 3 (.live [1, 3] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [1, 3] (by decide +kernel)
theorem p0321p1203q0n6d3m6u2_3 : value p0321 p1203 0 6 3 (.live [2, 3] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [2, 3] (by decide +kernel)
theorem p0321p1203q0n6d3m7u3_2_0 : value p0321 p1203 0 6 3 (.live [3, 2, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_4 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u4_2_0 : value p0321 p1203 0 6 3 (.live [4, 2, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_5 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u5_2_0 : value p0321 p1203 0 6 3 (.live [5, 2, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_6 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n5d4m3u2_0_4 : value p0321 p1203 0 5 4 (.live [2, 0, 4] 3) = 1800 := by
  refine node p0321 p1203 (states := [(.live [0, 3] 7), (.live [1, 3] 6), (.live [2, 3] 6), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n6d3m7u0_3 (join4 p0321p1203q0n6d3m6u1_3 (join4 p0321p1203q0n6d3m6u2_3 (join4 p0321p1203q0n6d3m7u3_2_0 (join4 p0321p1203q0n6d3m7u4_2_0 (join4 p0321p1203q0n6d3m7u5_2_0 doneSum4))))))
theorem p0321p1203q0n6d3m7u0_4 : value p0321 p1203 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m6u1_4 : value p0321 p1203 0 6 3 (.live [1, 4] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [1, 4] (by decide +kernel)
theorem p0321p1203q0n6d3m6u2_4 : value p0321 p1203 0 6 3 (.live [2, 4] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [2, 4] (by decide +kernel)
theorem p0321p1203q0n6d3m6u3_4 : value p0321 p1203 0 6 3 (.live [3, 4] 6) = 0 :=
  forced_value p0321 p1203 0 6 3 6 [3, 4] (by decide +kernel)
theorem p0321p1203q0n6d3m7u4_3_0 : value p0321 p1203 0 6 3 (.live [4, 3, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_5 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u5_3_0 : value p0321 p1203 0 6 3 (.live [5, 3, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_6 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n5d4m3u3_0_4 : value p0321 p1203 0 5 4 (.live [3, 0, 4] 3) = 1368 := by
  refine node p0321 p1203 (states := [(.live [0, 4] 7), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n6d3m7u0_4 (join4 p0321p1203q0n6d3m6u1_4 (join4 p0321p1203q0n6d3m6u2_4 (join4 p0321p1203q0n6d3m6u3_4 (join4 p0321p1203q0n6d3m7u4_3_0 (join4 p0321p1203q0n6d3m7u5_3_0 doneSum4))))))
theorem p0321p1203q0n6d3m7u0_5 : value p0321 p1203 0 6 3 (.live [0, 5] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u1_5 : value p0321 p1203 0 6 3 (.live [1, 5] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u2_5 : value p0321 p1203 0 6 3 (.live [2, 5] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u3_5 : value p0321 p1203 0 6 3 (.live [3, 5] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u4_5 : value p0321 p1203 0 6 3 (.live [4, 5] 7) = 504 := by
  refine node p0321 p1203 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n6d3m7u5_4_0 : value p0321 p1203 0 6 3 (.live [5, 4, 0] 7) = 432 := by
  refine node p0321 p1203 (states := [(.live [0, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n7d2m14u0_6 (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) (join4 (full p0321 p1203 0 7 2) doneSum4)))))))
theorem p0321p1203q0n5d4m3u4_0 : value p0321 p1203 0 5 4 (.live [4, 0] 3) = 2952 := by
  refine node p0321 p1203 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n6d3m7u0_5 (join4 p0321p1203q0n6d3m7u1_5 (join4 p0321p1203q0n6d3m7u2_5 (join4 p0321p1203q0n6d3m7u3_5 (join4 p0321p1203q0n6d3m7u4_5 (join4 p0321p1203q0n6d3m7u5_4_0 doneSum4))))))
theorem p0321p1203q0n4d5m1u0_3 : value p0321 p1203 0 4 5 (.live [0, 3] 1) = 11304 := by
  refine node p0321 p1203 (states := [(.live [0, 1] 3), (.live [1, 0, 4] 3), (.live [2, 0, 4] 3), (.live [3, 0, 4] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q0n5d4m3u0_1 (join4 p0321p1203q0n5d4m3u1_0_4 (join4 p0321p1203q0n5d4m3u2_0_4 (join4 p0321p1203q0n5d4m3u3_0_4 (join4 p0321p1203q0n5d4m3u4_0 doneSum4)))))
theorem p0321p1203p0321q0r5 : (dpRun 4 p0321 p1203 p0321 5).1 = 11304 := by
  exact low_end p0321 p1203 p0321 5 (u := [0, 3]) (by decide) (by decide +kernel) p0321p1203q0n4d5m1u0_3
theorem beatp0321p1203 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p1203 p1203 5).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p1203 p0321 5).1 := by
  exact strict p0321p1032p0321q1r7 p0321p1203p1203q1r5 p0321p1032p1032q0r7 p0321p1203p0321q0r5 (by decide)
theorem p0321p1230q1n4d3m1u1 : value p0321 p1230 1 4 3 (.live [1] 1) = 210 :=
  forced_value p0321 p1230 1 4 3 1 [1] (by decide +kernel)
theorem p0321p1230p1230q1r3 : (dpRun 4 p0321 p1230 p1230 3).2 = 210 := by
  exact high_end p0321 p1230 p1230 3 (u := [1]) (by decide) (by decide +kernel) p0321p1230q1n4d3m1u1
theorem p0321p1230q0n6d1m7u0 : value p0321 p1230 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u1_0 : value p0321 p1230 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u2_0 : value p0321 p1230 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u3_0 : value p0321 p1230 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u4_0 : value p0321 p1230 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u5_0 : value p0321 p1230 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1230q0n5d2m3u0 : value p0321 p1230 0 5 2 (.live [0] 3) = 42 := by
  refine node p0321 p1230 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n6d1m7u0 (join4 p0321p1230q0n6d1m7u1_0 (join4 p0321p1230q0n6d1m7u2_0 (join4 p0321p1230q0n6d1m7u3_0 (join4 p0321p1230q0n6d1m7u4_0 (join4 p0321p1230q0n6d1m7u5_0 doneSum4))))))
theorem p0321p1230q0n6d1m7u1_2_0 : value p0321 p1230 0 6 1 (.live [1, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u2_1_0 : value p0321 p1230 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u3_1_0 : value p0321 p1230 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u4_1_0 : value p0321 p1230 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u5_1_0 : value p0321 p1230 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n5d2m3u1_0 : value p0321 p1230 0 5 2 (.live [1, 0] 3) = 37 := by
  refine node p0321 p1230 (states := [(.live [0] 7), (.live [1, 2, 0] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n6d1m7u0 (join4 p0321p1230q0n6d1m7u1_2_0 (join4 p0321p1230q0n6d1m7u2_1_0 (join4 p0321p1230q0n6d1m7u3_1_0 (join4 p0321p1230q0n6d1m7u4_1_0 (join4 p0321p1230q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p1230q0n6d1m7u1_3_0 : value p0321 p1230 0 6 1 (.live [1, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u2_3_0 : value p0321 p1230 0 6 1 (.live [2, 3, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u3_2_0 : value p0321 p1230 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u4_2_0 : value p0321 p1230 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u5_2_0 : value p0321 p1230 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n5d2m3u2_0 : value p0321 p1230 0 5 2 (.live [2, 0] 3) = 36 := by
  refine node p0321 p1230 (states := [(.live [0] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n6d1m7u0 (join4 p0321p1230q0n6d1m7u1_3_0 (join4 p0321p1230q0n6d1m7u2_3_0 (join4 p0321p1230q0n6d1m7u3_2_0 (join4 p0321p1230q0n6d1m7u4_2_0 (join4 p0321p1230q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p1230q0n6d1m7u1_4_0 : value p0321 p1230 0 6 1 (.live [1, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u2_4_0 : value p0321 p1230 0 6 1 (.live [2, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u3_4_0 : value p0321 p1230 0 6 1 (.live [3, 4, 0] 7) = 4 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u4_3_0 : value p0321 p1230 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u5_3_0 : value p0321 p1230 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n5d2m3u3_0 : value p0321 p1230 0 5 2 (.live [3, 0] 3) = 34 := by
  refine node p0321 p1230 (states := [(.live [0] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n6d1m7u0 (join4 p0321p1230q0n6d1m7u1_4_0 (join4 p0321p1230q0n6d1m7u2_4_0 (join4 p0321p1230q0n6d1m7u3_4_0 (join4 p0321p1230q0n6d1m7u4_3_0 (join4 p0321p1230q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p1230q0n6d1m7u1_5_0 : value p0321 p1230 0 6 1 (.live [1, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u2_5_0 : value p0321 p1230 0 6 1 (.live [2, 5, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u3_5_0 : value p0321 p1230 0 6 1 (.live [3, 5, 0] 7) = 4 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u4_5_0 : value p0321 p1230 0 6 1 (.live [4, 5, 0] 7) = 3 := by
  decide +kernel
theorem p0321p1230q0n6d1m7u5_4_0 : value p0321 p1230 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1230q0n5d2m3u4_0 : value p0321 p1230 0 5 2 (.live [4, 0] 3) = 31 := by
  refine node p0321 p1230 (states := [(.live [0] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n6d1m7u0 (join4 p0321p1230q0n6d1m7u1_5_0 (join4 p0321p1230q0n6d1m7u2_5_0 (join4 p0321p1230q0n6d1m7u3_5_0 (join4 p0321p1230q0n6d1m7u4_5_0 (join4 p0321p1230q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p1230q0n4d3m1u0 : value p0321 p1230 0 4 3 (.live [0] 1) = 180 := by
  refine node p0321 p1230 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1230q0n5d2m3u0 (join4 p0321p1230q0n5d2m3u1_0 (join4 p0321p1230q0n5d2m3u2_0 (join4 p0321p1230q0n5d2m3u3_0 (join4 p0321p1230q0n5d2m3u4_0 doneSum4)))))
theorem p0321p1230p0321q0r3 : (dpRun 4 p0321 p1230 p0321 3).1 = 180 := by
  exact low_end p0321 p1230 p0321 3 (u := [0]) (by decide) (by decide +kernel) p0321p1230q0n4d3m1u0
theorem beatp0321p1230 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p1230 p1230 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p1230 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p1230p1230q1r3 p0321p1032p1032q0r7 p0321p1230p0321q0r3 (by decide)
theorem p0321p1302q1n4d3m1u1_3 : value p0321 p1302 1 4 3 (.live [1, 3] 1) = 210 :=
  forced_value p0321 p1302 1 4 3 1 [1, 3] (by decide +kernel)
theorem p0321p1302p1302q1r3 : (dpRun 4 p0321 p1302 p1302 3).2 = 210 := by
  exact high_end p0321 p1302 p1302 3 (u := [1, 3]) (by decide) (by decide +kernel) p0321p1302q1n4d3m1u1_3
theorem p0321p1302q0n6d1m7u0_1 : value p0321 p1302 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
end Races.Cert
