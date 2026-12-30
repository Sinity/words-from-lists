import Races30.History0321Part7
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p2031q1n8d1m8u6 : value p0321 p2031 1 8 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_6_2 : value p0321 p2031 1 8 1 (.live [7, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u6_2_0 : value p0321 p2031 1 7 2 (.live [6, 2, 0] 12) = 20 := by
  refine node p0321 p2031 (states := [(.live [0, 7, 3] 9), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_7_3 (join4 p0321p2031q1n8d1m8u1_7_3 (join4 p0321p2031q1n8d1m8u2_7_3 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6 (join4 p0321p2031q1n8d1m8u7_6_2 doneSum4))))))))
theorem p0321p2031q1n6d3m6u2_0 : value p0321 p2031 1 6 3 (.live [2, 0] 6) = 104 := by
  refine node p0321 p2031 (states := [(.live [0, 3, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3, 2, 0] 12), (.live [4, 2, 0] 12), (.live [5, 2, 0] 12), (.live [6, 2, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n7d2m12u0_3_1 (join4 p0321p2031q1n7d2m12u1 (join4 p0321p2031q1n7d2m12u2 (join4 p0321p2031q1n7d2m12u3_2_0 (join4 p0321p2031q1n7d2m12u4_2_0 (join4 p0321p2031q1n7d2m12u5_2_0 (join4 p0321p2031q1n7d2m12u6_2_0 doneSum4)))))))
theorem p0321p2031q1n8d1m9u4_0 : value p0321 p2031 1 8 1 (.live [4, 0] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [4, 0] (by decide +kernel)
theorem p0321p2031q1n7d2m12u0_4_1 : value p0321 p2031 1 7 2 (.live [0, 4, 1] 12) = 27 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1_0 (join4 p0321p2031q1n8d1m9u2_0 (join4 p0321p2031q1n8d1m9u3_0 (join4 p0321p2031q1n8d1m9u4_0 (join4 p0321p2031q1n8d1m8u5_0 (join4 p0321p2031q1n8d1m8u6_0 (join4 p0321p2031q1n8d1m8u7_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u4_3 : value p0321 p2031 1 8 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_3 : value p0321 p2031 1 8 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_3 : value p0321 p2031 1 8 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_3 : value p0321 p2031 1 8 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u3 : value p0321 p2031 1 7 2 (.live [3] 12) = 0 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4_3 (join4 p0321p2031q1n8d1m8u5_3 (join4 p0321p2031q1n8d1m8u6_3 (join4 p0321p2031q1n8d1m8u7_3 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_5_4 : value p0321 p2031 1 8 1 (.live [0, 5, 4] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 5, 4] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_5_4 : value p0321 p2031 1 8 1 (.live [1, 5, 4] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_5_4 : value p0321 p2031 1 8 1 (.live [2, 5, 4] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_5_4 : value p0321 p2031 1 8 1 (.live [3, 5, 4] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_4_3 : value p0321 p2031 1 8 1 (.live [5, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_4_3 : value p0321 p2031 1 8 1 (.live [6, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_4_3 : value p0321 p2031 1 8 1 (.live [7, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u4_3_0 : value p0321 p2031 1 7 2 (.live [4, 3, 0] 12) = 24 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 4] 9), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 8), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_5_4 (join4 p0321p2031q1n8d1m8u1_5_4 (join4 p0321p2031q1n8d1m8u2_5_4 (join4 p0321p2031q1n8d1m8u3_5_4 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5_4_3 (join4 p0321p2031q1n8d1m8u6_4_3 (join4 p0321p2031q1n8d1m8u7_4_3 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_6_4 : value p0321 p2031 1 8 1 (.live [0, 6, 4] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 6, 4] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_6_4 : value p0321 p2031 1 8 1 (.live [1, 6, 4] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_6_4 : value p0321 p2031 1 8 1 (.live [2, 6, 4] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_6_4 : value p0321 p2031 1 8 1 (.live [3, 6, 4] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_5_3 : value p0321 p2031 1 8 1 (.live [6, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_5_3 : value p0321 p2031 1 8 1 (.live [7, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u5_3_0 : value p0321 p2031 1 7 2 (.live [5, 3, 0] 12) = 23 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 4] 9), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_6_4 (join4 p0321p2031q1n8d1m8u1_6_4 (join4 p0321p2031q1n8d1m8u2_6_4 (join4 p0321p2031q1n8d1m8u3_6_4 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6_5_3 (join4 p0321p2031q1n8d1m8u7_5_3 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_7_4 : value p0321 p2031 1 8 1 (.live [0, 7, 4] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 7, 4] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_7_4 : value p0321 p2031 1 8 1 (.live [1, 7, 4] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_7_4 : value p0321 p2031 1 8 1 (.live [2, 7, 4] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_7_4 : value p0321 p2031 1 8 1 (.live [3, 7, 4] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_6_3 : value p0321 p2031 1 8 1 (.live [7, 6, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u6_3_0 : value p0321 p2031 1 7 2 (.live [6, 3, 0] 12) = 22 := by
  refine node p0321 p2031 (states := [(.live [0, 7, 4] 9), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_7_4 (join4 p0321p2031q1n8d1m8u1_7_4 (join4 p0321p2031q1n8d1m8u2_7_4 (join4 p0321p2031q1n8d1m8u3_7_4 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6 (join4 p0321p2031q1n8d1m8u7_6_3 doneSum4))))))))
theorem p0321p2031q1n6d3m6u3_0 : value p0321 p2031 1 6 3 (.live [3, 0] 6) = 96 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4, 3, 0] 12), (.live [5, 3, 0] 12), (.live [6, 3, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n7d2m12u0_4_1 (join4 p0321p2031q1n7d2m12u1 (join4 p0321p2031q1n7d2m12u2 (join4 p0321p2031q1n7d2m12u3 (join4 p0321p2031q1n7d2m12u4_3_0 (join4 p0321p2031q1n7d2m12u5_3_0 (join4 p0321p2031q1n7d2m12u6_3_0 doneSum4)))))))
theorem p0321p2031q1n6d3m7u4_0 : value p0321 p2031 1 6 3 (.live [4, 0] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [4, 0] (by decide +kernel)
theorem p0321p2031q1n6d3m7u5_0 : value p0321 p2031 1 6 3 (.live [5, 0] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [5, 0] (by decide +kernel)
theorem p0321p2031q1n5d4m3u0_3_1 : value p0321 p2031 1 5 4 (.live [0, 3, 1] 3) = 2216 := by
  refine node p0321 p2031 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n6d3m7u0 (join4 p0321p2031q1n6d3m7u1_0 (join4 p0321p2031q1n6d3m6u2_0 (join4 p0321p2031q1n6d3m6u3_0 (join4 p0321p2031q1n6d3m7u4_0 (join4 p0321p2031q1n6d3m7u5_0 doneSum4))))))
theorem p0321p2031q1n6d3m7u1 : value p0321 p2031 1 6 3 (.live [1] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [1] (by decide +kernel)
theorem p0321p2031q1n6d3m7u2_1 : value p0321 p2031 1 6 3 (.live [2, 1] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [2, 1] (by decide +kernel)
theorem p0321p2031q1n6d3m7u3_1 : value p0321 p2031 1 6 3 (.live [3, 1] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [3, 1] (by decide +kernel)
theorem p0321p2031q1n6d3m7u4_1 : value p0321 p2031 1 6 3 (.live [4, 1] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [4, 1] (by decide +kernel)
theorem p0321p2031q1n6d3m7u5_1 : value p0321 p2031 1 6 3 (.live [5, 1] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [5, 1] (by decide +kernel)
theorem p0321p2031q1n5d4m3u1 : value p0321 p2031 1 5 4 (.live [1] 3) = 3024 := by
  refine node p0321 p2031 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n6d3m7u0 (join4 p0321p2031q1n6d3m7u1 (join4 p0321p2031q1n6d3m7u2_1 (join4 p0321p2031q1n6d3m7u3_1 (join4 p0321p2031q1n6d3m7u4_1 (join4 p0321p2031q1n6d3m7u5_1 doneSum4))))))
theorem p0321p2031q1n6d3m7u2 : value p0321 p2031 1 6 3 (.live [2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [2] (by decide +kernel)
theorem p0321p2031q1n6d3m7u3_2 : value p0321 p2031 1 6 3 (.live [3, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [3, 2] (by decide +kernel)
theorem p0321p2031q1n6d3m7u4_2 : value p0321 p2031 1 6 3 (.live [4, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [4, 2] (by decide +kernel)
theorem p0321p2031q1n6d3m7u5_2 : value p0321 p2031 1 6 3 (.live [5, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [5, 2] (by decide +kernel)
theorem p0321p2031q1n5d4m3u2 : value p0321 p2031 1 5 4 (.live [2] 3) = 3024 := by
  refine node p0321 p2031 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n6d3m7u0 (join4 p0321p2031q1n6d3m7u1 (join4 p0321p2031q1n6d3m7u2 (join4 p0321p2031q1n6d3m7u3_2 (join4 p0321p2031q1n6d3m7u4_2 (join4 p0321p2031q1n6d3m7u5_2 doneSum4))))))
theorem p0321p2031q1n8d1m8u2_0 : value p0321 p2031 1 8 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_0 : value p0321 p2031 1 8 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u0 : value p0321 p2031 1 7 2 (.live [0] 12) = 0 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1_0 (join4 p0321p2031q1n8d1m8u2_0 (join4 p0321p2031q1n8d1m8u3_0 (join4 p0321p2031q1n8d1m8u4_0 (join4 p0321p2031q1n8d1m8u5_0 (join4 p0321p2031q1n8d1m8u6_0 (join4 p0321p2031q1n8d1m8u7_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_2_1 : value p0321 p2031 1 8 1 (.live [0, 2, 1] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_1_0 : value p0321 p2031 1 8 1 (.live [2, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_1_0 : value p0321 p2031 1 8 1 (.live [3, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_1_0 : value p0321 p2031 1 8 1 (.live [4, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_1_0 : value p0321 p2031 1 8 1 (.live [5, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_1_0 : value p0321 p2031 1 8 1 (.live [6, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_1_0 : value p0321 p2031 1 8 1 (.live [7, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u1_0 : value p0321 p2031 1 7 2 (.live [1, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8), (.live [7, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_2_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2_1_0 (join4 p0321p2031q1n8d1m8u3_1_0 (join4 p0321p2031q1n8d1m8u4_1_0 (join4 p0321p2031q1n8d1m8u5_1_0 (join4 p0321p2031q1n8d1m8u6_1_0 (join4 p0321p2031q1n8d1m8u7_1_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_3_1 : value p0321 p2031 1 8 1 (.live [0, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_2_0 : value p0321 p2031 1 8 1 (.live [3, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_2_0 : value p0321 p2031 1 8 1 (.live [4, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_2_0 : value p0321 p2031 1 8 1 (.live [5, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_2_0 : value p0321 p2031 1 8 1 (.live [6, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_2_0 : value p0321 p2031 1 8 1 (.live [7, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u2_0 : value p0321 p2031 1 7 2 (.live [2, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8), (.live [7, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_3_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3_2_0 (join4 p0321p2031q1n8d1m8u4_2_0 (join4 p0321p2031q1n8d1m8u5_2_0 (join4 p0321p2031q1n8d1m8u6_2_0 (join4 p0321p2031q1n8d1m8u7_2_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_4_1 : value p0321 p2031 1 8 1 (.live [0, 4, 1] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_3_0 : value p0321 p2031 1 8 1 (.live [4, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_3_0 : value p0321 p2031 1 8 1 (.live [5, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_3_0 : value p0321 p2031 1 8 1 (.live [6, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_3_0 : value p0321 p2031 1 8 1 (.live [7, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u3_0 : value p0321 p2031 1 7 2 (.live [3, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8), (.live [7, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_4_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4_3_0 (join4 p0321p2031q1n8d1m8u5_3_0 (join4 p0321p2031q1n8d1m8u6_3_0 (join4 p0321p2031q1n8d1m8u7_3_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_5_1 : value p0321 p2031 1 8 1 (.live [0, 5, 1] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_4_0 : value p0321 p2031 1 8 1 (.live [5, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_4_0 : value p0321 p2031 1 8 1 (.live [6, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_4_0 : value p0321 p2031 1 8 1 (.live [7, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u4_0 : value p0321 p2031 1 7 2 (.live [4, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8), (.live [7, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_5_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5_4_0 (join4 p0321p2031q1n8d1m8u6_4_0 (join4 p0321p2031q1n8d1m8u7_4_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_6_1 : value p0321 p2031 1 8 1 (.live [0, 6, 1] 8) = 5 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_5_0 : value p0321 p2031 1 8 1 (.live [6, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_5_0 : value p0321 p2031 1 8 1 (.live [7, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u5_0 : value p0321 p2031 1 7 2 (.live [5, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_6_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6_5_0 (join4 p0321p2031q1n8d1m8u7_5_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u0_7_1 : value p0321 p2031 1 8 1 (.live [0, 7, 1] 8) = 6 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_6_0 : value p0321 p2031 1 8 1 (.live [7, 6, 0] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u6_0 : value p0321 p2031 1 7 2 (.live [6, 0] 12) = 7 := by
  refine node p0321 p2031 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0_7_1 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6 (join4 p0321p2031q1n8d1m8u7_6_0 doneSum4))))))))
theorem p0321p2031q1n6d3m6u0_4_3 : value p0321 p2031 1 6 3 (.live [0, 4, 3] 6) = 42 := by
  refine node p0321 p2031 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n7d2m12u0 (join4 p0321p2031q1n7d2m12u1_0 (join4 p0321p2031q1n7d2m12u2_0 (join4 p0321p2031q1n7d2m12u3_0 (join4 p0321p2031q1n7d2m12u4_0 (join4 p0321p2031q1n7d2m12u5_0 (join4 p0321p2031q1n7d2m12u6_0 doneSum4)))))))
theorem p0321p2031q1n6d3m7u1_4_3 : value p0321 p2031 1 6 3 (.live [1, 4, 3] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [1, 4, 3] (by decide +kernel)
theorem p0321p2031q1n6d3m7u2_4_3 : value p0321 p2031 1 6 3 (.live [2, 4, 3] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [2, 4, 3] (by decide +kernel)
theorem p0321p2031q1n6d3m7u3 : value p0321 p2031 1 6 3 (.live [3] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [3] (by decide +kernel)
theorem p0321p2031q1n6d3m7u4_3_2 : value p0321 p2031 1 6 3 (.live [4, 3, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [4, 3, 2] (by decide +kernel)
theorem p0321p2031q1n6d3m7u5_3_2 : value p0321 p2031 1 6 3 (.live [5, 3, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [5, 3, 2] (by decide +kernel)
theorem p0321p2031q1n5d4m3u3_2_0 : value p0321 p2031 1 5 4 (.live [3, 2, 0] 3) = 2562 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 3] 6), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3] 7), (.live [4, 3, 2] 7), (.live [5, 3, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n6d3m6u0_4_3 (join4 p0321p2031q1n6d3m7u1_4_3 (join4 p0321p2031q1n6d3m7u2_4_3 (join4 p0321p2031q1n6d3m7u3 (join4 p0321p2031q1n6d3m7u4_3_2 (join4 p0321p2031q1n6d3m7u5_3_2 doneSum4))))))
theorem p0321p2031q1n6d3m6u0_5_3 : value p0321 p2031 1 6 3 (.live [0, 5, 3] 6) = 42 := by
  refine node p0321 p2031 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n7d2m12u0 (join4 p0321p2031q1n7d2m12u1_0 (join4 p0321p2031q1n7d2m12u2_0 (join4 p0321p2031q1n7d2m12u3_0 (join4 p0321p2031q1n7d2m12u4_0 (join4 p0321p2031q1n7d2m12u5_0 (join4 p0321p2031q1n7d2m12u6_0 doneSum4)))))))
theorem p0321p2031q1n6d3m7u1_5_3 : value p0321 p2031 1 6 3 (.live [1, 5, 3] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [1, 5, 3] (by decide +kernel)
theorem p0321p2031q1n6d3m7u2_5_3 : value p0321 p2031 1 6 3 (.live [2, 5, 3] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [2, 5, 3] (by decide +kernel)
theorem p0321p2031q1n6d3m7u4 : value p0321 p2031 1 6 3 (.live [4] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [4] (by decide +kernel)
theorem p0321p2031q1n6d3m7u5_4_2 : value p0321 p2031 1 6 3 (.live [5, 4, 2] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [5, 4, 2] (by decide +kernel)
theorem p0321p2031q1n5d4m3u4_2_0 : value p0321 p2031 1 5 4 (.live [4, 2, 0] 3) = 2562 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 3] 6), (.live [1, 5, 3] 7), (.live [2, 5, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n6d3m6u0_5_3 (join4 p0321p2031q1n6d3m7u1_5_3 (join4 p0321p2031q1n6d3m7u2_5_3 (join4 p0321p2031q1n6d3m7u3 (join4 p0321p2031q1n6d3m7u4 (join4 p0321p2031q1n6d3m7u5_4_2 doneSum4))))))
theorem p0321p2031q1n4d5m1u2_0 : value p0321 p2031 1 4 5 (.live [2, 0] 1) = 13388 := by
  refine node p0321 p2031 (states := [(.live [0, 3, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3, 2, 0] 3), (.live [4, 2, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n5d4m3u0_3_1 (join4 p0321p2031q1n5d4m3u1 (join4 p0321p2031q1n5d4m3u2 (join4 p0321p2031q1n5d4m3u3_2_0 (join4 p0321p2031q1n5d4m3u4_2_0 doneSum4)))))
theorem p0321p2031p2031q1r5 : (dpRun 4 p0321 p2031 p2031 5).2 = 13388 := by
  exact high_end p0321 p2031 p2031 5 (u := [2, 0]) (by decide) (by decide +kernel) p0321p2031q1n4d5m1u2_0
theorem p0321p2031q0n6d3m7u0 : value p0321 p2031 0 6 3 (.live [0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u1_0 : value p0321 p2031 0 6 3 (.live [1, 0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u2_0 : value p0321 p2031 0 6 3 (.live [2, 0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u3_0 : value p0321 p2031 0 6 3 (.live [3, 0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u4_0 : value p0321 p2031 0 6 3 (.live [4, 0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u5_0 : value p0321 p2031 0 6 3 (.live [5, 0] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n5d4m3u0 : value p0321 p2031 0 5 4 (.live [0] 3) = 3024 := by
  refine node p0321 p2031 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n6d3m7u0 (join4 p0321p2031q0n6d3m7u1_0 (join4 p0321p2031q0n6d3m7u2_0 (join4 p0321p2031q0n6d3m7u3_0 (join4 p0321p2031q0n6d3m7u4_0 (join4 p0321p2031q0n6d3m7u5_0 doneSum4))))))
theorem p0321p2031q0n7d2m14u2_0 : value p0321 p2031 0 7 2 (.live [2, 0] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [2, 0] (by decide +kernel)
theorem p0321p2031q0n6d3m7u0_2_1 : value p0321 p2031 0 6 3 (.live [0, 2, 1] 7) = 432 := by
  refine node p0321 p2031 (states := [.full, .full, (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 p0321p2031q0n7d2m14u2_0 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u1 : value p0321 p2031 0 6 3 (.live [1] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_3_2 : value p0321 p2031 0 7 2 (.live [0, 3, 2] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 3, 2] (by decide +kernel)
theorem p0321p2031q0n6d3m7u2_1_0 : value p0321 p2031 0 6 3 (.live [2, 1, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 3, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_3_2 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_4_2 : value p0321 p2031 0 7 2 (.live [0, 4, 2] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 4, 2] (by decide +kernel)
theorem p0321p2031q0n6d3m7u3_1_0 : value p0321 p2031 0 6 3 (.live [3, 1, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_4_2 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_5_2 : value p0321 p2031 0 7 2 (.live [0, 5, 2] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 5, 2] (by decide +kernel)
theorem p0321p2031q0n6d3m7u4_1_0 : value p0321 p2031 0 6 3 (.live [4, 1, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_5_2 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_6_2 : value p0321 p2031 0 7 2 (.live [0, 6, 2] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 6, 2] (by decide +kernel)
theorem p0321p2031q0n6d3m7u5_1_0 : value p0321 p2031 0 6 3 (.live [5, 1, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_6_2 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n5d4m3u1_0 : value p0321 p2031 0 5 4 (.live [1, 0] 3) = 2664 := by
  refine node p0321 p2031 (states := [(.live [0, 2, 1] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n6d3m7u0_2_1 (join4 p0321p2031q0n6d3m7u1 (join4 p0321p2031q0n6d3m7u2_1_0 (join4 p0321p2031q0n6d3m7u3_1_0 (join4 p0321p2031q0n6d3m7u4_1_0 (join4 p0321p2031q0n6d3m7u5_1_0 doneSum4))))))
theorem p0321p2031q0n7d2m14u3_0 : value p0321 p2031 0 7 2 (.live [3, 0] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [3, 0] (by decide +kernel)
theorem p0321p2031q0n6d3m7u0_3_1 : value p0321 p2031 0 6 3 (.live [0, 3, 1] 7) = 360 := by
  refine node p0321 p2031 (states := [.full, .full, (.live [2, 0] 14), (.live [3, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 p0321p2031q0n7d2m14u2_0 (join4 p0321p2031q0n7d2m14u3_0 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u2 : value p0321 p2031 0 6 3 (.live [2] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_4_3 : value p0321 p2031 0 7 2 (.live [0, 4, 3] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 4, 3] (by decide +kernel)
theorem p0321p2031q0n6d3m7u3_2_0 : value p0321 p2031 0 6 3 (.live [3, 2, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_4_3 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_5_3 : value p0321 p2031 0 7 2 (.live [0, 5, 3] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 5, 3] (by decide +kernel)
theorem p0321p2031q0n6d3m7u4_2_0 : value p0321 p2031 0 6 3 (.live [4, 2, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_5_3 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_6_3 : value p0321 p2031 0 7 2 (.live [0, 6, 3] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 6, 3] (by decide +kernel)
theorem p0321p2031q0n6d3m7u5_2_0 : value p0321 p2031 0 6 3 (.live [5, 2, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_6_3 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n5d4m3u2_0 : value p0321 p2031 0 5 4 (.live [2, 0] 3) = 2664 := by
  refine node p0321 p2031 (states := [(.live [0, 3, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n6d3m7u0_3_1 (join4 p0321p2031q0n6d3m7u1 (join4 p0321p2031q0n6d3m7u2 (join4 p0321p2031q0n6d3m7u3_2_0 (join4 p0321p2031q0n6d3m7u4_2_0 (join4 p0321p2031q0n6d3m7u5_2_0 doneSum4))))))
theorem p0321p2031q0n5d4m2u3_0 : value p0321 p2031 0 5 4 (.live [3, 0] 2) = 0 :=
  forced_value p0321 p2031 0 5 4 2 [3, 0] (by decide +kernel)
theorem p0321p2031q0n7d2m14u4_0 : value p0321 p2031 0 7 2 (.live [4, 0] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [4, 0] (by decide +kernel)
theorem p0321p2031q0n7d2m14u5_0 : value p0321 p2031 0 7 2 (.live [5, 0] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [5, 0] (by decide +kernel)
theorem p0321p2031q0n6d3m7u0_5_1 : value p0321 p2031 0 6 3 (.live [0, 5, 1] 7) = 216 := by
  refine node p0321 p2031 (states := [.full, .full, (.live [2, 0] 14), (.live [3, 0] 14), (.live [4, 0] 14), (.live [5, 0] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 p0321p2031q0n7d2m14u2_0 (join4 p0321p2031q0n7d2m14u3_0 (join4 p0321p2031q0n7d2m14u4_0 (join4 p0321p2031q0n7d2m14u5_0 (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u3 : value p0321 p2031 0 6 3 (.live [3] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n6d3m7u4 : value p0321 p2031 0 6 3 (.live [4] 7) = 504 := by
  refine node p0321 p2031 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n7d2m14u0_6_5 : value p0321 p2031 0 7 2 (.live [0, 6, 5] 14) = 0 :=
  forced_value p0321 p2031 0 7 2 14 [0, 6, 5] (by decide +kernel)
theorem p0321p2031q0n6d3m7u5_4_0 : value p0321 p2031 0 6 3 (.live [5, 4, 0] 7) = 432 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n7d2m14u0_6_5 (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) (join4 (full p0321 p2031 0 7 2) doneSum4)))))))
theorem p0321p2031q0n5d4m3u4_0 : value p0321 p2031 0 5 4 (.live [4, 0] 3) = 2664 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n6d3m7u0_5_1 (join4 p0321p2031q0n6d3m7u1 (join4 p0321p2031q0n6d3m7u2 (join4 p0321p2031q0n6d3m7u3 (join4 p0321p2031q0n6d3m7u4 (join4 p0321p2031q0n6d3m7u5_4_0 doneSum4))))))
theorem p0321p2031q0n4d5m1u0_3_2 : value p0321 p2031 0 4 5 (.live [0, 3, 2] 1) = 11016 := by
  refine node p0321 p2031 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 2), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q0n5d4m3u0 (join4 p0321p2031q0n5d4m3u1_0 (join4 p0321p2031q0n5d4m3u2_0 (join4 p0321p2031q0n5d4m2u3_0 (join4 p0321p2031q0n5d4m3u4_0 doneSum4)))))
theorem p0321p2031p0321q0r5 : (dpRun 4 p0321 p2031 p0321 5).1 = 11016 := by
  exact low_end p0321 p2031 p0321 5 (u := [0, 3, 2]) (by decide) (by decide +kernel) p0321p2031q0n4d5m1u0_3_2
theorem beatp0321p2031 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2031 p2031 5).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2031 p0321 5).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2031p2031q1r5 p0321p1032p1032q0r7 p0321p2031p0321q0r5 (by decide)
theorem p0321p2103q1n4d3m1u2_1_0 : value p0321 p2103 1 4 3 (.live [2, 1, 0] 1) = 210 :=
  forced_value p0321 p2103 1 4 3 1 [2, 1, 0] (by decide +kernel)
theorem p0321p2103p2103q1r3 : (dpRun 4 p0321 p2103 p2103 3).2 = 210 := by
  exact high_end p0321 p2103 p2103 3 (u := [2, 1, 0]) (by decide) (by decide +kernel) p0321p2103q1n4d3m1u2_1_0
theorem p0321p2103q0n6d1m7u0_1 : value p0321 p2103 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u1_0_2 : value p0321 p2103 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u2_0 : value p0321 p2103 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u3_0 : value p0321 p2103 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u4_0 : value p0321 p2103 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u5_0 : value p0321 p2103 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n5d2m3u0_1 : value p0321 p2103 0 5 2 (.live [0, 1] 3) = 41 := by
  refine node p0321 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n6d1m7u0_1 (join4 p0321p2103q0n6d1m7u1_0_2 (join4 p0321p2103q0n6d1m7u2_0 (join4 p0321p2103q0n6d1m7u3_0 (join4 p0321p2103q0n6d1m7u4_0 (join4 p0321p2103q0n6d1m7u5_0 doneSum4))))))
theorem p0321p2103q0n6d1m7u0_2 : value p0321 p2103 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u1_2 : value p0321 p2103 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m6u2_1_0 : value p0321 p2103 0 6 1 (.live [2, 1, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [2, 1, 0] (by decide +kernel)
theorem p0321p2103q0n6d1m6u3_1_0 : value p0321 p2103 0 6 1 (.live [3, 1, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [3, 1, 0] (by decide +kernel)
theorem p0321p2103q0n6d1m6u4_1_0 : value p0321 p2103 0 6 1 (.live [4, 1, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [4, 1, 0] (by decide +kernel)
theorem p0321p2103q0n6d1m7u5_1_0 : value p0321 p2103 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2103q0n5d2m3u1_0_4 : value p0321 p2103 0 5 2 (.live [1, 0, 4] 3) = 20 := by
  refine node p0321 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 0] 6), (.live [3, 1, 0] 6), (.live [4, 1, 0] 6), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n6d1m7u0_2 (join4 p0321p2103q0n6d1m7u1_2 (join4 p0321p2103q0n6d1m6u2_1_0 (join4 p0321p2103q0n6d1m6u3_1_0 (join4 p0321p2103q0n6d1m6u4_1_0 (join4 p0321p2103q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p2103q0n6d1m7u0_3 : value p0321 p2103 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u1_3 : value p0321 p2103 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u2_3 : value p0321 p2103 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m6u3_2_0 : value p0321 p2103 0 6 1 (.live [3, 2, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [3, 2, 0] (by decide +kernel)
theorem p0321p2103q0n6d1m6u4_2_0 : value p0321 p2103 0 6 1 (.live [4, 2, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [4, 2, 0] (by decide +kernel)
end Races.Cert
