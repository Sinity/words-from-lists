import Races30.History0321Part10
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p3021q1n9d1m8u3_8_7 : value p0321 p3021 1 9 1 (.live [3, 8, 7] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_8_7 : value p0321 p3021 1 9 1 (.live [4, 8, 7] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_8_7 : value p0321 p3021 1 9 1 (.live [5, 8, 7] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_8_7 : value p0321 p3021 1 9 1 (.live [6, 8, 7] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7 : value p0321 p3021 1 9 1 (.live [7] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_7_6 : value p0321 p3021 1 9 1 (.live [8, 7, 6] 8) = 7 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u7_6_1 : value p0321 p3021 1 8 2 (.live [7, 6, 1] 12) = 32 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 7] 9), (.live [1, 8, 7] 9), (.live [2, 8, 7] 8), (.live [3, 8, 7] 8), (.live [4, 8, 7] 8), (.live [5, 8, 7] 8), (.live [6, 8, 7] 8), (.live [7] 8), (.live [8, 7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m9u0_8_7 (join4 p0321p3021q1n9d1m9u1_8_7 (join4 p0321p3021q1n9d1m8u2_8_7 (join4 p0321p3021q1n9d1m8u3_8_7 (join4 p0321p3021q1n9d1m8u4_8_7 (join4 p0321p3021q1n9d1m8u5_8_7 (join4 p0321p3021q1n9d1m8u6_8_7 (join4 p0321p3021q1n9d1m8u7 (join4 p0321p3021q1n9d1m8u8_7_6 doneSum4)))))))))
theorem p0321p3021q1n7d3m14u6_1 : value p0321 p3021 1 7 3 (.live [6, 1] 14) = 52 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 2] 12), (.live [1, 7, 2] 12), (.live [2] 12), (.live [3] 12), (.live [4] 12), (.live [5] 12), (.live [6] 12), (.live [7, 6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0_7_2 (join4 p0321p3021q1n8d2m12u1_7_2 (join4 p0321p3021q1n8d2m12u2 (join4 p0321p3021q1n8d2m12u3 (join4 p0321p3021q1n8d2m12u4 (join4 p0321p3021q1n8d2m12u5 (join4 p0321p3021q1n8d2m12u6 (join4 p0321p3021q1n8d2m12u7_6_1 doneSum4))))))))
theorem p0321p3021q1n6d4m7u1_5_4 : value p0321 p3021 1 6 4 (.live [1, 5, 4] 7) = 4372 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 p0321p3021q1n7d3m14u6_1 doneSum4)))))))
theorem p0321p3021q1n8d2m12u0_7_3 : value p0321 p3021 1 8 2 (.live [0, 7, 3] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1_0 (join4 p0321p3021q1n9d1m8u2_0 (join4 p0321p3021q1n9d1m8u3_0 (join4 p0321p3021q1n9d1m8u4_0 (join4 p0321p3021q1n9d1m8u5_0 (join4 p0321p3021q1n9d1m8u6_0 (join4 p0321p3021q1n9d1m8u7_0 (join4 p0321p3021q1n9d1m9u8_0 doneSum4)))))))))
theorem p0321p3021q1n8d2m12u1_7_3 : value p0321 p3021 1 8 2 (.live [1, 7, 3] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2_1 (join4 p0321p3021q1n9d1m8u3_1 (join4 p0321p3021q1n9d1m8u4_1 (join4 p0321p3021q1n9d1m8u5_1 (join4 p0321p3021q1n9d1m8u6_1 (join4 p0321p3021q1n9d1m8u7_1 (join4 p0321p3021q1n9d1m9u8_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m9u8_2 : value p0321 p3021 1 9 1 (.live [8, 2] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [8, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m12u2_7_3 : value p0321 p3021 1 8 2 (.live [2, 7, 3] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3_2 (join4 p0321p3021q1n9d1m8u4_2 (join4 p0321p3021q1n9d1m8u5_2 (join4 p0321p3021q1n9d1m8u6_2 (join4 p0321p3021q1n9d1m8u7_2 (join4 p0321p3021q1n9d1m9u8_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m9u2_8_7 : value p0321 p3021 1 9 1 (.live [2, 8, 7] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [2, 8, 7] (by decide +kernel)
theorem p0321p3021q1n8d2m12u7_6_2 : value p0321 p3021 1 8 2 (.live [7, 6, 2] 12) = 41 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 7] 9), (.live [1, 8, 7] 9), (.live [2, 8, 7] 9), (.live [3, 8, 7] 8), (.live [4, 8, 7] 8), (.live [5, 8, 7] 8), (.live [6, 8, 7] 8), (.live [7] 8), (.live [8, 7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m9u0_8_7 (join4 p0321p3021q1n9d1m9u1_8_7 (join4 p0321p3021q1n9d1m9u2_8_7 (join4 p0321p3021q1n9d1m8u3_8_7 (join4 p0321p3021q1n9d1m8u4_8_7 (join4 p0321p3021q1n9d1m8u5_8_7 (join4 p0321p3021q1n9d1m8u6_8_7 (join4 p0321p3021q1n9d1m8u7 (join4 p0321p3021q1n9d1m8u8_7_6 doneSum4)))))))))
theorem p0321p3021q1n7d3m14u6_2 : value p0321 p3021 1 7 3 (.live [6, 2] 14) = 71 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 3] 12), (.live [1, 7, 3] 12), (.live [2, 7, 3] 12), (.live [3] 12), (.live [4] 12), (.live [5] 12), (.live [6] 12), (.live [7, 6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0_7_3 (join4 p0321p3021q1n8d2m12u1_7_3 (join4 p0321p3021q1n8d2m12u2_7_3 (join4 p0321p3021q1n8d2m12u3 (join4 p0321p3021q1n8d2m12u4 (join4 p0321p3021q1n8d2m12u5 (join4 p0321p3021q1n8d2m12u6 (join4 p0321p3021q1n8d2m12u7_6_2 doneSum4))))))))
theorem p0321p3021q1n6d4m7u2_5_4 : value p0321 p3021 1 6 4 (.live [2, 5, 4] 7) = 4391 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 p0321p3021q1n7d3m14u6_2 doneSum4)))))))
theorem p0321p3021q1n8d2m12u0_7_4 : value p0321 p3021 1 8 2 (.live [0, 7, 4] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1_0 (join4 p0321p3021q1n9d1m8u2_0 (join4 p0321p3021q1n9d1m8u3_0 (join4 p0321p3021q1n9d1m8u4_0 (join4 p0321p3021q1n9d1m8u5_0 (join4 p0321p3021q1n9d1m8u6_0 (join4 p0321p3021q1n9d1m8u7_0 (join4 p0321p3021q1n9d1m9u8_0 doneSum4)))))))))
theorem p0321p3021q1n8d2m12u1_7_4 : value p0321 p3021 1 8 2 (.live [1, 7, 4] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2_1 (join4 p0321p3021q1n9d1m8u3_1 (join4 p0321p3021q1n9d1m8u4_1 (join4 p0321p3021q1n9d1m8u5_1 (join4 p0321p3021q1n9d1m8u6_1 (join4 p0321p3021q1n9d1m8u7_1 (join4 p0321p3021q1n9d1m9u8_1 doneSum4)))))))))
theorem p0321p3021q1n8d2m12u2_7_4 : value p0321 p3021 1 8 2 (.live [2, 7, 4] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3_2 (join4 p0321p3021q1n9d1m8u4_2 (join4 p0321p3021q1n9d1m8u5_2 (join4 p0321p3021q1n9d1m8u6_2 (join4 p0321p3021q1n9d1m8u7_2 (join4 p0321p3021q1n9d1m9u8_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m9u8_3 : value p0321 p3021 1 9 1 (.live [8, 3] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [8, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m12u3_7_4 : value p0321 p3021 1 8 2 (.live [3, 7, 4] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4_3 (join4 p0321p3021q1n9d1m8u5_3 (join4 p0321p3021q1n9d1m8u6_3 (join4 p0321p3021q1n9d1m8u7_3 (join4 p0321p3021q1n9d1m9u8_3 doneSum4)))))))))
theorem p0321p3021q1n9d1m9u3_8_7 : value p0321 p3021 1 9 1 (.live [3, 8, 7] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [3, 8, 7] (by decide +kernel)
theorem p0321p3021q1n8d2m12u7_6_3 : value p0321 p3021 1 8 2 (.live [7, 6, 3] 12) = 50 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 7] 9), (.live [1, 8, 7] 9), (.live [2, 8, 7] 9), (.live [3, 8, 7] 9), (.live [4, 8, 7] 8), (.live [5, 8, 7] 8), (.live [6, 8, 7] 8), (.live [7] 8), (.live [8, 7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m9u0_8_7 (join4 p0321p3021q1n9d1m9u1_8_7 (join4 p0321p3021q1n9d1m9u2_8_7 (join4 p0321p3021q1n9d1m9u3_8_7 (join4 p0321p3021q1n9d1m8u4_8_7 (join4 p0321p3021q1n9d1m8u5_8_7 (join4 p0321p3021q1n9d1m8u6_8_7 (join4 p0321p3021q1n9d1m8u7 (join4 p0321p3021q1n9d1m8u8_7_6 doneSum4)))))))))
theorem p0321p3021q1n7d3m14u6_3 : value p0321 p3021 1 7 3 (.live [6, 3] 14) = 90 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 4] 12), (.live [1, 7, 4] 12), (.live [2, 7, 4] 12), (.live [3, 7, 4] 12), (.live [4] 12), (.live [5] 12), (.live [6] 12), (.live [7, 6, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0_7_4 (join4 p0321p3021q1n8d2m12u1_7_4 (join4 p0321p3021q1n8d2m12u2_7_4 (join4 p0321p3021q1n8d2m12u3_7_4 (join4 p0321p3021q1n8d2m12u4 (join4 p0321p3021q1n8d2m12u5 (join4 p0321p3021q1n8d2m12u6 (join4 p0321p3021q1n8d2m12u7_6_3 doneSum4))))))))
theorem p0321p3021q1n6d4m7u3_5_4 : value p0321 p3021 1 6 4 (.live [3, 5, 4] 7) = 4410 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 3] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 p0321p3021q1n7d3m14u6_3 doneSum4)))))))
theorem p0321p3021q1n6d4m7u4 : value p0321 p3021 1 6 4 (.live [4] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n9d1m8u8_0 : value p0321 p3021 1 9 1 (.live [8, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u0 : value p0321 p3021 1 8 2 (.live [0] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1_0 (join4 p0321p3021q1n9d1m8u2_0 (join4 p0321p3021q1n9d1m8u3_0 (join4 p0321p3021q1n9d1m8u4_0 (join4 p0321p3021q1n9d1m8u5_0 (join4 p0321p3021q1n9d1m8u6_0 (join4 p0321p3021q1n9d1m8u7_0 (join4 p0321p3021q1n9d1m8u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_2_1 : value p0321 p3021 1 9 1 (.live [0, 2, 1] 8) = 7 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_1_0 : value p0321 p3021 1 9 1 (.live [2, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_1_0 : value p0321 p3021 1 9 1 (.live [3, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_1_0 : value p0321 p3021 1 9 1 (.live [4, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_1_0 : value p0321 p3021 1 9 1 (.live [5, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_1_0 : value p0321 p3021 1 9 1 (.live [6, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_1_0 : value p0321 p3021 1 9 1 (.live [7, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_1_0 : value p0321 p3021 1 9 1 (.live [8, 1, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u1_0 : value p0321 p3021 1 8 2 (.live [1, 0] 12) = 14 := by
  refine node p0321 p3021 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8), (.live [7, 1, 0] 8), (.live [8, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_2_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2_1_0 (join4 p0321p3021q1n9d1m8u3_1_0 (join4 p0321p3021q1n9d1m8u4_1_0 (join4 p0321p3021q1n9d1m8u5_1_0 (join4 p0321p3021q1n9d1m8u6_1_0 (join4 p0321p3021q1n9d1m8u7_1_0 (join4 p0321p3021q1n9d1m8u8_1_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_3_1 : value p0321 p3021 1 9 1 (.live [0, 3, 1] 8) = 6 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_2_0 : value p0321 p3021 1 9 1 (.live [3, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_2_0 : value p0321 p3021 1 9 1 (.live [4, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_2_0 : value p0321 p3021 1 9 1 (.live [5, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_2_0 : value p0321 p3021 1 9 1 (.live [6, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_2_0 : value p0321 p3021 1 9 1 (.live [7, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_2_0 : value p0321 p3021 1 9 1 (.live [8, 2, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u2_0 : value p0321 p3021 1 8 2 (.live [2, 0] 12) = 12 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8), (.live [7, 2, 0] 8), (.live [8, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_3_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3_2_0 (join4 p0321p3021q1n9d1m8u4_2_0 (join4 p0321p3021q1n9d1m8u5_2_0 (join4 p0321p3021q1n9d1m8u6_2_0 (join4 p0321p3021q1n9d1m8u7_2_0 (join4 p0321p3021q1n9d1m8u8_2_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_4_1 : value p0321 p3021 1 9 1 (.live [0, 4, 1] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_3_0 : value p0321 p3021 1 9 1 (.live [4, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_3_0 : value p0321 p3021 1 9 1 (.live [5, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_3_0 : value p0321 p3021 1 9 1 (.live [6, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_3_0 : value p0321 p3021 1 9 1 (.live [7, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_3_0 : value p0321 p3021 1 9 1 (.live [8, 3, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u3_0 : value p0321 p3021 1 8 2 (.live [3, 0] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8), (.live [7, 3, 0] 8), (.live [8, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_4_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4_3_0 (join4 p0321p3021q1n9d1m8u5_3_0 (join4 p0321p3021q1n9d1m8u6_3_0 (join4 p0321p3021q1n9d1m8u7_3_0 (join4 p0321p3021q1n9d1m8u8_3_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_5_1 : value p0321 p3021 1 9 1 (.live [0, 5, 1] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_4_0 : value p0321 p3021 1 9 1 (.live [5, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_4_0 : value p0321 p3021 1 9 1 (.live [6, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_4_0 : value p0321 p3021 1 9 1 (.live [7, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_4_0 : value p0321 p3021 1 9 1 (.live [8, 4, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u4_0 : value p0321 p3021 1 8 2 (.live [4, 0] 12) = 8 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8), (.live [7, 4, 0] 8), (.live [8, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_5_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5_4_0 (join4 p0321p3021q1n9d1m8u6_4_0 (join4 p0321p3021q1n9d1m8u7_4_0 (join4 p0321p3021q1n9d1m8u8_4_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_6_1 : value p0321 p3021 1 9 1 (.live [0, 6, 1] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_5_0 : value p0321 p3021 1 9 1 (.live [6, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_5_0 : value p0321 p3021 1 9 1 (.live [7, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_5_0 : value p0321 p3021 1 9 1 (.live [8, 5, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u5_0 : value p0321 p3021 1 8 2 (.live [5, 0] 12) = 6 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8), (.live [8, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_6_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6_5_0 (join4 p0321p3021q1n9d1m8u7_5_0 (join4 p0321p3021q1n9d1m8u8_5_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_7_1 : value p0321 p3021 1 9 1 (.live [0, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_6_0 : value p0321 p3021 1 9 1 (.live [7, 6, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_6_0 : value p0321 p3021 1 9 1 (.live [8, 6, 0] 8) = 1 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u6_0 : value p0321 p3021 1 8 2 (.live [6, 0] 12) = 4 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8), (.live [8, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_7_1 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6 (join4 p0321p3021q1n9d1m8u7_6_0 (join4 p0321p3021q1n9d1m8u8_6_0 doneSum4)))))))))
theorem p0321p3021q1n8d2m13u7_0 : value p0321 p3021 1 8 2 (.live [7, 0] 13) = 90 :=
  forced_value p0321 p3021 1 8 2 13 [7, 0] (by decide +kernel)
theorem p0321p3021q1n7d3m14u0_6_5 : value p0321 p3021 1 7 3 (.live [0, 6, 5] 14) = 144 := by
  refine node p0321 p3021 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 13)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0 (join4 p0321p3021q1n8d2m12u1_0 (join4 p0321p3021q1n8d2m12u2_0 (join4 p0321p3021q1n8d2m12u3_0 (join4 p0321p3021q1n8d2m12u4_0 (join4 p0321p3021q1n8d2m12u5_0 (join4 p0321p3021q1n8d2m12u6_0 (join4 p0321p3021q1n8d2m13u7_0 doneSum4))))))))
theorem p0321p3021q1n9d1m8u8_1 : value p0321 p3021 1 9 1 (.live [8, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u1 : value p0321 p3021 1 8 2 (.live [1] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2_1 (join4 p0321p3021q1n9d1m8u3_1 (join4 p0321p3021q1n9d1m8u4_1 (join4 p0321p3021q1n9d1m8u5_1 (join4 p0321p3021q1n9d1m8u6_1 (join4 p0321p3021q1n9d1m8u7_1 (join4 p0321p3021q1n9d1m8u8_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_3_2 : value p0321 p3021 1 9 1 (.live [0, 3, 2] 8) = 6 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_3_2 : value p0321 p3021 1 9 1 (.live [1, 3, 2] 8) = 6 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_2_1 : value p0321 p3021 1 9 1 (.live [3, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_2_1 : value p0321 p3021 1 9 1 (.live [4, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_2_1 : value p0321 p3021 1 9 1 (.live [5, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_2_1 : value p0321 p3021 1 9 1 (.live [6, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_2_1 : value p0321 p3021 1 9 1 (.live [7, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_2_1 : value p0321 p3021 1 9 1 (.live [8, 2, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u2_1 : value p0321 p3021 1 8 2 (.live [2, 1] 12) = 24 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8), (.live [7, 2, 1] 8), (.live [8, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_3_2 (join4 p0321p3021q1n9d1m8u1_3_2 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3_2_1 (join4 p0321p3021q1n9d1m8u4_2_1 (join4 p0321p3021q1n9d1m8u5_2_1 (join4 p0321p3021q1n9d1m8u6_2_1 (join4 p0321p3021q1n9d1m8u7_2_1 (join4 p0321p3021q1n9d1m8u8_2_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_4_2 : value p0321 p3021 1 9 1 (.live [0, 4, 2] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_4_2 : value p0321 p3021 1 9 1 (.live [1, 4, 2] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_3_1 : value p0321 p3021 1 9 1 (.live [4, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_3_1 : value p0321 p3021 1 9 1 (.live [5, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_3_1 : value p0321 p3021 1 9 1 (.live [6, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_3_1 : value p0321 p3021 1 9 1 (.live [7, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_3_1 : value p0321 p3021 1 9 1 (.live [8, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u3_1 : value p0321 p3021 1 8 2 (.live [3, 1] 12) = 20 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8), (.live [7, 3, 1] 8), (.live [8, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_4_2 (join4 p0321p3021q1n9d1m8u1_4_2 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4_3_1 (join4 p0321p3021q1n9d1m8u5_3_1 (join4 p0321p3021q1n9d1m8u6_3_1 (join4 p0321p3021q1n9d1m8u7_3_1 (join4 p0321p3021q1n9d1m8u8_3_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_5_2 : value p0321 p3021 1 9 1 (.live [0, 5, 2] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_5_2 : value p0321 p3021 1 9 1 (.live [1, 5, 2] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_4_1 : value p0321 p3021 1 9 1 (.live [5, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_4_1 : value p0321 p3021 1 9 1 (.live [6, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_4_1 : value p0321 p3021 1 9 1 (.live [7, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_4_1 : value p0321 p3021 1 9 1 (.live [8, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u4_1 : value p0321 p3021 1 8 2 (.live [4, 1] 12) = 16 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8), (.live [7, 4, 1] 8), (.live [8, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_5_2 (join4 p0321p3021q1n9d1m8u1_5_2 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5_4_1 (join4 p0321p3021q1n9d1m8u6_4_1 (join4 p0321p3021q1n9d1m8u7_4_1 (join4 p0321p3021q1n9d1m8u8_4_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_6_2 : value p0321 p3021 1 9 1 (.live [0, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_6_2 : value p0321 p3021 1 9 1 (.live [1, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_5_1 : value p0321 p3021 1 9 1 (.live [6, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_5_1 : value p0321 p3021 1 9 1 (.live [7, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_5_1 : value p0321 p3021 1 9 1 (.live [8, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u5_1 : value p0321 p3021 1 8 2 (.live [5, 1] 12) = 12 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8), (.live [7, 5, 1] 8), (.live [8, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_6_2 (join4 p0321p3021q1n9d1m8u1_6_2 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6_5_1 (join4 p0321p3021q1n9d1m8u7_5_1 (join4 p0321p3021q1n9d1m8u8_5_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_7_2 : value p0321 p3021 1 9 1 (.live [0, 7, 2] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_7_2 : value p0321 p3021 1 9 1 (.live [1, 7, 2] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_6_1 : value p0321 p3021 1 9 1 (.live [7, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_6_1 : value p0321 p3021 1 9 1 (.live [8, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u6_1 : value p0321 p3021 1 8 2 (.live [6, 1] 12) = 8 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 1] 8), (.live [8, 6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_7_2 (join4 p0321p3021q1n9d1m8u1_7_2 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6 (join4 p0321p3021q1n9d1m8u7_6_1 (join4 p0321p3021q1n9d1m8u8_6_1 doneSum4)))))))))
theorem p0321p3021q1n8d2m13u7_1 : value p0321 p3021 1 8 2 (.live [7, 1] 13) = 90 :=
  forced_value p0321 p3021 1 8 2 13 [7, 1] (by decide +kernel)
theorem p0321p3021q1n7d3m14u1_6_5 : value p0321 p3021 1 7 3 (.live [1, 6, 5] 14) = 170 := by
  refine node p0321 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 13)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0 (join4 p0321p3021q1n8d2m12u1 (join4 p0321p3021q1n8d2m12u2_1 (join4 p0321p3021q1n8d2m12u3_1 (join4 p0321p3021q1n8d2m12u4_1 (join4 p0321p3021q1n8d2m12u5_1 (join4 p0321p3021q1n8d2m12u6_1 (join4 p0321p3021q1n8d2m13u7_1 doneSum4))))))))
theorem p0321p3021q1n9d1m8u0_4_3 : value p0321 p3021 1 9 1 (.live [0, 4, 3] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_4_3 : value p0321 p3021 1 9 1 (.live [1, 4, 3] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_4_3 : value p0321 p3021 1 9 1 (.live [2, 4, 3] 8) = 5 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_3_2 : value p0321 p3021 1 9 1 (.live [4, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_3_2 : value p0321 p3021 1 9 1 (.live [5, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_3_2 : value p0321 p3021 1 9 1 (.live [6, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_3_2 : value p0321 p3021 1 9 1 (.live [7, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_3_2 : value p0321 p3021 1 9 1 (.live [8, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u3_2 : value p0321 p3021 1 8 2 (.live [3, 2] 12) = 30 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 8), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8), (.live [8, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_4_3 (join4 p0321p3021q1n9d1m8u1_4_3 (join4 p0321p3021q1n9d1m8u2_4_3 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4_3_2 (join4 p0321p3021q1n9d1m8u5_3_2 (join4 p0321p3021q1n9d1m8u6_3_2 (join4 p0321p3021q1n9d1m8u7_3_2 (join4 p0321p3021q1n9d1m8u8_3_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_5_3 : value p0321 p3021 1 9 1 (.live [0, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_5_3 : value p0321 p3021 1 9 1 (.live [1, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_5_3 : value p0321 p3021 1 9 1 (.live [2, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_4_2 : value p0321 p3021 1 9 1 (.live [5, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_4_2 : value p0321 p3021 1 9 1 (.live [6, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_4_2 : value p0321 p3021 1 9 1 (.live [7, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_4_2 : value p0321 p3021 1 9 1 (.live [8, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u4_2 : value p0321 p3021 1 8 2 (.live [4, 2] 12) = 24 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8), (.live [8, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_5_3 (join4 p0321p3021q1n9d1m8u1_5_3 (join4 p0321p3021q1n9d1m8u2_5_3 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5_4_2 (join4 p0321p3021q1n9d1m8u6_4_2 (join4 p0321p3021q1n9d1m8u7_4_2 (join4 p0321p3021q1n9d1m8u8_4_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_6_3 : value p0321 p3021 1 9 1 (.live [0, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_6_3 : value p0321 p3021 1 9 1 (.live [1, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_6_3 : value p0321 p3021 1 9 1 (.live [2, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_5_2 : value p0321 p3021 1 9 1 (.live [6, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_5_2 : value p0321 p3021 1 9 1 (.live [7, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_5_2 : value p0321 p3021 1 9 1 (.live [8, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u5_2 : value p0321 p3021 1 8 2 (.live [5, 2] 12) = 18 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8), (.live [8, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_6_3 (join4 p0321p3021q1n9d1m8u1_6_3 (join4 p0321p3021q1n9d1m8u2_6_3 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6_5_2 (join4 p0321p3021q1n9d1m8u7_5_2 (join4 p0321p3021q1n9d1m8u8_5_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_7_3 : value p0321 p3021 1 9 1 (.live [0, 7, 3] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_7_3 : value p0321 p3021 1 9 1 (.live [1, 7, 3] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_7_3 : value p0321 p3021 1 9 1 (.live [2, 7, 3] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_6_2 : value p0321 p3021 1 9 1 (.live [7, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_6_2 : value p0321 p3021 1 9 1 (.live [8, 6, 2] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u6_2 : value p0321 p3021 1 8 2 (.live [6, 2] 12) = 12 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 2] 8), (.live [8, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_7_3 (join4 p0321p3021q1n9d1m8u1_7_3 (join4 p0321p3021q1n9d1m8u2_7_3 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6 (join4 p0321p3021q1n9d1m8u7_6_2 (join4 p0321p3021q1n9d1m8u8_6_2 doneSum4)))))))))
theorem p0321p3021q1n8d2m13u7_2 : value p0321 p3021 1 8 2 (.live [7, 2] 13) = 90 :=
  forced_value p0321 p3021 1 8 2 13 [7, 2] (by decide +kernel)
theorem p0321p3021q1n7d3m14u2_6_5 : value p0321 p3021 1 7 3 (.live [2, 6, 5] 14) = 174 := by
  refine node p0321 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0 (join4 p0321p3021q1n8d2m12u1 (join4 p0321p3021q1n8d2m12u2 (join4 p0321p3021q1n8d2m12u3_2 (join4 p0321p3021q1n8d2m12u4_2 (join4 p0321p3021q1n8d2m12u5_2 (join4 p0321p3021q1n8d2m12u6_2 (join4 p0321p3021q1n8d2m13u7_2 doneSum4))))))))
theorem p0321p3021q1n9d1m8u0_5_4 : value p0321 p3021 1 9 1 (.live [0, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_5_4 : value p0321 p3021 1 9 1 (.live [1, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_5_4 : value p0321 p3021 1 9 1 (.live [2, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_5_4 : value p0321 p3021 1 9 1 (.live [3, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_4_3 : value p0321 p3021 1 9 1 (.live [5, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_4_3 : value p0321 p3021 1 9 1 (.live [6, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_4_3 : value p0321 p3021 1 9 1 (.live [7, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_4_3 : value p0321 p3021 1 9 1 (.live [8, 4, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u4_3 : value p0321 p3021 1 8 2 (.live [4, 3] 12) = 32 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 8), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8), (.live [8, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_5_4 (join4 p0321p3021q1n9d1m8u1_5_4 (join4 p0321p3021q1n9d1m8u2_5_4 (join4 p0321p3021q1n9d1m8u3_5_4 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5_4_3 (join4 p0321p3021q1n9d1m8u6_4_3 (join4 p0321p3021q1n9d1m8u7_4_3 (join4 p0321p3021q1n9d1m8u8_4_3 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_6_4 : value p0321 p3021 1 9 1 (.live [0, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_6_4 : value p0321 p3021 1 9 1 (.live [1, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_6_4 : value p0321 p3021 1 9 1 (.live [2, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_6_4 : value p0321 p3021 1 9 1 (.live [3, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_5_3 : value p0321 p3021 1 9 1 (.live [6, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_5_3 : value p0321 p3021 1 9 1 (.live [7, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_5_3 : value p0321 p3021 1 9 1 (.live [8, 5, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u5_3 : value p0321 p3021 1 8 2 (.live [5, 3] 12) = 24 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8), (.live [8, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_6_4 (join4 p0321p3021q1n9d1m8u1_6_4 (join4 p0321p3021q1n9d1m8u2_6_4 (join4 p0321p3021q1n9d1m8u3_6_4 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6_5_3 (join4 p0321p3021q1n9d1m8u7_5_3 (join4 p0321p3021q1n9d1m8u8_5_3 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u0_7_4 : value p0321 p3021 1 9 1 (.live [0, 7, 4] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_7_4 : value p0321 p3021 1 9 1 (.live [1, 7, 4] 8) = 2 := by
  decide +kernel
end Races.Cert
