import Races30.History0132Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0132p3012q1n9d1m8u1_4_8 : value p0132 p3012 1 9 1 (.live [1, 4, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_4_8 : value p0132 p3012 1 9 1 (.live [2, 4, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_4_8 : value p0132 p3012 1 9 1 (.live [3, 4, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_3 : value p0132 p3012 1 9 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_3 : value p0132 p3012 1 9 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_3 : value p0132 p3012 1 9 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_3 : value p0132 p3012 1 9 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_3 : value p0132 p3012 1 9 1 (.live [8, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u3_7 : value p0132 p3012 1 8 2 (.live [3, 7] 12) = 4 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 8] 8), (.live [1, 4, 8] 8), (.live [2, 4, 8] 8), (.live [3, 4, 8] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_4_8 (join4 p0132p3012q1n9d1m8u1_4_8 (join4 p0132p3012q1n9d1m8u2_4_8 (join4 p0132p3012q1n9d1m8u3_4_8 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m8u6_3 (join4 p0132p3012q1n9d1m8u7_3 (join4 p0132p3012q1n9d1m8u8_3 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_5_8 : value p0132 p3012 1 9 1 (.live [0, 5, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_5_8 : value p0132 p3012 1 9 1 (.live [1, 5, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_5_8 : value p0132 p3012 1 9 1 (.live [2, 5, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_5_8 : value p0132 p3012 1 9 1 (.live [3, 5, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_5_8 : value p0132 p3012 1 9 1 (.live [4, 5, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_4 : value p0132 p3012 1 9 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_4 : value p0132 p3012 1 9 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_4 : value p0132 p3012 1 9 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_4 : value p0132 p3012 1 9 1 (.live [8, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u4_7 : value p0132 p3012 1 8 2 (.live [4, 7] 12) = 5 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 8] 8), (.live [1, 5, 8] 8), (.live [2, 5, 8] 8), (.live [3, 5, 8] 8), (.live [4, 5, 8] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_5_8 (join4 p0132p3012q1n9d1m8u1_5_8 (join4 p0132p3012q1n9d1m8u2_5_8 (join4 p0132p3012q1n9d1m8u3_5_8 (join4 p0132p3012q1n9d1m8u4_5_8 (join4 p0132p3012q1n9d1m8u5_4 (join4 p0132p3012q1n9d1m8u6_4 (join4 p0132p3012q1n9d1m8u7_4 (join4 p0132p3012q1n9d1m8u8_4 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_6_8 : value p0132 p3012 1 9 1 (.live [0, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_6_8 : value p0132 p3012 1 9 1 (.live [1, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_6_8 : value p0132 p3012 1 9 1 (.live [2, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_6_8 : value p0132 p3012 1 9 1 (.live [3, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_6_8 : value p0132 p3012 1 9 1 (.live [4, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_6_8 : value p0132 p3012 1 9 1 (.live [5, 6, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_5 : value p0132 p3012 1 9 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_5 : value p0132 p3012 1 9 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_5 : value p0132 p3012 1 9 1 (.live [8, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u5_7 : value p0132 p3012 1 8 2 (.live [5, 7] 12) = 6 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 8] 8), (.live [1, 6, 8] 8), (.live [2, 6, 8] 8), (.live [3, 6, 8] 8), (.live [4, 6, 8] 8), (.live [5, 6, 8] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_6_8 (join4 p0132p3012q1n9d1m8u1_6_8 (join4 p0132p3012q1n9d1m8u2_6_8 (join4 p0132p3012q1n9d1m8u3_6_8 (join4 p0132p3012q1n9d1m8u4_6_8 (join4 p0132p3012q1n9d1m8u5_6_8 (join4 p0132p3012q1n9d1m8u6_5 (join4 p0132p3012q1n9d1m8u7_5 (join4 p0132p3012q1n9d1m8u8_5 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_7_8 : value p0132 p3012 1 9 1 (.live [0, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_7_8 : value p0132 p3012 1 9 1 (.live [1, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_7_8 : value p0132 p3012 1 9 1 (.live [2, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_7_8 : value p0132 p3012 1 9 1 (.live [3, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_7_8 : value p0132 p3012 1 9 1 (.live [4, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_7_8 : value p0132 p3012 1 9 1 (.live [5, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_7_8 : value p0132 p3012 1 9 1 (.live [6, 7, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_6 : value p0132 p3012 1 9 1 (.live [7, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_6 : value p0132 p3012 1 9 1 (.live [8, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u6_7 : value p0132 p3012 1 8 2 (.live [6, 7] 12) = 7 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 8] 8), (.live [1, 7, 8] 8), (.live [2, 7, 8] 8), (.live [3, 7, 8] 8), (.live [4, 7, 8] 8), (.live [5, 7, 8] 8), (.live [6, 7, 8] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_7_8 (join4 p0132p3012q1n9d1m8u1_7_8 (join4 p0132p3012q1n9d1m8u2_7_8 (join4 p0132p3012q1n9d1m8u3_7_8 (join4 p0132p3012q1n9d1m8u4_7_8 (join4 p0132p3012q1n9d1m8u5_7_8 (join4 p0132p3012q1n9d1m8u6_7_8 (join4 p0132p3012q1n9d1m8u7_6 (join4 p0132p3012q1n9d1m8u8_6 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_8_7 : value p0132 p3012 1 9 1 (.live [0, 8, 7] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_8_7 : value p0132 p3012 1 9 1 (.live [1, 8, 7] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_8_7 : value p0132 p3012 1 9 1 (.live [2, 8, 7] 8) = 3 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_8_7 : value p0132 p3012 1 9 1 (.live [3, 8, 7] 8) = 4 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_8_7 : value p0132 p3012 1 9 1 (.live [4, 8, 7] 8) = 5 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_8_7 : value p0132 p3012 1 9 1 (.live [5, 8, 7] 8) = 6 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_8_7 : value p0132 p3012 1 9 1 (.live [6, 8, 7] 8) = 7 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_8 : value p0132 p3012 1 9 1 (.live [7, 8] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_7 : value p0132 p3012 1 9 1 (.live [8, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u7_6 : value p0132 p3012 1 8 2 (.live [7, 6] 12) = 28 := by
  refine node p0132 p3012 (states := [(.live [0, 8, 7] 8), (.live [1, 8, 7] 8), (.live [2, 8, 7] 8), (.live [3, 8, 7] 8), (.live [4, 8, 7] 8), (.live [5, 8, 7] 8), (.live [6, 8, 7] 8), (.live [7, 8] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_8_7 (join4 p0132p3012q1n9d1m8u1_8_7 (join4 p0132p3012q1n9d1m8u2_8_7 (join4 p0132p3012q1n9d1m8u3_8_7 (join4 p0132p3012q1n9d1m8u4_8_7 (join4 p0132p3012q1n9d1m8u5_8_7 (join4 p0132p3012q1n9d1m8u6_8_7 (join4 p0132p3012q1n9d1m8u7_8 (join4 p0132p3012q1n9d1m8u8_7 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u6_0 : value p0132 p3012 1 7 3 (.live [6, 0] 14) = 65 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 1] 12), (.live [1, 7] 12), (.live [2, 7] 12), (.live [3, 7] 12), (.live [4, 7] 12), (.live [5, 7] 12), (.live [6, 7] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_7_1 (join4 p0132p3012q1n8d2m12u1_7 (join4 p0132p3012q1n8d2m12u2_7 (join4 p0132p3012q1n8d2m12u3_7 (join4 p0132p3012q1n8d2m12u4_7 (join4 p0132p3012q1n8d2m12u5_7 (join4 p0132p3012q1n8d2m12u6_7 (join4 p0132p3012q1n8d2m12u7_6 doneSum4))))))))
theorem p0132p3012q1n6d4m7u0_2_5 : value p0132 p3012 1 6 4 (.live [0, 2, 5] 7) = 4385 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_0 doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_7_2 : value p0132 p3012 1 8 2 (.live [0, 7, 2] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 8] 9), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_1_8 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m8u6_0 (join4 p0132p3012q1n9d1m8u7_0 (join4 p0132p3012q1n9d1m8u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m9u0_2_8 : value p0132 p3012 1 9 1 (.live [0, 2, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [0, 2, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u1_2_8 : value p0132 p3012 1 9 1 (.live [1, 2, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [1, 2, 8] (by decide +kernel)
theorem p0132p3012q1n8d2m12u1_7_2 : value p0132 p3012 1 8 2 (.live [1, 7, 2] 12) = 20 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 8] 9), (.live [1, 2, 8] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_2_8 (join4 p0132p3012q1n9d1m9u1_2_8 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m8u6_1 (join4 p0132p3012q1n9d1m8u7_1 (join4 p0132p3012q1n9d1m8u8_1 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u6_1 : value p0132 p3012 1 7 3 (.live [6, 1] 14) = 83 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 2] 12), (.live [1, 7, 2] 12), (.live [2, 7] 12), (.live [3, 7] 12), (.live [4, 7] 12), (.live [5, 7] 12), (.live [6, 7] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_7_2 (join4 p0132p3012q1n8d2m12u1_7_2 (join4 p0132p3012q1n8d2m12u2_7 (join4 p0132p3012q1n8d2m12u3_7 (join4 p0132p3012q1n8d2m12u4_7 (join4 p0132p3012q1n8d2m12u5_7 (join4 p0132p3012q1n8d2m12u6_7 (join4 p0132p3012q1n8d2m12u7_6 doneSum4))))))))
theorem p0132p3012q1n6d4m7u1_2_5 : value p0132 p3012 1 6 4 (.live [1, 2, 5] 7) = 4403 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_1 doneSum4)))))))
theorem p0132p3012q1n6d4m7u2_1 : value p0132 p3012 1 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u3_1 : value p0132 p3012 1 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u4_1 : value p0132 p3012 1 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u5_1 : value p0132 p3012 1 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n5d5m3u1_4 : value p0132 p3012 1 5 5 (.live [1, 4] 3) = 28948 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n6d4m7u0_2_5 (join4 p0132p3012q1n6d4m7u1_2_5 (join4 p0132p3012q1n6d4m7u2_1 (join4 p0132p3012q1n6d4m7u3_1 (join4 p0132p3012q1n6d4m7u4_1 (join4 p0132p3012q1n6d4m7u5_1 doneSum4))))))
theorem p0132p3012q1n6d4m7u0_3_5 : value p0132 p3012 1 6 4 (.live [0, 3, 5] 7) = 4385 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_0 doneSum4)))))))
theorem p0132p3012q1n6d4m7u1_3_5 : value p0132 p3012 1 6 4 (.live [1, 3, 5] 7) = 4403 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_1 doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_7_3 : value p0132 p3012 1 8 2 (.live [0, 7, 3] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 8] 9), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_1_8 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m8u6_0 (join4 p0132p3012q1n9d1m8u7_0 (join4 p0132p3012q1n9d1m8u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u1_7_3 : value p0132 p3012 1 8 2 (.live [1, 7, 3] 12) = 20 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 8] 9), (.live [1, 2, 8] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_2_8 (join4 p0132p3012q1n9d1m9u1_2_8 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m8u6_1 (join4 p0132p3012q1n9d1m8u7_1 (join4 p0132p3012q1n9d1m8u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m9u0_3_8 : value p0132 p3012 1 9 1 (.live [0, 3, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [0, 3, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u1_3_8 : value p0132 p3012 1 9 1 (.live [1, 3, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [1, 3, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u2_3_8 : value p0132 p3012 1 9 1 (.live [2, 3, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [2, 3, 8] (by decide +kernel)
theorem p0132p3012q1n8d2m12u2_7_3 : value p0132 p3012 1 8 2 (.live [2, 7, 3] 12) = 30 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 8] 9), (.live [1, 3, 8] 9), (.live [2, 3, 8] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_3_8 (join4 p0132p3012q1n9d1m9u1_3_8 (join4 p0132p3012q1n9d1m9u2_3_8 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m8u6_2 (join4 p0132p3012q1n9d1m8u7_2 (join4 p0132p3012q1n9d1m8u8_2 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u6_2 : value p0132 p3012 1 7 3 (.live [6, 2] 14) = 110 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 3] 12), (.live [1, 7, 3] 12), (.live [2, 7, 3] 12), (.live [3, 7] 12), (.live [4, 7] 12), (.live [5, 7] 12), (.live [6, 7] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_7_3 (join4 p0132p3012q1n8d2m12u1_7_3 (join4 p0132p3012q1n8d2m12u2_7_3 (join4 p0132p3012q1n8d2m12u3_7 (join4 p0132p3012q1n8d2m12u4_7 (join4 p0132p3012q1n8d2m12u5_7 (join4 p0132p3012q1n8d2m12u6_7 (join4 p0132p3012q1n8d2m12u7_6 doneSum4))))))))
theorem p0132p3012q1n6d4m7u2_3_5 : value p0132 p3012 1 6 4 (.live [2, 3, 5] 7) = 4430 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_2 doneSum4)))))))
theorem p0132p3012q1n6d4m7u3_2 : value p0132 p3012 1 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u4_2 : value p0132 p3012 1 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u5_2 : value p0132 p3012 1 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n5d5m3u2_4 : value p0132 p3012 1 5 5 (.live [2, 4] 3) = 28338 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n6d4m7u0_3_5 (join4 p0132p3012q1n6d4m7u1_3_5 (join4 p0132p3012q1n6d4m7u2_3_5 (join4 p0132p3012q1n6d4m7u3_2 (join4 p0132p3012q1n6d4m7u4_2 (join4 p0132p3012q1n6d4m7u5_2 doneSum4))))))
theorem p0132p3012q1n6d4m7u0_4_5 : value p0132 p3012 1 6 4 (.live [0, 4, 5] 7) = 4385 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_0 doneSum4)))))))
theorem p0132p3012q1n6d4m7u1_4_5 : value p0132 p3012 1 6 4 (.live [1, 4, 5] 7) = 4403 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_1 doneSum4)))))))
theorem p0132p3012q1n6d4m7u2_4_5 : value p0132 p3012 1 6 4 (.live [2, 4, 5] 7) = 4430 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_2 doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_7_4 : value p0132 p3012 1 8 2 (.live [0, 7, 4] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 8] 9), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_1_8 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m8u6_0 (join4 p0132p3012q1n9d1m8u7_0 (join4 p0132p3012q1n9d1m8u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u1_7_4 : value p0132 p3012 1 8 2 (.live [1, 7, 4] 12) = 20 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 8] 9), (.live [1, 2, 8] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_2_8 (join4 p0132p3012q1n9d1m9u1_2_8 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m8u6_1 (join4 p0132p3012q1n9d1m8u7_1 (join4 p0132p3012q1n9d1m8u8_1 doneSum4)))))))))
theorem p0132p3012q1n8d2m12u2_7_4 : value p0132 p3012 1 8 2 (.live [2, 7, 4] 12) = 30 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 8] 9), (.live [1, 3, 8] 9), (.live [2, 3, 8] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_3_8 (join4 p0132p3012q1n9d1m9u1_3_8 (join4 p0132p3012q1n9d1m9u2_3_8 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m8u6_2 (join4 p0132p3012q1n9d1m8u7_2 (join4 p0132p3012q1n9d1m8u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m9u0_4_8 : value p0132 p3012 1 9 1 (.live [0, 4, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [0, 4, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u1_4_8 : value p0132 p3012 1 9 1 (.live [1, 4, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [1, 4, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u2_4_8 : value p0132 p3012 1 9 1 (.live [2, 4, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [2, 4, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m9u3_4_8 : value p0132 p3012 1 9 1 (.live [3, 4, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [3, 4, 8] (by decide +kernel)
theorem p0132p3012q1n8d2m12u3_7_4 : value p0132 p3012 1 8 2 (.live [3, 7, 4] 12) = 40 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 8] 9), (.live [1, 4, 8] 9), (.live [2, 4, 8] 9), (.live [3, 4, 8] 9), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_4_8 (join4 p0132p3012q1n9d1m9u1_4_8 (join4 p0132p3012q1n9d1m9u2_4_8 (join4 p0132p3012q1n9d1m9u3_4_8 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m8u6_3 (join4 p0132p3012q1n9d1m8u7_3 (join4 p0132p3012q1n9d1m8u8_3 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u6_3 : value p0132 p3012 1 7 3 (.live [6, 3] 14) = 146 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 4] 12), (.live [1, 7, 4] 12), (.live [2, 7, 4] 12), (.live [3, 7, 4] 12), (.live [4, 7] 12), (.live [5, 7] 12), (.live [6, 7] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_7_4 (join4 p0132p3012q1n8d2m12u1_7_4 (join4 p0132p3012q1n8d2m12u2_7_4 (join4 p0132p3012q1n8d2m12u3_7_4 (join4 p0132p3012q1n8d2m12u4_7 (join4 p0132p3012q1n8d2m12u5_7 (join4 p0132p3012q1n8d2m12u6_7 (join4 p0132p3012q1n8d2m12u7_6 doneSum4))))))))
theorem p0132p3012q1n6d4m7u3_4_5 : value p0132 p3012 1 6 4 (.live [3, 4, 5] 7) = 4466 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 3] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 p0132p3012q1n7d3m14u6_3 doneSum4)))))))
theorem p0132p3012q1n6d4m7u4_3 : value p0132 p3012 1 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u5_3 : value p0132 p3012 1 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n5d5m3u3_4 : value p0132 p3012 1 5 5 (.live [3, 4] 3) = 27764 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n6d4m7u0_4_5 (join4 p0132p3012q1n6d4m7u1_4_5 (join4 p0132p3012q1n6d4m7u2_4_5 (join4 p0132p3012q1n6d4m7u3_4_5 (join4 p0132p3012q1n6d4m7u4_3 (join4 p0132p3012q1n6d4m7u5_3 doneSum4))))))
theorem p0132p3012q1n9d1m8u0_1_2 : value p0132 p3012 1 9 1 (.live [0, 1, 2] 8) = 7 := by
  decide +kernel
theorem p0132p3012q1n9d1m9u3_0 : value p0132 p3012 1 9 1 (.live [3, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [3, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m9u4_0 : value p0132 p3012 1 9 1 (.live [4, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [4, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m9u5_0 : value p0132 p3012 1 9 1 (.live [5, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [5, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m9u6_0 : value p0132 p3012 1 9 1 (.live [6, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [6, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m9u7_0 : value p0132 p3012 1 9 1 (.live [7, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [7, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m9u8_0 : value p0132 p3012 1 9 1 (.live [8, 0] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [8, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m12u0_1_2 : value p0132 p3012 1 8 2 (.live [0, 1, 2] 12) = 67 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_2 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m9u3_0 (join4 p0132p3012q1n9d1m9u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_2_1 : value p0132 p3012 1 9 1 (.live [0, 2, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_2 : value p0132 p3012 1 9 1 (.live [1, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u1_0 : value p0132 p3012 1 8 2 (.live [1, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 1] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_1 (join4 p0132p3012q1n9d1m8u1_2 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m8u6_1 (join4 p0132p3012q1n9d1m8u7_1 (join4 p0132p3012q1n9d1m8u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_3_1 : value p0132 p3012 1 9 1 (.live [0, 3, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_3 : value p0132 p3012 1 9 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_3 : value p0132 p3012 1 9 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u2_0 : value p0132 p3012 1 8 2 (.live [2, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 1] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_1 (join4 p0132p3012q1n9d1m8u1_3 (join4 p0132p3012q1n9d1m8u2_3 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m8u6_2 (join4 p0132p3012q1n9d1m8u7_2 (join4 p0132p3012q1n9d1m8u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_4_1 : value p0132 p3012 1 9 1 (.live [0, 4, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_4 : value p0132 p3012 1 9 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_4 : value p0132 p3012 1 9 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_4 : value p0132 p3012 1 9 1 (.live [3, 4] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u3_0 : value p0132 p3012 1 8 2 (.live [3, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 1] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_4_1 (join4 p0132p3012q1n9d1m8u1_4 (join4 p0132p3012q1n9d1m8u2_4 (join4 p0132p3012q1n9d1m8u3_4 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m8u6_3 (join4 p0132p3012q1n9d1m8u7_3 (join4 p0132p3012q1n9d1m8u8_3 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_5_1 : value p0132 p3012 1 9 1 (.live [0, 5, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_5 : value p0132 p3012 1 9 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_5 : value p0132 p3012 1 9 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_5 : value p0132 p3012 1 9 1 (.live [3, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_5 : value p0132 p3012 1 9 1 (.live [4, 5] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u4_0 : value p0132 p3012 1 8 2 (.live [4, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 1] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_5_1 (join4 p0132p3012q1n9d1m8u1_5 (join4 p0132p3012q1n9d1m8u2_5 (join4 p0132p3012q1n9d1m8u3_5 (join4 p0132p3012q1n9d1m8u4_5 (join4 p0132p3012q1n9d1m8u5_4 (join4 p0132p3012q1n9d1m8u6_4 (join4 p0132p3012q1n9d1m8u7_4 (join4 p0132p3012q1n9d1m8u8_4 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_6_1 : value p0132 p3012 1 9 1 (.live [0, 6, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_6 : value p0132 p3012 1 9 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_6 : value p0132 p3012 1 9 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_6 : value p0132 p3012 1 9 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_6 : value p0132 p3012 1 9 1 (.live [4, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_6 : value p0132 p3012 1 9 1 (.live [5, 6] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u5_0 : value p0132 p3012 1 8 2 (.live [5, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 1] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_6_1 (join4 p0132p3012q1n9d1m8u1_6 (join4 p0132p3012q1n9d1m8u2_6 (join4 p0132p3012q1n9d1m8u3_6 (join4 p0132p3012q1n9d1m8u4_6 (join4 p0132p3012q1n9d1m8u5_6 (join4 p0132p3012q1n9d1m8u6_5 (join4 p0132p3012q1n9d1m8u7_5 (join4 p0132p3012q1n9d1m8u8_5 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_7_1 : value p0132 p3012 1 9 1 (.live [0, 7, 1] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_7 : value p0132 p3012 1 9 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_7 : value p0132 p3012 1 9 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_7 : value p0132 p3012 1 9 1 (.live [3, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_7 : value p0132 p3012 1 9 1 (.live [4, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_7 : value p0132 p3012 1 9 1 (.live [5, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_7 : value p0132 p3012 1 9 1 (.live [6, 7] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u6_0 : value p0132 p3012 1 8 2 (.live [6, 0] 12) = 1 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 1] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_7_1 (join4 p0132p3012q1n9d1m8u1_7 (join4 p0132p3012q1n9d1m8u2_7 (join4 p0132p3012q1n9d1m8u3_7 (join4 p0132p3012q1n9d1m8u4_7 (join4 p0132p3012q1n9d1m8u5_7 (join4 p0132p3012q1n9d1m8u6_7 (join4 p0132p3012q1n9d1m8u7_6 (join4 p0132p3012q1n9d1m8u8_6 doneSum4)))))))))
theorem p0132p3012q1n8d2m13u7_0 : value p0132 p3012 1 8 2 (.live [7, 0] 13) = 90 :=
  forced_value p0132 p3012 1 8 2 13 [7, 0] (by decide +kernel)
theorem p0132p3012q1n7d3m14u0_1_6 : value p0132 p3012 1 7 3 (.live [0, 1, 6] 14) = 163 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_1_2 (join4 p0132p3012q1n8d2m12u1_0 (join4 p0132p3012q1n8d2m12u2_0 (join4 p0132p3012q1n8d2m12u3_0 (join4 p0132p3012q1n8d2m12u4_0 (join4 p0132p3012q1n8d2m12u5_0 (join4 p0132p3012q1n8d2m12u6_0 (join4 p0132p3012q1n8d2m13u7_0 doneSum4))))))))
theorem p0132p3012q1n6d4m7u0_5_4 : value p0132 p3012 1 6 4 (.live [0, 5, 4] 7) = 4483 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n7d3m14u0_1_6 (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n8d2m12u0_1_3 : value p0132 p3012 1 8 2 (.live [0, 1, 3] 12) = 57 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 9), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_2 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m9u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n7d3m14u0_2_6 : value p0132 p3012 1 7 3 (.live [0, 2, 6] 14) = 153 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 13)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m12u0_1_3 (join4 p0132p3012q1n8d2m12u1_0 (join4 p0132p3012q1n8d2m12u2_0 (join4 p0132p3012q1n8d2m12u3_0 (join4 p0132p3012q1n8d2m12u4_0 (join4 p0132p3012q1n8d2m12u5_0 (join4 p0132p3012q1n8d2m12u6_0 (join4 p0132p3012q1n8d2m13u7_0 doneSum4))))))))
theorem p0132p3012q1n9d1m8u0_1_3 : value p0132 p3012 1 9 1 (.live [0, 1, 3] 8) = 6 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u0_2_3 : value p0132 p3012 1 8 2 (.live [0, 2, 3] 12) = 56 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 9), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_1_3 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m9u4_0 (join4 p0132p3012q1n9d1m9u5_0 (join4 p0132p3012q1n9d1m9u6_0 (join4 p0132p3012q1n9d1m9u7_0 (join4 p0132p3012q1n9d1m9u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_2_3 : value p0132 p3012 1 9 1 (.live [0, 2, 3] 8) = 6 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_2_3 : value p0132 p3012 1 9 1 (.live [1, 2, 3] 8) = 6 := by
  decide +kernel
theorem p0132p3012q1n9d1m9u4_1 : value p0132 p3012 1 9 1 (.live [4, 1] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [4, 1] (by decide +kernel)
theorem p0132p3012q1n9d1m9u5_1 : value p0132 p3012 1 9 1 (.live [5, 1] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [5, 1] (by decide +kernel)
theorem p0132p3012q1n9d1m9u6_1 : value p0132 p3012 1 9 1 (.live [6, 1] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [6, 1] (by decide +kernel)
theorem p0132p3012q1n9d1m9u7_1 : value p0132 p3012 1 9 1 (.live [7, 1] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [7, 1] (by decide +kernel)
theorem p0132p3012q1n9d1m9u8_1 : value p0132 p3012 1 9 1 (.live [8, 1] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [8, 1] (by decide +kernel)
theorem p0132p3012q1n8d2m12u1_2_3 : value p0132 p3012 1 8 2 (.live [1, 2, 3] 12) = 62 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 9), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 9), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_3 (join4 p0132p3012q1n9d1m8u1_2_3 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m9u4_1 (join4 p0132p3012q1n9d1m9u5_1 (join4 p0132p3012q1n9d1m9u6_1 (join4 p0132p3012q1n9d1m9u7_1 (join4 p0132p3012q1n9d1m9u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_3_2 : value p0132 p3012 1 9 1 (.live [0, 3, 2] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_3_2 : value p0132 p3012 1 9 1 (.live [1, 3, 2] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u2_1 : value p0132 p3012 1 8 2 (.live [2, 1] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_2 (join4 p0132p3012q1n9d1m8u1_3_2 (join4 p0132p3012q1n9d1m8u2_3 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m8u6_2 (join4 p0132p3012q1n9d1m8u7_2 (join4 p0132p3012q1n9d1m8u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_4_2 : value p0132 p3012 1 9 1 (.live [0, 4, 2] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_4_2 : value p0132 p3012 1 9 1 (.live [1, 4, 2] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u3_1 : value p0132 p3012 1 8 2 (.live [3, 1] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_4_2 (join4 p0132p3012q1n9d1m8u1_4_2 (join4 p0132p3012q1n9d1m8u2_4 (join4 p0132p3012q1n9d1m8u3_4 (join4 p0132p3012q1n9d1m8u4_3 (join4 p0132p3012q1n9d1m8u5_3 (join4 p0132p3012q1n9d1m8u6_3 (join4 p0132p3012q1n9d1m8u7_3 (join4 p0132p3012q1n9d1m8u8_3 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_5_2 : value p0132 p3012 1 9 1 (.live [0, 5, 2] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_5_2 : value p0132 p3012 1 9 1 (.live [1, 5, 2] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u4_1 : value p0132 p3012 1 8 2 (.live [4, 1] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_5_2 (join4 p0132p3012q1n9d1m8u1_5_2 (join4 p0132p3012q1n9d1m8u2_5 (join4 p0132p3012q1n9d1m8u3_5 (join4 p0132p3012q1n9d1m8u4_5 (join4 p0132p3012q1n9d1m8u5_4 (join4 p0132p3012q1n9d1m8u6_4 (join4 p0132p3012q1n9d1m8u7_4 (join4 p0132p3012q1n9d1m8u8_4 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_6_2 : value p0132 p3012 1 9 1 (.live [0, 6, 2] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_6_2 : value p0132 p3012 1 9 1 (.live [1, 6, 2] 8) = 2 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u5_1 : value p0132 p3012 1 8 2 (.live [5, 1] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_6_2 (join4 p0132p3012q1n9d1m8u1_6_2 (join4 p0132p3012q1n9d1m8u2_6 (join4 p0132p3012q1n9d1m8u3_6 (join4 p0132p3012q1n9d1m8u4_6 (join4 p0132p3012q1n9d1m8u5_6 (join4 p0132p3012q1n9d1m8u6_5 (join4 p0132p3012q1n9d1m8u7_5 (join4 p0132p3012q1n9d1m8u8_5 doneSum4)))))))))
end Races.Cert
