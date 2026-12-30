import Races30.History0213Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0213p3021q1n7d2m8u4_6 : value p0213 p3021 1 7 2 (.live [4, 6] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u5_6 : value p0213 p3021 1 7 2 (.live [5, 6] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u6_5 : value p0213 p3021 1 7 2 (.live [6, 5] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u5_3 : value p0213 p3021 1 6 3 (.live [5, 3] 4) = 36 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_6_4 (join4 p0213p3021q1n7d2m8u1_6_4 (join4 p0213p3021q1n7d2m8u2_6_4 (join4 p0213p3021q1n7d2m8u3_6_4 (join4 p0213p3021q1n7d2m8u4_6 (join4 p0213p3021q1n7d2m8u5_6 (join4 p0213p3021q1n7d2m8u6_5 doneSum4)))))))
theorem p0213p3021q1n5d4m2u3_0 : value p0213 p3021 1 5 4 (.live [3, 0] 2) = 288 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 1] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n6d3m4u0_4_1 (join4 p0213p3021q1n6d3m4u1_4 (join4 p0213p3021q1n6d3m4u2_4 (join4 p0213p3021q1n6d3m4u3_4 (join4 p0213p3021q1n6d3m4u4_3 (join4 p0213p3021q1n6d3m4u5_3 doneSum4))))))
theorem p0213p3021q1n7d2m8u1_0_6 : value p0213 p3021 1 7 2 (.live [1, 0, 6] 8) = 9 := by
  refine node p0213 p3021 (states := [(.live [0, 2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_2_1 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u2_0_6 : value p0213 p3021 1 7 2 (.live [2, 0, 6] 8) = 9 := by
  refine node p0213 p3021 (states := [(.live [0, 3, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_3_1 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u3_0_6 : value p0213 p3021 1 7 2 (.live [3, 0, 6] 8) = 9 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_4_1 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u4_0_6 : value p0213 p3021 1 7 2 (.live [4, 0, 6] 8) = 9 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_5_1 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n8d1m1u0_6_1 : value p0213 p3021 1 8 1 (.live [0, 6, 1] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [0, 6, 1] (by decide +kernel)
theorem p0213p3021q1n7d2m8u5_0_6 : value p0213 p3021 1 7 2 (.live [5, 0, 6] 8) = 9 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_6_1 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u0_5_1 : value p0213 p3021 1 6 3 (.live [0, 5, 1] 4) = 45 := by
  refine node p0213 p3021 (states := [(.live [0, 1] 8), (.live [1, 0, 6] 8), (.live [2, 0, 6] 8), (.live [3, 0, 6] 8), (.live [4, 0, 6] 8), (.live [5, 0, 6] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_1 (join4 p0213p3021q1n7d2m8u1_0_6 (join4 p0213p3021q1n7d2m8u2_0_6 (join4 p0213p3021q1n7d2m8u3_0_6 (join4 p0213p3021q1n7d2m8u4_0_6 (join4 p0213p3021q1n7d2m8u5_0_6 (join4 p0213p3021q1n7d2m8u6_0 doneSum4)))))))
theorem p0213p3021q1n7d2m8u2_1_6 : value p0213 p3021 1 7 2 (.live [2, 1, 6] 8) = 18 := by
  refine node p0213 p3021 (states := [(.live [0, 3, 2] 1), (.live [1, 3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_3_2 (join4 p0213p3021q1n8d1m1u1_3_2 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u3_1_6 : value p0213 p3021 1 7 2 (.live [3, 1, 6] 8) = 18 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 2] 1), (.live [1, 4, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_4_2 (join4 p0213p3021q1n8d1m1u1_4_2 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u4_1_6 : value p0213 p3021 1 7 2 (.live [4, 1, 6] 8) = 18 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 2] 1), (.live [1, 5, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_5_2 (join4 p0213p3021q1n8d1m1u1_5_2 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n8d1m1u0_6_2 : value p0213 p3021 1 8 1 (.live [0, 6, 2] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [0, 6, 2] (by decide +kernel)
theorem p0213p3021q1n8d1m1u1_6_2 : value p0213 p3021 1 8 1 (.live [1, 6, 2] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [1, 6, 2] (by decide +kernel)
theorem p0213p3021q1n7d2m8u5_1_6 : value p0213 p3021 1 7 2 (.live [5, 1, 6] 8) = 18 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 2] 1), (.live [1, 6, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_6_2 (join4 p0213p3021q1n8d1m1u1_6_2 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u1_5 : value p0213 p3021 1 6 3 (.live [1, 5] 4) = 72 := by
  refine node p0213 p3021 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 6] 8), (.live [3, 1, 6] 8), (.live [4, 1, 6] 8), (.live [5, 1, 6] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_2 (join4 p0213p3021q1n7d2m8u1_2 (join4 p0213p3021q1n7d2m8u2_1_6 (join4 p0213p3021q1n7d2m8u3_1_6 (join4 p0213p3021q1n7d2m8u4_1_6 (join4 p0213p3021q1n7d2m8u5_1_6 (join4 p0213p3021q1n7d2m8u6_1 doneSum4)))))))
theorem p0213p3021q1n7d2m8u3_2_6 : value p0213 p3021 1 7 2 (.live [3, 2, 6] 8) = 27 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 3] 1), (.live [1, 4, 3] 1), (.live [2, 4, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_4_3 (join4 p0213p3021q1n8d1m1u1_4_3 (join4 p0213p3021q1n8d1m1u2_4_3 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u4_2_6 : value p0213 p3021 1 7 2 (.live [4, 2, 6] 8) = 27 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 3] 1), (.live [1, 5, 3] 1), (.live [2, 5, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_5_3 (join4 p0213p3021q1n8d1m1u1_5_3 (join4 p0213p3021q1n8d1m1u2_5_3 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n8d1m1u0_6_3 : value p0213 p3021 1 8 1 (.live [0, 6, 3] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [0, 6, 3] (by decide +kernel)
theorem p0213p3021q1n8d1m1u1_6_3 : value p0213 p3021 1 8 1 (.live [1, 6, 3] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [1, 6, 3] (by decide +kernel)
theorem p0213p3021q1n8d1m1u2_6_3 : value p0213 p3021 1 8 1 (.live [2, 6, 3] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [2, 6, 3] (by decide +kernel)
theorem p0213p3021q1n7d2m8u5_2_6 : value p0213 p3021 1 7 2 (.live [5, 2, 6] 8) = 27 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 3] 1), (.live [1, 6, 3] 1), (.live [2, 6, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_6_3 (join4 p0213p3021q1n8d1m1u1_6_3 (join4 p0213p3021q1n8d1m1u2_6_3 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u2_5 : value p0213 p3021 1 6 3 (.live [2, 5] 4) = 81 := by
  refine node p0213 p3021 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 6] 8), (.live [4, 2, 6] 8), (.live [5, 2, 6] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_3 (join4 p0213p3021q1n7d2m8u1_3 (join4 p0213p3021q1n7d2m8u2_3 (join4 p0213p3021q1n7d2m8u3_2_6 (join4 p0213p3021q1n7d2m8u4_2_6 (join4 p0213p3021q1n7d2m8u5_2_6 (join4 p0213p3021q1n7d2m8u6_2 doneSum4)))))))
theorem p0213p3021q1n7d2m8u4_3_6 : value p0213 p3021 1 7 2 (.live [4, 3, 6] 8) = 36 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 4] 1), (.live [1, 5, 4] 1), (.live [2, 5, 4] 1), (.live [3, 5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_5_4 (join4 p0213p3021q1n8d1m1u1_5_4 (join4 p0213p3021q1n8d1m1u2_5_4 (join4 p0213p3021q1n8d1m1u3_5_4 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n8d1m1u0_6_4 : value p0213 p3021 1 8 1 (.live [0, 6, 4] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [0, 6, 4] (by decide +kernel)
theorem p0213p3021q1n8d1m1u1_6_4 : value p0213 p3021 1 8 1 (.live [1, 6, 4] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [1, 6, 4] (by decide +kernel)
theorem p0213p3021q1n8d1m1u2_6_4 : value p0213 p3021 1 8 1 (.live [2, 6, 4] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [2, 6, 4] (by decide +kernel)
theorem p0213p3021q1n8d1m1u3_6_4 : value p0213 p3021 1 8 1 (.live [3, 6, 4] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [3, 6, 4] (by decide +kernel)
theorem p0213p3021q1n7d2m8u5_3_6 : value p0213 p3021 1 7 2 (.live [5, 3, 6] 8) = 36 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 4] 1), (.live [1, 6, 4] 1), (.live [2, 6, 4] 1), (.live [3, 6, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_6_4 (join4 p0213p3021q1n8d1m1u1_6_4 (join4 p0213p3021q1n8d1m1u2_6_4 (join4 p0213p3021q1n8d1m1u3_6_4 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u3_5 : value p0213 p3021 1 6 3 (.live [3, 5] 4) = 72 := by
  refine node p0213 p3021 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3, 6] 8), (.live [5, 3, 6] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_4 (join4 p0213p3021q1n7d2m8u1_4 (join4 p0213p3021q1n7d2m8u2_4 (join4 p0213p3021q1n7d2m8u3_4 (join4 p0213p3021q1n7d2m8u4_3_6 (join4 p0213p3021q1n7d2m8u5_3_6 (join4 p0213p3021q1n7d2m8u6_3 doneSum4)))))))
theorem p0213p3021q1n7d2m8u0_5 : value p0213 p3021 1 7 2 (.live [0, 5] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u1_5 : value p0213 p3021 1 7 2 (.live [1, 5] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u2_5 : value p0213 p3021 1 7 2 (.live [2, 5] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n7d2m8u3_5 : value p0213 p3021 1 7 2 (.live [3, 5] 8) = 0 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n8d1m1u0_6_5 : value p0213 p3021 1 8 1 (.live [0, 6, 5] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [0, 6, 5] (by decide +kernel)
theorem p0213p3021q1n8d1m1u1_6_5 : value p0213 p3021 1 8 1 (.live [1, 6, 5] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [1, 6, 5] (by decide +kernel)
theorem p0213p3021q1n8d1m1u2_6_5 : value p0213 p3021 1 8 1 (.live [2, 6, 5] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [2, 6, 5] (by decide +kernel)
theorem p0213p3021q1n8d1m1u3_6_5 : value p0213 p3021 1 8 1 (.live [3, 6, 5] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [3, 6, 5] (by decide +kernel)
theorem p0213p3021q1n8d1m1u4_6_5 : value p0213 p3021 1 8 1 (.live [4, 6, 5] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [4, 6, 5] (by decide +kernel)
theorem p0213p3021q1n7d2m8u5_4_6 : value p0213 p3021 1 7 2 (.live [5, 4, 6] 8) = 45 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 5] 1), (.live [1, 6, 5] 1), (.live [2, 6, 5] 1), (.live [3, 6, 5] 1), (.live [4, 6, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n8d1m1u0_6_5 (join4 p0213p3021q1n8d1m1u1_6_5 (join4 p0213p3021q1n8d1m1u2_6_5 (join4 p0213p3021q1n8d1m1u3_6_5 (join4 p0213p3021q1n8d1m1u4_6_5 (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) doneSum4))))))))
theorem p0213p3021q1n6d3m4u4_5 : value p0213 p3021 1 6 3 (.live [4, 5] 4) = 45 := by
  refine node p0213 p3021 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4, 6] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_5 (join4 p0213p3021q1n7d2m8u1_5 (join4 p0213p3021q1n7d2m8u2_5 (join4 p0213p3021q1n7d2m8u3_5 (join4 p0213p3021q1n7d2m8u4_5 (join4 p0213p3021q1n7d2m8u5_4_6 (join4 p0213p3021q1n7d2m8u6_4 doneSum4)))))))
theorem p0213p3021q1n7d2m8u0_6_5 : value p0213 p3021 1 7 2 (.live [0, 6, 5] 8) = 9 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 p0213p3021q1n8d1m1u7_0 doneSum4))))))))
theorem p0213p3021q1n7d2m8u1_6_5 : value p0213 p3021 1 7 2 (.live [1, 6, 5] 8) = 9 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 p0213p3021q1n8d1m1u7_1 doneSum4))))))))
theorem p0213p3021q1n7d2m8u2_6_5 : value p0213 p3021 1 7 2 (.live [2, 6, 5] 8) = 9 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 p0213p3021q1n8d1m1u7_2 doneSum4))))))))
theorem p0213p3021q1n7d2m8u3_6_5 : value p0213 p3021 1 7 2 (.live [3, 6, 5] 8) = 9 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 p0213p3021q1n8d1m1u7_3 doneSum4))))))))
theorem p0213p3021q1n8d1m1u7_4 : value p0213 p3021 1 8 1 (.live [7, 4] 1) = 9 :=
  forced_value p0213 p3021 1 8 1 1 [7, 4] (by decide +kernel)
theorem p0213p3021q1n7d2m8u4_6_5 : value p0213 p3021 1 7 2 (.live [4, 6, 5] 8) = 9 := by
  refine node p0213 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 4] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 (dead p0213 p3021 1 8 1) (join4 p0213p3021q1n8d1m1u7_4 doneSum4))))))))
theorem p0213p3021q1n6d3m4u5_4 : value p0213 p3021 1 6 3 (.live [5, 4] 4) = 45 := by
  refine node p0213 p3021 (states := [(.live [0, 6, 5] 8), (.live [1, 6, 5] 8), (.live [2, 6, 5] 8), (.live [3, 6, 5] 8), (.live [4, 6, 5] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n7d2m8u0_6_5 (join4 p0213p3021q1n7d2m8u1_6_5 (join4 p0213p3021q1n7d2m8u2_6_5 (join4 p0213p3021q1n7d2m8u3_6_5 (join4 p0213p3021q1n7d2m8u4_6_5 (join4 p0213p3021q1n7d2m8u5_6 (join4 p0213p3021q1n7d2m8u6_5 doneSum4)))))))
theorem p0213p3021q1n5d4m2u4_0 : value p0213 p3021 1 5 4 (.live [4, 0] 2) = 360 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 1] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n6d3m4u0_5_1 (join4 p0213p3021q1n6d3m4u1_5 (join4 p0213p3021q1n6d3m4u2_5 (join4 p0213p3021q1n6d3m4u3_5 (join4 p0213p3021q1n6d3m4u4_5 (join4 p0213p3021q1n6d3m4u5_4 doneSum4))))))
theorem p0213p3021q1n4d5m1u0_2_1 : value p0213 p3021 1 4 5 (.live [0, 2, 1] 1) = 8775 := by
  refine node p0213 p3021 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0] 2), (.live [4, 0] 2)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q1n5d4m3u0_1 (join4 p0213p3021q1n5d4m3u1_0_3 (join4 p0213p3021q1n5d4m3u2_0_3 (join4 p0213p3021q1n5d4m2u3_0 (join4 p0213p3021q1n5d4m2u4_0 doneSum4)))))
theorem p0213p3021p0213q1r5 : (dpRun 4 p0213 p3021 p0213 5).2 = 8775 := by
  exact high_end p0213 p3021 p0213 5 (u := [0, 2, 1]) (by decide) (by decide +kernel) p0213p3021q1n4d5m1u0_2_1
theorem p0213p0132q1n4d3m1u0_1 : value p0213 p0132 1 4 3 (.live [0, 1] 1) = 210 :=
  forced_value p0213 p0132 1 4 3 1 [0, 1] (by decide +kernel)
theorem p0213p0132p0132q1r3 : (dpRun 4 p0213 p0132 p0132 3).2 = 210 := by
  exact high_end p0213 p0132 p0132 3 (u := [0, 1]) (by decide) (by decide +kernel) p0213p0132q1n4d3m1u0_1
theorem p0213p3021q0n6d3m7u0_1 : value p0213 p3021 0 6 3 (.live [0, 1] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_2_1 : value p0213 p3021 0 7 2 (.live [0, 2, 1] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 2, 1] (by decide +kernel)
theorem p0213p3021q0n6d3m7u1_0_5 : value p0213 p3021 0 6 3 (.live [1, 0, 5] 7) = 432 := by
  refine node p0213 p3021 (states := [(.live [0, 2, 1] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_2_1 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_3_1 : value p0213 p3021 0 7 2 (.live [0, 3, 1] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 3, 1] (by decide +kernel)
theorem p0213p3021q0n6d3m7u2_0_5 : value p0213 p3021 0 6 3 (.live [2, 0, 5] 7) = 432 := by
  refine node p0213 p3021 (states := [(.live [0, 3, 1] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_3_1 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_4_1 : value p0213 p3021 0 7 2 (.live [0, 4, 1] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 4, 1] (by decide +kernel)
theorem p0213p3021q0n6d3m7u3_0_5 : value p0213 p3021 0 6 3 (.live [3, 0, 5] 7) = 432 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 1] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_4_1 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_5_1 : value p0213 p3021 0 7 2 (.live [0, 5, 1] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 5, 1] (by decide +kernel)
theorem p0213p3021q0n6d3m7u4_0_5 : value p0213 p3021 0 6 3 (.live [4, 0, 5] 7) = 432 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 1] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_5_1 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m6u5_0 : value p0213 p3021 0 6 3 (.live [5, 0] 6) = 0 :=
  forced_value p0213 p3021 0 6 3 6 [5, 0] (by decide +kernel)
theorem p0213p3021q0n5d4m3u0_4_1 : value p0213 p3021 0 5 4 (.live [0, 4, 1] 3) = 2232 := by
  refine node p0213 p3021 (states := [(.live [0, 1] 7), (.live [1, 0, 5] 7), (.live [2, 0, 5] 7), (.live [3, 0, 5] 7), (.live [4, 0, 5] 7), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n6d3m7u0_1 (join4 p0213p3021q0n6d3m7u1_0_5 (join4 p0213p3021q0n6d3m7u2_0_5 (join4 p0213p3021q0n6d3m7u3_0_5 (join4 p0213p3021q0n6d3m7u4_0_5 (join4 p0213p3021q0n6d3m6u5_0 doneSum4))))))
theorem p0213p3021q0n6d3m7u0_2 : value p0213 p3021 0 6 3 (.live [0, 2] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u1_2 : value p0213 p3021 0 6 3 (.live [1, 2] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_3_2 : value p0213 p3021 0 7 2 (.live [0, 3, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 3, 2] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_3_2 : value p0213 p3021 0 7 2 (.live [1, 3, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 3, 2] (by decide +kernel)
theorem p0213p3021q0n6d3m7u2_1_5 : value p0213 p3021 0 6 3 (.live [2, 1, 5] 7) = 360 := by
  refine node p0213 p3021 (states := [(.live [0, 3, 2] 14), (.live [1, 3, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_3_2 (join4 p0213p3021q0n7d2m14u1_3_2 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_4_2 : value p0213 p3021 0 7 2 (.live [0, 4, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 4, 2] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_4_2 : value p0213 p3021 0 7 2 (.live [1, 4, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 4, 2] (by decide +kernel)
theorem p0213p3021q0n6d3m7u3_1_5 : value p0213 p3021 0 6 3 (.live [3, 1, 5] 7) = 360 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 2] 14), (.live [1, 4, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_4_2 (join4 p0213p3021q0n7d2m14u1_4_2 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_5_2 : value p0213 p3021 0 7 2 (.live [0, 5, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 5, 2] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_5_2 : value p0213 p3021 0 7 2 (.live [1, 5, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 5, 2] (by decide +kernel)
theorem p0213p3021q0n6d3m7u4_1_5 : value p0213 p3021 0 6 3 (.live [4, 1, 5] 7) = 360 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 2] 14), (.live [1, 5, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_5_2 (join4 p0213p3021q0n7d2m14u1_5_2 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u5_1 : value p0213 p3021 0 6 3 (.live [5, 1] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n5d4m3u1_4 : value p0213 p3021 0 5 4 (.live [1, 4] 3) = 2592 := by
  refine node p0213 p3021 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 5] 7), (.live [3, 1, 5] 7), (.live [4, 1, 5] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n6d3m7u0_2 (join4 p0213p3021q0n6d3m7u1_2 (join4 p0213p3021q0n6d3m7u2_1_5 (join4 p0213p3021q0n6d3m7u3_1_5 (join4 p0213p3021q0n6d3m7u4_1_5 (join4 p0213p3021q0n6d3m7u5_1 doneSum4))))))
theorem p0213p3021q0n6d3m7u0_3 : value p0213 p3021 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u1_3 : value p0213 p3021 0 6 3 (.live [1, 3] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u2_3 : value p0213 p3021 0 6 3 (.live [2, 3] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_4_3 : value p0213 p3021 0 7 2 (.live [0, 4, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 4, 3] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_4_3 : value p0213 p3021 0 7 2 (.live [1, 4, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 4, 3] (by decide +kernel)
theorem p0213p3021q0n7d2m14u2_4_3 : value p0213 p3021 0 7 2 (.live [2, 4, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [2, 4, 3] (by decide +kernel)
theorem p0213p3021q0n6d3m7u3_2_5 : value p0213 p3021 0 6 3 (.live [3, 2, 5] 7) = 288 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 3] 14), (.live [1, 4, 3] 14), (.live [2, 4, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_4_3 (join4 p0213p3021q0n7d2m14u1_4_3 (join4 p0213p3021q0n7d2m14u2_4_3 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_5_3 : value p0213 p3021 0 7 2 (.live [0, 5, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 5, 3] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_5_3 : value p0213 p3021 0 7 2 (.live [1, 5, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 5, 3] (by decide +kernel)
theorem p0213p3021q0n7d2m14u2_5_3 : value p0213 p3021 0 7 2 (.live [2, 5, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [2, 5, 3] (by decide +kernel)
theorem p0213p3021q0n6d3m7u4_2_5 : value p0213 p3021 0 6 3 (.live [4, 2, 5] 7) = 288 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 3] 14), (.live [1, 5, 3] 14), (.live [2, 5, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_5_3 (join4 p0213p3021q0n7d2m14u1_5_3 (join4 p0213p3021q0n7d2m14u2_5_3 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u5_2 : value p0213 p3021 0 6 3 (.live [5, 2] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n5d4m3u2_4 : value p0213 p3021 0 5 4 (.live [2, 4] 3) = 2592 := by
  refine node p0213 p3021 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 5] 7), (.live [4, 2, 5] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n6d3m7u0_3 (join4 p0213p3021q0n6d3m7u1_3 (join4 p0213p3021q0n6d3m7u2_3 (join4 p0213p3021q0n6d3m7u3_2_5 (join4 p0213p3021q0n6d3m7u4_2_5 (join4 p0213p3021q0n6d3m7u5_2 doneSum4))))))
theorem p0213p3021q0n6d3m7u0_4 : value p0213 p3021 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u1_4 : value p0213 p3021 0 6 3 (.live [1, 4] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u2_4 : value p0213 p3021 0 6 3 (.live [2, 4] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u3_4 : value p0213 p3021 0 6 3 (.live [3, 4] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n7d2m14u0_5_4 : value p0213 p3021 0 7 2 (.live [0, 5, 4] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [0, 5, 4] (by decide +kernel)
theorem p0213p3021q0n7d2m14u1_5_4 : value p0213 p3021 0 7 2 (.live [1, 5, 4] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [1, 5, 4] (by decide +kernel)
theorem p0213p3021q0n7d2m14u2_5_4 : value p0213 p3021 0 7 2 (.live [2, 5, 4] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [2, 5, 4] (by decide +kernel)
theorem p0213p3021q0n7d2m14u3_5_4 : value p0213 p3021 0 7 2 (.live [3, 5, 4] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [3, 5, 4] (by decide +kernel)
theorem p0213p3021q0n6d3m7u4_3_5 : value p0213 p3021 0 6 3 (.live [4, 3, 5] 7) = 216 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 4] 14), (.live [1, 5, 4] 14), (.live [2, 5, 4] 14), (.live [3, 5, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n7d2m14u0_5_4 (join4 p0213p3021q0n7d2m14u1_5_4 (join4 p0213p3021q0n7d2m14u2_5_4 (join4 p0213p3021q0n7d2m14u3_5_4 (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u5_3 : value p0213 p3021 0 6 3 (.live [5, 3] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n5d4m3u3_4 : value p0213 p3021 0 5 4 (.live [3, 4] 3) = 2736 := by
  refine node p0213 p3021 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 5] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n6d3m7u0_4 (join4 p0213p3021q0n6d3m7u1_4 (join4 p0213p3021q0n6d3m7u2_4 (join4 p0213p3021q0n6d3m7u3_4 (join4 p0213p3021q0n6d3m7u4_3_5 (join4 p0213p3021q0n6d3m7u5_3 doneSum4))))))
theorem p0213p3021q0n7d2m14u6_0 : value p0213 p3021 0 7 2 (.live [6, 0] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [6, 0] (by decide +kernel)
theorem p0213p3021q0n6d3m7u0_5_4 : value p0213 p3021 0 6 3 (.live [0, 5, 4] 7) = 432 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 p0213p3021q0n7d2m14u6_0 doneSum4)))))))
theorem p0213p3021q0n7d2m14u6_1 : value p0213 p3021 0 7 2 (.live [6, 1] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [6, 1] (by decide +kernel)
theorem p0213p3021q0n6d3m7u1_5_4 : value p0213 p3021 0 6 3 (.live [1, 5, 4] 7) = 432 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 p0213p3021q0n7d2m14u6_1 doneSum4)))))))
theorem p0213p3021q0n7d2m14u6_2 : value p0213 p3021 0 7 2 (.live [6, 2] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [6, 2] (by decide +kernel)
theorem p0213p3021q0n6d3m7u2_5_4 : value p0213 p3021 0 6 3 (.live [2, 5, 4] 7) = 432 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 2] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 p0213p3021q0n7d2m14u6_2 doneSum4)))))))
theorem p0213p3021q0n7d2m14u6_3 : value p0213 p3021 0 7 2 (.live [6, 3] 14) = 0 :=
  forced_value p0213 p3021 0 7 2 14 [6, 3] (by decide +kernel)
theorem p0213p3021q0n6d3m7u3_5_4 : value p0213 p3021 0 6 3 (.live [3, 5, 4] 7) = 432 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 3] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 p0213p3021q0n7d2m14u6_3 doneSum4)))))))
theorem p0213p3021q0n6d3m7u4_5 : value p0213 p3021 0 6 3 (.live [4, 5] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n6d3m7u5_4 : value p0213 p3021 0 6 3 (.live [5, 4] 7) = 504 := by
  refine node p0213 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) (join4 (full p0213 p3021 0 7 2) doneSum4)))))))
theorem p0213p3021q0n5d4m3u4_3 : value p0213 p3021 0 5 4 (.live [4, 3] 3) = 2736 := by
  refine node p0213 p3021 (states := [(.live [0, 5, 4] 7), (.live [1, 5, 4] 7), (.live [2, 5, 4] 7), (.live [3, 5, 4] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n6d3m7u0_5_4 (join4 p0213p3021q0n6d3m7u1_5_4 (join4 p0213p3021q0n6d3m7u2_5_4 (join4 p0213p3021q0n6d3m7u3_5_4 (join4 p0213p3021q0n6d3m7u4_5 (join4 p0213p3021q0n6d3m7u5_4 doneSum4))))))
theorem p0213p3021q0n4d5m1u3_0 : value p0213 p3021 0 4 5 (.live [3, 0] 1) = 12888 := by
  refine node p0213 p3021 (states := [(.live [0, 4, 1] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p3021q0n5d4m3u0_4_1 (join4 p0213p3021q0n5d4m3u1_4 (join4 p0213p3021q0n5d4m3u2_4 (join4 p0213p3021q0n5d4m3u3_4 (join4 p0213p3021q0n5d4m3u4_3 doneSum4)))))
theorem p0213p3021p3021q0r5 : (dpRun 4 p0213 p3021 p3021 5).1 = 12888 := by
  exact low_end p0213 p3021 p3021 5 (u := [3, 0]) (by decide) (by decide +kernel) p0213p3021q0n4d5m1u3_0
theorem p0213p0132q0n5d2m2u0_1 : value p0213 p0132 0 5 2 (.live [0, 1] 2) = 0 :=
  forced_value p0213 p0132 0 5 2 2 [0, 1] (by decide +kernel)
theorem p0213p0132q0n6d1m6u0_2_1 : value p0213 p0132 0 6 1 (.live [0, 2, 1] 6) = 0 :=
  forced_value p0213 p0132 0 6 1 6 [0, 2, 1] (by decide +kernel)
theorem p0213p0132q0n6d1m7u1_2 : value p0213 p0132 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u2_1 : value p0213 p0132 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u3_1 : value p0213 p0132 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u4_1 : value p0213 p0132 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u5_1 : value p0213 p0132 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n5d2m3u1_0_3 : value p0213 p0132 0 5 2 (.live [1, 0, 3] 3) = 35 := by
  refine node p0213 p0132 (states := [(.live [0, 2, 1] 6), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p0132q0n6d1m6u0_2_1 (join4 p0213p0132q0n6d1m7u1_2 (join4 p0213p0132q0n6d1m7u2_1 (join4 p0213p0132q0n6d1m7u3_1 (join4 p0213p0132q0n6d1m7u4_1 (join4 p0213p0132q0n6d1m7u5_1 doneSum4))))))
theorem p0213p0132q0n6d1m6u0_3_1 : value p0213 p0132 0 6 1 (.live [0, 3, 1] 6) = 0 :=
  forced_value p0213 p0132 0 6 1 6 [0, 3, 1] (by decide +kernel)
theorem p0213p0132q0n6d1m7u1_3 : value p0213 p0132 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u2_3 : value p0213 p0132 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u3_2 : value p0213 p0132 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u4_2 : value p0213 p0132 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u5_2 : value p0213 p0132 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n5d2m3u2_0_3 : value p0213 p0132 0 5 2 (.live [2, 0, 3] 3) = 35 := by
  refine node p0213 p0132 (states := [(.live [0, 3, 1] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p0132q0n6d1m6u0_3_1 (join4 p0213p0132q0n6d1m7u1_3 (join4 p0213p0132q0n6d1m7u2_3 (join4 p0213p0132q0n6d1m7u3_2 (join4 p0213p0132q0n6d1m7u4_2 (join4 p0213p0132q0n6d1m7u5_2 doneSum4))))))
theorem p0213p0132q0n6d1m7u0_4_1 : value p0213 p0132 0 6 1 (.live [0, 4, 1] 7) = 6 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u1_4 : value p0213 p0132 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u2_4 : value p0213 p0132 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u3_4 : value p0213 p0132 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u4_3 : value p0213 p0132 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u5_3 : value p0213 p0132 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n5d2m3u3_0 : value p0213 p0132 0 5 2 (.live [3, 0] 3) = 41 := by
  refine node p0213 p0132 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p0132q0n6d1m7u0_4_1 (join4 p0213p0132q0n6d1m7u1_4 (join4 p0213p0132q0n6d1m7u2_4 (join4 p0213p0132q0n6d1m7u3_4 (join4 p0213p0132q0n6d1m7u4_3 (join4 p0213p0132q0n6d1m7u5_3 doneSum4))))))
theorem p0213p0132q0n6d1m7u0_5_1 : value p0213 p0132 0 6 1 (.live [0, 5, 1] 7) = 6 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u1_5 : value p0213 p0132 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u2_5 : value p0213 p0132 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u3_5 : value p0213 p0132 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u4_5 : value p0213 p0132 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n6d1m7u5_4 : value p0213 p0132 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p0213p0132q0n5d2m3u4_0 : value p0213 p0132 0 5 2 (.live [4, 0] 3) = 41 := by
  refine node p0213 p0132 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p0132q0n6d1m7u0_5_1 (join4 p0213p0132q0n6d1m7u1_5 (join4 p0213p0132q0n6d1m7u2_5 (join4 p0213p0132q0n6d1m7u3_5 (join4 p0213p0132q0n6d1m7u4_5 (join4 p0213p0132q0n6d1m7u5_4 doneSum4))))))
theorem p0213p0132q0n4d3m1u0_2_1 : value p0213 p0132 0 4 3 (.live [0, 2, 1] 1) = 152 := by
  refine node p0213 p0132 (states := [(.live [0, 1] 2), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p0132q0n5d2m2u0_1 (join4 p0213p0132q0n5d2m3u1_0_3 (join4 p0213p0132q0n5d2m3u2_0_3 (join4 p0213p0132q0n5d2m3u3_0 (join4 p0213p0132q0n5d2m3u4_0 doneSum4)))))
theorem p0213p0132p0213q0r3 : (dpRun 4 p0213 p0132 p0213 3).1 = 152 := by
  exact low_end p0213 p0132 p0213 3 (u := [0, 2, 1]) (by decide) (by decide +kernel) p0213p0132q0n4d3m1u0_2_1
theorem beatp0213p0132 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p0132 p0132 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p0132 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p0132p0132q1r3 p0213p3021p3021q0r5 p0213p0132p0213q0r3 (by decide)
theorem p0213p1302q1n4d3m1u1_3 : value p0213 p1302 1 4 3 (.live [1, 3] 1) = 210 :=
  forced_value p0213 p1302 1 4 3 1 [1, 3] (by decide +kernel)
theorem p0213p1302p1302q1r3 : (dpRun 4 p0213 p1302 p1302 3).2 = 210 := by
  exact high_end p0213 p1302 p1302 3 (u := [1, 3]) (by decide) (by decide +kernel) p0213p1302q1n4d3m1u1_3
theorem p0213p1302q0n6d1m7u0_1 : value p0213 p1302 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u1_0_2 : value p0213 p1302 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u2_0_1 : value p0213 p1302 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u3_0_1 : value p0213 p1302 0 6 1 (.live [3, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u4_0_1 : value p0213 p1302 0 6 1 (.live [4, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u5_0_1 : value p0213 p1302 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p1302q0n5d2m3u0_1 : value p0213 p1302 0 5 2 (.live [0, 1] 3) = 37 := by
  refine node p0213 p1302 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n6d1m7u0_1 (join4 p0213p1302q0n6d1m7u1_0_2 (join4 p0213p1302q0n6d1m7u2_0_1 (join4 p0213p1302q0n6d1m7u3_0_1 (join4 p0213p1302q0n6d1m7u4_0_1 (join4 p0213p1302q0n6d1m7u5_0_1 doneSum4))))))
theorem p0213p1302q0n6d1m6u0_2 : value p0213 p1302 0 6 1 (.live [0, 2] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [0, 2] (by decide +kernel)
theorem p0213p1302q0n6d1m7u1_2 : value p0213 p1302 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
end Races.Cert
