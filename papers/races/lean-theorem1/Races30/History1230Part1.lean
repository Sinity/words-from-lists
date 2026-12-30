import Races30.History1230Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p1023q1n9d1m1u2_3_8 : value p1230 p1023 1 9 1 (.live [2, 3, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 3, 8] (by decide +kernel)
theorem p1230p1023q1n8d2m8u2_7_1 : value p1230 p1023 1 8 2 (.live [2, 7, 1] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 3, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_3_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n9d1m1u2_4_8 : value p1230 p1023 1 9 1 (.live [2, 4, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 4, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u3_4_8 : value p1230 p1023 1 9 1 (.live [3, 4, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 4, 8] (by decide +kernel)
theorem p1230p1023q1n8d2m8u3_7_1 : value p1230 p1023 1 8 2 (.live [3, 7, 1] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 4, 8] 1), (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_4_8 (join4 p1230p1023q1n9d1m1u3_4_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n9d1m1u2_5_8 : value p1230 p1023 1 9 1 (.live [2, 5, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 5, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u3_5_8 : value p1230 p1023 1 9 1 (.live [3, 5, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 5, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u4_5_8 : value p1230 p1023 1 9 1 (.live [4, 5, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [4, 5, 8] (by decide +kernel)
theorem p1230p1023q1n8d2m8u4_7_1 : value p1230 p1023 1 8 2 (.live [4, 7, 1] 8) = 30 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 5, 8] 1), (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_5_8 (join4 p1230p1023q1n9d1m1u3_5_8 (join4 p1230p1023q1n9d1m1u4_5_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n9d1m1u2_6_8 : value p1230 p1023 1 9 1 (.live [2, 6, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 6, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u3_6_8 : value p1230 p1023 1 9 1 (.live [3, 6, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 6, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u4_6_8 : value p1230 p1023 1 9 1 (.live [4, 6, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [4, 6, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u5_6_8 : value p1230 p1023 1 9 1 (.live [5, 6, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [5, 6, 8] (by decide +kernel)
theorem p1230p1023q1n8d2m8u5_7_1 : value p1230 p1023 1 8 2 (.live [5, 7, 1] 8) = 40 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 6, 8] 1), (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_6_8 (join4 p1230p1023q1n9d1m1u3_6_8 (join4 p1230p1023q1n9d1m1u4_6_8 (join4 p1230p1023q1n9d1m1u5_6_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n9d1m1u2_7_8 : value p1230 p1023 1 9 1 (.live [2, 7, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 7, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u3_7_8 : value p1230 p1023 1 9 1 (.live [3, 7, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 7, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u4_7_8 : value p1230 p1023 1 9 1 (.live [4, 7, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [4, 7, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u5_7_8 : value p1230 p1023 1 9 1 (.live [5, 7, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [5, 7, 8] (by decide +kernel)
theorem p1230p1023q1n9d1m1u6_7_8 : value p1230 p1023 1 9 1 (.live [6, 7, 8] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [6, 7, 8] (by decide +kernel)
theorem p1230p1023q1n8d2m8u6_7_1 : value p1230 p1023 1 8 2 (.live [6, 7, 1] 8) = 50 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 7, 8] 1), (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_7_8 (join4 p1230p1023q1n9d1m1u3_7_8 (join4 p1230p1023q1n9d1m1u4_7_8 (join4 p1230p1023q1n9d1m1u5_7_8 (join4 p1230p1023q1n9d1m1u6_7_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u7_6 : value p1230 p1023 1 8 2 (.live [7, 6] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u6_1 : value p1230 p1023 1 7 3 (.live [6, 1] 12) = 150 := by
  refine node p1230 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7, 1] 8), (.live [3, 7, 1] 8), (.live [4, 7, 1] 8), (.live [5, 7, 1] 8), (.live [6, 7, 1] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_7 (join4 p1230p1023q1n8d2m8u1_7 (join4 p1230p1023q1n8d2m8u2_7_1 (join4 p1230p1023q1n8d2m8u3_7_1 (join4 p1230p1023q1n8d2m8u4_7_1 (join4 p1230p1023q1n8d2m8u5_7_1 (join4 p1230p1023q1n8d2m8u6_7_1 (join4 p1230p1023q1n8d2m8u7_6 doneSum4))))))))
theorem p1230p1023q1n6d4m6u1_0 : value p1230 p1023 1 6 4 (.live [1, 0] 6) = 470 := by
  refine node p1230 p1023 (states := [(.live [0, 2] 12), (.live [1, 2, 0] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m12u0_2 (join4 p1230p1023q1n7d3m12u1_2_0 (join4 p1230p1023q1n7d3m12u2_1 (join4 p1230p1023q1n7d3m12u3_1 (join4 p1230p1023q1n7d3m12u4_1 (join4 p1230p1023q1n7d3m12u5_1 (join4 p1230p1023q1n7d3m12u6_1 doneSum4)))))))
theorem p1230p1023q1n8d2m8u0_1_4 : value p1230 p1023 1 8 2 (.live [0, 1, 4] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u1_0 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u0_3 : value p1230 p1023 1 7 3 (.live [0, 3] 12) = 10 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_1_4 (join4 p1230p1023q1n8d2m8u1_0 (join4 p1230p1023q1n8d2m8u2_0 (join4 p1230p1023q1n8d2m8u3_0 (join4 p1230p1023q1n8d2m8u4_0 (join4 p1230p1023q1n8d2m8u5_0 (join4 p1230p1023q1n8d2m8u6_0 (join4 p1230p1023q1n8d2m8u7_0 doneSum4))))))))
theorem p1230p1023q1n8d2m8u0_2_4 : value p1230 p1023 1 8 2 (.live [0, 2, 4] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u1_0 (join4 p1230p1023q1n9d1m1u2_0 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m9u1_2_4 : value p1230 p1023 1 8 2 (.live [1, 2, 4] 9) = 90 :=
  forced_value p1230 p1023 1 8 2 9 [1, 2, 4] (by decide +kernel)
theorem p1230p1023q1n7d3m12u1_3_0 : value p1230 p1023 1 7 3 (.live [1, 3, 0] 12) = 110 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_2_4 (join4 p1230p1023q1n8d2m9u1_2_4 (join4 p1230p1023q1n8d2m8u2_1 (join4 p1230p1023q1n8d2m8u3_1 (join4 p1230p1023q1n8d2m8u4_1 (join4 p1230p1023q1n8d2m8u5_1 (join4 p1230p1023q1n8d2m8u6_1 (join4 p1230p1023q1n8d2m8u7_1 doneSum4))))))))
theorem p1230p1023q1n9d1m1u3_0 : value p1230 p1023 1 9 1 (.live [3, 0] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 0] (by decide +kernel)
theorem p1230p1023q1n8d2m8u0_3_4 : value p1230 p1023 1 8 2 (.live [0, 3, 4] 8) = 30 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u1_0 (join4 p1230p1023q1n9d1m1u2_0 (join4 p1230p1023q1n9d1m1u3_0 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m9u1_3_4 : value p1230 p1023 1 8 2 (.live [1, 3, 4] 9) = 90 :=
  forced_value p1230 p1023 1 8 2 9 [1, 3, 4] (by decide +kernel)
theorem p1230p1023q1n8d2m9u2_3_4 : value p1230 p1023 1 8 2 (.live [2, 3, 4] 9) = 90 :=
  forced_value p1230 p1023 1 8 2 9 [2, 3, 4] (by decide +kernel)
theorem p1230p1023q1n7d3m12u2_3_0 : value p1230 p1023 1 7 3 (.live [2, 3, 0] 12) = 210 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 9), (.live [2, 3, 4] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_3_4 (join4 p1230p1023q1n8d2m9u1_3_4 (join4 p1230p1023q1n8d2m9u2_3_4 (join4 p1230p1023q1n8d2m8u3_2 (join4 p1230p1023q1n8d2m8u4_2 (join4 p1230p1023q1n8d2m8u5_2 (join4 p1230p1023q1n8d2m8u6_2 (join4 p1230p1023q1n8d2m8u7_2 doneSum4))))))))
theorem p1230p1023q1n8d2m8u2_4 : value p1230 p1023 1 8 2 (.live [2, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u3_4_2 : value p1230 p1023 1 8 2 (.live [3, 4, 2] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_4_5 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u3_2 : value p1230 p1023 1 7 3 (.live [3, 2] 12) = 10 := by
  refine node p1230 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_4 (join4 p1230p1023q1n8d2m8u1_4 (join4 p1230p1023q1n8d2m8u2_4 (join4 p1230p1023q1n8d2m8u3_4_2 (join4 p1230p1023q1n8d2m8u4_3 (join4 p1230p1023q1n8d2m8u5_3 (join4 p1230p1023q1n8d2m8u6_3 (join4 p1230p1023q1n8d2m8u7_3 doneSum4))))))))
theorem p1230p1023q1n8d2m8u2_5 : value p1230 p1023 1 8 2 (.live [2, 5] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u3_5_2 : value p1230 p1023 1 8 2 (.live [3, 5, 2] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_4_6 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u4_5_2 : value p1230 p1023 1 8 2 (.live [4, 5, 2] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_5_6 (join4 p1230p1023q1n9d1m1u4_5_6 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u4_2 : value p1230 p1023 1 7 3 (.live [4, 2] 12) = 30 := by
  refine node p1230 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_5 (join4 p1230p1023q1n8d2m8u1_5 (join4 p1230p1023q1n8d2m8u2_5 (join4 p1230p1023q1n8d2m8u3_5_2 (join4 p1230p1023q1n8d2m8u4_5_2 (join4 p1230p1023q1n8d2m8u5_4 (join4 p1230p1023q1n8d2m8u6_4 (join4 p1230p1023q1n8d2m8u7_4 doneSum4))))))))
theorem p1230p1023q1n8d2m8u2_6 : value p1230 p1023 1 8 2 (.live [2, 6] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u3_6_2 : value p1230 p1023 1 8 2 (.live [3, 6, 2] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_4_7 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u4_6_2 : value p1230 p1023 1 8 2 (.live [4, 6, 2] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_5_7 (join4 p1230p1023q1n9d1m1u4_5_7 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u5_6_2 : value p1230 p1023 1 8 2 (.live [5, 6, 2] 8) = 30 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_6_7 (join4 p1230p1023q1n9d1m1u4_6_7 (join4 p1230p1023q1n9d1m1u5_6_7 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u5_2 : value p1230 p1023 1 7 3 (.live [5, 2] 12) = 60 := by
  refine node p1230 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_6 (join4 p1230p1023q1n8d2m8u1_6 (join4 p1230p1023q1n8d2m8u2_6 (join4 p1230p1023q1n8d2m8u3_6_2 (join4 p1230p1023q1n8d2m8u4_6_2 (join4 p1230p1023q1n8d2m8u5_6_2 (join4 p1230p1023q1n8d2m8u6_5 (join4 p1230p1023q1n8d2m8u7_5 doneSum4))))))))
theorem p1230p1023q1n8d2m8u2_7 : value p1230 p1023 1 8 2 (.live [2, 7] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u3_7_2 : value p1230 p1023 1 8 2 (.live [3, 7, 2] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_4_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u4_7_2 : value p1230 p1023 1 8 2 (.live [4, 7, 2] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_5_8 (join4 p1230p1023q1n9d1m1u4_5_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u5_7_2 : value p1230 p1023 1 8 2 (.live [5, 7, 2] 8) = 30 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_6_8 (join4 p1230p1023q1n9d1m1u4_6_8 (join4 p1230p1023q1n9d1m1u5_6_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n8d2m8u6_7_2 : value p1230 p1023 1 8 2 (.live [6, 7, 2] 8) = 40 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u3_7_8 (join4 p1230p1023q1n9d1m1u4_7_8 (join4 p1230p1023q1n9d1m1u5_7_8 (join4 p1230p1023q1n9d1m1u6_7_8 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u6_2 : value p1230 p1023 1 7 3 (.live [6, 2] 12) = 100 := by
  refine node p1230 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_7 (join4 p1230p1023q1n8d2m8u1_7 (join4 p1230p1023q1n8d2m8u2_7 (join4 p1230p1023q1n8d2m8u3_7_2 (join4 p1230p1023q1n8d2m8u4_7_2 (join4 p1230p1023q1n8d2m8u5_7_2 (join4 p1230p1023q1n8d2m8u6_7_2 (join4 p1230p1023q1n8d2m8u7_6 doneSum4))))))))
theorem p1230p1023q1n6d4m6u2_0 : value p1230 p1023 1 6 4 (.live [2, 0] 6) = 530 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 12), (.live [1, 3, 0] 12), (.live [2, 3, 0] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m12u0_3 (join4 p1230p1023q1n7d3m12u1_3_0 (join4 p1230p1023q1n7d3m12u2_3_0 (join4 p1230p1023q1n7d3m12u3_2 (join4 p1230p1023q1n7d3m12u4_2 (join4 p1230p1023q1n7d3m12u5_2 (join4 p1230p1023q1n7d3m12u6_2 doneSum4)))))))
theorem p1230p1023q1n6d4m7u3_0 : value p1230 p1023 1 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u4_0 : value p1230 p1023 1 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u5_0 : value p1230 p1023 1 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n5d5m3u0_2_3 : value p1230 p1023 1 5 5 (.live [0, 2, 3] 3) = 20509 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n6d4m7u0_1_3 (join4 p1230p1023q1n6d4m6u1_0 (join4 p1230p1023q1n6d4m6u2_0 (join4 p1230p1023q1n6d4m7u3_0 (join4 p1230p1023q1n6d4m7u4_0 (join4 p1230p1023q1n6d4m7u5_0 doneSum4))))))
theorem p1230p1023q1n9d1m8u0_1_4 : value p1230 p1023 1 9 1 (.live [0, 1, 4] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u0_3 : value p1230 p1023 1 8 2 (.live [0, 3] 12) = 1 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_1_4 (join4 p1230p1023q1n9d1m8u1_0 (join4 p1230p1023q1n9d1m8u2_0 (join4 p1230p1023q1n9d1m8u3_0 (join4 p1230p1023q1n9d1m8u4_0 (join4 p1230p1023q1n9d1m8u5_0 (join4 p1230p1023q1n9d1m8u6_0 (join4 p1230p1023q1n9d1m8u7_0 (join4 p1230p1023q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_2_4 : value p1230 p1023 1 9 1 (.live [0, 2, 4] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u1_2_4 : value p1230 p1023 1 9 1 (.live [1, 2, 4] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [1, 2, 4] (by decide +kernel)
theorem p1230p1023q1n8d2m12u1_3_0 : value p1230 p1023 1 8 2 (.live [1, 3, 0] 12) = 12 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_4 (join4 p1230p1023q1n9d1m9u1_2_4 (join4 p1230p1023q1n9d1m8u2_1 (join4 p1230p1023q1n9d1m8u3_1 (join4 p1230p1023q1n9d1m8u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u0_3_4 : value p1230 p1023 1 9 1 (.live [0, 3, 4] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m9u1_3_4 : value p1230 p1023 1 9 1 (.live [1, 3, 4] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [1, 3, 4] (by decide +kernel)
theorem p1230p1023q1n9d1m9u2_3_4 : value p1230 p1023 1 9 1 (.live [2, 3, 4] 9) = 10 :=
  forced_value p1230 p1023 1 9 1 9 [2, 3, 4] (by decide +kernel)
theorem p1230p1023q1n8d2m12u2_3_0 : value p1230 p1023 1 8 2 (.live [2, 3, 0] 12) = 23 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 9), (.live [2, 3, 4] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_4 (join4 p1230p1023q1n9d1m9u1_3_4 (join4 p1230p1023q1n9d1m9u2_3_4 (join4 p1230p1023q1n9d1m8u3_2 (join4 p1230p1023q1n9d1m8u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_4 : value p1230 p1023 1 9 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_4_2 : value p1230 p1023 1 9 1 (.live [3, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u3_2 : value p1230 p1023 1 8 2 (.live [3, 2] 12) = 1 := by
  refine node p1230 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_4 (join4 p1230p1023q1n9d1m8u1_4 (join4 p1230p1023q1n9d1m8u2_4 (join4 p1230p1023q1n9d1m8u3_4_2 (join4 p1230p1023q1n9d1m8u4_3 (join4 p1230p1023q1n9d1m8u5_3 (join4 p1230p1023q1n9d1m8u6_3 (join4 p1230p1023q1n9d1m8u7_3 (join4 p1230p1023q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_5 : value p1230 p1023 1 9 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_5_2 : value p1230 p1023 1 9 1 (.live [3, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_5_2 : value p1230 p1023 1 9 1 (.live [4, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u4_2 : value p1230 p1023 1 8 2 (.live [4, 2] 12) = 3 := by
  refine node p1230 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_5 (join4 p1230p1023q1n9d1m8u1_5 (join4 p1230p1023q1n9d1m8u2_5 (join4 p1230p1023q1n9d1m8u3_5_2 (join4 p1230p1023q1n9d1m8u4_5_2 (join4 p1230p1023q1n9d1m8u5_4 (join4 p1230p1023q1n9d1m8u6_4 (join4 p1230p1023q1n9d1m8u7_4 (join4 p1230p1023q1n9d1m8u8_4 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_6 : value p1230 p1023 1 9 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_6_2 : value p1230 p1023 1 9 1 (.live [3, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_6_2 : value p1230 p1023 1 9 1 (.live [4, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_6_2 : value p1230 p1023 1 9 1 (.live [5, 6, 2] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u5_2 : value p1230 p1023 1 8 2 (.live [5, 2] 12) = 6 := by
  refine node p1230 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_6 (join4 p1230p1023q1n9d1m8u1_6 (join4 p1230p1023q1n9d1m8u2_6 (join4 p1230p1023q1n9d1m8u3_6_2 (join4 p1230p1023q1n9d1m8u4_6_2 (join4 p1230p1023q1n9d1m8u5_6_2 (join4 p1230p1023q1n9d1m8u6_5 (join4 p1230p1023q1n9d1m8u7_5 (join4 p1230p1023q1n9d1m8u8_5 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_7 : value p1230 p1023 1 9 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_7_2 : value p1230 p1023 1 9 1 (.live [3, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_7_2 : value p1230 p1023 1 9 1 (.live [4, 7, 2] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_7_2 : value p1230 p1023 1 9 1 (.live [5, 7, 2] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_7_2 : value p1230 p1023 1 9 1 (.live [6, 7, 2] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u6_2 : value p1230 p1023 1 8 2 (.live [6, 2] 12) = 10 := by
  refine node p1230 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_7 (join4 p1230p1023q1n9d1m8u1_7 (join4 p1230p1023q1n9d1m8u2_7 (join4 p1230p1023q1n9d1m8u3_7_2 (join4 p1230p1023q1n9d1m8u4_7_2 (join4 p1230p1023q1n9d1m8u5_7_2 (join4 p1230p1023q1n9d1m8u6_7_2 (join4 p1230p1023q1n9d1m8u7_6 (join4 p1230p1023q1n9d1m8u8_6 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u2_8 : value p1230 p1023 1 9 1 (.live [2, 8] 8) = 0 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u3_8_2 : value p1230 p1023 1 9 1 (.live [3, 8, 2] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u4_8_2 : value p1230 p1023 1 9 1 (.live [4, 8, 2] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u5_8_2 : value p1230 p1023 1 9 1 (.live [5, 8, 2] 8) = 3 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u6_8_2 : value p1230 p1023 1 9 1 (.live [6, 8, 2] 8) = 4 := by
  decide +kernel
theorem p1230p1023q1n9d1m8u7_8_2 : value p1230 p1023 1 9 1 (.live [7, 8, 2] 8) = 5 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u7_2 : value p1230 p1023 1 8 2 (.live [7, 2] 12) = 15 := by
  refine node p1230 p1023 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8, 2] 8), (.live [4, 8, 2] 8), (.live [5, 8, 2] 8), (.live [6, 8, 2] 8), (.live [7, 8, 2] 8), (.live [8, 7] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_8 (join4 p1230p1023q1n9d1m8u1_8 (join4 p1230p1023q1n9d1m8u2_8 (join4 p1230p1023q1n9d1m8u3_8_2 (join4 p1230p1023q1n9d1m8u4_8_2 (join4 p1230p1023q1n9d1m8u5_8_2 (join4 p1230p1023q1n9d1m8u6_8_2 (join4 p1230p1023q1n9d1m8u7_8_2 (join4 p1230p1023q1n9d1m8u8_7 doneSum4)))))))))
theorem p1230p1023q1n7d3m14u2_0 : value p1230 p1023 1 7 3 (.live [2, 0] 14) = 71 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 12), (.live [1, 3, 0] 12), (.live [2, 3, 0] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3 (join4 p1230p1023q1n8d2m12u1_3_0 (join4 p1230p1023q1n8d2m12u2_3_0 (join4 p1230p1023q1n8d2m12u3_2 (join4 p1230p1023q1n8d2m12u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n6d4m7u0_2_3 : value p1230 p1023 1 6 4 (.live [0, 2, 3] 7) = 3740 := by
  refine node p1230 p1023 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u1_0 (join4 p1230p1023q1n7d3m14u2_0 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n9d1m8u1_2_4 : value p1230 p1023 1 9 1 (.live [1, 2, 4] 8) = 1 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u1_3 : value p1230 p1023 1 8 2 (.live [1, 3] 12) = 3 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_2_4 (join4 p1230p1023q1n9d1m8u1_2_4 (join4 p1230p1023q1n9d1m8u2_1 (join4 p1230p1023q1n9d1m8u3_1 (join4 p1230p1023q1n9d1m8u4_1 (join4 p1230p1023q1n9d1m8u5_1 (join4 p1230p1023q1n9d1m8u6_1 (join4 p1230p1023q1n9d1m8u7_1 (join4 p1230p1023q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p1023q1n9d1m8u1_3_4 : value p1230 p1023 1 9 1 (.live [1, 3, 4] 8) = 2 := by
  decide +kernel
theorem p1230p1023q1n8d2m12u2_3_1 : value p1230 p1023 1 8 2 (.live [2, 3, 1] 12) = 15 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n9d1m8u0_3_4 (join4 p1230p1023q1n9d1m8u1_3_4 (join4 p1230p1023q1n9d1m9u2_3_4 (join4 p1230p1023q1n9d1m8u3_2 (join4 p1230p1023q1n9d1m8u4_2 (join4 p1230p1023q1n9d1m8u5_2 (join4 p1230p1023q1n9d1m8u6_2 (join4 p1230p1023q1n9d1m8u7_2 (join4 p1230p1023q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p1023q1n7d3m14u2_1 : value p1230 p1023 1 7 3 (.live [2, 1] 14) = 54 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 12), (.live [1, 3] 12), (.live [2, 3, 1] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m12u0_3 (join4 p1230p1023q1n8d2m12u1_3 (join4 p1230p1023q1n8d2m12u2_3_1 (join4 p1230p1023q1n8d2m12u3_2 (join4 p1230p1023q1n8d2m12u4_2 (join4 p1230p1023q1n8d2m12u5_2 (join4 p1230p1023q1n8d2m12u6_2 (join4 p1230p1023q1n8d2m12u7_2 doneSum4))))))))
theorem p1230p1023q1n6d4m7u1_2_3 : value p1230 p1023 1 6 4 (.live [1, 2, 3] 7) = 4374 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 p1230p1023q1n7d3m14u2_1 (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n9d1m1u2_1 : value p1230 p1023 1 9 1 (.live [2, 1] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [2, 1] (by decide +kernel)
theorem p1230p1023q1n8d2m8u1_2_4 : value p1230 p1023 1 8 2 (.live [1, 2, 4] 8) = 10 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_1 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u1_3 : value p1230 p1023 1 7 3 (.live [1, 3] 12) = 30 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_2_4 (join4 p1230p1023q1n8d2m8u1_2_4 (join4 p1230p1023q1n8d2m8u2_1 (join4 p1230p1023q1n8d2m8u3_1 (join4 p1230p1023q1n8d2m8u4_1 (join4 p1230p1023q1n8d2m8u5_1 (join4 p1230p1023q1n8d2m8u6_1 (join4 p1230p1023q1n8d2m8u7_1 doneSum4))))))))
theorem p1230p1023q1n9d1m1u3_1 : value p1230 p1023 1 9 1 (.live [3, 1] 1) = 10 :=
  forced_value p1230 p1023 1 9 1 1 [3, 1] (by decide +kernel)
theorem p1230p1023q1n8d2m8u1_3_4 : value p1230 p1023 1 8 2 (.live [1, 3, 4] 8) = 20 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 p1230p1023q1n9d1m1u2_1 (join4 p1230p1023q1n9d1m1u3_1 (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) (join4 (dead p1230 p1023 1 9 1) doneSum4)))))))))
theorem p1230p1023q1n7d3m12u2_3_1 : value p1230 p1023 1 7 3 (.live [2, 3, 1] 12) = 140 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n8d2m8u0_3_4 (join4 p1230p1023q1n8d2m8u1_3_4 (join4 p1230p1023q1n8d2m9u2_3_4 (join4 p1230p1023q1n8d2m8u3_2 (join4 p1230p1023q1n8d2m8u4_2 (join4 p1230p1023q1n8d2m8u5_2 (join4 p1230p1023q1n8d2m8u6_2 (join4 p1230p1023q1n8d2m8u7_2 doneSum4))))))))
theorem p1230p1023q1n6d4m6u2_1 : value p1230 p1023 1 6 4 (.live [2, 1] 6) = 380 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 12), (.live [1, 3] 12), (.live [2, 3, 1] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m12u0_3 (join4 p1230p1023q1n7d3m12u1_3 (join4 p1230p1023q1n7d3m12u2_3_1 (join4 p1230p1023q1n7d3m12u3_2 (join4 p1230p1023q1n7d3m12u4_2 (join4 p1230p1023q1n7d3m12u5_2 (join4 p1230p1023q1n7d3m12u6_2 doneSum4)))))))
theorem p1230p1023q1n6d4m7u3_1 : value p1230 p1023 1 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u4_1 : value p1230 p1023 1 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n6d4m7u5_1 : value p1230 p1023 1 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) (join4 (full p1230 p1023 1 7 3) doneSum4)))))))
theorem p1230p1023q1n5d5m3u1_2_3 : value p1230 p1023 1 5 5 (.live [1, 2, 3] 3) = 23614 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 6), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n6d4m7u0_2_3 (join4 p1230p1023q1n6d4m7u1_2_3 (join4 p1230p1023q1n6d4m6u2_1 (join4 p1230p1023q1n6d4m7u3_1 (join4 p1230p1023q1n6d4m7u4_1 (join4 p1230p1023q1n6d4m7u5_1 doneSum4))))))
theorem p1230p1023q1n8d2m1u1_0 : value p1230 p1023 1 8 2 (.live [1, 0] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [1, 0] (by decide +kernel)
theorem p1230p1023q1n7d3m8u0_1_4 : value p1230 p1023 1 7 3 (.live [0, 1, 4] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u1_0 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u1_0 : value p1230 p1023 1 7 3 (.live [1, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u2_0 : value p1230 p1023 1 7 3 (.live [2, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u3_0 : value p1230 p1023 1 7 3 (.live [3, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u4_0 : value p1230 p1023 1 7 3 (.live [4, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u5_0 : value p1230 p1023 1 7 3 (.live [5, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_0 : value p1230 p1023 1 7 3 (.live [6, 0] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u0_3 : value p1230 p1023 1 6 4 (.live [0, 3] 4) = 90 := by
  refine node p1230 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_1_4 (join4 p1230p1023q1n7d3m8u1_0 (join4 p1230p1023q1n7d3m8u2_0 (join4 p1230p1023q1n7d3m8u3_0 (join4 p1230p1023q1n7d3m8u4_0 (join4 p1230p1023q1n7d3m8u5_0 (join4 p1230p1023q1n7d3m8u6_0 doneSum4)))))))
theorem p1230p1023q1n8d2m1u2_0 : value p1230 p1023 1 8 2 (.live [2, 0] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [2, 0] (by decide +kernel)
theorem p1230p1023q1n7d3m8u0_2_4 : value p1230 p1023 1 7 3 (.live [0, 2, 4] 8) = 180 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u1_0 (join4 p1230p1023q1n8d2m1u2_0 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u2_1 : value p1230 p1023 1 8 2 (.live [2, 1] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [2, 1] (by decide +kernel)
theorem p1230p1023q1n7d3m8u1_2_4 : value p1230 p1023 1 7 3 (.live [1, 2, 4] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u2_1 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u2_1 : value p1230 p1023 1 7 3 (.live [2, 1] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u3_1 : value p1230 p1023 1 7 3 (.live [3, 1] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u4_1 : value p1230 p1023 1 7 3 (.live [4, 1] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u5_1 : value p1230 p1023 1 7 3 (.live [5, 1] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_1 : value p1230 p1023 1 7 3 (.live [6, 1] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u1_3 : value p1230 p1023 1 6 4 (.live [1, 3] 4) = 270 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_2_4 (join4 p1230p1023q1n7d3m8u1_2_4 (join4 p1230p1023q1n7d3m8u2_1 (join4 p1230p1023q1n7d3m8u3_1 (join4 p1230p1023q1n7d3m8u4_1 (join4 p1230p1023q1n7d3m8u5_1 (join4 p1230p1023q1n7d3m8u6_1 doneSum4)))))))
theorem p1230p1023q1n8d2m1u3_0 : value p1230 p1023 1 8 2 (.live [3, 0] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 0] (by decide +kernel)
theorem p1230p1023q1n7d3m8u0_3_4 : value p1230 p1023 1 7 3 (.live [0, 3, 4] 8) = 270 := by
  refine node p1230 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u1_0 (join4 p1230p1023q1n8d2m1u2_0 (join4 p1230p1023q1n8d2m1u3_0 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_1 : value p1230 p1023 1 8 2 (.live [3, 1] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 1] (by decide +kernel)
theorem p1230p1023q1n7d3m8u1_3_4 : value p1230 p1023 1 7 3 (.live [1, 3, 4] 8) = 180 := by
  refine node p1230 p1023 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u2_1 (join4 p1230p1023q1n8d2m1u3_1 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_2 : value p1230 p1023 1 8 2 (.live [3, 2] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 2] (by decide +kernel)
theorem p1230p1023q1n7d3m8u2_3_4 : value p1230 p1023 1 7 3 (.live [2, 3, 4] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_2 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u3_2 : value p1230 p1023 1 7 3 (.live [3, 2] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u4_2 : value p1230 p1023 1 7 3 (.live [4, 2] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u5_2 : value p1230 p1023 1 7 3 (.live [5, 2] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_2 : value p1230 p1023 1 7 3 (.live [6, 2] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u2_3_1 : value p1230 p1023 1 6 4 (.live [2, 3, 1] 4) = 540 := by
  refine node p1230 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_3_4 (join4 p1230p1023q1n7d3m8u1_3_4 (join4 p1230p1023q1n7d3m8u2_3_4 (join4 p1230p1023q1n7d3m8u3_2 (join4 p1230p1023q1n7d3m8u4_2 (join4 p1230p1023q1n7d3m8u5_2 (join4 p1230p1023q1n7d3m8u6_2 doneSum4)))))))
theorem p1230p1023q1n7d3m8u0_4 : value p1230 p1023 1 7 3 (.live [0, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u1_4 : value p1230 p1023 1 7 3 (.live [1, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u2_4 : value p1230 p1023 1 7 3 (.live [2, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_4_5 : value p1230 p1023 1 8 2 (.live [3, 4, 5] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 4, 5] (by decide +kernel)
theorem p1230p1023q1n7d3m8u3_4_2 : value p1230 p1023 1 7 3 (.live [3, 4, 2] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_4_5 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u4_3 : value p1230 p1023 1 7 3 (.live [4, 3] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u5_3 : value p1230 p1023 1 7 3 (.live [5, 3] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_3 : value p1230 p1023 1 7 3 (.live [6, 3] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u3_2 : value p1230 p1023 1 6 4 (.live [3, 2] 4) = 90 := by
  refine node p1230 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_4 (join4 p1230p1023q1n7d3m8u1_4 (join4 p1230p1023q1n7d3m8u2_4 (join4 p1230p1023q1n7d3m8u3_4_2 (join4 p1230p1023q1n7d3m8u4_3 (join4 p1230p1023q1n7d3m8u5_3 (join4 p1230p1023q1n7d3m8u6_3 doneSum4)))))))
theorem p1230p1023q1n7d3m8u0_5 : value p1230 p1023 1 7 3 (.live [0, 5] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u1_5 : value p1230 p1023 1 7 3 (.live [1, 5] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u2_5 : value p1230 p1023 1 7 3 (.live [2, 5] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_4_6 : value p1230 p1023 1 8 2 (.live [3, 4, 6] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 4, 6] (by decide +kernel)
theorem p1230p1023q1n7d3m8u3_5_2 : value p1230 p1023 1 7 3 (.live [3, 5, 2] 8) = 90 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_4_6 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n8d2m1u3_5_6 : value p1230 p1023 1 8 2 (.live [3, 5, 6] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [3, 5, 6] (by decide +kernel)
theorem p1230p1023q1n8d2m1u4_5_6 : value p1230 p1023 1 8 2 (.live [4, 5, 6] 1) = 90 :=
  forced_value p1230 p1023 1 8 2 1 [4, 5, 6] (by decide +kernel)
theorem p1230p1023q1n7d3m8u4_5_2 : value p1230 p1023 1 7 3 (.live [4, 5, 2] 8) = 180 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 p1230p1023q1n8d2m1u3_5_6 (join4 p1230p1023q1n8d2m1u4_5_6 (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u5_4 : value p1230 p1023 1 7 3 (.live [5, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n7d3m8u6_4 : value p1230 p1023 1 7 3 (.live [6, 4] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
theorem p1230p1023q1n6d4m4u4_2 : value p1230 p1023 1 6 4 (.live [4, 2] 4) = 270 := by
  refine node p1230 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q1n7d3m8u0_5 (join4 p1230p1023q1n7d3m8u1_5 (join4 p1230p1023q1n7d3m8u2_5 (join4 p1230p1023q1n7d3m8u3_5_2 (join4 p1230p1023q1n7d3m8u4_5_2 (join4 p1230p1023q1n7d3m8u5_4 (join4 p1230p1023q1n7d3m8u6_4 doneSum4)))))))
theorem p1230p1023q1n7d3m8u0_6 : value p1230 p1023 1 7 3 (.live [0, 6] 8) = 0 := by
  refine node p1230 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) (join4 (dead p1230 p1023 1 8 2) doneSum4))))))))
end Races.Cert
