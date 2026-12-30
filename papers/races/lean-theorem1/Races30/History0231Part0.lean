import Races30.FourBase
import Races30.History0213
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0231p1023q1n6d3m7u0_1_2 : value p0231 p1023 1 6 3 (.live [0, 1, 2] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [0, 1, 2] (by decide +kernel)
theorem p0231p1023q1n8d1m8u0_1_3 : value p0231 p1023 1 8 1 (.live [0, 1, 3] 8) = 1 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_0 : value p0231 p1023 1 8 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_0 : value p0231 p1023 1 8 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_0 : value p0231 p1023 1 8 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_0 : value p0231 p1023 1 8 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_0 : value p0231 p1023 1 8 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_0 : value p0231 p1023 1 8 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_0 : value p0231 p1023 1 8 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u0_2 : value p0231 p1023 1 7 2 (.live [0, 2] 12) = 1 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_1_3 (join4 p0231p1023q1n8d1m8u1_0 (join4 p0231p1023q1n8d1m8u2_0 (join4 p0231p1023q1n8d1m8u3_0 (join4 p0231p1023q1n8d1m8u4_0 (join4 p0231p1023q1n8d1m8u5_0 (join4 p0231p1023q1n8d1m8u6_0 (join4 p0231p1023q1n8d1m8u7_0 doneSum4))))))))
theorem p0231p1023q1n8d1m9u0_2_3 : value p0231 p1023 1 8 1 (.live [0, 2, 3] 9) = 9 :=
  forced_value p0231 p1023 1 8 1 9 [0, 2, 3] (by decide +kernel)
theorem p0231p1023q1n8d1m8u1_2_3 : value p0231 p1023 1 8 1 (.live [1, 2, 3] 8) = 1 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_1 : value p0231 p1023 1 8 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_1 : value p0231 p1023 1 8 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_1 : value p0231 p1023 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_1 : value p0231 p1023 1 8 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_1 : value p0231 p1023 1 8 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_1 : value p0231 p1023 1 8 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u1_2_0 : value p0231 p1023 1 7 2 (.live [1, 2, 0] 12) = 10 := by
  refine node p0231 p1023 (states := [(.live [0, 2, 3] 9), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m9u0_2_3 (join4 p0231p1023q1n8d1m8u1_2_3 (join4 p0231p1023q1n8d1m8u2_1 (join4 p0231p1023q1n8d1m8u3_1 (join4 p0231p1023q1n8d1m8u4_1 (join4 p0231p1023q1n8d1m8u5_1 (join4 p0231p1023q1n8d1m8u6_1 (join4 p0231p1023q1n8d1m8u7_1 doneSum4))))))))
theorem p0231p1023q1n8d1m8u0_3 : value p0231 p1023 1 8 1 (.live [0, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_3 : value p0231 p1023 1 8 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_3_1 : value p0231 p1023 1 8 1 (.live [2, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_2 : value p0231 p1023 1 8 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_2 : value p0231 p1023 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_2 : value p0231 p1023 1 8 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_2 : value p0231 p1023 1 8 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_2 : value p0231 p1023 1 8 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u2_1 : value p0231 p1023 1 7 2 (.live [2, 1] 12) = 2 := by
  refine node p0231 p1023 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3, 1] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_3 (join4 p0231p1023q1n8d1m8u1_3 (join4 p0231p1023q1n8d1m8u2_3_1 (join4 p0231p1023q1n8d1m8u3_2 (join4 p0231p1023q1n8d1m8u4_2 (join4 p0231p1023q1n8d1m8u5_2 (join4 p0231p1023q1n8d1m8u6_2 (join4 p0231p1023q1n8d1m8u7_2 doneSum4))))))))
theorem p0231p1023q1n8d1m8u0_4 : value p0231 p1023 1 8 1 (.live [0, 4] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_4 : value p0231 p1023 1 8 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_4_1 : value p0231 p1023 1 8 1 (.live [2, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_4_1 : value p0231 p1023 1 8 1 (.live [3, 4, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_3 : value p0231 p1023 1 8 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_3 : value p0231 p1023 1 8 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_3 : value p0231 p1023 1 8 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_3 : value p0231 p1023 1 8 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u3_1 : value p0231 p1023 1 7 2 (.live [3, 1] 12) = 4 := by
  refine node p0231 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4, 1] 8), (.live [3, 4, 1] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_4 (join4 p0231p1023q1n8d1m8u1_4 (join4 p0231p1023q1n8d1m8u2_4_1 (join4 p0231p1023q1n8d1m8u3_4_1 (join4 p0231p1023q1n8d1m8u4_3 (join4 p0231p1023q1n8d1m8u5_3 (join4 p0231p1023q1n8d1m8u6_3 (join4 p0231p1023q1n8d1m8u7_3 doneSum4))))))))
theorem p0231p1023q1n8d1m8u0_5 : value p0231 p1023 1 8 1 (.live [0, 5] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_5 : value p0231 p1023 1 8 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_5_1 : value p0231 p1023 1 8 1 (.live [2, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_5_1 : value p0231 p1023 1 8 1 (.live [3, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_5_1 : value p0231 p1023 1 8 1 (.live [4, 5, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_4 : value p0231 p1023 1 8 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_4 : value p0231 p1023 1 8 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_4 : value p0231 p1023 1 8 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u4_1 : value p0231 p1023 1 7 2 (.live [4, 1] 12) = 6 := by
  refine node p0231 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5, 1] 8), (.live [3, 5, 1] 8), (.live [4, 5, 1] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_5 (join4 p0231p1023q1n8d1m8u1_5 (join4 p0231p1023q1n8d1m8u2_5_1 (join4 p0231p1023q1n8d1m8u3_5_1 (join4 p0231p1023q1n8d1m8u4_5_1 (join4 p0231p1023q1n8d1m8u5_4 (join4 p0231p1023q1n8d1m8u6_4 (join4 p0231p1023q1n8d1m8u7_4 doneSum4))))))))
theorem p0231p1023q1n8d1m8u0_6 : value p0231 p1023 1 8 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_6 : value p0231 p1023 1 8 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_6_1 : value p0231 p1023 1 8 1 (.live [2, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_6_1 : value p0231 p1023 1 8 1 (.live [3, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_6_1 : value p0231 p1023 1 8 1 (.live [4, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_6_1 : value p0231 p1023 1 8 1 (.live [5, 6, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_5 : value p0231 p1023 1 8 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_5 : value p0231 p1023 1 8 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u5_1 : value p0231 p1023 1 7 2 (.live [5, 1] 12) = 8 := by
  refine node p0231 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6, 1] 8), (.live [3, 6, 1] 8), (.live [4, 6, 1] 8), (.live [5, 6, 1] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_6 (join4 p0231p1023q1n8d1m8u1_6 (join4 p0231p1023q1n8d1m8u2_6_1 (join4 p0231p1023q1n8d1m8u3_6_1 (join4 p0231p1023q1n8d1m8u4_6_1 (join4 p0231p1023q1n8d1m8u5_6_1 (join4 p0231p1023q1n8d1m8u6_5 (join4 p0231p1023q1n8d1m8u7_5 doneSum4))))))))
theorem p0231p1023q1n8d1m8u0_7 : value p0231 p1023 1 8 1 (.live [0, 7] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u1_7 : value p0231 p1023 1 8 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u2_7_1 : value p0231 p1023 1 8 1 (.live [2, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u3_7_1 : value p0231 p1023 1 8 1 (.live [3, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u4_7_1 : value p0231 p1023 1 8 1 (.live [4, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u5_7_1 : value p0231 p1023 1 8 1 (.live [5, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u6_7_1 : value p0231 p1023 1 8 1 (.live [6, 7, 1] 8) = 2 := by
  decide +kernel
theorem p0231p1023q1n8d1m8u7_6 : value p0231 p1023 1 8 1 (.live [7, 6] 8) = 0 := by
  decide +kernel
theorem p0231p1023q1n7d2m12u6_1 : value p0231 p1023 1 7 2 (.live [6, 1] 12) = 10 := by
  refine node p0231 p1023 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7, 1] 8), (.live [3, 7, 1] 8), (.live [4, 7, 1] 8), (.live [5, 7, 1] 8), (.live [6, 7, 1] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m8u0_7 (join4 p0231p1023q1n8d1m8u1_7 (join4 p0231p1023q1n8d1m8u2_7_1 (join4 p0231p1023q1n8d1m8u3_7_1 (join4 p0231p1023q1n8d1m8u4_7_1 (join4 p0231p1023q1n8d1m8u5_7_1 (join4 p0231p1023q1n8d1m8u6_7_1 (join4 p0231p1023q1n8d1m8u7_6 doneSum4))))))))
theorem p0231p1023q1n6d3m6u1_0 : value p0231 p1023 1 6 3 (.live [1, 0] 6) = 41 := by
  refine node p0231 p1023 (states := [(.live [0, 2] 12), (.live [1, 2, 0] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m12u0_2 (join4 p0231p1023q1n7d2m12u1_2_0 (join4 p0231p1023q1n7d2m12u2_1 (join4 p0231p1023q1n7d2m12u3_1 (join4 p0231p1023q1n7d2m12u4_1 (join4 p0231p1023q1n7d2m12u5_1 (join4 p0231p1023q1n7d2m12u6_1 doneSum4)))))))
theorem p0231p1023q1n6d3m7u2_0 : value p0231 p1023 1 6 3 (.live [2, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [2, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u3_0 : value p0231 p1023 1 6 3 (.live [3, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [3, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u4_0 : value p0231 p1023 1 6 3 (.live [4, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [4, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u5_0 : value p0231 p1023 1 6 3 (.live [5, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [5, 0] (by decide +kernel)
theorem p0231p1023q1n5d4m3u0_1_3 : value p0231 p1023 1 5 4 (.live [0, 1, 3] 3) = 2561 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n6d3m7u0_1_2 (join4 p0231p1023q1n6d3m6u1_0 (join4 p0231p1023q1n6d3m7u2_0 (join4 p0231p1023q1n6d3m7u3_0 (join4 p0231p1023q1n6d3m7u4_0 (join4 p0231p1023q1n6d3m7u5_0 doneSum4))))))
theorem p0231p1023q1n8d1m1u1_0 : value p0231 p1023 1 8 1 (.live [1, 0] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 0] (by decide +kernel)
theorem p0231p1023q1n7d2m8u0_1_3 : value p0231 p1023 1 7 2 (.live [0, 1, 3] 8) = 9 := by
  refine node p0231 p1023 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u1_0 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_0 : value p0231 p1023 1 7 2 (.live [1, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u2_0 : value p0231 p1023 1 7 2 (.live [2, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u3_0 : value p0231 p1023 1 7 2 (.live [3, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u4_0 : value p0231 p1023 1 7 2 (.live [4, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u5_0 : value p0231 p1023 1 7 2 (.live [5, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_0 : value p0231 p1023 1 7 2 (.live [6, 0] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u0_2 : value p0231 p1023 1 6 3 (.live [0, 2] 4) = 9 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_1_3 (join4 p0231p1023q1n7d2m8u1_0 (join4 p0231p1023q1n7d2m8u2_0 (join4 p0231p1023q1n7d2m8u3_0 (join4 p0231p1023q1n7d2m8u4_0 (join4 p0231p1023q1n7d2m8u5_0 (join4 p0231p1023q1n7d2m8u6_0 doneSum4)))))))
theorem p0231p1023q1n8d1m1u2_0 : value p0231 p1023 1 8 1 (.live [2, 0] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 0] (by decide +kernel)
theorem p0231p1023q1n7d2m8u0_2_3 : value p0231 p1023 1 7 2 (.live [0, 2, 3] 8) = 18 := by
  refine node p0231 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u1_0 (join4 p0231p1023q1n8d1m1u2_0 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_1 : value p0231 p1023 1 8 1 (.live [2, 1] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 1] (by decide +kernel)
theorem p0231p1023q1n7d2m8u1_2_3 : value p0231 p1023 1 7 2 (.live [1, 2, 3] 8) = 9 := by
  refine node p0231 p1023 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u2_1 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u2_1 : value p0231 p1023 1 7 2 (.live [2, 1] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u3_1 : value p0231 p1023 1 7 2 (.live [3, 1] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u4_1 : value p0231 p1023 1 7 2 (.live [4, 1] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u5_1 : value p0231 p1023 1 7 2 (.live [5, 1] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_1 : value p0231 p1023 1 7 2 (.live [6, 1] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u1_2_0 : value p0231 p1023 1 6 3 (.live [1, 2, 0] 4) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_2_3 (join4 p0231p1023q1n7d2m8u1_2_3 (join4 p0231p1023q1n7d2m8u2_1 (join4 p0231p1023q1n7d2m8u3_1 (join4 p0231p1023q1n7d2m8u4_1 (join4 p0231p1023q1n7d2m8u5_1 (join4 p0231p1023q1n7d2m8u6_1 doneSum4)))))))
theorem p0231p1023q1n7d2m8u0_3 : value p0231 p1023 1 7 2 (.live [0, 3] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_3 : value p0231 p1023 1 7 2 (.live [1, 3] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_3_4 : value p0231 p1023 1 8 1 (.live [0, 3, 4] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 3, 4] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_3_4 : value p0231 p1023 1 8 1 (.live [1, 3, 4] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 3, 4] (by decide +kernel)
theorem p0231p1023q1n7d2m8u2_3_1 : value p0231 p1023 1 7 2 (.live [2, 3, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 4] 1), (.live [1, 3, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_3_4 (join4 p0231p1023q1n8d1m1u1_3_4 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u3_2 : value p0231 p1023 1 7 2 (.live [3, 2] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u4_2 : value p0231 p1023 1 7 2 (.live [4, 2] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u5_2 : value p0231 p1023 1 7 2 (.live [5, 2] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_2 : value p0231 p1023 1 7 2 (.live [6, 2] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u2_1 : value p0231 p1023 1 6 3 (.live [2, 1] 4) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3, 1] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_3 (join4 p0231p1023q1n7d2m8u1_3 (join4 p0231p1023q1n7d2m8u2_3_1 (join4 p0231p1023q1n7d2m8u3_2 (join4 p0231p1023q1n7d2m8u4_2 (join4 p0231p1023q1n7d2m8u5_2 (join4 p0231p1023q1n7d2m8u6_2 doneSum4)))))))
theorem p0231p1023q1n7d2m8u0_4 : value p0231 p1023 1 7 2 (.live [0, 4] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_4 : value p0231 p1023 1 7 2 (.live [1, 4] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_3_5 : value p0231 p1023 1 8 1 (.live [0, 3, 5] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 3, 5] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_3_5 : value p0231 p1023 1 8 1 (.live [1, 3, 5] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 3, 5] (by decide +kernel)
theorem p0231p1023q1n7d2m8u2_4_1 : value p0231 p1023 1 7 2 (.live [2, 4, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 5] 1), (.live [1, 3, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_3_5 (join4 p0231p1023q1n8d1m1u1_3_5 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_4_5 : value p0231 p1023 1 8 1 (.live [0, 4, 5] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 4, 5] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_4_5 : value p0231 p1023 1 8 1 (.live [1, 4, 5] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 4, 5] (by decide +kernel)
theorem p0231p1023q1n7d2m8u3_4_1 : value p0231 p1023 1 7 2 (.live [3, 4, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 5] 1), (.live [1, 4, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_5 (join4 p0231p1023q1n8d1m1u1_4_5 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u4_3 : value p0231 p1023 1 7 2 (.live [4, 3] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u5_3 : value p0231 p1023 1 7 2 (.live [5, 3] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_3 : value p0231 p1023 1 7 2 (.live [6, 3] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u3_1 : value p0231 p1023 1 6 3 (.live [3, 1] 4) = 36 := by
  refine node p0231 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4, 1] 8), (.live [3, 4, 1] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_4 (join4 p0231p1023q1n7d2m8u1_4 (join4 p0231p1023q1n7d2m8u2_4_1 (join4 p0231p1023q1n7d2m8u3_4_1 (join4 p0231p1023q1n7d2m8u4_3 (join4 p0231p1023q1n7d2m8u5_3 (join4 p0231p1023q1n7d2m8u6_3 doneSum4)))))))
theorem p0231p1023q1n7d2m8u0_5 : value p0231 p1023 1 7 2 (.live [0, 5] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_5 : value p0231 p1023 1 7 2 (.live [1, 5] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_3_6 : value p0231 p1023 1 8 1 (.live [0, 3, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 3, 6] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_3_6 : value p0231 p1023 1 8 1 (.live [1, 3, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 3, 6] (by decide +kernel)
theorem p0231p1023q1n7d2m8u2_5_1 : value p0231 p1023 1 7 2 (.live [2, 5, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 6] 1), (.live [1, 3, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_3_6 (join4 p0231p1023q1n8d1m1u1_3_6 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_4_6 : value p0231 p1023 1 8 1 (.live [0, 4, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 4, 6] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_4_6 : value p0231 p1023 1 8 1 (.live [1, 4, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 4, 6] (by decide +kernel)
theorem p0231p1023q1n7d2m8u3_5_1 : value p0231 p1023 1 7 2 (.live [3, 5, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 6] 1), (.live [1, 4, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_6 (join4 p0231p1023q1n8d1m1u1_4_6 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_5_6 : value p0231 p1023 1 8 1 (.live [0, 5, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 5, 6] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_5_6 : value p0231 p1023 1 8 1 (.live [1, 5, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 5, 6] (by decide +kernel)
theorem p0231p1023q1n7d2m8u4_5_1 : value p0231 p1023 1 7 2 (.live [4, 5, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 5, 6] 1), (.live [1, 5, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_5_6 (join4 p0231p1023q1n8d1m1u1_5_6 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u5_4 : value p0231 p1023 1 7 2 (.live [5, 4] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_4 : value p0231 p1023 1 7 2 (.live [6, 4] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u4_1 : value p0231 p1023 1 6 3 (.live [4, 1] 4) = 54 := by
  refine node p0231 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5, 1] 8), (.live [3, 5, 1] 8), (.live [4, 5, 1] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_5 (join4 p0231p1023q1n7d2m8u1_5 (join4 p0231p1023q1n7d2m8u2_5_1 (join4 p0231p1023q1n7d2m8u3_5_1 (join4 p0231p1023q1n7d2m8u4_5_1 (join4 p0231p1023q1n7d2m8u5_4 (join4 p0231p1023q1n7d2m8u6_4 doneSum4)))))))
theorem p0231p1023q1n7d2m8u0_6 : value p0231 p1023 1 7 2 (.live [0, 6] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_6 : value p0231 p1023 1 7 2 (.live [1, 6] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_3_7 : value p0231 p1023 1 8 1 (.live [0, 3, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 3, 7] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_3_7 : value p0231 p1023 1 8 1 (.live [1, 3, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 3, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u2_6_1 : value p0231 p1023 1 7 2 (.live [2, 6, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 7] 1), (.live [1, 3, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_3_7 (join4 p0231p1023q1n8d1m1u1_3_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_4_7 : value p0231 p1023 1 8 1 (.live [0, 4, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 4, 7] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_4_7 : value p0231 p1023 1 8 1 (.live [1, 4, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 4, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u3_6_1 : value p0231 p1023 1 7 2 (.live [3, 6, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 7] 1), (.live [1, 4, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_7 (join4 p0231p1023q1n8d1m1u1_4_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_5_7 : value p0231 p1023 1 8 1 (.live [0, 5, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 5, 7] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_5_7 : value p0231 p1023 1 8 1 (.live [1, 5, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 5, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u4_6_1 : value p0231 p1023 1 7 2 (.live [4, 6, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 5, 7] 1), (.live [1, 5, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_5_7 (join4 p0231p1023q1n8d1m1u1_5_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u0_6_7 : value p0231 p1023 1 8 1 (.live [0, 6, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [0, 6, 7] (by decide +kernel)
theorem p0231p1023q1n8d1m1u1_6_7 : value p0231 p1023 1 8 1 (.live [1, 6, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [1, 6, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u5_6_1 : value p0231 p1023 1 7 2 (.live [5, 6, 1] 8) = 18 := by
  refine node p0231 p1023 (states := [(.live [0, 6, 7] 1), (.live [1, 6, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_6_7 (join4 p0231p1023q1n8d1m1u1_6_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u6_5 : value p0231 p1023 1 7 2 (.live [6, 5] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u5_1 : value p0231 p1023 1 6 3 (.live [5, 1] 4) = 72 := by
  refine node p0231 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6, 1] 8), (.live [3, 6, 1] 8), (.live [4, 6, 1] 8), (.live [5, 6, 1] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_6 (join4 p0231p1023q1n7d2m8u1_6 (join4 p0231p1023q1n7d2m8u2_6_1 (join4 p0231p1023q1n7d2m8u3_6_1 (join4 p0231p1023q1n7d2m8u4_6_1 (join4 p0231p1023q1n7d2m8u5_6_1 (join4 p0231p1023q1n7d2m8u6_5 doneSum4)))))))
theorem p0231p1023q1n5d4m2u1_0 : value p0231 p1023 1 5 4 (.live [1, 0] 2) = 216 := by
  refine node p0231 p1023 (states := [(.live [0, 2] 4), (.live [1, 2, 0] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n6d3m4u0_2 (join4 p0231p1023q1n6d3m4u1_2_0 (join4 p0231p1023q1n6d3m4u2_1 (join4 p0231p1023q1n6d3m4u3_1 (join4 p0231p1023q1n6d3m4u4_1 (join4 p0231p1023q1n6d3m4u5_1 doneSum4))))))
theorem p0231p1023q1n7d2m8u0_1_4 : value p0231 p1023 1 7 2 (.live [0, 1, 4] 8) = 9 := by
  refine node p0231 p1023 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u1_0 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u0_3 : value p0231 p1023 1 6 3 (.live [0, 3] 4) = 9 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_1_4 (join4 p0231p1023q1n7d2m8u1_0 (join4 p0231p1023q1n7d2m8u2_0 (join4 p0231p1023q1n7d2m8u3_0 (join4 p0231p1023q1n7d2m8u4_0 (join4 p0231p1023q1n7d2m8u5_0 (join4 p0231p1023q1n7d2m8u6_0 doneSum4)))))))
theorem p0231p1023q1n7d2m8u0_2_4 : value p0231 p1023 1 7 2 (.live [0, 2, 4] 8) = 18 := by
  refine node p0231 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u1_0 (join4 p0231p1023q1n8d1m1u2_0 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n7d2m8u1_2_4 : value p0231 p1023 1 7 2 (.live [1, 2, 4] 8) = 9 := by
  refine node p0231 p1023 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u2_1 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u1_3_0 : value p0231 p1023 1 6 3 (.live [1, 3, 0] 4) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_2_4 (join4 p0231p1023q1n7d2m8u1_2_4 (join4 p0231p1023q1n7d2m8u2_1 (join4 p0231p1023q1n7d2m8u3_1 (join4 p0231p1023q1n7d2m8u4_1 (join4 p0231p1023q1n7d2m8u5_1 (join4 p0231p1023q1n7d2m8u6_1 doneSum4)))))))
theorem p0231p1023q1n8d1m1u3_0 : value p0231 p1023 1 8 1 (.live [3, 0] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [3, 0] (by decide +kernel)
theorem p0231p1023q1n7d2m8u0_3_4 : value p0231 p1023 1 7 2 (.live [0, 3, 4] 8) = 27 := by
  refine node p0231 p1023 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u1_0 (join4 p0231p1023q1n8d1m1u2_0 (join4 p0231p1023q1n8d1m1u3_0 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u3_1 : value p0231 p1023 1 8 1 (.live [3, 1] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [3, 1] (by decide +kernel)
theorem p0231p1023q1n7d2m8u1_3_4 : value p0231 p1023 1 7 2 (.live [1, 3, 4] 8) = 18 := by
  refine node p0231 p1023 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u2_1 (join4 p0231p1023q1n8d1m1u3_1 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u3_2 : value p0231 p1023 1 8 1 (.live [3, 2] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [3, 2] (by decide +kernel)
theorem p0231p1023q1n7d2m8u2_3_4 : value p0231 p1023 1 7 2 (.live [2, 3, 4] 8) = 9 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 p0231p1023q1n8d1m1u3_2 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u2_3_0 : value p0231 p1023 1 6 3 (.live [2, 3, 0] 4) = 54 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_3_4 (join4 p0231p1023q1n7d2m8u1_3_4 (join4 p0231p1023q1n7d2m8u2_3_4 (join4 p0231p1023q1n7d2m8u3_2 (join4 p0231p1023q1n7d2m8u4_2 (join4 p0231p1023q1n7d2m8u5_2 (join4 p0231p1023q1n7d2m8u6_2 doneSum4)))))))
theorem p0231p1023q1n7d2m8u2_4 : value p0231 p1023 1 7 2 (.live [2, 4] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_4_5 : value p0231 p1023 1 8 1 (.live [2, 4, 5] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 4, 5] (by decide +kernel)
theorem p0231p1023q1n7d2m8u3_4_2 : value p0231 p1023 1 7 2 (.live [3, 4, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 5] 1), (.live [1, 4, 5] 1), (.live [2, 4, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_5 (join4 p0231p1023q1n8d1m1u1_4_5 (join4 p0231p1023q1n8d1m1u2_4_5 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u3_2 : value p0231 p1023 1 6 3 (.live [3, 2] 4) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_4 (join4 p0231p1023q1n7d2m8u1_4 (join4 p0231p1023q1n7d2m8u2_4 (join4 p0231p1023q1n7d2m8u3_4_2 (join4 p0231p1023q1n7d2m8u4_3 (join4 p0231p1023q1n7d2m8u5_3 (join4 p0231p1023q1n7d2m8u6_3 doneSum4)))))))
theorem p0231p1023q1n7d2m8u2_5 : value p0231 p1023 1 7 2 (.live [2, 5] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_4_6 : value p0231 p1023 1 8 1 (.live [2, 4, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 4, 6] (by decide +kernel)
end Races.Cert
