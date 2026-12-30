import Races30.FourBase
import Races30.History0231
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0312p2031q1n6d3m7u0_1 : value p0312 p2031 1 6 3 (.live [0, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [0, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u1_0 : value p0312 p2031 1 6 3 (.live [1, 0] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [1, 0] (by decide +kernel)
theorem p0312p2031q1n6d3m7u2_0_1 : value p0312 p2031 1 6 3 (.live [2, 0, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [2, 0, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u3_0_1 : value p0312 p2031 1 6 3 (.live [3, 0, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [3, 0, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u4_0_1 : value p0312 p2031 1 6 3 (.live [4, 0, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [4, 0, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u5_0_1 : value p0312 p2031 1 6 3 (.live [5, 0, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [5, 0, 1] (by decide +kernel)
theorem p0312p2031q1n5d4m3u0_1 : value p0312 p2031 1 5 4 (.live [0, 1] 3) = 3024 := by
  refine node p0312 p2031 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n6d3m7u0_1 (join4 p0312p2031q1n6d3m7u1_0 (join4 p0312p2031q1n6d3m7u2_0_1 (join4 p0312p2031q1n6d3m7u3_0_1 (join4 p0312p2031q1n6d3m7u4_0_1 (join4 p0312p2031q1n6d3m7u5_0_1 doneSum4))))))
theorem p0312p2031q1n6d3m7u0_2_1 : value p0312 p2031 1 6 3 (.live [0, 2, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [0, 2, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u1_2 : value p0312 p2031 1 6 3 (.live [1, 2] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [1, 2] (by decide +kernel)
theorem p0312p2031q1n6d3m7u2_1 : value p0312 p2031 1 6 3 (.live [2, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [2, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u3_1 : value p0312 p2031 1 6 3 (.live [3, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [3, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u4_1 : value p0312 p2031 1 6 3 (.live [4, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [4, 1] (by decide +kernel)
theorem p0312p2031q1n6d3m7u5_1 : value p0312 p2031 1 6 3 (.live [5, 1] 7) = 504 :=
  forced_value p0312 p2031 1 6 3 7 [5, 1] (by decide +kernel)
theorem p0312p2031q1n5d4m3u1_0 : value p0312 p2031 1 5 4 (.live [1, 0] 3) = 3024 := by
  refine node p0312 p2031 (states := [(.live [0, 2, 1] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n6d3m7u0_2_1 (join4 p0312p2031q1n6d3m7u1_2 (join4 p0312p2031q1n6d3m7u2_1 (join4 p0312p2031q1n6d3m7u3_1 (join4 p0312p2031q1n6d3m7u4_1 (join4 p0312p2031q1n6d3m7u5_1 doneSum4))))))
theorem p0312p2031q1n7d2m8u0_1 : value p0312 p2031 1 7 2 (.live [0, 1] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_0 : value p0312 p2031 1 7 2 (.live [1, 0] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_0 : value p0312 p2031 1 7 2 (.live [2, 0] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_0 : value p0312 p2031 1 7 2 (.live [3, 0] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_5_1 : value p0312 p2031 1 8 1 (.live [0, 5, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 5, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u4_0_3 : value p0312 p2031 1 7 2 (.live [4, 0, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [(.live [0, 5, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_5_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_6_1 : value p0312 p2031 1 8 1 (.live [0, 6, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 6, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u5_0_3 : value p0312 p2031 1 7 2 (.live [5, 0, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_7_1 : value p0312 p2031 1 8 1 (.live [0, 7, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 7, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u6_0_3 : value p0312 p2031 1 7 2 (.live [6, 0, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u0_3_1 : value p0312 p2031 1 6 3 (.live [0, 3, 1] 4) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0, 3] 8), (.live [5, 0, 3] 8), (.live [6, 0, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_1 (join4 p0312p2031q1n7d2m8u1_0 (join4 p0312p2031q1n7d2m8u2_0 (join4 p0312p2031q1n7d2m8u3_0 (join4 p0312p2031q1n7d2m8u4_0_3 (join4 p0312p2031q1n7d2m8u5_0_3 (join4 p0312p2031q1n7d2m8u6_0_3 doneSum4)))))))
theorem p0312p2031q1n7d2m8u0_2 : value p0312 p2031 1 7 2 (.live [0, 2] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_2 : value p0312 p2031 1 7 2 (.live [1, 2] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_1 : value p0312 p2031 1 7 2 (.live [2, 1] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_1 : value p0312 p2031 1 7 2 (.live [3, 1] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_5_2 : value p0312 p2031 1 8 1 (.live [0, 5, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 5, 2] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_5_2 : value p0312 p2031 1 8 1 (.live [1, 5, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 5, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u4_1_3 : value p0312 p2031 1 7 2 (.live [4, 1, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 5, 2] 1), (.live [1, 5, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_5_2 (join4 p0312p2031q1n8d1m1u1_5_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_6_2 : value p0312 p2031 1 8 1 (.live [0, 6, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 6, 2] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_6_2 : value p0312 p2031 1 8 1 (.live [1, 6, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 6, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u5_1_3 : value p0312 p2031 1 7 2 (.live [5, 1, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 2] 1), (.live [1, 6, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_2 (join4 p0312p2031q1n8d1m1u1_6_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_7_2 : value p0312 p2031 1 8 1 (.live [0, 7, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 7, 2] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_7_2 : value p0312 p2031 1 8 1 (.live [1, 7, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 7, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u6_1_3 : value p0312 p2031 1 7 2 (.live [6, 1, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 2] 1), (.live [1, 7, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_2 (join4 p0312p2031q1n8d1m1u1_7_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u1_3 : value p0312 p2031 1 6 3 (.live [1, 3] 4) = 54 := by
  refine node p0312 p2031 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1, 3] 8), (.live [5, 1, 3] 8), (.live [6, 1, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_2 (join4 p0312p2031q1n7d2m8u1_2 (join4 p0312p2031q1n7d2m8u2_1 (join4 p0312p2031q1n7d2m8u3_1 (join4 p0312p2031q1n7d2m8u4_1_3 (join4 p0312p2031q1n7d2m8u5_1_3 (join4 p0312p2031q1n7d2m8u6_1_3 doneSum4)))))))
theorem p0312p2031q1n7d2m8u0_3 : value p0312 p2031 1 7 2 (.live [0, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_3 : value p0312 p2031 1 7 2 (.live [1, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_3 : value p0312 p2031 1 7 2 (.live [2, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_2 : value p0312 p2031 1 7 2 (.live [3, 2] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_5_3 : value p0312 p2031 1 8 1 (.live [0, 5, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 5, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_5_3 : value p0312 p2031 1 8 1 (.live [1, 5, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 5, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u2_5_3 : value p0312 p2031 1 8 1 (.live [2, 5, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [2, 5, 3] (by decide +kernel)
theorem p0312p2031q1n7d2m8u4_2_3 : value p0312 p2031 1 7 2 (.live [4, 2, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 5, 3] 1), (.live [1, 5, 3] 1), (.live [2, 5, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_5_3 (join4 p0312p2031q1n8d1m1u1_5_3 (join4 p0312p2031q1n8d1m1u2_5_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_6_3 : value p0312 p2031 1 8 1 (.live [0, 6, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 6, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_6_3 : value p0312 p2031 1 8 1 (.live [1, 6, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 6, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u2_6_3 : value p0312 p2031 1 8 1 (.live [2, 6, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [2, 6, 3] (by decide +kernel)
theorem p0312p2031q1n7d2m8u5_2_3 : value p0312 p2031 1 7 2 (.live [5, 2, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 3] 1), (.live [1, 6, 3] 1), (.live [2, 6, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_3 (join4 p0312p2031q1n8d1m1u1_6_3 (join4 p0312p2031q1n8d1m1u2_6_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_7_3 : value p0312 p2031 1 8 1 (.live [0, 7, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 7, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_7_3 : value p0312 p2031 1 8 1 (.live [1, 7, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 7, 3] (by decide +kernel)
theorem p0312p2031q1n8d1m1u2_7_3 : value p0312 p2031 1 8 1 (.live [2, 7, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [2, 7, 3] (by decide +kernel)
theorem p0312p2031q1n7d2m8u6_2_3 : value p0312 p2031 1 7 2 (.live [6, 2, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 3] 1), (.live [1, 7, 3] 1), (.live [2, 7, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_3 (join4 p0312p2031q1n8d1m1u1_7_3 (join4 p0312p2031q1n8d1m1u2_7_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u2_3 : value p0312 p2031 1 6 3 (.live [2, 3] 4) = 81 := by
  refine node p0312 p2031 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2, 3] 8), (.live [5, 2, 3] 8), (.live [6, 2, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_3 (join4 p0312p2031q1n7d2m8u1_3 (join4 p0312p2031q1n7d2m8u2_3 (join4 p0312p2031q1n7d2m8u3_2 (join4 p0312p2031q1n7d2m8u4_2_3 (join4 p0312p2031q1n7d2m8u5_2_3 (join4 p0312p2031q1n7d2m8u6_2_3 doneSum4)))))))
theorem p0312p2031q1n8d1m1u4_0 : value p0312 p2031 1 8 1 (.live [4, 0] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [4, 0] (by decide +kernel)
theorem p0312p2031q1n7d2m8u0_4_3 : value p0312 p2031 1 7 2 (.live [0, 4, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_0 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u4_1 : value p0312 p2031 1 8 1 (.live [4, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [4, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u1_4_3 : value p0312 p2031 1 7 2 (.live [1, 4, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u4_2 : value p0312 p2031 1 8 1 (.live [4, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [4, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u2_4_3 : value p0312 p2031 1 7 2 (.live [2, 4, 3] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_4 : value p0312 p2031 1 7 2 (.live [3, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u4_3 : value p0312 p2031 1 7 2 (.live [4, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_3 : value p0312 p2031 1 7 2 (.live [5, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_3 : value p0312 p2031 1 7 2 (.live [6, 3] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u3_2 : value p0312 p2031 1 6 3 (.live [3, 2] 4) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_4_3 (join4 p0312p2031q1n7d2m8u1_4_3 (join4 p0312p2031q1n7d2m8u2_4_3 (join4 p0312p2031q1n7d2m8u3_4 (join4 p0312p2031q1n7d2m8u4_3 (join4 p0312p2031q1n7d2m8u5_3 (join4 p0312p2031q1n7d2m8u6_3 doneSum4)))))))
theorem p0312p2031q1n8d1m1u5_0 : value p0312 p2031 1 8 1 (.live [5, 0] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [5, 0] (by decide +kernel)
theorem p0312p2031q1n7d2m8u0_5_3 : value p0312 p2031 1 7 2 (.live [0, 5, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), (.live [5, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_0 (join4 p0312p2031q1n8d1m1u5_0 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u5_1 : value p0312 p2031 1 8 1 (.live [5, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [5, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u1_5_3 : value p0312 p2031 1 7 2 (.live [1, 5, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_1 (join4 p0312p2031q1n8d1m1u5_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u5_2 : value p0312 p2031 1 8 1 (.live [5, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [5, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u2_5_3 : value p0312 p2031 1 7 2 (.live [2, 5, 3] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_2 (join4 p0312p2031q1n8d1m1u5_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_5 : value p0312 p2031 1 7 2 (.live [3, 5] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u4_5 : value p0312 p2031 1 7 2 (.live [4, 5] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_4 : value p0312 p2031 1 7 2 (.live [5, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_4 : value p0312 p2031 1 7 2 (.live [6, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u4_2 : value p0312 p2031 1 6 3 (.live [4, 2] 4) = 54 := by
  refine node p0312 p2031 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_5_3 (join4 p0312p2031q1n7d2m8u1_5_3 (join4 p0312p2031q1n7d2m8u2_5_3 (join4 p0312p2031q1n7d2m8u3_5 (join4 p0312p2031q1n7d2m8u4_5 (join4 p0312p2031q1n7d2m8u5_4 (join4 p0312p2031q1n7d2m8u6_4 doneSum4)))))))
theorem p0312p2031q1n8d1m1u6_0 : value p0312 p2031 1 8 1 (.live [6, 0] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [6, 0] (by decide +kernel)
theorem p0312p2031q1n7d2m8u0_6_3 : value p0312 p2031 1 7 2 (.live [0, 6, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_0 (join4 p0312p2031q1n8d1m1u5_0 (join4 p0312p2031q1n8d1m1u6_0 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u6_1 : value p0312 p2031 1 8 1 (.live [6, 1] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [6, 1] (by decide +kernel)
theorem p0312p2031q1n7d2m8u1_6_3 : value p0312 p2031 1 7 2 (.live [1, 6, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_1 (join4 p0312p2031q1n8d1m1u5_1 (join4 p0312p2031q1n8d1m1u6_1 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u6_2 : value p0312 p2031 1 8 1 (.live [6, 2] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [6, 2] (by decide +kernel)
theorem p0312p2031q1n7d2m8u2_6_3 : value p0312 p2031 1 7 2 (.live [2, 6, 3] 8) = 27 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u4_2 (join4 p0312p2031q1n8d1m1u5_2 (join4 p0312p2031q1n8d1m1u6_2 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u3_6 : value p0312 p2031 1 7 2 (.live [3, 6] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u4_6 : value p0312 p2031 1 7 2 (.live [4, 6] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_6 : value p0312 p2031 1 7 2 (.live [5, 6] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_5 : value p0312 p2031 1 7 2 (.live [6, 5] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u5_2 : value p0312 p2031 1 6 3 (.live [5, 2] 4) = 81 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_6_3 (join4 p0312p2031q1n7d2m8u1_6_3 (join4 p0312p2031q1n7d2m8u2_6_3 (join4 p0312p2031q1n7d2m8u3_6 (join4 p0312p2031q1n7d2m8u4_6 (join4 p0312p2031q1n7d2m8u5_6 (join4 p0312p2031q1n7d2m8u6_5 doneSum4)))))))
theorem p0312p2031q1n5d4m2u2_0 : value p0312 p2031 1 5 4 (.live [2, 0] 2) = 324 := by
  refine node p0312 p2031 (states := [(.live [0, 3, 1] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n6d3m4u0_3_1 (join4 p0312p2031q1n6d3m4u1_3 (join4 p0312p2031q1n6d3m4u2_3 (join4 p0312p2031q1n6d3m4u3_2 (join4 p0312p2031q1n6d3m4u4_2 (join4 p0312p2031q1n6d3m4u5_2 doneSum4))))))
theorem p0312p2031q1n7d2m8u4_0 : value p0312 p2031 1 7 2 (.live [4, 0] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_0_4 : value p0312 p2031 1 7 2 (.live [5, 0, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_0_4 : value p0312 p2031 1 7 2 (.live [6, 0, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u0_4_1 : value p0312 p2031 1 6 3 (.live [0, 4, 1] 4) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0, 4] 8), (.live [6, 0, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_1 (join4 p0312p2031q1n7d2m8u1_0 (join4 p0312p2031q1n7d2m8u2_0 (join4 p0312p2031q1n7d2m8u3_0 (join4 p0312p2031q1n7d2m8u4_0 (join4 p0312p2031q1n7d2m8u5_0_4 (join4 p0312p2031q1n7d2m8u6_0_4 doneSum4)))))))
theorem p0312p2031q1n7d2m8u4_1 : value p0312 p2031 1 7 2 (.live [4, 1] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_1_4 : value p0312 p2031 1 7 2 (.live [5, 1, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 2] 1), (.live [1, 6, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_2 (join4 p0312p2031q1n8d1m1u1_6_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_1_4 : value p0312 p2031 1 7 2 (.live [6, 1, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 2] 1), (.live [1, 7, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_2 (join4 p0312p2031q1n8d1m1u1_7_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u1_4 : value p0312 p2031 1 6 3 (.live [1, 4] 4) = 36 := by
  refine node p0312 p2031 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1, 4] 8), (.live [6, 1, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_2 (join4 p0312p2031q1n7d2m8u1_2 (join4 p0312p2031q1n7d2m8u2_1 (join4 p0312p2031q1n7d2m8u3_1 (join4 p0312p2031q1n7d2m8u4_1 (join4 p0312p2031q1n7d2m8u5_1_4 (join4 p0312p2031q1n7d2m8u6_1_4 doneSum4)))))))
theorem p0312p2031q1n7d2m8u4_2 : value p0312 p2031 1 7 2 (.live [4, 2] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u5_2_4 : value p0312 p2031 1 7 2 (.live [5, 2, 4] 8) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 3] 1), (.live [1, 6, 3] 1), (.live [2, 6, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_3 (join4 p0312p2031q1n8d1m1u1_6_3 (join4 p0312p2031q1n8d1m1u2_6_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u6_2_4 : value p0312 p2031 1 7 2 (.live [6, 2, 4] 8) = 27 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 3] 1), (.live [1, 7, 3] 1), (.live [2, 7, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_3 (join4 p0312p2031q1n8d1m1u1_7_3 (join4 p0312p2031q1n8d1m1u2_7_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u2_4 : value p0312 p2031 1 6 3 (.live [2, 4] 4) = 54 := by
  refine node p0312 p2031 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2, 4] 8), (.live [6, 2, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_3 (join4 p0312p2031q1n7d2m8u1_3 (join4 p0312p2031q1n7d2m8u2_3 (join4 p0312p2031q1n7d2m8u3_2 (join4 p0312p2031q1n7d2m8u4_2 (join4 p0312p2031q1n7d2m8u5_2_4 (join4 p0312p2031q1n7d2m8u6_2_4 doneSum4)))))))
theorem p0312p2031q1n7d2m8u0_4 : value p0312 p2031 1 7 2 (.live [0, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_4 : value p0312 p2031 1 7 2 (.live [1, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_4 : value p0312 p2031 1 7 2 (.live [2, 4] 8) = 0 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_6_4 : value p0312 p2031 1 8 1 (.live [0, 6, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 6, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_6_4 : value p0312 p2031 1 8 1 (.live [1, 6, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 6, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u2_6_4 : value p0312 p2031 1 8 1 (.live [2, 6, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [2, 6, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u3_6_4 : value p0312 p2031 1 8 1 (.live [3, 6, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [3, 6, 4] (by decide +kernel)
theorem p0312p2031q1n7d2m8u5_3_4 : value p0312 p2031 1 7 2 (.live [5, 3, 4] 8) = 36 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 4] 1), (.live [1, 6, 4] 1), (.live [2, 6, 4] 1), (.live [3, 6, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_6_4 (join4 p0312p2031q1n8d1m1u1_6_4 (join4 p0312p2031q1n8d1m1u2_6_4 (join4 p0312p2031q1n8d1m1u3_6_4 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u0_7_4 : value p0312 p2031 1 8 1 (.live [0, 7, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [0, 7, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u1_7_4 : value p0312 p2031 1 8 1 (.live [1, 7, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [1, 7, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u2_7_4 : value p0312 p2031 1 8 1 (.live [2, 7, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [2, 7, 4] (by decide +kernel)
theorem p0312p2031q1n8d1m1u3_7_4 : value p0312 p2031 1 8 1 (.live [3, 7, 4] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [3, 7, 4] (by decide +kernel)
theorem p0312p2031q1n7d2m8u6_3_4 : value p0312 p2031 1 7 2 (.live [6, 3, 4] 8) = 36 := by
  refine node p0312 p2031 (states := [(.live [0, 7, 4] 1), (.live [1, 7, 4] 1), (.live [2, 7, 4] 1), (.live [3, 7, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m1u0_7_4 (join4 p0312p2031q1n8d1m1u1_7_4 (join4 p0312p2031q1n8d1m1u2_7_4 (join4 p0312p2031q1n8d1m1u3_7_4 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u3_4 : value p0312 p2031 1 6 3 (.live [3, 4] 4) = 72 := by
  refine node p0312 p2031 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3, 4] 8), (.live [6, 3, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_4 (join4 p0312p2031q1n7d2m8u1_4 (join4 p0312p2031q1n7d2m8u2_4 (join4 p0312p2031q1n7d2m8u3_4 (join4 p0312p2031q1n7d2m8u4_3 (join4 p0312p2031q1n7d2m8u5_3_4 (join4 p0312p2031q1n7d2m8u6_3_4 doneSum4)))))))
theorem p0312p2031q1n7d2m8u0_5_4 : value p0312 p2031 1 7 2 (.live [0, 5, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_0 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_5_4 : value p0312 p2031 1 7 2 (.live [1, 5, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_1 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_5_4 : value p0312 p2031 1 7 2 (.live [2, 5, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_2 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u5_3 : value p0312 p2031 1 8 1 (.live [5, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [5, 3] (by decide +kernel)
theorem p0312p2031q1n7d2m8u3_5_4 : value p0312 p2031 1 7 2 (.live [3, 5, 4] 8) = 9 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_3 (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u4_3 : value p0312 p2031 1 6 3 (.live [4, 3] 4) = 36 := by
  refine node p0312 p2031 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_5_4 (join4 p0312p2031q1n7d2m8u1_5_4 (join4 p0312p2031q1n7d2m8u2_5_4 (join4 p0312p2031q1n7d2m8u3_5_4 (join4 p0312p2031q1n7d2m8u4_5 (join4 p0312p2031q1n7d2m8u5_4 (join4 p0312p2031q1n7d2m8u6_4 doneSum4)))))))
theorem p0312p2031q1n7d2m8u0_6_4 : value p0312 p2031 1 7 2 (.live [0, 6, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), (.live [6, 0] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_0 (join4 p0312p2031q1n8d1m1u6_0 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u1_6_4 : value p0312 p2031 1 7 2 (.live [1, 6, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 1] 1), (.live [6, 1] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_1 (join4 p0312p2031q1n8d1m1u6_1 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n7d2m8u2_6_4 : value p0312 p2031 1 7 2 (.live [2, 6, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 2] 1), (.live [6, 2] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_2 (join4 p0312p2031q1n8d1m1u6_2 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n8d1m1u6_3 : value p0312 p2031 1 8 1 (.live [6, 3] 1) = 9 :=
  forced_value p0312 p2031 1 8 1 1 [6, 3] (by decide +kernel)
theorem p0312p2031q1n7d2m8u3_6_4 : value p0312 p2031 1 7 2 (.live [3, 6, 4] 8) = 18 := by
  refine node p0312 p2031 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 3] 1), (.live [6, 3] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 (dead p0312 p2031 1 8 1) (join4 p0312p2031q1n8d1m1u5_3 (join4 p0312p2031q1n8d1m1u6_3 (join4 (dead p0312 p2031 1 8 1) doneSum4))))))))
theorem p0312p2031q1n6d3m4u5_3 : value p0312 p2031 1 6 3 (.live [5, 3] 4) = 72 := by
  refine node p0312 p2031 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n7d2m8u0_6_4 (join4 p0312p2031q1n7d2m8u1_6_4 (join4 p0312p2031q1n7d2m8u2_6_4 (join4 p0312p2031q1n7d2m8u3_6_4 (join4 p0312p2031q1n7d2m8u4_6 (join4 p0312p2031q1n7d2m8u5_6 (join4 p0312p2031q1n7d2m8u6_5 doneSum4)))))))
theorem p0312p2031q1n5d4m2u3_0 : value p0312 p2031 1 5 4 (.live [3, 0] 2) = 288 := by
  refine node p0312 p2031 (states := [(.live [0, 4, 1] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n6d3m4u0_4_1 (join4 p0312p2031q1n6d3m4u1_4 (join4 p0312p2031q1n6d3m4u2_4 (join4 p0312p2031q1n6d3m4u3_4 (join4 p0312p2031q1n6d3m4u4_3 (join4 p0312p2031q1n6d3m4u5_3 doneSum4))))))
theorem p0312p2031q1n8d1m8u0_1 : value p0312 p2031 1 8 1 (.live [0, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u1_0 : value p0312 p2031 1 8 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u2_0_1 : value p0312 p2031 1 8 1 (.live [2, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u3_0_1 : value p0312 p2031 1 8 1 (.live [3, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u4_0_1 : value p0312 p2031 1 8 1 (.live [4, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u5_0_1 : value p0312 p2031 1 8 1 (.live [5, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u6_0_1 : value p0312 p2031 1 8 1 (.live [6, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u7_0_1 : value p0312 p2031 1 8 1 (.live [7, 0, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n7d2m12u0_1 : value p0312 p2031 1 7 2 (.live [0, 1] 12) = 6 := by
  refine node p0312 p2031 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0, 1] 8), (.live [3, 0, 1] 8), (.live [4, 0, 1] 8), (.live [5, 0, 1] 8), (.live [6, 0, 1] 8), (.live [7, 0, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m8u0_1 (join4 p0312p2031q1n8d1m8u1_0 (join4 p0312p2031q1n8d1m8u2_0_1 (join4 p0312p2031q1n8d1m8u3_0_1 (join4 p0312p2031q1n8d1m8u4_0_1 (join4 p0312p2031q1n8d1m8u5_0_1 (join4 p0312p2031q1n8d1m8u6_0_1 (join4 p0312p2031q1n8d1m8u7_0_1 doneSum4))))))))
theorem p0312p2031q1n8d1m8u0_2_1 : value p0312 p2031 1 8 1 (.live [0, 2, 1] 8) = 1 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u1_2 : value p0312 p2031 1 8 1 (.live [1, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u2_1 : value p0312 p2031 1 8 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u3_1 : value p0312 p2031 1 8 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u4_1 : value p0312 p2031 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u5_1 : value p0312 p2031 1 8 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u6_1 : value p0312 p2031 1 8 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u7_1 : value p0312 p2031 1 8 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n7d2m12u1_0 : value p0312 p2031 1 7 2 (.live [1, 0] 12) = 1 := by
  refine node p0312 p2031 (states := [(.live [0, 2, 1] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m8u0_2_1 (join4 p0312p2031q1n8d1m8u1_2 (join4 p0312p2031q1n8d1m8u2_1 (join4 p0312p2031q1n8d1m8u3_1 (join4 p0312p2031q1n8d1m8u4_1 (join4 p0312p2031q1n8d1m8u5_1 (join4 p0312p2031q1n8d1m8u6_1 (join4 p0312p2031q1n8d1m8u7_1 doneSum4))))))))
theorem p0312p2031q1n8d1m8u0_3_1 : value p0312 p2031 1 8 1 (.live [0, 3, 1] 8) = 2 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u1_3 : value p0312 p2031 1 8 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u2_3 : value p0312 p2031 1 8 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u3_2 : value p0312 p2031 1 8 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u4_2 : value p0312 p2031 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u5_2 : value p0312 p2031 1 8 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u6_2 : value p0312 p2031 1 8 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u7_2 : value p0312 p2031 1 8 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n7d2m12u2_0 : value p0312 p2031 1 7 2 (.live [2, 0] 12) = 2 := by
  refine node p0312 p2031 (states := [(.live [0, 3, 1] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0312p2031q1n8d1m8u0_3_1 (join4 p0312p2031q1n8d1m8u1_3 (join4 p0312p2031q1n8d1m8u2_3 (join4 p0312p2031q1n8d1m8u3_2 (join4 p0312p2031q1n8d1m8u4_2 (join4 p0312p2031q1n8d1m8u5_2 (join4 p0312p2031q1n8d1m8u6_2 (join4 p0312p2031q1n8d1m8u7_2 doneSum4))))))))
theorem p0312p2031q1n8d1m8u0_4_1 : value p0312 p2031 1 8 1 (.live [0, 4, 1] 8) = 3 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u1_4 : value p0312 p2031 1 8 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u2_4 : value p0312 p2031 1 8 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p0312p2031q1n8d1m8u3_4 : value p0312 p2031 1 8 1 (.live [3, 4] 8) = 0 := by
  decide +kernel
end Races.Cert
