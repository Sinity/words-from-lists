import Races30.FourBase
import Races30.History1230
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1302p2130q1n6d3m7u0_1 : value p1302 p2130 1 6 3 (.live [0, 1] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [0, 1] (by decide +kernel)
theorem p1302p2130q1n6d3m7u1_0 : value p1302 p2130 1 6 3 (.live [1, 0] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [1, 0] (by decide +kernel)
theorem p1302p2130q1n6d3m7u2_0 : value p1302 p2130 1 6 3 (.live [2, 0] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [2, 0] (by decide +kernel)
theorem p1302p2130q1n6d3m7u3_0_2 : value p1302 p2130 1 6 3 (.live [3, 0, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [3, 0, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u4_0_2 : value p1302 p2130 1 6 3 (.live [4, 0, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [4, 0, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u5_0_2 : value p1302 p2130 1 6 3 (.live [5, 0, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [5, 0, 2] (by decide +kernel)
theorem p1302p2130q1n5d4m3u0_2 : value p1302 p2130 1 5 4 (.live [0, 2] 3) = 3024 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n6d3m7u0_1 (join4 p1302p2130q1n6d3m7u1_0 (join4 p1302p2130q1n6d3m7u2_0 (join4 p1302p2130q1n6d3m7u3_0_2 (join4 p1302p2130q1n6d3m7u4_0_2 (join4 p1302p2130q1n6d3m7u5_0_2 doneSum4))))))
theorem p1302p2130q1n6d3m7u0_2 : value p1302 p2130 1 6 3 (.live [0, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [0, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u1_2 : value p1302 p2130 1 6 3 (.live [1, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [1, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u2_1 : value p1302 p2130 1 6 3 (.live [2, 1] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [2, 1] (by decide +kernel)
theorem p1302p2130q1n6d3m7u3_1_2 : value p1302 p2130 1 6 3 (.live [3, 1, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [3, 1, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u4_1_2 : value p1302 p2130 1 6 3 (.live [4, 1, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [4, 1, 2] (by decide +kernel)
theorem p1302p2130q1n6d3m7u5_1_2 : value p1302 p2130 1 6 3 (.live [5, 1, 2] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [5, 1, 2] (by decide +kernel)
theorem p1302p2130q1n5d4m3u1_2 : value p1302 p2130 1 5 4 (.live [1, 2] 3) = 3024 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n6d3m7u0_2 (join4 p1302p2130q1n6d3m7u1_2 (join4 p1302p2130q1n6d3m7u2_1 (join4 p1302p2130q1n6d3m7u3_1_2 (join4 p1302p2130q1n6d3m7u4_1_2 (join4 p1302p2130q1n6d3m7u5_1_2 doneSum4))))))
theorem p1302p2130q1n7d2m8u0_1 : value p1302 p2130 1 7 2 (.live [0, 1] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_0 : value p1302 p2130 1 7 2 (.live [1, 0] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_0 : value p1302 p2130 1 7 2 (.live [2, 0] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u3_0 : value p1302 p2130 1 7 2 (.live [3, 0] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u1_5_0 : value p1302 p2130 1 8 1 (.live [1, 5, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [1, 5, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u2_5_0 : value p1302 p2130 1 8 1 (.live [2, 5, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 5, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_5_0 : value p1302 p2130 1 8 1 (.live [3, 5, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 5, 0] (by decide +kernel)
theorem p1302p2130q1n7d2m8u4_0_3 : value p1302 p2130 1 7 2 (.live [4, 0, 3] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, (.live [1, 5, 0] 1), (.live [2, 5, 0] 1), (.live [3, 5, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u1_5_0 (join4 p1302p2130q1n8d1m1u2_5_0 (join4 p1302p2130q1n8d1m1u3_5_0 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u1_6_0 : value p1302 p2130 1 8 1 (.live [1, 6, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [1, 6, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u2_6_0 : value p1302 p2130 1 8 1 (.live [2, 6, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 6, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_6_0 : value p1302 p2130 1 8 1 (.live [3, 6, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 6, 0] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_0_3 : value p1302 p2130 1 7 2 (.live [5, 0, 3] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, (.live [1, 6, 0] 1), (.live [2, 6, 0] 1), (.live [3, 6, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u1_6_0 (join4 p1302p2130q1n8d1m1u2_6_0 (join4 p1302p2130q1n8d1m1u3_6_0 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u1_7_0 : value p1302 p2130 1 8 1 (.live [1, 7, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [1, 7, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u2_7_0 : value p1302 p2130 1 8 1 (.live [2, 7, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 7, 0] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_7_0 : value p1302 p2130 1 8 1 (.live [3, 7, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 7, 0] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_0_3 : value p1302 p2130 1 7 2 (.live [6, 0, 3] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, (.live [1, 7, 0] 1), (.live [2, 7, 0] 1), (.live [3, 7, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u1_7_0 (join4 p1302p2130q1n8d1m1u2_7_0 (join4 p1302p2130q1n8d1m1u3_7_0 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u0_3 : value p1302 p2130 1 6 3 (.live [0, 3] 4) = 81 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0, 3] 8), (.live [5, 0, 3] 8), (.live [6, 0, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_1 (join4 p1302p2130q1n7d2m8u1_0 (join4 p1302p2130q1n7d2m8u2_0 (join4 p1302p2130q1n7d2m8u3_0 (join4 p1302p2130q1n7d2m8u4_0_3 (join4 p1302p2130q1n7d2m8u5_0_3 (join4 p1302p2130q1n7d2m8u6_0_3 doneSum4)))))))
theorem p1302p2130q1n7d2m8u0_2 : value p1302 p2130 1 7 2 (.live [0, 2] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_2 : value p1302 p2130 1 7 2 (.live [1, 2] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_1 : value p1302 p2130 1 7 2 (.live [2, 1] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u3_1 : value p1302 p2130 1 7 2 (.live [3, 1] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u2_5_1 : value p1302 p2130 1 8 1 (.live [2, 5, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 5, 1] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_5_1 : value p1302 p2130 1 8 1 (.live [3, 5, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 5, 1] (by decide +kernel)
theorem p1302p2130q1n7d2m8u4_1_3 : value p1302 p2130 1 7 2 (.live [4, 1, 3] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, (.live [2, 5, 1] 1), (.live [3, 5, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u2_5_1 (join4 p1302p2130q1n8d1m1u3_5_1 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u2_6_1 : value p1302 p2130 1 8 1 (.live [2, 6, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 6, 1] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_6_1 : value p1302 p2130 1 8 1 (.live [3, 6, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 6, 1] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_1_3 : value p1302 p2130 1 7 2 (.live [5, 1, 3] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, (.live [2, 6, 1] 1), (.live [3, 6, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u2_6_1 (join4 p1302p2130q1n8d1m1u3_6_1 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u2_7_1 : value p1302 p2130 1 8 1 (.live [2, 7, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [2, 7, 1] (by decide +kernel)
theorem p1302p2130q1n8d1m1u3_7_1 : value p1302 p2130 1 8 1 (.live [3, 7, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 7, 1] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_1_3 : value p1302 p2130 1 7 2 (.live [6, 1, 3] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, (.live [2, 7, 1] 1), (.live [3, 7, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u2_7_1 (join4 p1302p2130q1n8d1m1u3_7_1 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u1_3 : value p1302 p2130 1 6 3 (.live [1, 3] 4) = 54 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1, 3] 8), (.live [5, 1, 3] 8), (.live [6, 1, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_2 (join4 p1302p2130q1n7d2m8u1_2 (join4 p1302p2130q1n7d2m8u2_1 (join4 p1302p2130q1n7d2m8u3_1 (join4 p1302p2130q1n7d2m8u4_1_3 (join4 p1302p2130q1n7d2m8u5_1_3 (join4 p1302p2130q1n7d2m8u6_1_3 doneSum4)))))))
theorem p1302p2130q1n7d2m8u0_3 : value p1302 p2130 1 7 2 (.live [0, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_3 : value p1302 p2130 1 7 2 (.live [1, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_3 : value p1302 p2130 1 7 2 (.live [2, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u3_2 : value p1302 p2130 1 7 2 (.live [3, 2] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u3_5_2 : value p1302 p2130 1 8 1 (.live [3, 5, 2] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 5, 2] (by decide +kernel)
theorem p1302p2130q1n7d2m8u4_2_3 : value p1302 p2130 1 7 2 (.live [4, 2, 3] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, (.live [3, 5, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u3_5_2 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u3_6_2 : value p1302 p2130 1 8 1 (.live [3, 6, 2] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 6, 2] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_2_3 : value p1302 p2130 1 7 2 (.live [5, 2, 3] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, (.live [3, 6, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u3_6_2 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u3_7_2 : value p1302 p2130 1 8 1 (.live [3, 7, 2] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [3, 7, 2] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_2_3 : value p1302 p2130 1 7 2 (.live [6, 2, 3] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, (.live [3, 7, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u3_7_2 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u2_3_1 : value p1302 p2130 1 6 3 (.live [2, 3, 1] 4) = 27 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2, 3] 8), (.live [5, 2, 3] 8), (.live [6, 2, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_3 (join4 p1302p2130q1n7d2m8u1_3 (join4 p1302p2130q1n7d2m8u2_3 (join4 p1302p2130q1n7d2m8u3_2 (join4 p1302p2130q1n7d2m8u4_2_3 (join4 p1302p2130q1n7d2m8u5_2_3 (join4 p1302p2130q1n7d2m8u6_2_3 doneSum4)))))))
theorem p1302p2130q1n7d2m8u0_4 : value p1302 p2130 1 7 2 (.live [0, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_4 : value p1302 p2130 1 7 2 (.live [1, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_4 : value p1302 p2130 1 7 2 (.live [2, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_3 : value p1302 p2130 1 8 1 (.live [4, 3] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 3] (by decide +kernel)
theorem p1302p2130q1n7d2m8u3_4_2 : value p1302 p2130 1 7 2 (.live [3, 4, 2] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u4_3 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u4_3 : value p1302 p2130 1 7 2 (.live [4, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u5_3 : value p1302 p2130 1 7 2 (.live [5, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u6_3 : value p1302 p2130 1 7 2 (.live [6, 3] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u3_2 : value p1302 p2130 1 6 3 (.live [3, 2] 4) = 9 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_4 (join4 p1302p2130q1n7d2m8u1_4 (join4 p1302p2130q1n7d2m8u2_4 (join4 p1302p2130q1n7d2m8u3_4_2 (join4 p1302p2130q1n7d2m8u4_3 (join4 p1302p2130q1n7d2m8u5_3 (join4 p1302p2130q1n7d2m8u6_3 doneSum4)))))))
theorem p1302p2130q1n7d2m8u0_5 : value p1302 p2130 1 7 2 (.live [0, 5] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_5 : value p1302 p2130 1 7 2 (.live [1, 5] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_5 : value p1302 p2130 1 7 2 (.live [2, 5] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u5_3 : value p1302 p2130 1 8 1 (.live [5, 3] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [5, 3] (by decide +kernel)
theorem p1302p2130q1n7d2m8u3_5_2 : value p1302 p2130 1 7 2 (.live [3, 5, 2] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u4_3 (join4 p1302p2130q1n8d1m1u5_3 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u5_4 : value p1302 p2130 1 8 1 (.live [5, 4] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [5, 4] (by decide +kernel)
theorem p1302p2130q1n7d2m8u4_5_2 : value p1302 p2130 1 7 2 (.live [4, 5, 2] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u5_4 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u5_4 : value p1302 p2130 1 7 2 (.live [5, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u6_4 : value p1302 p2130 1 7 2 (.live [6, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u4_2 : value p1302 p2130 1 6 3 (.live [4, 2] 4) = 27 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_5 (join4 p1302p2130q1n7d2m8u1_5 (join4 p1302p2130q1n7d2m8u2_5 (join4 p1302p2130q1n7d2m8u3_5_2 (join4 p1302p2130q1n7d2m8u4_5_2 (join4 p1302p2130q1n7d2m8u5_4 (join4 p1302p2130q1n7d2m8u6_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u0_6 : value p1302 p2130 1 7 2 (.live [0, 6] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u1_6 : value p1302 p2130 1 7 2 (.live [1, 6] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u2_6 : value p1302 p2130 1 7 2 (.live [2, 6] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u6_3 : value p1302 p2130 1 8 1 (.live [6, 3] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [6, 3] (by decide +kernel)
theorem p1302p2130q1n7d2m8u3_6_2 : value p1302 p2130 1 7 2 (.live [3, 6, 2] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u4_3 (join4 p1302p2130q1n8d1m1u5_3 (join4 p1302p2130q1n8d1m1u6_3 (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u6_4 : value p1302 p2130 1 8 1 (.live [6, 4] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [6, 4] (by decide +kernel)
theorem p1302p2130q1n7d2m8u4_6_2 : value p1302 p2130 1 7 2 (.live [4, 6, 2] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u5_4 (join4 p1302p2130q1n8d1m1u6_4 (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u6_5 : value p1302 p2130 1 8 1 (.live [6, 5] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [6, 5] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_6_2 : value p1302 p2130 1 7 2 (.live [5, 6, 2] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u6_5 (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u6_5 : value p1302 p2130 1 7 2 (.live [6, 5] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u5_2 : value p1302 p2130 1 6 3 (.live [5, 2] 4) = 54 := by
  refine node p1302 p2130 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_6 (join4 p1302p2130q1n7d2m8u1_6 (join4 p1302p2130q1n7d2m8u2_6 (join4 p1302p2130q1n7d2m8u3_6_2 (join4 p1302p2130q1n7d2m8u4_6_2 (join4 p1302p2130q1n7d2m8u5_6_2 (join4 p1302p2130q1n7d2m8u6_5 doneSum4)))))))
theorem p1302p2130q1n5d4m2u2_1 : value p1302 p2130 1 5 4 (.live [2, 1] 2) = 252 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3, 1] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n6d3m4u0_3 (join4 p1302p2130q1n6d3m4u1_3 (join4 p1302p2130q1n6d3m4u2_3_1 (join4 p1302p2130q1n6d3m4u3_2 (join4 p1302p2130q1n6d3m4u4_2 (join4 p1302p2130q1n6d3m4u5_2 doneSum4))))))
theorem p1302p2130q1n7d2m8u4_0 : value p1302 p2130 1 7 2 (.live [4, 0] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_6_0 : value p1302 p2130 1 8 1 (.live [4, 6, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 6, 0] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_0_4 : value p1302 p2130 1 7 2 (.live [5, 0, 4] 8) = 36 := by
  refine node p1302 p2130 (states := [.dead, (.live [1, 6, 0] 1), (.live [2, 6, 0] 1), (.live [3, 6, 0] 1), (.live [4, 6, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u1_6_0 (join4 p1302p2130q1n8d1m1u2_6_0 (join4 p1302p2130q1n8d1m1u3_6_0 (join4 p1302p2130q1n8d1m1u4_6_0 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_7_0 : value p1302 p2130 1 8 1 (.live [4, 7, 0] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 7, 0] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_0_4 : value p1302 p2130 1 7 2 (.live [6, 0, 4] 8) = 36 := by
  refine node p1302 p2130 (states := [.dead, (.live [1, 7, 0] 1), (.live [2, 7, 0] 1), (.live [3, 7, 0] 1), (.live [4, 7, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u1_7_0 (join4 p1302p2130q1n8d1m1u2_7_0 (join4 p1302p2130q1n8d1m1u3_7_0 (join4 p1302p2130q1n8d1m1u4_7_0 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u0_4 : value p1302 p2130 1 6 3 (.live [0, 4] 4) = 72 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0, 4] 8), (.live [6, 0, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_1 (join4 p1302p2130q1n7d2m8u1_0 (join4 p1302p2130q1n7d2m8u2_0 (join4 p1302p2130q1n7d2m8u3_0 (join4 p1302p2130q1n7d2m8u4_0 (join4 p1302p2130q1n7d2m8u5_0_4 (join4 p1302p2130q1n7d2m8u6_0_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u4_1 : value p1302 p2130 1 7 2 (.live [4, 1] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_6_1 : value p1302 p2130 1 8 1 (.live [4, 6, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 6, 1] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_1_4 : value p1302 p2130 1 7 2 (.live [5, 1, 4] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, .dead, (.live [2, 6, 1] 1), (.live [3, 6, 1] 1), (.live [4, 6, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u2_6_1 (join4 p1302p2130q1n8d1m1u3_6_1 (join4 p1302p2130q1n8d1m1u4_6_1 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_7_1 : value p1302 p2130 1 8 1 (.live [4, 7, 1] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 7, 1] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_1_4 : value p1302 p2130 1 7 2 (.live [6, 1, 4] 8) = 27 := by
  refine node p1302 p2130 (states := [.dead, .dead, (.live [2, 7, 1] 1), (.live [3, 7, 1] 1), (.live [4, 7, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u2_7_1 (join4 p1302p2130q1n8d1m1u3_7_1 (join4 p1302p2130q1n8d1m1u4_7_1 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u1_4 : value p1302 p2130 1 6 3 (.live [1, 4] 4) = 54 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1, 4] 8), (.live [6, 1, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_2 (join4 p1302p2130q1n7d2m8u1_2 (join4 p1302p2130q1n7d2m8u2_1 (join4 p1302p2130q1n7d2m8u3_1 (join4 p1302p2130q1n7d2m8u4_1 (join4 p1302p2130q1n7d2m8u5_1_4 (join4 p1302p2130q1n7d2m8u6_1_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u4_2 : value p1302 p2130 1 7 2 (.live [4, 2] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_6_2 : value p1302 p2130 1 8 1 (.live [4, 6, 2] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 6, 2] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_2_4 : value p1302 p2130 1 7 2 (.live [5, 2, 4] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, (.live [3, 6, 2] 1), (.live [4, 6, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u3_6_2 (join4 p1302p2130q1n8d1m1u4_6_2 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_7_2 : value p1302 p2130 1 8 1 (.live [4, 7, 2] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 7, 2] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_2_4 : value p1302 p2130 1 7 2 (.live [6, 2, 4] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, (.live [3, 7, 2] 1), (.live [4, 7, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u3_7_2 (join4 p1302p2130q1n8d1m1u4_7_2 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u2_4_1 : value p1302 p2130 1 6 3 (.live [2, 4, 1] 4) = 36 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2, 4] 8), (.live [6, 2, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_3 (join4 p1302p2130q1n7d2m8u1_3 (join4 p1302p2130q1n7d2m8u2_3 (join4 p1302p2130q1n7d2m8u3_2 (join4 p1302p2130q1n7d2m8u4_2 (join4 p1302p2130q1n7d2m8u5_2_4 (join4 p1302p2130q1n7d2m8u6_2_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u3_4 : value p1302 p2130 1 7 2 (.live [3, 4] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_6_3 : value p1302 p2130 1 8 1 (.live [4, 6, 3] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 6, 3] (by decide +kernel)
theorem p1302p2130q1n7d2m8u5_3_4 : value p1302 p2130 1 7 2 (.live [5, 3, 4] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, (.live [4, 6, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u4_6_3 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n8d1m1u4_7_3 : value p1302 p2130 1 8 1 (.live [4, 7, 3] 1) = 9 :=
  forced_value p1302 p2130 1 8 1 1 [4, 7, 3] (by decide +kernel)
theorem p1302p2130q1n7d2m8u6_3_4 : value p1302 p2130 1 7 2 (.live [6, 3, 4] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, (.live [4, 7, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u4_7_3 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u3_4_1 : value p1302 p2130 1 6 3 (.live [3, 4, 1] 4) = 18 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3, 4] 8), (.live [6, 3, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_4 (join4 p1302p2130q1n7d2m8u1_4 (join4 p1302p2130q1n7d2m8u2_4 (join4 p1302p2130q1n7d2m8u3_4 (join4 p1302p2130q1n7d2m8u4_3 (join4 p1302p2130q1n7d2m8u5_3_4 (join4 p1302p2130q1n7d2m8u6_3_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u3_5 : value p1302 p2130 1 7 2 (.live [3, 5] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u4_5_3 : value p1302 p2130 1 7 2 (.live [4, 5, 3] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u5_4 (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u4_3 : value p1302 p2130 1 6 3 (.live [4, 3] 4) = 9 := by
  refine node p1302 p2130 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5, 3] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_5 (join4 p1302p2130q1n7d2m8u1_5 (join4 p1302p2130q1n7d2m8u2_5 (join4 p1302p2130q1n7d2m8u3_5 (join4 p1302p2130q1n7d2m8u4_5_3 (join4 p1302p2130q1n7d2m8u5_4 (join4 p1302p2130q1n7d2m8u6_4 doneSum4)))))))
theorem p1302p2130q1n7d2m8u3_6 : value p1302 p2130 1 7 2 (.live [3, 6] 8) = 0 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u4_6_3 : value p1302 p2130 1 7 2 (.live [4, 6, 3] 8) = 18 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u5_4 (join4 p1302p2130q1n8d1m1u6_4 (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n7d2m8u5_6_3 : value p1302 p2130 1 7 2 (.live [5, 6, 3] 8) = 9 := by
  refine node p1302 p2130 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 (dead p1302 p2130 1 8 1) (join4 p1302p2130q1n8d1m1u6_5 (join4 (dead p1302 p2130 1 8 1) doneSum4))))))))
theorem p1302p2130q1n6d3m4u5_3 : value p1302 p2130 1 6 3 (.live [5, 3] 4) = 27 := by
  refine node p1302 p2130 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6, 3] 8), (.live [5, 6, 3] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n7d2m8u0_6 (join4 p1302p2130q1n7d2m8u1_6 (join4 p1302p2130q1n7d2m8u2_6 (join4 p1302p2130q1n7d2m8u3_6 (join4 p1302p2130q1n7d2m8u4_6_3 (join4 p1302p2130q1n7d2m8u5_6_3 (join4 p1302p2130q1n7d2m8u6_5 doneSum4)))))))
theorem p1302p2130q1n5d4m2u3_1 : value p1302 p2130 1 5 4 (.live [3, 1] 2) = 216 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4, 1] 4), (.live [3, 4, 1] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n6d3m4u0_4 (join4 p1302p2130q1n6d3m4u1_4 (join4 p1302p2130q1n6d3m4u2_4_1 (join4 p1302p2130q1n6d3m4u3_4_1 (join4 p1302p2130q1n6d3m4u4_3 (join4 p1302p2130q1n6d3m4u5_3 doneSum4))))))
theorem p1302p2130q1n6d3m7u0_5 : value p1302 p2130 1 6 3 (.live [0, 5] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [0, 5] (by decide +kernel)
theorem p1302p2130q1n6d3m7u1_5 : value p1302 p2130 1 6 3 (.live [1, 5] 7) = 504 :=
  forced_value p1302 p2130 1 6 3 7 [1, 5] (by decide +kernel)
theorem p1302p2130q1n8d1m8u0_1 : value p1302 p2130 1 8 1 (.live [0, 1] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_0 : value p1302 p2130 1 8 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_0 : value p1302 p2130 1 8 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u3_0 : value p1302 p2130 1 8 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_0_3 : value p1302 p2130 1 8 1 (.live [4, 0, 3] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_0_3 : value p1302 p2130 1 8 1 (.live [5, 0, 3] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_0_3 : value p1302 p2130 1 8 1 (.live [6, 0, 3] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_0_3 : value p1302 p2130 1 8 1 (.live [7, 0, 3] 8) = 3 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u0_3 : value p1302 p2130 1 7 2 (.live [0, 3] 12) = 12 := by
  refine node p1302 p2130 (states := [(.live [0, 1] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0, 3] 8), (.live [5, 0, 3] 8), (.live [6, 0, 3] 8), (.live [7, 0, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_1 (join4 p1302p2130q1n8d1m8u1_0 (join4 p1302p2130q1n8d1m8u2_0 (join4 p1302p2130q1n8d1m8u3_0 (join4 p1302p2130q1n8d1m8u4_0_3 (join4 p1302p2130q1n8d1m8u5_0_3 (join4 p1302p2130q1n8d1m8u6_0_3 (join4 p1302p2130q1n8d1m8u7_0_3 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_2 : value p1302 p2130 1 8 1 (.live [0, 2] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_2 : value p1302 p2130 1 8 1 (.live [1, 2] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_1 : value p1302 p2130 1 8 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u3_1 : value p1302 p2130 1 8 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_1_3 : value p1302 p2130 1 8 1 (.live [4, 1, 3] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_1_3 : value p1302 p2130 1 8 1 (.live [5, 1, 3] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_1_3 : value p1302 p2130 1 8 1 (.live [6, 1, 3] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_1_3 : value p1302 p2130 1 8 1 (.live [7, 1, 3] 8) = 2 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u1_3 : value p1302 p2130 1 7 2 (.live [1, 3] 12) = 8 := by
  refine node p1302 p2130 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1, 3] 8), (.live [5, 1, 3] 8), (.live [6, 1, 3] 8), (.live [7, 1, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_2 (join4 p1302p2130q1n8d1m8u1_2 (join4 p1302p2130q1n8d1m8u2_1 (join4 p1302p2130q1n8d1m8u3_1 (join4 p1302p2130q1n8d1m8u4_1_3 (join4 p1302p2130q1n8d1m8u5_1_3 (join4 p1302p2130q1n8d1m8u6_1_3 (join4 p1302p2130q1n8d1m8u7_1_3 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_3 : value p1302 p2130 1 8 1 (.live [0, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_3 : value p1302 p2130 1 8 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_3 : value p1302 p2130 1 8 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u3_2 : value p1302 p2130 1 8 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_2_3 : value p1302 p2130 1 8 1 (.live [4, 2, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_2_3 : value p1302 p2130 1 8 1 (.live [5, 2, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_2_3 : value p1302 p2130 1 8 1 (.live [6, 2, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_2_3 : value p1302 p2130 1 8 1 (.live [7, 2, 3] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u2_3 : value p1302 p2130 1 7 2 (.live [2, 3] 12) = 4 := by
  refine node p1302 p2130 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2, 3] 8), (.live [5, 2, 3] 8), (.live [6, 2, 3] 8), (.live [7, 2, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_3 (join4 p1302p2130q1n8d1m8u1_3 (join4 p1302p2130q1n8d1m8u2_3 (join4 p1302p2130q1n8d1m8u3_2 (join4 p1302p2130q1n8d1m8u4_2_3 (join4 p1302p2130q1n8d1m8u5_2_3 (join4 p1302p2130q1n8d1m8u6_2_3 (join4 p1302p2130q1n8d1m8u7_2_3 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_4 : value p1302 p2130 1 8 1 (.live [0, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_4 : value p1302 p2130 1 8 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_4 : value p1302 p2130 1 8 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u3_4_2 : value p1302 p2130 1 8 1 (.live [3, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u4_3 : value p1302 p2130 1 8 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u5_3 : value p1302 p2130 1 8 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u6_3 : value p1302 p2130 1 8 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u7_3 : value p1302 p2130 1 8 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n7d2m12u3_2 : value p1302 p2130 1 7 2 (.live [3, 2] 12) = 1 := by
  refine node p1302 p2130 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1302p2130q1n8d1m8u0_4 (join4 p1302p2130q1n8d1m8u1_4 (join4 p1302p2130q1n8d1m8u2_4 (join4 p1302p2130q1n8d1m8u3_4_2 (join4 p1302p2130q1n8d1m8u4_3 (join4 p1302p2130q1n8d1m8u5_3 (join4 p1302p2130q1n8d1m8u6_3 (join4 p1302p2130q1n8d1m8u7_3 doneSum4))))))))
theorem p1302p2130q1n8d1m8u0_5 : value p1302 p2130 1 8 1 (.live [0, 5] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u1_5 : value p1302 p2130 1 8 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p1302p2130q1n8d1m8u2_5 : value p1302 p2130 1 8 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
end Races.Cert
