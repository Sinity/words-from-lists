import Races30.FourBase
import Races30.History1023
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2103q1n6d5m7u0_1 : value p1032 p2103 1 6 5 (.live [0, 1] 7) = 55440 := by
  refine node p1032 p2103 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) (join4 (full p1032 p2103 1 7 4) doneSum4)))))))
theorem p1032p2103q1n8d3m8u0_1 : value p1032 p2103 1 8 3 (.live [0, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m9u1_0_3 : value p1032 p2103 1 8 3 (.live [1, 0, 3] 9) = 990 :=
  forced_value p1032 p2103 1 8 3 9 [1, 0, 3] (by decide +kernel)
theorem p1032p2103q1n9d2m1u3_2 : value p1032 p2103 1 9 2 (.live [3, 2] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [3, 2] (by decide +kernel)
theorem p1032p2103q1n8d3m8u2_0_3 : value p1032 p2103 1 8 3 (.live [2, 0, 3] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u3_2 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_0 : value p1032 p2103 1 8 3 (.live [3, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_0 : value p1032 p2103 1 8 3 (.live [4, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_0 : value p1032 p2103 1 8 3 (.live [5, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_0 : value p1032 p2103 1 8 3 (.live [6, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_0 : value p1032 p2103 1 8 3 (.live [7, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u0_2_1 : value p1032 p2103 1 7 4 (.live [0, 2, 1] 12) = 1100 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 3] 9), (.live [2, 0, 3] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_1 (join4 p1032p2103q1n8d3m9u1_0_3 (join4 p1032p2103q1n8d3m8u2_0_3 (join4 p1032p2103q1n8d3m8u3_0 (join4 p1032p2103q1n8d3m8u4_0 (join4 p1032p2103q1n8d3m8u5_0 (join4 p1032p2103q1n8d3m8u6_0 (join4 p1032p2103q1n8d3m8u7_0 doneSum4))))))))
theorem p1032p2103q1n8d3m8u0_2 : value p1032 p2103 1 8 3 (.live [0, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u1_2 : value p1032 p2103 1 8 3 (.live [1, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_1_3 : value p1032 p2103 1 8 3 (.live [2, 1, 3] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u3_2 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_1 : value p1032 p2103 1 8 3 (.live [3, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_1 : value p1032 p2103 1 8 3 (.live [4, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_1 : value p1032 p2103 1 8 3 (.live [5, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_1 : value p1032 p2103 1 8 3 (.live [6, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_1 : value p1032 p2103 1 8 3 (.live [7, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u1_2 : value p1032 p2103 1 7 4 (.live [1, 2] 12) = 110 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 3] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_2 (join4 p1032p2103q1n8d3m8u1_2 (join4 p1032p2103q1n8d3m8u2_1_3 (join4 p1032p2103q1n8d3m8u3_1 (join4 p1032p2103q1n8d3m8u4_1 (join4 p1032p2103q1n8d3m8u5_1 (join4 p1032p2103q1n8d3m8u6_1 (join4 p1032p2103q1n8d3m8u7_1 doneSum4))))))))
theorem p1032p2103q1n9d2m1u1_0_4 : value p1032 p2103 1 9 2 (.live [1, 0, 4] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [1, 0, 4] (by decide +kernel)
theorem p1032p2103q1n9d2m1u2_0_4 : value p1032 p2103 1 9 2 (.live [2, 0, 4] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 0, 4] (by decide +kernel)
theorem p1032p2103q1n8d3m8u0_3_2 : value p1032 p2103 1 8 3 (.live [0, 3, 2] 8) = 220 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 4] 1), (.live [2, 0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u1_0_4 (join4 p1032p2103q1n9d2m1u2_0_4 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n9d2m1u2_1_4 : value p1032 p2103 1 9 2 (.live [2, 1, 4] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 1, 4] (by decide +kernel)
theorem p1032p2103q1n8d3m8u1_3_2 : value p1032 p2103 1 8 3 (.live [1, 3, 2] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u2_1_4 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_3 : value p1032 p2103 1 8 3 (.live [2, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_2 : value p1032 p2103 1 8 3 (.live [3, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_2 : value p1032 p2103 1 8 3 (.live [4, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_2 : value p1032 p2103 1 8 3 (.live [5, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_2 : value p1032 p2103 1 8 3 (.live [6, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_2 : value p1032 p2103 1 8 3 (.live [7, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u2_1 : value p1032 p2103 1 7 4 (.live [2, 1] 12) = 330 := by
  refine node p1032 p2103 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_3_2 (join4 p1032p2103q1n8d3m8u1_3_2 (join4 p1032p2103q1n8d3m8u2_3 (join4 p1032p2103q1n8d3m8u3_2 (join4 p1032p2103q1n8d3m8u4_2 (join4 p1032p2103q1n8d3m8u5_2 (join4 p1032p2103q1n8d3m8u6_2 (join4 p1032p2103q1n8d3m8u7_2 doneSum4))))))))
theorem p1032p2103q1n9d2m1u1_0_5 : value p1032 p2103 1 9 2 (.live [1, 0, 5] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [1, 0, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m1u2_0_5 : value p1032 p2103 1 9 2 (.live [2, 0, 5] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 0, 5] (by decide +kernel)
theorem p1032p2103q1n8d3m8u0_4_2 : value p1032 p2103 1 8 3 (.live [0, 4, 2] 8) = 220 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 5] 1), (.live [2, 0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u1_0_5 (join4 p1032p2103q1n9d2m1u2_0_5 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n9d2m1u2_1_5 : value p1032 p2103 1 9 2 (.live [2, 1, 5] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 1, 5] (by decide +kernel)
theorem p1032p2103q1n8d3m8u1_4_2 : value p1032 p2103 1 8 3 (.live [1, 4, 2] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u2_1_5 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_4 : value p1032 p2103 1 8 3 (.live [2, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_4 : value p1032 p2103 1 8 3 (.live [3, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_3 : value p1032 p2103 1 8 3 (.live [4, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_3 : value p1032 p2103 1 8 3 (.live [5, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_3 : value p1032 p2103 1 8 3 (.live [6, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_3 : value p1032 p2103 1 8 3 (.live [7, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u3_1 : value p1032 p2103 1 7 4 (.live [3, 1] 12) = 330 := by
  refine node p1032 p2103 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_4_2 (join4 p1032p2103q1n8d3m8u1_4_2 (join4 p1032p2103q1n8d3m8u2_4 (join4 p1032p2103q1n8d3m8u3_4 (join4 p1032p2103q1n8d3m8u4_3 (join4 p1032p2103q1n8d3m8u5_3 (join4 p1032p2103q1n8d3m8u6_3 (join4 p1032p2103q1n8d3m8u7_3 doneSum4))))))))
theorem p1032p2103q1n9d2m1u1_0_6 : value p1032 p2103 1 9 2 (.live [1, 0, 6] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [1, 0, 6] (by decide +kernel)
theorem p1032p2103q1n9d2m1u2_0_6 : value p1032 p2103 1 9 2 (.live [2, 0, 6] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 0, 6] (by decide +kernel)
theorem p1032p2103q1n8d3m8u0_5_2 : value p1032 p2103 1 8 3 (.live [0, 5, 2] 8) = 220 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 6] 1), (.live [2, 0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u1_0_6 (join4 p1032p2103q1n9d2m1u2_0_6 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n9d2m1u2_1_6 : value p1032 p2103 1 9 2 (.live [2, 1, 6] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 1, 6] (by decide +kernel)
theorem p1032p2103q1n8d3m8u1_5_2 : value p1032 p2103 1 8 3 (.live [1, 5, 2] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u2_1_6 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_5 : value p1032 p2103 1 8 3 (.live [2, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_5 : value p1032 p2103 1 8 3 (.live [3, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_5 : value p1032 p2103 1 8 3 (.live [4, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_4 : value p1032 p2103 1 8 3 (.live [5, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_4 : value p1032 p2103 1 8 3 (.live [6, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_4 : value p1032 p2103 1 8 3 (.live [7, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u4_1 : value p1032 p2103 1 7 4 (.live [4, 1] 12) = 330 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_5_2 (join4 p1032p2103q1n8d3m8u1_5_2 (join4 p1032p2103q1n8d3m8u2_5 (join4 p1032p2103q1n8d3m8u3_5 (join4 p1032p2103q1n8d3m8u4_5 (join4 p1032p2103q1n8d3m8u5_4 (join4 p1032p2103q1n8d3m8u6_4 (join4 p1032p2103q1n8d3m8u7_4 doneSum4))))))))
theorem p1032p2103q1n9d2m1u1_0_7 : value p1032 p2103 1 9 2 (.live [1, 0, 7] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [1, 0, 7] (by decide +kernel)
theorem p1032p2103q1n9d2m1u2_0_7 : value p1032 p2103 1 9 2 (.live [2, 0, 7] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 0, 7] (by decide +kernel)
theorem p1032p2103q1n8d3m8u0_6_2 : value p1032 p2103 1 8 3 (.live [0, 6, 2] 8) = 220 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 7] 1), (.live [2, 0, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u1_0_7 (join4 p1032p2103q1n9d2m1u2_0_7 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n9d2m1u2_1_7 : value p1032 p2103 1 9 2 (.live [2, 1, 7] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 1, 7] (by decide +kernel)
theorem p1032p2103q1n8d3m8u1_6_2 : value p1032 p2103 1 8 3 (.live [1, 6, 2] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u2_1_7 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_6 : value p1032 p2103 1 8 3 (.live [2, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_6 : value p1032 p2103 1 8 3 (.live [3, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_6 : value p1032 p2103 1 8 3 (.live [4, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_6 : value p1032 p2103 1 8 3 (.live [5, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_5 : value p1032 p2103 1 8 3 (.live [6, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_5 : value p1032 p2103 1 8 3 (.live [7, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u5_1 : value p1032 p2103 1 7 4 (.live [5, 1] 12) = 330 := by
  refine node p1032 p2103 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_6_2 (join4 p1032p2103q1n8d3m8u1_6_2 (join4 p1032p2103q1n8d3m8u2_6 (join4 p1032p2103q1n8d3m8u3_6 (join4 p1032p2103q1n8d3m8u4_6 (join4 p1032p2103q1n8d3m8u5_6 (join4 p1032p2103q1n8d3m8u6_5 (join4 p1032p2103q1n8d3m8u7_5 doneSum4))))))))
theorem p1032p2103q1n9d2m1u1_0_8 : value p1032 p2103 1 9 2 (.live [1, 0, 8] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [1, 0, 8] (by decide +kernel)
theorem p1032p2103q1n9d2m1u2_0_8 : value p1032 p2103 1 9 2 (.live [2, 0, 8] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 0, 8] (by decide +kernel)
theorem p1032p2103q1n8d3m8u0_7_2 : value p1032 p2103 1 8 3 (.live [0, 7, 2] 8) = 220 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 8] 1), (.live [2, 0, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u1_0_8 (join4 p1032p2103q1n9d2m1u2_0_8 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n9d2m1u2_1_8 : value p1032 p2103 1 9 2 (.live [2, 1, 8] 1) = 110 :=
  forced_value p1032 p2103 1 9 2 1 [2, 1, 8] (by decide +kernel)
theorem p1032p2103q1n8d3m8u1_7_2 : value p1032 p2103 1 8 3 (.live [1, 7, 2] 8) = 110 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 p1032p2103q1n9d2m1u2_1_8 (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u2_7 : value p1032 p2103 1 8 3 (.live [2, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u3_7 : value p1032 p2103 1 8 3 (.live [3, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u4_7 : value p1032 p2103 1 8 3 (.live [4, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u5_7 : value p1032 p2103 1 8 3 (.live [5, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u6_7 : value p1032 p2103 1 8 3 (.live [6, 7] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n8d3m8u7_6 : value p1032 p2103 1 8 3 (.live [7, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) (join4 (dead p1032 p2103 1 9 2) doneSum4)))))))))
theorem p1032p2103q1n7d4m12u6_1 : value p1032 p2103 1 7 4 (.live [6, 1] 12) = 330 := by
  refine node p1032 p2103 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n8d3m8u0_7_2 (join4 p1032p2103q1n8d3m8u1_7_2 (join4 p1032p2103q1n8d3m8u2_7 (join4 p1032p2103q1n8d3m8u3_7 (join4 p1032p2103q1n8d3m8u4_7 (join4 p1032p2103q1n8d3m8u5_7 (join4 p1032p2103q1n8d3m8u6_7 (join4 p1032p2103q1n8d3m8u7_6 doneSum4))))))))
theorem p1032p2103q1n6d5m6u1_0_3 : value p1032 p2103 1 6 5 (.live [1, 0, 3] 6) = 2860 := by
  refine node p1032 p2103 (states := [(.live [0, 2, 1] 12), (.live [1, 2] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n7d4m12u0_2_1 (join4 p1032p2103q1n7d4m12u1_2 (join4 p1032p2103q1n7d4m12u2_1 (join4 p1032p2103q1n7d4m12u3_1 (join4 p1032p2103q1n7d4m12u4_1 (join4 p1032p2103q1n7d4m12u5_1 (join4 p1032p2103q1n7d4m12u6_1 doneSum4)))))))
theorem p1032p2103q1n9d2m8u0_1 : value p1032 p2103 1 9 2 (.live [0, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m9u1_0_5 : value p1032 p2103 1 9 2 (.live [1, 0, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [1, 0, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m9u2_0_5 : value p1032 p2103 1 9 2 (.live [2, 0, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [2, 0, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m9u3_0_5 : value p1032 p2103 1 9 2 (.live [3, 0, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [3, 0, 5] (by decide +kernel)
theorem p1032p2103q1n10d1m1u5_4 : value p1032 p2103 1 10 1 (.live [5, 4] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [5, 4] (by decide +kernel)
theorem p1032p2103q1n9d2m8u4_0_5 : value p1032 p2103 1 9 2 (.live [4, 0, 5] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u5_4 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_0 : value p1032 p2103 1 9 2 (.live [5, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_0 : value p1032 p2103 1 9 2 (.live [6, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_0 : value p1032 p2103 1 9 2 (.live [7, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_0 : value p1032 p2103 1 9 2 (.live [8, 0] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u0_4_3 : value p1032 p2103 1 8 3 (.live [0, 4, 3] 12) = 341 := by
  refine node p1032 p2103 (states := [(.live [0, 1] 8), (.live [1, 0, 5] 9), (.live [2, 0, 5] 9), (.live [3, 0, 5] 9), (.live [4, 0, 5] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_1 (join4 p1032p2103q1n9d2m9u1_0_5 (join4 p1032p2103q1n9d2m9u2_0_5 (join4 p1032p2103q1n9d2m9u3_0_5 (join4 p1032p2103q1n9d2m8u4_0_5 (join4 p1032p2103q1n9d2m8u5_0 (join4 p1032p2103q1n9d2m8u6_0 (join4 p1032p2103q1n9d2m8u7_0 (join4 p1032p2103q1n9d2m8u8_0 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u0_2 : value p1032 p2103 1 9 2 (.live [0, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u1_2 : value p1032 p2103 1 9 2 (.live [1, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m9u2_1_5 : value p1032 p2103 1 9 2 (.live [2, 1, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [2, 1, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m9u3_1_5 : value p1032 p2103 1 9 2 (.live [3, 1, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [3, 1, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m8u4_1_5 : value p1032 p2103 1 9 2 (.live [4, 1, 5] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u5_4 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_1 : value p1032 p2103 1 9 2 (.live [5, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_1 : value p1032 p2103 1 9 2 (.live [6, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_1 : value p1032 p2103 1 9 2 (.live [7, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_1 : value p1032 p2103 1 9 2 (.live [8, 1] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u1_4_3 : value p1032 p2103 1 8 3 (.live [1, 4, 3] 12) = 231 := by
  refine node p1032 p2103 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2, 1, 5] 9), (.live [3, 1, 5] 9), (.live [4, 1, 5] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_2 (join4 p1032p2103q1n9d2m8u1_2 (join4 p1032p2103q1n9d2m9u2_1_5 (join4 p1032p2103q1n9d2m9u3_1_5 (join4 p1032p2103q1n9d2m8u4_1_5 (join4 p1032p2103q1n9d2m8u5_1 (join4 p1032p2103q1n9d2m8u6_1 (join4 p1032p2103q1n9d2m8u7_1 (join4 p1032p2103q1n9d2m8u8_1 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u0_3 : value p1032 p2103 1 9 2 (.live [0, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u1_3 : value p1032 p2103 1 9 2 (.live [1, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u2_3 : value p1032 p2103 1 9 2 (.live [2, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m9u3_2_5 : value p1032 p2103 1 9 2 (.live [3, 2, 5] 9) = 110 :=
  forced_value p1032 p2103 1 9 2 9 [3, 2, 5] (by decide +kernel)
theorem p1032p2103q1n9d2m8u4_2_5 : value p1032 p2103 1 9 2 (.live [4, 2, 5] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u5_4 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_2 : value p1032 p2103 1 9 2 (.live [5, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_2 : value p1032 p2103 1 9 2 (.live [6, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_2 : value p1032 p2103 1 9 2 (.live [7, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_2 : value p1032 p2103 1 9 2 (.live [8, 2] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u2_4_3 : value p1032 p2103 1 8 3 (.live [2, 4, 3] 12) = 121 := by
  refine node p1032 p2103 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2, 5] 9), (.live [4, 2, 5] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_3 (join4 p1032p2103q1n9d2m8u1_3 (join4 p1032p2103q1n9d2m8u2_3 (join4 p1032p2103q1n9d2m9u3_2_5 (join4 p1032p2103q1n9d2m8u4_2_5 (join4 p1032p2103q1n9d2m8u5_2 (join4 p1032p2103q1n9d2m8u6_2 (join4 p1032p2103q1n9d2m8u7_2 (join4 p1032p2103q1n9d2m8u8_2 doneSum4)))))))))
theorem p1032p2103q1n9d2m8u0_4 : value p1032 p2103 1 9 2 (.live [0, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u1_4 : value p1032 p2103 1 9 2 (.live [1, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u2_4 : value p1032 p2103 1 9 2 (.live [2, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u3_4 : value p1032 p2103 1 9 2 (.live [3, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_3_5 : value p1032 p2103 1 9 2 (.live [4, 3, 5] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u5_4 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_3 : value p1032 p2103 1 9 2 (.live [5, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_3 : value p1032 p2103 1 9 2 (.live [6, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_3 : value p1032 p2103 1 9 2 (.live [7, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_3 : value p1032 p2103 1 9 2 (.live [8, 3] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u3_4 : value p1032 p2103 1 8 3 (.live [3, 4] 12) = 11 := by
  refine node p1032 p2103 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3, 5] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_4 (join4 p1032p2103q1n9d2m8u1_4 (join4 p1032p2103q1n9d2m8u2_4 (join4 p1032p2103q1n9d2m8u3_4 (join4 p1032p2103q1n9d2m8u4_3_5 (join4 p1032p2103q1n9d2m8u5_3 (join4 p1032p2103q1n9d2m8u6_3 (join4 p1032p2103q1n9d2m8u7_3 (join4 p1032p2103q1n9d2m8u8_3 doneSum4)))))))))
theorem p1032p2103q1n10d1m1u1_0_6 : value p1032 p2103 1 10 1 (.live [1, 0, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [1, 0, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u2_0_6 : value p1032 p2103 1 10 1 (.live [2, 0, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 0, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_0_6 : value p1032 p2103 1 10 1 (.live [3, 0, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 0, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_0_6 : value p1032 p2103 1 10 1 (.live [4, 0, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 0, 6] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_5_4 : value p1032 p2103 1 9 2 (.live [0, 5, 4] 8) = 44 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 6] 1), (.live [2, 0, 6] 1), (.live [3, 0, 6] 1), (.live [4, 0, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_6 (join4 p1032p2103q1n10d1m1u2_0_6 (join4 p1032p2103q1n10d1m1u3_0_6 (join4 p1032p2103q1n10d1m1u4_0_6 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u2_1_6 : value p1032 p2103 1 10 1 (.live [2, 1, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 1, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_1_6 : value p1032 p2103 1 10 1 (.live [3, 1, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 1, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_1_6 : value p1032 p2103 1 10 1 (.live [4, 1, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 1, 6] (by decide +kernel)
theorem p1032p2103q1n9d2m8u1_5_4 : value p1032 p2103 1 9 2 (.live [1, 5, 4] 8) = 33 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 6] 1), (.live [3, 1, 6] 1), (.live [4, 1, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_6 (join4 p1032p2103q1n10d1m1u3_1_6 (join4 p1032p2103q1n10d1m1u4_1_6 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u3_2_6 : value p1032 p2103 1 10 1 (.live [3, 2, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 2, 6] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_2_6 : value p1032 p2103 1 10 1 (.live [4, 2, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 2, 6] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_5_4 : value p1032 p2103 1 9 2 (.live [2, 5, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 6] 1), (.live [4, 2, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2_6 (join4 p1032p2103q1n10d1m1u4_2_6 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u4_3_6 : value p1032 p2103 1 10 1 (.live [4, 3, 6] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 3, 6] (by decide +kernel)
theorem p1032p2103q1n9d2m8u3_5_4 : value p1032 p2103 1 9 2 (.live [3, 5, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3_6 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_5 : value p1032 p2103 1 9 2 (.live [4, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_4 : value p1032 p2103 1 9 2 (.live [5, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_4 : value p1032 p2103 1 9 2 (.live [6, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_4 : value p1032 p2103 1 9 2 (.live [7, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u8_4 : value p1032 p2103 1 9 2 (.live [8, 4] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n8d3m12u4_3 : value p1032 p2103 1 8 3 (.live [4, 3] 12) = 110 := by
  refine node p1032 p2103 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2103q1n9d2m8u0_5_4 (join4 p1032p2103q1n9d2m8u1_5_4 (join4 p1032p2103q1n9d2m8u2_5_4 (join4 p1032p2103q1n9d2m8u3_5_4 (join4 p1032p2103q1n9d2m8u4_5 (join4 p1032p2103q1n9d2m8u5_4 (join4 p1032p2103q1n9d2m8u6_4 (join4 p1032p2103q1n9d2m8u7_4 (join4 p1032p2103q1n9d2m8u8_4 doneSum4)))))))))
theorem p1032p2103q1n10d1m1u1_0_7 : value p1032 p2103 1 10 1 (.live [1, 0, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [1, 0, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u2_0_7 : value p1032 p2103 1 10 1 (.live [2, 0, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 0, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_0_7 : value p1032 p2103 1 10 1 (.live [3, 0, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 0, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_0_7 : value p1032 p2103 1 10 1 (.live [4, 0, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 0, 7] (by decide +kernel)
theorem p1032p2103q1n9d2m8u0_6_4 : value p1032 p2103 1 9 2 (.live [0, 6, 4] 8) = 44 := by
  refine node p1032 p2103 (states := [.dead, (.live [1, 0, 7] 1), (.live [2, 0, 7] 1), (.live [3, 0, 7] 1), (.live [4, 0, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u1_0_7 (join4 p1032p2103q1n10d1m1u2_0_7 (join4 p1032p2103q1n10d1m1u3_0_7 (join4 p1032p2103q1n10d1m1u4_0_7 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u2_1_7 : value p1032 p2103 1 10 1 (.live [2, 1, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [2, 1, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u3_1_7 : value p1032 p2103 1 10 1 (.live [3, 1, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 1, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_1_7 : value p1032 p2103 1 10 1 (.live [4, 1, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 1, 7] (by decide +kernel)
theorem p1032p2103q1n9d2m8u1_6_4 : value p1032 p2103 1 9 2 (.live [1, 6, 4] 8) = 33 := by
  refine node p1032 p2103 (states := [.dead, .dead, (.live [2, 1, 7] 1), (.live [3, 1, 7] 1), (.live [4, 1, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u2_1_7 (join4 p1032p2103q1n10d1m1u3_1_7 (join4 p1032p2103q1n10d1m1u4_1_7 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u3_2_7 : value p1032 p2103 1 10 1 (.live [3, 2, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [3, 2, 7] (by decide +kernel)
theorem p1032p2103q1n10d1m1u4_2_7 : value p1032 p2103 1 10 1 (.live [4, 2, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 2, 7] (by decide +kernel)
theorem p1032p2103q1n9d2m8u2_6_4 : value p1032 p2103 1 9 2 (.live [2, 6, 4] 8) = 22 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, (.live [3, 2, 7] 1), (.live [4, 2, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u3_2_7 (join4 p1032p2103q1n10d1m1u4_2_7 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n10d1m1u4_3_7 : value p1032 p2103 1 10 1 (.live [4, 3, 7] 1) = 11 :=
  forced_value p1032 p2103 1 10 1 1 [4, 3, 7] (by decide +kernel)
theorem p1032p2103q1n9d2m8u3_6_4 : value p1032 p2103 1 9 2 (.live [3, 6, 4] 8) = 11 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 p1032p2103q1n10d1m1u4_3_7 (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u4_6 : value p1032 p2103 1 9 2 (.live [4, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u5_6 : value p1032 p2103 1 9 2 (.live [5, 6] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u6_5 : value p1032 p2103 1 9 2 (.live [6, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
theorem p1032p2103q1n9d2m8u7_5 : value p1032 p2103 1 9 2 (.live [7, 5] 8) = 0 := by
  refine node p1032 p2103 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) (join4 (dead p1032 p2103 1 10 1) doneSum4))))))))))
end Races.Cert
