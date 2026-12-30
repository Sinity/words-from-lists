import Races30.History03142Part8
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p01324q1n7d5m7u2_5 : value p03142 p01324 1 7 5 (.live [2, 5] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 6] 15), (.live [4, 2, 6] 15), (.live [5, 2, 6] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_3 (join5 p03142p01324q1n8d4m15u1_3 (join5 p03142p01324q1n8d4m15u2_3 (join5 p03142p01324q1n8d4m15u3_2_6 (join5 p03142p01324q1n8d4m15u4_2_6 (join5 p03142p01324q1n8d4m15u5_2_6 (join5 p03142p01324q1n8d4m15u6_2 (join5 p03142p01324q1n8d4m15u7_2 doneSum5))))))))
theorem p03142p01324q1n8d4m15u4_3_6 : value p03142 p01324 1 8 4 (.live [4, 3, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 3, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_3_6 : value p03142 p01324 1 8 4 (.live [5, 3, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 3, 6] (by decide +kernel)
theorem p03142p01324q1n7d5m7u3_5 : value p03142 p01324 1 7 5 (.live [3, 5] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3, 6] 15), (.live [5, 3, 6] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_4 (join5 p03142p01324q1n8d4m15u1_4 (join5 p03142p01324q1n8d4m15u2_4 (join5 p03142p01324q1n8d4m15u3_4 (join5 p03142p01324q1n8d4m15u4_3_6 (join5 p03142p01324q1n8d4m15u5_3_6 (join5 p03142p01324q1n8d4m15u6_3 (join5 p03142p01324q1n8d4m15u7_3 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_5 : value p03142 p01324 1 8 4 (.live [0, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_5 : value p03142 p01324 1 8 4 (.live [1, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_4_6 : value p03142 p01324 1 8 4 (.live [5, 4, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 4, 6] (by decide +kernel)
theorem p03142p01324q1n7d5m7u4_5 : value p03142 p01324 1 7 5 (.live [4, 5] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4, 6] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_5 (join5 p03142p01324q1n8d4m15u1_5 (join5 p03142p01324q1n8d4m15u2_5 (join5 p03142p01324q1n8d4m15u3_5 (join5 p03142p01324q1n8d4m15u4_5 (join5 p03142p01324q1n8d4m15u5_4_6 (join5 p03142p01324q1n8d4m15u6_4 (join5 p03142p01324q1n8d4m15u7_4 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_6_5 : value p03142 p01324 1 8 4 (.live [0, 6, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 6, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_6_5 : value p03142 p01324 1 8 4 (.live [1, 6, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 6, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_6_5 : value p03142 p01324 1 8 4 (.live [2, 6, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 6, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_6_5 : value p03142 p01324 1 8 4 (.live [3, 6, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 6, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_6_5 : value p03142 p01324 1 8 4 (.live [4, 6, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 6, 5] (by decide +kernel)
theorem p03142p01324q1n7d5m7u5_4 : value p03142 p01324 1 7 5 (.live [5, 4] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 5] 15), (.live [1, 6, 5] 15), (.live [2, 6, 5] 15), (.live [3, 6, 5] 15), (.live [4, 6, 5] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_6_5 (join5 p03142p01324q1n8d4m15u1_6_5 (join5 p03142p01324q1n8d4m15u2_6_5 (join5 p03142p01324q1n8d4m15u3_6_5 (join5 p03142p01324q1n8d4m15u4_6_5 (join5 p03142p01324q1n8d4m15u5_6 (join5 p03142p01324q1n8d4m15u6_5 (join5 p03142p01324q1n8d4m15u7_5 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_7_5 : value p03142 p01324 1 8 4 (.live [0, 7, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 7, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_7_5 : value p03142 p01324 1 8 4 (.live [1, 7, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 7, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_7_5 : value p03142 p01324 1 8 4 (.live [2, 7, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 7, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_7_5 : value p03142 p01324 1 8 4 (.live [3, 7, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 7, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_7_5 : value p03142 p01324 1 8 4 (.live [4, 7, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 7, 5] (by decide +kernel)
theorem p03142p01324q1n7d5m7u6_4 : value p03142 p01324 1 7 5 (.live [6, 4] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 5] 15), (.live [1, 7, 5] 15), (.live [2, 7, 5] 15), (.live [3, 7, 5] 15), (.live [4, 7, 5] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_7_5 (join5 p03142p01324q1n8d4m15u1_7_5 (join5 p03142p01324q1n8d4m15u2_7_5 (join5 p03142p01324q1n8d4m15u3_7_5 (join5 p03142p01324q1n8d4m15u4_7_5 (join5 p03142p01324q1n8d4m15u5_7 (join5 p03142p01324q1n8d4m15u6_7 (join5 p03142p01324q1n8d4m15u7_6 doneSum5))))))))
theorem p03142p01324q1n6d6m3u4_0 : value p03142 p01324 1 6 6 (.live [4, 0] 3) = 665280 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7), (.live [6, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n7d5m7u0_5_1 (join5 p03142p01324q1n7d5m7u1_5 (join5 p03142p01324q1n7d5m7u2_5 (join5 p03142p01324q1n7d5m7u3_5 (join5 p03142p01324q1n7d5m7u4_5 (join5 p03142p01324q1n7d5m7u5_4 (join5 p03142p01324q1n7d5m7u6_4 doneSum5)))))))
theorem p03142p01324q1n8d4m15u1_0_7 : value p03142 p01324 1 8 4 (.live [1, 0, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 0, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_0_7_1 : value p03142 p01324 1 8 4 (.live [2, 0, 7, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 0, 7, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_0_7_1 : value p03142 p01324 1 8 4 (.live [3, 0, 7, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 0, 7, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_0_7_1 : value p03142 p01324 1 8 4 (.live [4, 0, 7, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 0, 7, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_0_7_1 : value p03142 p01324 1 8 4 (.live [5, 0, 7, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 0, 7, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_0_7_1 : value p03142 p01324 1 8 4 (.live [6, 0, 7, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 0, 7, 1] (by decide +kernel)
theorem p03142p01324q1n7d5m7u0_6_1 : value p03142 p01324 1 7 5 (.live [0, 6, 1] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 15), (.live [1, 0, 7] 15), (.live [2, 0, 7, 1] 15), (.live [3, 0, 7, 1] 15), (.live [4, 0, 7, 1] 15), (.live [5, 0, 7, 1] 15), (.live [6, 0, 7, 1] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_1 (join5 p03142p01324q1n8d4m15u1_0_7 (join5 p03142p01324q1n8d4m15u2_0_7_1 (join5 p03142p01324q1n8d4m15u3_0_7_1 (join5 p03142p01324q1n8d4m15u4_0_7_1 (join5 p03142p01324q1n8d4m15u5_0_7_1 (join5 p03142p01324q1n8d4m15u6_0_7_1 (join5 p03142p01324q1n8d4m15u7_0 doneSum5))))))))
theorem p03142p01324q1n8d4m15u2_1_7 : value p03142 p01324 1 8 4 (.live [2, 1, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 1, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_1_7 : value p03142 p01324 1 8 4 (.live [3, 1, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 1, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_1_7 : value p03142 p01324 1 8 4 (.live [4, 1, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 1, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_1_7 : value p03142 p01324 1 8 4 (.live [5, 1, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 1, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_1_7 : value p03142 p01324 1 8 4 (.live [6, 1, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 1, 7] (by decide +kernel)
theorem p03142p01324q1n7d5m7u1_6 : value p03142 p01324 1 7 5 (.live [1, 6] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 7] 15), (.live [3, 1, 7] 15), (.live [4, 1, 7] 15), (.live [5, 1, 7] 15), (.live [6, 1, 7] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_2 (join5 p03142p01324q1n8d4m15u1_2 (join5 p03142p01324q1n8d4m15u2_1_7 (join5 p03142p01324q1n8d4m15u3_1_7 (join5 p03142p01324q1n8d4m15u4_1_7 (join5 p03142p01324q1n8d4m15u5_1_7 (join5 p03142p01324q1n8d4m15u6_1_7 (join5 p03142p01324q1n8d4m15u7_1 doneSum5))))))))
theorem p03142p01324q1n8d4m15u3_2_7 : value p03142 p01324 1 8 4 (.live [3, 2, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 2, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_2_7 : value p03142 p01324 1 8 4 (.live [4, 2, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 2, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_2_7 : value p03142 p01324 1 8 4 (.live [5, 2, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 2, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_2_7 : value p03142 p01324 1 8 4 (.live [6, 2, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 2, 7] (by decide +kernel)
theorem p03142p01324q1n7d5m7u2_6 : value p03142 p01324 1 7 5 (.live [2, 6] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 7] 15), (.live [4, 2, 7] 15), (.live [5, 2, 7] 15), (.live [6, 2, 7] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_3 (join5 p03142p01324q1n8d4m15u1_3 (join5 p03142p01324q1n8d4m15u2_3 (join5 p03142p01324q1n8d4m15u3_2_7 (join5 p03142p01324q1n8d4m15u4_2_7 (join5 p03142p01324q1n8d4m15u5_2_7 (join5 p03142p01324q1n8d4m15u6_2_7 (join5 p03142p01324q1n8d4m15u7_2 doneSum5))))))))
theorem p03142p01324q1n8d4m15u4_3_7 : value p03142 p01324 1 8 4 (.live [4, 3, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 3, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_3_7 : value p03142 p01324 1 8 4 (.live [5, 3, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 3, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_3_7 : value p03142 p01324 1 8 4 (.live [6, 3, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 3, 7] (by decide +kernel)
theorem p03142p01324q1n7d5m7u3_6 : value p03142 p01324 1 7 5 (.live [3, 6] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3, 7] 15), (.live [5, 3, 7] 15), (.live [6, 3, 7] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_4 (join5 p03142p01324q1n8d4m15u1_4 (join5 p03142p01324q1n8d4m15u2_4 (join5 p03142p01324q1n8d4m15u3_4 (join5 p03142p01324q1n8d4m15u4_3_7 (join5 p03142p01324q1n8d4m15u5_3_7 (join5 p03142p01324q1n8d4m15u6_3_7 (join5 p03142p01324q1n8d4m15u7_3 doneSum5))))))))
theorem p03142p01324q1n8d4m15u5_4_7 : value p03142 p01324 1 8 4 (.live [5, 4, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 4, 7] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_4_7 : value p03142 p01324 1 8 4 (.live [6, 4, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 4, 7] (by decide +kernel)
theorem p03142p01324q1n7d5m7u4_6 : value p03142 p01324 1 7 5 (.live [4, 6] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4, 7] 15), (.live [6, 4, 7] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_5 (join5 p03142p01324q1n8d4m15u1_5 (join5 p03142p01324q1n8d4m15u2_5 (join5 p03142p01324q1n8d4m15u3_5 (join5 p03142p01324q1n8d4m15u4_5 (join5 p03142p01324q1n8d4m15u5_4_7 (join5 p03142p01324q1n8d4m15u6_4_7 (join5 p03142p01324q1n8d4m15u7_4 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_6 : value p03142 p01324 1 8 4 (.live [0, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_6 : value p03142 p01324 1 8 4 (.live [1, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u6_5_7 : value p03142 p01324 1 8 4 (.live [6, 5, 7] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [6, 5, 7] (by decide +kernel)
theorem p03142p01324q1n7d5m7u5_6 : value p03142 p01324 1 7 5 (.live [5, 6] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5, 7] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_6 (join5 p03142p01324q1n8d4m15u1_6 (join5 p03142p01324q1n8d4m15u2_6 (join5 p03142p01324q1n8d4m15u3_6 (join5 p03142p01324q1n8d4m15u4_6 (join5 p03142p01324q1n8d4m15u5_6 (join5 p03142p01324q1n8d4m15u6_5_7 (join5 p03142p01324q1n8d4m15u7_5 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_7_6 : value p03142 p01324 1 8 4 (.live [0, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 7, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_7_6 : value p03142 p01324 1 8 4 (.live [1, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 7, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_7_6 : value p03142 p01324 1 8 4 (.live [2, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 7, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_7_6 : value p03142 p01324 1 8 4 (.live [3, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 7, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_7_6 : value p03142 p01324 1 8 4 (.live [4, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 7, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_7_6 : value p03142 p01324 1 8 4 (.live [5, 7, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 7, 6] (by decide +kernel)
theorem p03142p01324q1n7d5m7u6_5 : value p03142 p01324 1 7 5 (.live [6, 5] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 6] 15), (.live [1, 7, 6] 15), (.live [2, 7, 6] 15), (.live [3, 7, 6] 15), (.live [4, 7, 6] 15), (.live [5, 7, 6] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_7_6 (join5 p03142p01324q1n8d4m15u1_7_6 (join5 p03142p01324q1n8d4m15u2_7_6 (join5 p03142p01324q1n8d4m15u3_7_6 (join5 p03142p01324q1n8d4m15u4_7_6 (join5 p03142p01324q1n8d4m15u5_7_6 (join5 p03142p01324q1n8d4m15u6_7 (join5 p03142p01324q1n8d4m15u7_6 doneSum5))))))))
theorem p03142p01324q1n6d6m3u5_0 : value p03142 p01324 1 6 6 (.live [5, 0] 3) = 665280 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 1] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6] 7), (.live [6, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n7d5m7u0_6_1 (join5 p03142p01324q1n7d5m7u1_6 (join5 p03142p01324q1n7d5m7u2_6 (join5 p03142p01324q1n7d5m7u3_6 (join5 p03142p01324q1n7d5m7u4_6 (join5 p03142p01324q1n7d5m7u5_6 (join5 p03142p01324q1n7d5m7u6_5 doneSum5)))))))
theorem p03142p01324q1n5d7m1u0_3_1_4 : value p03142 p01324 1 5 7 (.live [0, 3, 1, 4] 1) = 3129013 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 2), (.live [1, 0, 4] 3), (.live [2, 0, 4, 1] 3), (.live [3, 0, 4, 1] 3), (.live [4, 0] 3), (.live [5, 0] 3)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n6d6m2u0_1 (join5 p03142p01324q1n6d6m3u1_0_4 (join5 p03142p01324q1n6d6m3u2_0_4_1 (join5 p03142p01324q1n6d6m3u3_0_4_1 (join5 p03142p01324q1n6d6m3u4_0 (join5 p03142p01324q1n6d6m3u5_0 doneSum5))))))
theorem p03142p01324p03142q1r7 : (dpRun 5 p03142 p01324 p03142 7).2 = 3129013 := by
  exact high_end p03142 p01324 p03142 7 (u := [0, 3, 1, 4]) (by decide) (by decide +kernel) p03142p01324q1n5d7m1u0_3_1_4
theorem p03142p01324q0n8d1m15u0_1 : value p03142 p01324 0 8 1 (.live [0, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_0_2 : value p03142 p01324 0 8 1 (.live [1, 0, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_0 : value p03142 p01324 0 8 1 (.live [2, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_0 : value p03142 p01324 0 8 1 (.live [3, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_0 : value p03142 p01324 0 8 1 (.live [4, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_0 : value p03142 p01324 0 8 1 (.live [5, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_0 : value p03142 p01324 0 8 1 (.live [6, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_0 : value p03142 p01324 0 8 1 (.live [7, 0] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u0_1 : value p03142 p01324 0 7 2 (.live [0, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 15), (.live [1, 0, 2] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_1 (join5 p03142p01324q0n8d1m15u1_0_2 (join5 p03142p01324q0n8d1m15u2_0 (join5 p03142p01324q0n8d1m15u3_0 (join5 p03142p01324q0n8d1m15u4_0 (join5 p03142p01324q0n8d1m15u5_0 (join5 p03142p01324q0n8d1m15u6_0 (join5 p03142p01324q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_2_1_3 : value p03142 p01324 0 8 1 (.live [0, 2, 1, 3] 15) = 8 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_2 : value p03142 p01324 0 8 1 (.live [1, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_1 : value p03142 p01324 0 8 1 (.live [2, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_1 : value p03142 p01324 0 8 1 (.live [3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_1 : value p03142 p01324 0 8 1 (.live [4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_1 : value p03142 p01324 0 8 1 (.live [5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_1 : value p03142 p01324 0 8 1 (.live [6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_1 : value p03142 p01324 0 8 1 (.live [7, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u1_0_2 : value p03142 p01324 0 7 2 (.live [1, 0, 2] 7) = 71 := by
  refine node p03142 p01324 (states := [(.live [0, 2, 1, 3] 15), (.live [1, 2] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_2_1_3 (join5 p03142p01324q0n8d1m15u1_2 (join5 p03142p01324q0n8d1m15u2_1 (join5 p03142p01324q0n8d1m15u3_1 (join5 p03142p01324q0n8d1m15u4_1 (join5 p03142p01324q0n8d1m15u5_1 (join5 p03142p01324q0n8d1m15u6_1 (join5 p03142p01324q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_3_1 : value p03142 p01324 0 8 1 (.live [0, 3, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_3 : value p03142 p01324 0 8 1 (.live [1, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_3 : value p03142 p01324 0 8 1 (.live [2, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_2 : value p03142 p01324 0 8 1 (.live [3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_2 : value p03142 p01324 0 8 1 (.live [4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_2 : value p03142 p01324 0 8 1 (.live [5, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_2 : value p03142 p01324 0 8 1 (.live [6, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_2 : value p03142 p01324 0 8 1 (.live [7, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u2_0 : value p03142 p01324 0 7 2 (.live [2, 0] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 1] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_3_1 (join5 p03142p01324q0n8d1m15u1_3 (join5 p03142p01324q0n8d1m15u2_3 (join5 p03142p01324q0n8d1m15u3_2 (join5 p03142p01324q0n8d1m15u4_2 (join5 p03142p01324q0n8d1m15u5_2 (join5 p03142p01324q0n8d1m15u6_2 (join5 p03142p01324q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_4_1 : value p03142 p01324 0 8 1 (.live [0, 4, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_4 : value p03142 p01324 0 8 1 (.live [1, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_4 : value p03142 p01324 0 8 1 (.live [2, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_4 : value p03142 p01324 0 8 1 (.live [3, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_3 : value p03142 p01324 0 8 1 (.live [4, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_3 : value p03142 p01324 0 8 1 (.live [5, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_3 : value p03142 p01324 0 8 1 (.live [6, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_3 : value p03142 p01324 0 8 1 (.live [7, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u3_0 : value p03142 p01324 0 7 2 (.live [3, 0] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 1] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_4_1 (join5 p03142p01324q0n8d1m15u1_4 (join5 p03142p01324q0n8d1m15u2_4 (join5 p03142p01324q0n8d1m15u3_4 (join5 p03142p01324q0n8d1m15u4_3 (join5 p03142p01324q0n8d1m15u5_3 (join5 p03142p01324q0n8d1m15u6_3 (join5 p03142p01324q0n8d1m15u7_3 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_5_1 : value p03142 p01324 0 8 1 (.live [0, 5, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_5 : value p03142 p01324 0 8 1 (.live [1, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_5 : value p03142 p01324 0 8 1 (.live [2, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_5 : value p03142 p01324 0 8 1 (.live [3, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_5 : value p03142 p01324 0 8 1 (.live [4, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_4 : value p03142 p01324 0 8 1 (.live [5, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_4 : value p03142 p01324 0 8 1 (.live [6, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_4 : value p03142 p01324 0 8 1 (.live [7, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u4_0 : value p03142 p01324 0 7 2 (.live [4, 0] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 1] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_5_1 (join5 p03142p01324q0n8d1m15u1_5 (join5 p03142p01324q0n8d1m15u2_5 (join5 p03142p01324q0n8d1m15u3_5 (join5 p03142p01324q0n8d1m15u4_5 (join5 p03142p01324q0n8d1m15u5_4 (join5 p03142p01324q0n8d1m15u6_4 (join5 p03142p01324q0n8d1m15u7_4 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_6_1 : value p03142 p01324 0 8 1 (.live [0, 6, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_6 : value p03142 p01324 0 8 1 (.live [1, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_6 : value p03142 p01324 0 8 1 (.live [2, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_6 : value p03142 p01324 0 8 1 (.live [3, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_6 : value p03142 p01324 0 8 1 (.live [4, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_6 : value p03142 p01324 0 8 1 (.live [5, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_5 : value p03142 p01324 0 8 1 (.live [6, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_5 : value p03142 p01324 0 8 1 (.live [7, 5] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u5_0 : value p03142 p01324 0 7 2 (.live [5, 0] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 1] 15), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_6_1 (join5 p03142p01324q0n8d1m15u1_6 (join5 p03142p01324q0n8d1m15u2_6 (join5 p03142p01324q0n8d1m15u3_6 (join5 p03142p01324q0n8d1m15u4_6 (join5 p03142p01324q0n8d1m15u5_6 (join5 p03142p01324q0n8d1m15u6_5 (join5 p03142p01324q0n8d1m15u7_5 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_7_1 : value p03142 p01324 0 8 1 (.live [0, 7, 1] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_7 : value p03142 p01324 0 8 1 (.live [1, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_7 : value p03142 p01324 0 8 1 (.live [2, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_7 : value p03142 p01324 0 8 1 (.live [3, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u4_7 : value p03142 p01324 0 8 1 (.live [4, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u5_7 : value p03142 p01324 0 8 1 (.live [5, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u6_7 : value p03142 p01324 0 8 1 (.live [6, 7] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u7_6 : value p03142 p01324 0 8 1 (.live [7, 6] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u6_0 : value p03142 p01324 0 7 2 (.live [6, 0] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 1] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_7_1 (join5 p03142p01324q0n8d1m15u1_7 (join5 p03142p01324q0n8d1m15u2_7 (join5 p03142p01324q0n8d1m15u3_7 (join5 p03142p01324q0n8d1m15u4_7 (join5 p03142p01324q0n8d1m15u5_7 (join5 p03142p01324q0n8d1m15u6_7 (join5 p03142p01324q0n8d1m15u7_6 doneSum5))))))))
theorem p03142p01324q0n6d3m3u0_1 : value p03142 p01324 0 6 3 (.live [0, 1] 3) = 503 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n7d2m7u0_1 (join5 p03142p01324q0n7d2m7u1_0_2 (join5 p03142p01324q0n7d2m7u2_0 (join5 p03142p01324q0n7d2m7u3_0 (join5 p03142p01324q0n7d2m7u4_0 (join5 p03142p01324q0n7d2m7u5_0 (join5 p03142p01324q0n7d2m7u6_0 doneSum5)))))))
theorem p03142p01324q0n8d1m14u0_1 : value p03142 p01324 0 8 1 (.live [0, 1] 14) = 0 :=
  forced_value p03142 p01324 0 8 1 14 [0, 1] (by decide +kernel)
theorem p03142p01324q0n8d1m15u1_0_3 : value p03142 p01324 0 8 1 (.live [1, 0, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_0_3_1 : value p03142 p01324 0 8 1 (.live [2, 0, 3, 1] 15) = 8 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u0_2_1_3 : value p03142 p01324 0 7 2 (.live [0, 2, 1, 3] 7) = 62 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 14), (.live [1, 0, 3] 15), (.live [2, 0, 3, 1] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m14u0_1 (join5 p03142p01324q0n8d1m15u1_0_3 (join5 p03142p01324q0n8d1m15u2_0_3_1 (join5 p03142p01324q0n8d1m15u3_0 (join5 p03142p01324q0n8d1m15u4_0 (join5 p03142p01324q0n8d1m15u5_0 (join5 p03142p01324q0n8d1m15u6_0 (join5 p03142p01324q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_2 : value p03142 p01324 0 8 1 (.live [0, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_1_3 : value p03142 p01324 0 8 1 (.live [2, 1, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u1_2 : value p03142 p01324 0 7 2 (.live [1, 2] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 3] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_2 (join5 p03142p01324q0n8d1m15u1_2 (join5 p03142p01324q0n8d1m15u2_1_3 (join5 p03142p01324q0n8d1m15u3_1 (join5 p03142p01324q0n8d1m15u4_1 (join5 p03142p01324q0n8d1m15u5_1 (join5 p03142p01324q0n8d1m15u6_1 (join5 p03142p01324q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_3_2 : value p03142 p01324 0 8 1 (.live [0, 3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_3_2 : value p03142 p01324 0 8 1 (.live [1, 3, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u2_1 : value p03142 p01324 0 7 2 (.live [2, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 2] 15), (.live [1, 3, 2] 15), (.live [2, 3] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_3_2 (join5 p03142p01324q0n8d1m15u1_3_2 (join5 p03142p01324q0n8d1m15u2_3 (join5 p03142p01324q0n8d1m15u3_2 (join5 p03142p01324q0n8d1m15u4_2 (join5 p03142p01324q0n8d1m15u5_2 (join5 p03142p01324q0n8d1m15u6_2 (join5 p03142p01324q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_4_2 : value p03142 p01324 0 8 1 (.live [0, 4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_4_2 : value p03142 p01324 0 8 1 (.live [1, 4, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u3_1 : value p03142 p01324 0 7 2 (.live [3, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 2] 15), (.live [1, 4, 2] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_4_2 (join5 p03142p01324q0n8d1m15u1_4_2 (join5 p03142p01324q0n8d1m15u2_4 (join5 p03142p01324q0n8d1m15u3_4 (join5 p03142p01324q0n8d1m15u4_3 (join5 p03142p01324q0n8d1m15u5_3 (join5 p03142p01324q0n8d1m15u6_3 (join5 p03142p01324q0n8d1m15u7_3 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_5_2 : value p03142 p01324 0 8 1 (.live [0, 5, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_5_2 : value p03142 p01324 0 8 1 (.live [1, 5, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u4_1 : value p03142 p01324 0 7 2 (.live [4, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 2] 15), (.live [1, 5, 2] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_5_2 (join5 p03142p01324q0n8d1m15u1_5_2 (join5 p03142p01324q0n8d1m15u2_5 (join5 p03142p01324q0n8d1m15u3_5 (join5 p03142p01324q0n8d1m15u4_5 (join5 p03142p01324q0n8d1m15u5_4 (join5 p03142p01324q0n8d1m15u6_4 (join5 p03142p01324q0n8d1m15u7_4 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_6_2 : value p03142 p01324 0 8 1 (.live [0, 6, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_6_2 : value p03142 p01324 0 8 1 (.live [1, 6, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u5_1 : value p03142 p01324 0 7 2 (.live [5, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 2] 15), (.live [1, 6, 2] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_6_2 (join5 p03142p01324q0n8d1m15u1_6_2 (join5 p03142p01324q0n8d1m15u2_6 (join5 p03142p01324q0n8d1m15u3_6 (join5 p03142p01324q0n8d1m15u4_6 (join5 p03142p01324q0n8d1m15u5_6 (join5 p03142p01324q0n8d1m15u6_5 (join5 p03142p01324q0n8d1m15u7_5 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_7_2 : value p03142 p01324 0 8 1 (.live [0, 7, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_7_2 : value p03142 p01324 0 8 1 (.live [1, 7, 2] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u6_1 : value p03142 p01324 0 7 2 (.live [6, 1] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 2] 15), (.live [1, 7, 2] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_7_2 (join5 p03142p01324q0n8d1m15u1_7_2 (join5 p03142p01324q0n8d1m15u2_7 (join5 p03142p01324q0n8d1m15u3_7 (join5 p03142p01324q0n8d1m15u4_7 (join5 p03142p01324q0n8d1m15u5_7 (join5 p03142p01324q0n8d1m15u6_7 (join5 p03142p01324q0n8d1m15u7_6 doneSum5))))))))
theorem p03142p01324q0n6d3m3u1_0_2 : value p03142 p01324 0 6 3 (.live [1, 0, 2] 3) = 494 := by
  refine node p03142 p01324 (states := [(.live [0, 2, 1, 3] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n7d2m7u0_2_1_3 (join5 p03142p01324q0n7d2m7u1_2 (join5 p03142p01324q0n7d2m7u2_1 (join5 p03142p01324q0n7d2m7u3_1 (join5 p03142p01324q0n7d2m7u4_1 (join5 p03142p01324q0n7d2m7u5_1 (join5 p03142p01324q0n7d2m7u6_1 doneSum5)))))))
theorem p03142p01324q0n8d1m15u1_0_4 : value p03142 p01324 0 8 1 (.live [1, 0, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_0_4_1 : value p03142 p01324 0 8 1 (.live [2, 0, 4, 1] 15) = 8 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_0_4_1 : value p03142 p01324 0 8 1 (.live [3, 0, 4, 1] 15) = 8 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u0_3_1 : value p03142 p01324 0 7 2 (.live [0, 3, 1] 7) = 70 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 15), (.live [1, 0, 4] 15), (.live [2, 0, 4, 1] 15), (.live [3, 0, 4, 1] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_1 (join5 p03142p01324q0n8d1m15u1_0_4 (join5 p03142p01324q0n8d1m15u2_0_4_1 (join5 p03142p01324q0n8d1m15u3_0_4_1 (join5 p03142p01324q0n8d1m15u4_0 (join5 p03142p01324q0n8d1m15u5_0 (join5 p03142p01324q0n8d1m15u6_0 (join5 p03142p01324q0n8d1m15u7_0 doneSum5))))))))
theorem p03142p01324q0n8d1m15u2_1_4 : value p03142 p01324 0 8 1 (.live [2, 1, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_1_4 : value p03142 p01324 0 8 1 (.live [3, 1, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u1_3 : value p03142 p01324 0 7 2 (.live [1, 3] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 4] 15), (.live [3, 1, 4] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_2 (join5 p03142p01324q0n8d1m15u1_2 (join5 p03142p01324q0n8d1m15u2_1_4 (join5 p03142p01324q0n8d1m15u3_1_4 (join5 p03142p01324q0n8d1m15u4_1 (join5 p03142p01324q0n8d1m15u5_1 (join5 p03142p01324q0n8d1m15u6_1 (join5 p03142p01324q0n8d1m15u7_1 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_3 : value p03142 p01324 0 8 1 (.live [0, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u3_2_4 : value p03142 p01324 0 8 1 (.live [3, 2, 4] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n7d2m7u2_3 : value p03142 p01324 0 7 2 (.live [2, 3] 7) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 4] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q0n8d1m15u0_3 (join5 p03142p01324q0n8d1m15u1_3 (join5 p03142p01324q0n8d1m15u2_3 (join5 p03142p01324q0n8d1m15u3_2_4 (join5 p03142p01324q0n8d1m15u4_2 (join5 p03142p01324q0n8d1m15u5_2 (join5 p03142p01324q0n8d1m15u6_2 (join5 p03142p01324q0n8d1m15u7_2 doneSum5))))))))
theorem p03142p01324q0n8d1m15u0_4_3 : value p03142 p01324 0 8 1 (.live [0, 4, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u1_4_3 : value p03142 p01324 0 8 1 (.live [1, 4, 3] 15) = 9 := by
  decide +kernel
theorem p03142p01324q0n8d1m15u2_4_3 : value p03142 p01324 0 8 1 (.live [2, 4, 3] 15) = 9 := by
  decide +kernel
end Races.Cert
