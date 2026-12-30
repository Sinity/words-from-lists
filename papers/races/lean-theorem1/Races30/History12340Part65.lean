import Races30.History12340Part64
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p04123q0n7d2m7u6_4 : value p12340 p04123 0 7 2 (.live [6, 4] 7) = 72 := by
  refine node p12340 p04123 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7, 4] 15), (.live [6, 7, 4] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_7 (join5 p12340p04123q0n8d1m15u1_7 (join5 p12340p04123q0n8d1m15u2_7 (join5 p12340p04123q0n8d1m15u3_7 (join5 p12340p04123q0n8d1m15u4_7 (join5 p12340p04123q0n8d1m15u5_7_4 (join5 p12340p04123q0n8d1m15u6_7_4 (join5 p12340p04123q0n8d1m15u7_6 doneSum5))))))))
theorem p12340p04123q0n6d3m3u4_1_2_3 : value p12340 p04123 0 6 3 (.live [4, 1, 2, 3] 3) = 350 := by
  refine node p12340 p04123 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7), (.live [6, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n7d2m6u0_5 (join5 p12340p04123q0n7d2m6u1_5 (join5 p12340p04123q0n7d2m7u2_5_1 (join5 p12340p04123q0n7d2m7u3_5_1 (join5 p12340p04123q0n7d2m7u4_5_1 (join5 p12340p04123q0n7d2m7u5_4 (join5 p12340p04123q0n7d2m7u6_4 doneSum5)))))))
theorem p12340p04123q0n7d2m6u0_6 : value p12340 p04123 0 7 2 (.live [0, 6] 6) = 0 :=
  forced_value p12340 p04123 0 7 2 6 [0, 6] (by decide +kernel)
theorem p12340p04123q0n7d2m6u1_6 : value p12340 p04123 0 7 2 (.live [1, 6] 6) = 0 :=
  forced_value p12340 p04123 0 7 2 6 [1, 6] (by decide +kernel)
theorem p12340p04123q0n8d1m15u0_3_7 : value p12340 p04123 0 8 1 (.live [0, 3, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_3_7 : value p12340 p04123 0 8 1 (.live [1, 3, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_3_7_1 : value p12340 p04123 0 8 1 (.live [2, 3, 7, 1] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u2_6_1 : value p12340 p04123 0 7 2 (.live [2, 6, 1] 7) = 71 := by
  refine node p12340 p04123 (states := [(.live [0, 3, 7] 15), (.live [1, 3, 7] 15), (.live [2, 3, 7, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_3_7 (join5 p12340p04123q0n8d1m15u1_3_7 (join5 p12340p04123q0n8d1m15u2_3_7_1 (join5 p12340p04123q0n8d1m15u3_2 (join5 p12340p04123q0n8d1m15u4_2 (join5 p12340p04123q0n8d1m15u5_2 (join5 p12340p04123q0n8d1m15u6_2 (join5 p12340p04123q0n8d1m15u7_2 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_4_7 : value p12340 p04123 0 8 1 (.live [0, 4, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_4_7 : value p12340 p04123 0 8 1 (.live [1, 4, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_4_7_1 : value p12340 p04123 0 8 1 (.live [2, 4, 7, 1] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_4_7_1 : value p12340 p04123 0 8 1 (.live [3, 4, 7, 1] 15) = 7 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u3_6_1 : value p12340 p04123 0 7 2 (.live [3, 6, 1] 7) = 69 := by
  refine node p12340 p04123 (states := [(.live [0, 4, 7] 15), (.live [1, 4, 7] 15), (.live [2, 4, 7, 1] 15), (.live [3, 4, 7, 1] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_4_7 (join5 p12340p04123q0n8d1m15u1_4_7 (join5 p12340p04123q0n8d1m15u2_4_7_1 (join5 p12340p04123q0n8d1m15u3_4_7_1 (join5 p12340p04123q0n8d1m15u4_3 (join5 p12340p04123q0n8d1m15u5_3 (join5 p12340p04123q0n8d1m15u6_3 (join5 p12340p04123q0n8d1m15u7_3 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_5_7 : value p12340 p04123 0 8 1 (.live [0, 5, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_5_7 : value p12340 p04123 0 8 1 (.live [1, 5, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_5_7_1 : value p12340 p04123 0 8 1 (.live [2, 5, 7, 1] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_5_7_1 : value p12340 p04123 0 8 1 (.live [3, 5, 7, 1] 15) = 7 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u4_5_7_1 : value p12340 p04123 0 8 1 (.live [4, 5, 7, 1] 15) = 6 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u4_6_1 : value p12340 p04123 0 7 2 (.live [4, 6, 1] 7) = 66 := by
  refine node p12340 p04123 (states := [(.live [0, 5, 7] 15), (.live [1, 5, 7] 15), (.live [2, 5, 7, 1] 15), (.live [3, 5, 7, 1] 15), (.live [4, 5, 7, 1] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_5_7 (join5 p12340p04123q0n8d1m15u1_5_7 (join5 p12340p04123q0n8d1m15u2_5_7_1 (join5 p12340p04123q0n8d1m15u3_5_7_1 (join5 p12340p04123q0n8d1m15u4_5_7_1 (join5 p12340p04123q0n8d1m15u5_4 (join5 p12340p04123q0n8d1m15u6_4 (join5 p12340p04123q0n8d1m15u7_4 doneSum5))))))))
theorem p12340p04123q0n8d1m15u0_6_7 : value p12340 p04123 0 8 1 (.live [0, 6, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u1_6_7 : value p12340 p04123 0 8 1 (.live [1, 6, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u2_6_7_1 : value p12340 p04123 0 8 1 (.live [2, 6, 7, 1] 15) = 8 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u3_6_7_1 : value p12340 p04123 0 8 1 (.live [3, 6, 7, 1] 15) = 7 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u4_6_7_1 : value p12340 p04123 0 8 1 (.live [4, 6, 7, 1] 15) = 6 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u5_6_7_1 : value p12340 p04123 0 8 1 (.live [5, 6, 7, 1] 15) = 5 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u5_6_1 : value p12340 p04123 0 7 2 (.live [5, 6, 1] 7) = 62 := by
  refine node p12340 p04123 (states := [(.live [0, 6, 7] 15), (.live [1, 6, 7] 15), (.live [2, 6, 7, 1] 15), (.live [3, 6, 7, 1] 15), (.live [4, 6, 7, 1] 15), (.live [5, 6, 7, 1] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_6_7 (join5 p12340p04123q0n8d1m15u1_6_7 (join5 p12340p04123q0n8d1m15u2_6_7_1 (join5 p12340p04123q0n8d1m15u3_6_7_1 (join5 p12340p04123q0n8d1m15u4_6_7_1 (join5 p12340p04123q0n8d1m15u5_6_7_1 (join5 p12340p04123q0n8d1m15u6_5 (join5 p12340p04123q0n8d1m15u7_5 doneSum5))))))))
theorem p12340p04123q0n8d1m15u5_7 : value p12340 p04123 0 8 1 (.live [5, 7] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n8d1m15u6_7_5 : value p12340 p04123 0 8 1 (.live [6, 7, 5] 15) = 9 := by
  decide +kernel
theorem p12340p04123q0n7d2m7u6_5 : value p12340 p04123 0 7 2 (.live [6, 5] 7) = 72 := by
  refine node p12340 p04123 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7, 5] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n8d1m15u0_7 (join5 p12340p04123q0n8d1m15u1_7 (join5 p12340p04123q0n8d1m15u2_7 (join5 p12340p04123q0n8d1m15u3_7 (join5 p12340p04123q0n8d1m15u4_7 (join5 p12340p04123q0n8d1m15u5_7 (join5 p12340p04123q0n8d1m15u6_7_5 (join5 p12340p04123q0n8d1m15u7_6 doneSum5))))))))
theorem p12340p04123q0n6d3m3u5_1_2_3 : value p12340 p04123 0 6 3 (.live [5, 1, 2, 3] 3) = 340 := by
  refine node p12340 p04123 (states := [(.live [0, 6] 6), (.live [1, 6] 6), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n7d2m6u0_6 (join5 p12340p04123q0n7d2m6u1_6 (join5 p12340p04123q0n7d2m7u2_6_1 (join5 p12340p04123q0n7d2m7u3_6_1 (join5 p12340p04123q0n7d2m7u4_6_1 (join5 p12340p04123q0n7d2m7u5_6_1 (join5 p12340p04123q0n7d2m7u6_5 doneSum5)))))))
theorem p12340p04123q0n5d4m1u1_2_3 : value p12340 p04123 0 5 4 (.live [1, 2, 3] 1) = 2604 := by
  refine node p12340 p04123 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1, 2, 3] 3), (.live [5, 1, 2, 3] 3)]) (by decide +kernel) ?_
  exact (join5 p12340p04123q0n6d3m3u0_2_3 (join5 p12340p04123q0n6d3m3u1_2_3 (join5 p12340p04123q0n6d3m3u2_1 (join5 p12340p04123q0n6d3m3u3_1 (join5 p12340p04123q0n6d3m3u4_1_2_3 (join5 p12340p04123q0n6d3m3u5_1_2_3 doneSum5))))))
theorem p12340p04123p12340q0r4 : (dpRun 5 p12340 p04123 p12340 4).1 = 2604 := by
  exact low_end p12340 p04123 p12340 4 (u := [1, 2, 3]) (by decide) (by decide +kernel) p12340p04123q0n5d4m1u1_2_3
theorem p12340p04123q1n5d4m1u0_4 : value p12340 p04123 1 5 4 (.live [0, 4] 1) = 3024 :=
  forced_value p12340 p04123 1 5 4 1 [0, 4] (by decide +kernel)
theorem p12340p04123p04123q1r4 : (dpRun 5 p12340 p04123 p04123 4).2 = 3024 := by
  exact high_end p12340 p04123 p04123 4 (u := [0, 4]) (by decide) (by decide +kernel) p12340p04123q1n5d4m1u0_4
theorem p12340p20134q0n8d1m15u0_1_2_4 : value p12340 p20134 0 8 1 (.live [0, 1, 2, 4] 15) = 8 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_0 : value p12340 p20134 0 8 1 (.live [1, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m14u2_0 : value p12340 p20134 0 8 1 (.live [2, 0] 14) = 0 :=
  forced_value p12340 p20134 0 8 1 14 [2, 0] (by decide +kernel)
theorem p12340p20134q0n8d1m14u3_0 : value p12340 p20134 0 8 1 (.live [3, 0] 14) = 0 :=
  forced_value p12340 p20134 0 8 1 14 [3, 0] (by decide +kernel)
theorem p12340p20134q0n8d1m15u4_0 : value p12340 p20134 0 8 1 (.live [4, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_0 : value p12340 p20134 0 8 1 (.live [5, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_0 : value p12340 p20134 0 8 1 (.live [6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_0 : value p12340 p20134 0 8 1 (.live [7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u0_1_3_4 : value p12340 p20134 0 7 2 (.live [0, 1, 3, 4] 7) = 53 := by
  refine node p12340 p20134 (states := [(.live [0, 1, 2, 4] 15), (.live [1, 0] 15), (.live [2, 0] 14), (.live [3, 0] 14), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_1_2_4 (join5 p12340p20134q0n8d1m15u1_0 (join5 p12340p20134q0n8d1m14u2_0 (join5 p12340p20134q0n8d1m14u3_0 (join5 p12340p20134q0n8d1m15u4_0 (join5 p12340p20134q0n8d1m15u5_0 (join5 p12340p20134q0n8d1m15u6_0 (join5 p12340p20134q0n8d1m15u7_0 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_2 : value p12340 p20134 0 8 1 (.live [0, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_2_0 : value p12340 p20134 0 8 1 (.live [1, 2, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_1 : value p12340 p20134 0 8 1 (.live [2, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_1 : value p12340 p20134 0 8 1 (.live [3, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_1 : value p12340 p20134 0 8 1 (.live [4, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_1 : value p12340 p20134 0 8 1 (.live [5, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_1 : value p12340 p20134 0 8 1 (.live [6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_1 : value p12340 p20134 0 8 1 (.live [7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u1_0 : value p12340 p20134 0 7 2 (.live [1, 0] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 2] 15), (.live [1, 2, 0] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_2 (join5 p12340p20134q0n8d1m15u1_2_0 (join5 p12340p20134q0n8d1m15u2_1 (join5 p12340p20134q0n8d1m15u3_1 (join5 p12340p20134q0n8d1m15u4_1 (join5 p12340p20134q0n8d1m15u5_1 (join5 p12340p20134q0n8d1m15u6_1 (join5 p12340p20134q0n8d1m15u7_1 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_3 : value p12340 p20134 0 8 1 (.live [0, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_3_0 : value p12340 p20134 0 8 1 (.live [1, 3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_3_0 : value p12340 p20134 0 8 1 (.live [2, 3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_2 : value p12340 p20134 0 8 1 (.live [3, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_2 : value p12340 p20134 0 8 1 (.live [4, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_2 : value p12340 p20134 0 8 1 (.live [5, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_2 : value p12340 p20134 0 8 1 (.live [6, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_2 : value p12340 p20134 0 8 1 (.live [7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u2_0 : value p12340 p20134 0 7 2 (.live [2, 0] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 3] 15), (.live [1, 3, 0] 15), (.live [2, 3, 0] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_3 (join5 p12340p20134q0n8d1m15u1_3_0 (join5 p12340p20134q0n8d1m15u2_3_0 (join5 p12340p20134q0n8d1m15u3_2 (join5 p12340p20134q0n8d1m15u4_2 (join5 p12340p20134q0n8d1m15u5_2 (join5 p12340p20134q0n8d1m15u6_2 (join5 p12340p20134q0n8d1m15u7_2 doneSum5))))))))
theorem p12340p20134q0n7d2m6u3_0 : value p12340 p20134 0 7 2 (.live [3, 0] 6) = 0 :=
  forced_value p12340 p20134 0 7 2 6 [3, 0] (by decide +kernel)
theorem p12340p20134q0n8d1m15u0_5 : value p12340 p20134 0 8 1 (.live [0, 5] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_5_0 : value p12340 p20134 0 8 1 (.live [1, 5, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_5_0 : value p12340 p20134 0 8 1 (.live [2, 5, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_5_0 : value p12340 p20134 0 8 1 (.live [3, 5, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_5_0 : value p12340 p20134 0 8 1 (.live [4, 5, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_4 : value p12340 p20134 0 8 1 (.live [5, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_4 : value p12340 p20134 0 8 1 (.live [6, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_4 : value p12340 p20134 0 8 1 (.live [7, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u4_0 : value p12340 p20134 0 7 2 (.live [4, 0] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 5] 15), (.live [1, 5, 0] 15), (.live [2, 5, 0] 15), (.live [3, 5, 0] 15), (.live [4, 5, 0] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_5 (join5 p12340p20134q0n8d1m15u1_5_0 (join5 p12340p20134q0n8d1m15u2_5_0 (join5 p12340p20134q0n8d1m15u3_5_0 (join5 p12340p20134q0n8d1m15u4_5_0 (join5 p12340p20134q0n8d1m15u5_4 (join5 p12340p20134q0n8d1m15u6_4 (join5 p12340p20134q0n8d1m15u7_4 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_6 : value p12340 p20134 0 8 1 (.live [0, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_6_0 : value p12340 p20134 0 8 1 (.live [1, 6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_6_0 : value p12340 p20134 0 8 1 (.live [2, 6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_6_0 : value p12340 p20134 0 8 1 (.live [3, 6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_6_0 : value p12340 p20134 0 8 1 (.live [4, 6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_6_0 : value p12340 p20134 0 8 1 (.live [5, 6, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_5 : value p12340 p20134 0 8 1 (.live [6, 5] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_5 : value p12340 p20134 0 8 1 (.live [7, 5] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u5_0 : value p12340 p20134 0 7 2 (.live [5, 0] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 6] 15), (.live [1, 6, 0] 15), (.live [2, 6, 0] 15), (.live [3, 6, 0] 15), (.live [4, 6, 0] 15), (.live [5, 6, 0] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_6 (join5 p12340p20134q0n8d1m15u1_6_0 (join5 p12340p20134q0n8d1m15u2_6_0 (join5 p12340p20134q0n8d1m15u3_6_0 (join5 p12340p20134q0n8d1m15u4_6_0 (join5 p12340p20134q0n8d1m15u5_6_0 (join5 p12340p20134q0n8d1m15u6_5 (join5 p12340p20134q0n8d1m15u7_5 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_7 : value p12340 p20134 0 8 1 (.live [0, 7] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_7_0 : value p12340 p20134 0 8 1 (.live [1, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_7_0 : value p12340 p20134 0 8 1 (.live [2, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_7_0 : value p12340 p20134 0 8 1 (.live [3, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_7_0 : value p12340 p20134 0 8 1 (.live [4, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_7_0 : value p12340 p20134 0 8 1 (.live [5, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_7_0 : value p12340 p20134 0 8 1 (.live [6, 7, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_6 : value p12340 p20134 0 8 1 (.live [7, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u6_0 : value p12340 p20134 0 7 2 (.live [6, 0] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 7] 15), (.live [1, 7, 0] 15), (.live [2, 7, 0] 15), (.live [3, 7, 0] 15), (.live [4, 7, 0] 15), (.live [5, 7, 0] 15), (.live [6, 7, 0] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_7 (join5 p12340p20134q0n8d1m15u1_7_0 (join5 p12340p20134q0n8d1m15u2_7_0 (join5 p12340p20134q0n8d1m15u3_7_0 (join5 p12340p20134q0n8d1m15u4_7_0 (join5 p12340p20134q0n8d1m15u5_7_0 (join5 p12340p20134q0n8d1m15u6_7_0 (join5 p12340p20134q0n8d1m15u7_6 doneSum5))))))))
theorem p12340p20134q0n6d3m3u0_2_3_4 : value p12340 p20134 0 6 3 (.live [0, 2, 3, 4] 3) = 413 := by
  refine node p12340 p20134 (states := [(.live [0, 1, 3, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 6), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n7d2m7u0_1_3_4 (join5 p12340p20134q0n7d2m7u1_0 (join5 p12340p20134q0n7d2m7u2_0 (join5 p12340p20134q0n7d2m6u3_0 (join5 p12340p20134q0n7d2m7u4_0 (join5 p12340p20134q0n7d2m7u5_0 (join5 p12340p20134q0n7d2m7u6_0 doneSum5)))))))
theorem p12340p20134q0n8d1m15u0_1_3_4 : value p12340 p20134 0 8 1 (.live [0, 1, 3, 4] 15) = 7 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_0 : value p12340 p20134 0 8 1 (.live [2, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u0_2_3_4 : value p12340 p20134 0 7 2 (.live [0, 2, 3, 4] 7) = 61 := by
  refine node p12340 p20134 (states := [(.live [0, 1, 3, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 14), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_1_3_4 (join5 p12340p20134q0n8d1m15u1_0 (join5 p12340p20134q0n8d1m15u2_0 (join5 p12340p20134q0n8d1m14u3_0 (join5 p12340p20134q0n8d1m15u4_0 (join5 p12340p20134q0n8d1m15u5_0 (join5 p12340p20134q0n8d1m15u6_0 (join5 p12340p20134q0n8d1m15u7_0 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_2_3_4 : value p12340 p20134 0 8 1 (.live [0, 2, 3, 4] 15) = 8 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_2_3_4 : value p12340 p20134 0 8 1 (.live [1, 2, 3, 4] 15) = 8 := by
  decide +kernel
theorem p12340p20134q0n8d1m14u3_1 : value p12340 p20134 0 8 1 (.live [3, 1] 14) = 0 :=
  forced_value p12340 p20134 0 8 1 14 [3, 1] (by decide +kernel)
theorem p12340p20134q0n7d2m7u1_2_3_4 : value p12340 p20134 0 7 2 (.live [1, 2, 3, 4] 7) = 61 := by
  refine node p12340 p20134 (states := [(.live [0, 2, 3, 4] 15), (.live [1, 2, 3, 4] 15), (.live [2, 1] 15), (.live [3, 1] 14), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_2_3_4 (join5 p12340p20134q0n8d1m15u1_2_3_4 (join5 p12340p20134q0n8d1m15u2_1 (join5 p12340p20134q0n8d1m14u3_1 (join5 p12340p20134q0n8d1m15u4_1 (join5 p12340p20134q0n8d1m15u5_1 (join5 p12340p20134q0n8d1m15u6_1 (join5 p12340p20134q0n8d1m15u7_1 doneSum5))))))))
theorem p12340p20134q0n8d1m15u1_3 : value p12340 p20134 0 8 1 (.live [1, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_3_1 : value p12340 p20134 0 8 1 (.live [2, 3, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u2_1 : value p12340 p20134 0 7 2 (.live [2, 1] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_3 (join5 p12340p20134q0n8d1m15u1_3 (join5 p12340p20134q0n8d1m15u2_3_1 (join5 p12340p20134q0n8d1m15u3_2 (join5 p12340p20134q0n8d1m15u4_2 (join5 p12340p20134q0n8d1m15u5_2 (join5 p12340p20134q0n8d1m15u6_2 (join5 p12340p20134q0n8d1m15u7_2 doneSum5))))))))
theorem p12340p20134q0n7d2m6u3_1 : value p12340 p20134 0 7 2 (.live [3, 1] 6) = 0 :=
  forced_value p12340 p20134 0 7 2 6 [3, 1] (by decide +kernel)
theorem p12340p20134q0n8d1m15u1_5 : value p12340 p20134 0 8 1 (.live [1, 5] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_5_1 : value p12340 p20134 0 8 1 (.live [2, 5, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_5_1 : value p12340 p20134 0 8 1 (.live [3, 5, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_5_1 : value p12340 p20134 0 8 1 (.live [4, 5, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u4_1 : value p12340 p20134 0 7 2 (.live [4, 1] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5, 1] 15), (.live [3, 5, 1] 15), (.live [4, 5, 1] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_5 (join5 p12340p20134q0n8d1m15u1_5 (join5 p12340p20134q0n8d1m15u2_5_1 (join5 p12340p20134q0n8d1m15u3_5_1 (join5 p12340p20134q0n8d1m15u4_5_1 (join5 p12340p20134q0n8d1m15u5_4 (join5 p12340p20134q0n8d1m15u6_4 (join5 p12340p20134q0n8d1m15u7_4 doneSum5))))))))
theorem p12340p20134q0n8d1m15u1_6 : value p12340 p20134 0 8 1 (.live [1, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_6_1 : value p12340 p20134 0 8 1 (.live [2, 6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_6_1 : value p12340 p20134 0 8 1 (.live [3, 6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_6_1 : value p12340 p20134 0 8 1 (.live [4, 6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_6_1 : value p12340 p20134 0 8 1 (.live [5, 6, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u5_1 : value p12340 p20134 0 7 2 (.live [5, 1] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6, 1] 15), (.live [3, 6, 1] 15), (.live [4, 6, 1] 15), (.live [5, 6, 1] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_6 (join5 p12340p20134q0n8d1m15u1_6 (join5 p12340p20134q0n8d1m15u2_6_1 (join5 p12340p20134q0n8d1m15u3_6_1 (join5 p12340p20134q0n8d1m15u4_6_1 (join5 p12340p20134q0n8d1m15u5_6_1 (join5 p12340p20134q0n8d1m15u6_5 (join5 p12340p20134q0n8d1m15u7_5 doneSum5))))))))
theorem p12340p20134q0n8d1m15u1_7 : value p12340 p20134 0 8 1 (.live [1, 7] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_7_1 : value p12340 p20134 0 8 1 (.live [2, 7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_7_1 : value p12340 p20134 0 8 1 (.live [3, 7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_7_1 : value p12340 p20134 0 8 1 (.live [4, 7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_7_1 : value p12340 p20134 0 8 1 (.live [5, 7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_7_1 : value p12340 p20134 0 8 1 (.live [6, 7, 1] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u6_1 : value p12340 p20134 0 7 2 (.live [6, 1] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7, 1] 15), (.live [3, 7, 1] 15), (.live [4, 7, 1] 15), (.live [5, 7, 1] 15), (.live [6, 7, 1] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_7 (join5 p12340p20134q0n8d1m15u1_7 (join5 p12340p20134q0n8d1m15u2_7_1 (join5 p12340p20134q0n8d1m15u3_7_1 (join5 p12340p20134q0n8d1m15u4_7_1 (join5 p12340p20134q0n8d1m15u5_7_1 (join5 p12340p20134q0n8d1m15u6_7_1 (join5 p12340p20134q0n8d1m15u7_6 doneSum5))))))))
theorem p12340p20134q0n6d3m3u1_2_3_4 : value p12340 p20134 0 6 3 (.live [1, 2, 3, 4] 3) = 410 := by
  refine node p12340 p20134 (states := [(.live [0, 2, 3, 4] 7), (.live [1, 2, 3, 4] 7), (.live [2, 1] 7), (.live [3, 1] 6), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n7d2m7u0_2_3_4 (join5 p12340p20134q0n7d2m7u1_2_3_4 (join5 p12340p20134q0n7d2m7u2_1 (join5 p12340p20134q0n7d2m6u3_1 (join5 p12340p20134q0n7d2m7u4_1 (join5 p12340p20134q0n7d2m7u5_1 (join5 p12340p20134q0n7d2m7u6_1 doneSum5)))))))
theorem p12340p20134q0n8d1m15u0_1_4 : value p12340 p20134 0 8 1 (.live [0, 1, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_0 : value p12340 p20134 0 8 1 (.live [3, 0] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u0_3 : value p12340 p20134 0 7 2 (.live [0, 3] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 1, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_1_4 (join5 p12340p20134q0n8d1m15u1_0 (join5 p12340p20134q0n8d1m15u2_0 (join5 p12340p20134q0n8d1m15u3_0 (join5 p12340p20134q0n8d1m15u4_0 (join5 p12340p20134q0n8d1m15u5_0 (join5 p12340p20134q0n8d1m15u6_0 (join5 p12340p20134q0n8d1m15u7_0 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_2_4 : value p12340 p20134 0 8 1 (.live [0, 2, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_2_4 : value p12340 p20134 0 8 1 (.live [1, 2, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u1_3 : value p12340 p20134 0 7 2 (.live [1, 3] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 2, 4] 15), (.live [1, 2, 4] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_2_4 (join5 p12340p20134q0n8d1m15u1_2_4 (join5 p12340p20134q0n8d1m15u2_1 (join5 p12340p20134q0n8d1m15u3_1 (join5 p12340p20134q0n8d1m15u4_1 (join5 p12340p20134q0n8d1m15u5_1 (join5 p12340p20134q0n8d1m15u6_1 (join5 p12340p20134q0n8d1m15u7_1 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_3_4 : value p12340 p20134 0 8 1 (.live [0, 3, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_3_4 : value p12340 p20134 0 8 1 (.live [1, 3, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_3_4_1 : value p12340 p20134 0 8 1 (.live [2, 3, 4, 1] 15) = 8 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u2_3_1 : value p12340 p20134 0 7 2 (.live [2, 3, 1] 7) = 71 := by
  refine node p12340 p20134 (states := [(.live [0, 3, 4] 15), (.live [1, 3, 4] 15), (.live [2, 3, 4, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_3_4 (join5 p12340p20134q0n8d1m15u1_3_4 (join5 p12340p20134q0n8d1m15u2_3_4_1 (join5 p12340p20134q0n8d1m15u3_2 (join5 p12340p20134q0n8d1m15u4_2 (join5 p12340p20134q0n8d1m15u5_2 (join5 p12340p20134q0n8d1m15u6_2 (join5 p12340p20134q0n8d1m15u7_2 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_4 : value p12340 p20134 0 8 1 (.live [0, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_4 : value p12340 p20134 0 8 1 (.live [1, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u2_4 : value p12340 p20134 0 8 1 (.live [2, 4] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_4_2 : value p12340 p20134 0 8 1 (.live [3, 4, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_3 : value p12340 p20134 0 8 1 (.live [4, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_3 : value p12340 p20134 0 8 1 (.live [5, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_3 : value p12340 p20134 0 8 1 (.live [6, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u7_3 : value p12340 p20134 0 8 1 (.live [7, 3] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u3_2 : value p12340 p20134 0 7 2 (.live [3, 2] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4, 2] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_4 (join5 p12340p20134q0n8d1m15u1_4 (join5 p12340p20134q0n8d1m15u2_4 (join5 p12340p20134q0n8d1m15u3_4_2 (join5 p12340p20134q0n8d1m15u4_3 (join5 p12340p20134q0n8d1m15u5_3 (join5 p12340p20134q0n8d1m15u6_3 (join5 p12340p20134q0n8d1m15u7_3 doneSum5))))))))
theorem p12340p20134q0n8d1m15u2_5 : value p12340 p20134 0 8 1 (.live [2, 5] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_5_2 : value p12340 p20134 0 8 1 (.live [3, 5, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_5_2 : value p12340 p20134 0 8 1 (.live [4, 5, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u4_2 : value p12340 p20134 0 7 2 (.live [4, 2] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5, 2] 15), (.live [4, 5, 2] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_5 (join5 p12340p20134q0n8d1m15u1_5 (join5 p12340p20134q0n8d1m15u2_5 (join5 p12340p20134q0n8d1m15u3_5_2 (join5 p12340p20134q0n8d1m15u4_5_2 (join5 p12340p20134q0n8d1m15u5_4 (join5 p12340p20134q0n8d1m15u6_4 (join5 p12340p20134q0n8d1m15u7_4 doneSum5))))))))
theorem p12340p20134q0n8d1m15u2_6 : value p12340 p20134 0 8 1 (.live [2, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_6_2 : value p12340 p20134 0 8 1 (.live [3, 6, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_6_2 : value p12340 p20134 0 8 1 (.live [4, 6, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_6_2 : value p12340 p20134 0 8 1 (.live [5, 6, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u5_2 : value p12340 p20134 0 7 2 (.live [5, 2] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6, 2] 15), (.live [4, 6, 2] 15), (.live [5, 6, 2] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_6 (join5 p12340p20134q0n8d1m15u1_6 (join5 p12340p20134q0n8d1m15u2_6 (join5 p12340p20134q0n8d1m15u3_6_2 (join5 p12340p20134q0n8d1m15u4_6_2 (join5 p12340p20134q0n8d1m15u5_6_2 (join5 p12340p20134q0n8d1m15u6_5 (join5 p12340p20134q0n8d1m15u7_5 doneSum5))))))))
theorem p12340p20134q0n8d1m15u2_7 : value p12340 p20134 0 8 1 (.live [2, 7] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u3_7_2 : value p12340 p20134 0 8 1 (.live [3, 7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u4_7_2 : value p12340 p20134 0 8 1 (.live [4, 7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u5_7_2 : value p12340 p20134 0 8 1 (.live [5, 7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u6_7_2 : value p12340 p20134 0 8 1 (.live [6, 7, 2] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u6_2 : value p12340 p20134 0 7 2 (.live [6, 2] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7, 2] 15), (.live [4, 7, 2] 15), (.live [5, 7, 2] 15), (.live [6, 7, 2] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_7 (join5 p12340p20134q0n8d1m15u1_7 (join5 p12340p20134q0n8d1m15u2_7 (join5 p12340p20134q0n8d1m15u3_7_2 (join5 p12340p20134q0n8d1m15u4_7_2 (join5 p12340p20134q0n8d1m15u5_7_2 (join5 p12340p20134q0n8d1m15u6_7_2 (join5 p12340p20134q0n8d1m15u7_6 doneSum5))))))))
theorem p12340p20134q0n6d3m3u2_1 : value p12340 p20134 0 6 3 (.live [2, 1] 3) = 503 := by
  refine node p12340 p20134 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n7d2m7u0_3 (join5 p12340p20134q0n7d2m7u1_3 (join5 p12340p20134q0n7d2m7u2_3_1 (join5 p12340p20134q0n7d2m7u3_2 (join5 p12340p20134q0n7d2m7u4_2 (join5 p12340p20134q0n7d2m7u5_2 (join5 p12340p20134q0n7d2m7u6_2 doneSum5)))))))
theorem p12340p20134q0n6d3m2u3_1 : value p12340 p20134 0 6 3 (.live [3, 1] 2) = 0 :=
  forced_value p12340 p20134 0 6 3 2 [3, 1] (by decide +kernel)
theorem p12340p20134q0n8d1m15u0_1_6 : value p12340 p20134 0 8 1 (.live [0, 1, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n7d2m7u0_5 : value p12340 p20134 0 7 2 (.live [0, 5] 7) = 72 := by
  refine node p12340 p20134 (states := [(.live [0, 1, 6] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p20134q0n8d1m15u0_1_6 (join5 p12340p20134q0n8d1m15u1_0 (join5 p12340p20134q0n8d1m15u2_0 (join5 p12340p20134q0n8d1m15u3_0 (join5 p12340p20134q0n8d1m15u4_0 (join5 p12340p20134q0n8d1m15u5_0 (join5 p12340p20134q0n8d1m15u6_0 (join5 p12340p20134q0n8d1m15u7_0 doneSum5))))))))
theorem p12340p20134q0n8d1m15u0_2_6 : value p12340 p20134 0 8 1 (.live [0, 2, 6] 15) = 9 := by
  decide +kernel
theorem p12340p20134q0n8d1m15u1_2_6 : value p12340 p20134 0 8 1 (.live [1, 2, 6] 15) = 9 := by
  decide +kernel
end Races.Cert
