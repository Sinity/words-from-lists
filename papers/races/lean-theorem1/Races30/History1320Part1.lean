import Races30.History1320Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1320p2031q0n6d1m7u2_0 : value p1320 p2031 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u3_0 : value p1320 p2031 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u4_0 : value p1320 p2031 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u5_0 : value p1320 p2031 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n5d2m3u0 : value p1320 p2031 0 5 2 (.live [0] 3) = 42 := by
  refine node p1320 p2031 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p2031q0n6d1m7u0 (join4 p1320p2031q0n6d1m7u1_0 (join4 p1320p2031q0n6d1m7u2_0 (join4 p1320p2031q0n6d1m7u3_0 (join4 p1320p2031q0n6d1m7u4_0 (join4 p1320p2031q0n6d1m7u5_0 doneSum4))))))
theorem p1320p2031q0n6d1m7u1 : value p1320 p2031 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u2_1 : value p1320 p2031 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u3_1 : value p1320 p2031 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u4_1 : value p1320 p2031 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u5_1 : value p1320 p2031 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n5d2m3u1 : value p1320 p2031 0 5 2 (.live [1] 3) = 42 := by
  refine node p1320 p2031 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p2031q0n6d1m7u0 (join4 p1320p2031q0n6d1m7u1 (join4 p1320p2031q0n6d1m7u2_1 (join4 p1320p2031q0n6d1m7u3_1 (join4 p1320p2031q0n6d1m7u4_1 (join4 p1320p2031q0n6d1m7u5_1 doneSum4))))))
theorem p1320p2031q0n6d1m7u0_3_2 : value p1320 p2031 0 6 1 (.live [0, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u1_3_2 : value p1320 p2031 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u2 : value p1320 p2031 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u3_2_1 : value p1320 p2031 0 6 1 (.live [3, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u4_2_1 : value p1320 p2031 0 6 1 (.live [4, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u5_2_1 : value p1320 p2031 0 6 1 (.live [5, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1320p2031q0n5d2m3u2_1 : value p1320 p2031 0 5 2 (.live [2, 1] 3) = 37 := by
  refine node p1320 p2031 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p2031q0n6d1m7u0_3_2 (join4 p1320p2031q0n6d1m7u1_3_2 (join4 p1320p2031q0n6d1m7u2 (join4 p1320p2031q0n6d1m7u3_2_1 (join4 p1320p2031q0n6d1m7u4_2_1 (join4 p1320p2031q0n6d1m7u5_2_1 doneSum4))))))
theorem p1320p2031q0n5d2m2u3_1 : value p1320 p2031 0 5 2 (.live [3, 1] 2) = 0 :=
  forced_value p1320 p2031 0 5 2 2 [3, 1] (by decide +kernel)
theorem p1320p2031q0n6d1m7u0_5_2 : value p1320 p2031 0 6 1 (.live [0, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u1_5_2 : value p1320 p2031 0 6 1 (.live [1, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u3 : value p1320 p2031 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u4 : value p1320 p2031 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u5_4_1 : value p1320 p2031 0 6 1 (.live [5, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1320p2031q0n5d2m3u4_1 : value p1320 p2031 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1320 p2031 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p2031q0n6d1m7u0_5_2 (join4 p1320p2031q0n6d1m7u1_5_2 (join4 p1320p2031q0n6d1m7u2 (join4 p1320p2031q0n6d1m7u3 (join4 p1320p2031q0n6d1m7u4 (join4 p1320p2031q0n6d1m7u5_4_1 doneSum4))))))
theorem p1320p2031q0n4d3m1u1_3_2 : value p1320 p2031 0 4 3 (.live [1, 3, 2] 1) = 154 := by
  refine node p1320 p2031 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 2), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1320p2031q0n5d2m3u0 (join4 p1320p2031q0n5d2m3u1 (join4 p1320p2031q0n5d2m3u2_1 (join4 p1320p2031q0n5d2m2u3_1 (join4 p1320p2031q0n5d2m3u4_1 doneSum4)))))
theorem p1320p2031p1320q0r3 : (dpRun 4 p1320 p2031 p1320 3).1 = 154 := by
  exact low_end p1320 p2031 p1320 3 (u := [1, 3, 2]) (by decide) (by decide +kernel) p1320p2031q0n4d3m1u1_3_2
theorem beatp1320p2031 :
    (dpRun 4 p1320 p0132 p1320 4).2 * (dpRun 4 p1320 p2031 p2031 3).2 <
    (dpRun 4 p1320 p0132 p0132 4).1 * (dpRun 4 p1320 p2031 p1320 3).1 := by
  exact strict p1320p0132p1320q1r4 p1320p2031p2031q1r3 p1320p0132p0132q0r4 p1320p2031p1320q0r3 (by decide)
theorem p1320p3021q1n6d3m7u0 : value p1320 p3021 1 6 3 (.live [0] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [0] (by decide +kernel)
theorem p1320p3021q1n6d3m7u1_0 : value p1320 p3021 1 6 3 (.live [1, 0] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [1, 0] (by decide +kernel)
theorem p1320p3021q1n6d3m7u2_0 : value p1320 p3021 1 6 3 (.live [2, 0] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [2, 0] (by decide +kernel)
theorem p1320p3021q1n6d3m7u3_0 : value p1320 p3021 1 6 3 (.live [3, 0] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [3, 0] (by decide +kernel)
theorem p1320p3021q1n6d3m7u4_0 : value p1320 p3021 1 6 3 (.live [4, 0] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [4, 0] (by decide +kernel)
theorem p1320p3021q1n8d1m8u0 : value p1320 p3021 1 8 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_0 : value p1320 p3021 1 8 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_0 : value p1320 p3021 1 8 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_0 : value p1320 p3021 1 8 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_0 : value p1320 p3021 1 8 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_0 : value p1320 p3021 1 8 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_0 : value p1320 p3021 1 8 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m9u7_0 : value p1320 p3021 1 8 1 (.live [7, 0] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [7, 0] (by decide +kernel)
theorem p1320p3021q1n7d2m12u0_6_1 : value p1320 p3021 1 7 2 (.live [0, 6, 1] 12) = 9 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1_0 (join4 p1320p3021q1n8d1m8u2_0 (join4 p1320p3021q1n8d1m8u3_0 (join4 p1320p3021q1n8d1m8u4_0 (join4 p1320p3021q1n8d1m8u5_0 (join4 p1320p3021q1n8d1m8u6_0 (join4 p1320p3021q1n8d1m9u7_0 doneSum4))))))))
theorem p1320p3021q1n8d1m8u1 : value p1320 p3021 1 8 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_1 : value p1320 p3021 1 8 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_1 : value p1320 p3021 1 8 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_1 : value p1320 p3021 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_1 : value p1320 p3021 1 8 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_1 : value p1320 p3021 1 8 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_1 : value p1320 p3021 1 8 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u1 : value p1320 p3021 1 7 2 (.live [1] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1 (join4 p1320p3021q1n8d1m8u2_1 (join4 p1320p3021q1n8d1m8u3_1 (join4 p1320p3021q1n8d1m8u4_1 (join4 p1320p3021q1n8d1m8u5_1 (join4 p1320p3021q1n8d1m8u6_1 (join4 p1320p3021q1n8d1m8u7_1 doneSum4))))))))
theorem p1320p3021q1n8d1m8u2 : value p1320 p3021 1 8 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_2 : value p1320 p3021 1 8 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_2 : value p1320 p3021 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_2 : value p1320 p3021 1 8 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_2 : value p1320 p3021 1 8 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_2 : value p1320 p3021 1 8 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u2 : value p1320 p3021 1 7 2 (.live [2] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3_2 (join4 p1320p3021q1n8d1m8u4_2 (join4 p1320p3021q1n8d1m8u5_2 (join4 p1320p3021q1n8d1m8u6_2 (join4 p1320p3021q1n8d1m8u7_2 doneSum4))))))))
theorem p1320p3021q1n8d1m8u3 : value p1320 p3021 1 8 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_3 : value p1320 p3021 1 8 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_3 : value p1320 p3021 1 8 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_3 : value p1320 p3021 1 8 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_3 : value p1320 p3021 1 8 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u3 : value p1320 p3021 1 7 2 (.live [3] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4_3 (join4 p1320p3021q1n8d1m8u5_3 (join4 p1320p3021q1n8d1m8u6_3 (join4 p1320p3021q1n8d1m8u7_3 doneSum4))))))))
theorem p1320p3021q1n8d1m8u4 : value p1320 p3021 1 8 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_4 : value p1320 p3021 1 8 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_4 : value p1320 p3021 1 8 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_4 : value p1320 p3021 1 8 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u4 : value p1320 p3021 1 7 2 (.live [4] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5_4 (join4 p1320p3021q1n8d1m8u6_4 (join4 p1320p3021q1n8d1m8u7_4 doneSum4))))))))
theorem p1320p3021q1n8d1m8u5 : value p1320 p3021 1 8 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_5 : value p1320 p3021 1 8 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_5 : value p1320 p3021 1 8 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u5 : value p1320 p3021 1 7 2 (.live [5] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6_5 (join4 p1320p3021q1n8d1m8u7_5 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_7_6 : value p1320 p3021 1 8 1 (.live [0, 7, 6] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m9u1_7_6 : value p1320 p3021 1 8 1 (.live [1, 7, 6] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [1, 7, 6] (by decide +kernel)
theorem p1320p3021q1n8d1m9u2_7_6 : value p1320 p3021 1 8 1 (.live [2, 7, 6] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [2, 7, 6] (by decide +kernel)
theorem p1320p3021q1n8d1m9u3_7_6 : value p1320 p3021 1 8 1 (.live [3, 7, 6] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [3, 7, 6] (by decide +kernel)
theorem p1320p3021q1n8d1m9u4_7_6 : value p1320 p3021 1 8 1 (.live [4, 7, 6] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [4, 7, 6] (by decide +kernel)
theorem p1320p3021q1n8d1m9u5_7_6 : value p1320 p3021 1 8 1 (.live [5, 7, 6] 9) = 9 :=
  forced_value p1320 p3021 1 8 1 9 [5, 7, 6] (by decide +kernel)
theorem p1320p3021q1n8d1m8u6 : value p1320 p3021 1 8 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_6_5 : value p1320 p3021 1 8 1 (.live [7, 6, 5] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u6_5_0 : value p1320 p3021 1 7 2 (.live [6, 5, 0] 12) = 47 := by
  refine node p1320 p3021 (states := [(.live [0, 7, 6] 8), (.live [1, 7, 6] 9), (.live [2, 7, 6] 9), (.live [3, 7, 6] 9), (.live [4, 7, 6] 9), (.live [5, 7, 6] 9), (.live [6] 8), (.live [7, 6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_7_6 (join4 p1320p3021q1n8d1m9u1_7_6 (join4 p1320p3021q1n8d1m9u2_7_6 (join4 p1320p3021q1n8d1m9u3_7_6 (join4 p1320p3021q1n8d1m9u4_7_6 (join4 p1320p3021q1n8d1m9u5_7_6 (join4 p1320p3021q1n8d1m8u6 (join4 p1320p3021q1n8d1m8u7_6_5 doneSum4))))))))
theorem p1320p3021q1n6d3m6u5_0 : value p1320 p3021 1 6 3 (.live [5, 0] 6) = 56 := by
  refine node p1320 p3021 (states := [(.live [0, 6, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4] 12), (.live [5] 12), (.live [6, 5, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n7d2m12u0_6_1 (join4 p1320p3021q1n7d2m12u1 (join4 p1320p3021q1n7d2m12u2 (join4 p1320p3021q1n7d2m12u3 (join4 p1320p3021q1n7d2m12u4 (join4 p1320p3021q1n7d2m12u5 (join4 p1320p3021q1n7d2m12u6_5_0 doneSum4)))))))
theorem p1320p3021q1n5d4m3u0_4_1 : value p1320 p3021 1 5 4 (.live [0, 4, 1] 3) = 2576 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n6d3m7u0 (join4 p1320p3021q1n6d3m7u1_0 (join4 p1320p3021q1n6d3m7u2_0 (join4 p1320p3021q1n6d3m7u3_0 (join4 p1320p3021q1n6d3m7u4_0 (join4 p1320p3021q1n6d3m6u5_0 doneSum4))))))
theorem p1320p3021q1n6d3m7u1 : value p1320 p3021 1 6 3 (.live [1] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [1] (by decide +kernel)
theorem p1320p3021q1n6d3m7u2_1 : value p1320 p3021 1 6 3 (.live [2, 1] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [2, 1] (by decide +kernel)
theorem p1320p3021q1n6d3m7u3_1 : value p1320 p3021 1 6 3 (.live [3, 1] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [3, 1] (by decide +kernel)
theorem p1320p3021q1n6d3m7u4_1 : value p1320 p3021 1 6 3 (.live [4, 1] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [4, 1] (by decide +kernel)
theorem p1320p3021q1n6d3m7u5_1 : value p1320 p3021 1 6 3 (.live [5, 1] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [5, 1] (by decide +kernel)
theorem p1320p3021q1n5d4m3u1 : value p1320 p3021 1 5 4 (.live [1] 3) = 3024 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n6d3m7u0 (join4 p1320p3021q1n6d3m7u1 (join4 p1320p3021q1n6d3m7u2_1 (join4 p1320p3021q1n6d3m7u3_1 (join4 p1320p3021q1n6d3m7u4_1 (join4 p1320p3021q1n6d3m7u5_1 doneSum4))))))
theorem p1320p3021q1n6d3m7u2 : value p1320 p3021 1 6 3 (.live [2] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [2] (by decide +kernel)
theorem p1320p3021q1n6d3m7u3_2 : value p1320 p3021 1 6 3 (.live [3, 2] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [3, 2] (by decide +kernel)
theorem p1320p3021q1n6d3m7u4_2 : value p1320 p3021 1 6 3 (.live [4, 2] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [4, 2] (by decide +kernel)
theorem p1320p3021q1n6d3m7u5_2 : value p1320 p3021 1 6 3 (.live [5, 2] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [5, 2] (by decide +kernel)
theorem p1320p3021q1n5d4m3u2 : value p1320 p3021 1 5 4 (.live [2] 3) = 3024 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n6d3m7u0 (join4 p1320p3021q1n6d3m7u1 (join4 p1320p3021q1n6d3m7u2 (join4 p1320p3021q1n6d3m7u3_2 (join4 p1320p3021q1n6d3m7u4_2 (join4 p1320p3021q1n6d3m7u5_2 doneSum4))))))
theorem p1320p3021q1n6d3m7u3 : value p1320 p3021 1 6 3 (.live [3] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [3] (by decide +kernel)
theorem p1320p3021q1n6d3m7u4_3 : value p1320 p3021 1 6 3 (.live [4, 3] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [4, 3] (by decide +kernel)
theorem p1320p3021q1n6d3m7u5_3 : value p1320 p3021 1 6 3 (.live [5, 3] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [5, 3] (by decide +kernel)
theorem p1320p3021q1n5d4m3u3 : value p1320 p3021 1 5 4 (.live [3] 3) = 3024 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n6d3m7u0 (join4 p1320p3021q1n6d3m7u1 (join4 p1320p3021q1n6d3m7u2 (join4 p1320p3021q1n6d3m7u3 (join4 p1320p3021q1n6d3m7u4_3 (join4 p1320p3021q1n6d3m7u5_3 doneSum4))))))
theorem p1320p3021q1n6d3m7u0_5_4 : value p1320 p3021 1 6 3 (.live [0, 5, 4] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [0, 5, 4] (by decide +kernel)
theorem p1320p3021q1n8d1m8u7_0 : value p1320 p3021 1 8 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u0 : value p1320 p3021 1 7 2 (.live [0] 12) = 0 := by
  refine node p1320 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0 (join4 p1320p3021q1n8d1m8u1_0 (join4 p1320p3021q1n8d1m8u2_0 (join4 p1320p3021q1n8d1m8u3_0 (join4 p1320p3021q1n8d1m8u4_0 (join4 p1320p3021q1n8d1m8u5_0 (join4 p1320p3021q1n8d1m8u6_0 (join4 p1320p3021q1n8d1m8u7_0 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_3_2 : value p1320 p3021 1 8 1 (.live [0, 3, 2] 8) = 5 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_3_2 : value p1320 p3021 1 8 1 (.live [1, 3, 2] 8) = 5 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_2_1 : value p1320 p3021 1 8 1 (.live [3, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_2_1 : value p1320 p3021 1 8 1 (.live [4, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_2_1 : value p1320 p3021 1 8 1 (.live [5, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_2_1 : value p1320 p3021 1 8 1 (.live [6, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_2_1 : value p1320 p3021 1 8 1 (.live [7, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u2_1 : value p1320 p3021 1 7 2 (.live [2, 1] 12) = 15 := by
  refine node p1320 p3021 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8), (.live [7, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_3_2 (join4 p1320p3021q1n8d1m8u1_3_2 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3_2_1 (join4 p1320p3021q1n8d1m8u4_2_1 (join4 p1320p3021q1n8d1m8u5_2_1 (join4 p1320p3021q1n8d1m8u6_2_1 (join4 p1320p3021q1n8d1m8u7_2_1 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_4_2 : value p1320 p3021 1 8 1 (.live [0, 4, 2] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_4_2 : value p1320 p3021 1 8 1 (.live [1, 4, 2] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_3_1 : value p1320 p3021 1 8 1 (.live [4, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_3_1 : value p1320 p3021 1 8 1 (.live [5, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_3_1 : value p1320 p3021 1 8 1 (.live [6, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_3_1 : value p1320 p3021 1 8 1 (.live [7, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u3_1 : value p1320 p3021 1 7 2 (.live [3, 1] 12) = 16 := by
  refine node p1320 p3021 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8), (.live [7, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_4_2 (join4 p1320p3021q1n8d1m8u1_4_2 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4_3_1 (join4 p1320p3021q1n8d1m8u5_3_1 (join4 p1320p3021q1n8d1m8u6_3_1 (join4 p1320p3021q1n8d1m8u7_3_1 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_5_2 : value p1320 p3021 1 8 1 (.live [0, 5, 2] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_5_2 : value p1320 p3021 1 8 1 (.live [1, 5, 2] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_4_1 : value p1320 p3021 1 8 1 (.live [5, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_4_1 : value p1320 p3021 1 8 1 (.live [6, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_4_1 : value p1320 p3021 1 8 1 (.live [7, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u4_1 : value p1320 p3021 1 7 2 (.live [4, 1] 12) = 15 := by
  refine node p1320 p3021 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8), (.live [7, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_5_2 (join4 p1320p3021q1n8d1m8u1_5_2 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5_4_1 (join4 p1320p3021q1n8d1m8u6_4_1 (join4 p1320p3021q1n8d1m8u7_4_1 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_6_2 : value p1320 p3021 1 8 1 (.live [0, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_6_2 : value p1320 p3021 1 8 1 (.live [1, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_5_1 : value p1320 p3021 1 8 1 (.live [6, 5, 1] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_5_1 : value p1320 p3021 1 8 1 (.live [7, 5, 1] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u5_1 : value p1320 p3021 1 7 2 (.live [5, 1] 12) = 12 := by
  refine node p1320 p3021 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8), (.live [7, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_6_2 (join4 p1320p3021q1n8d1m8u1_6_2 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6_5_1 (join4 p1320p3021q1n8d1m8u7_5_1 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_7_2 : value p1320 p3021 1 8 1 (.live [0, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_7_2 : value p1320 p3021 1 8 1 (.live [1, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_6_1 : value p1320 p3021 1 8 1 (.live [7, 6, 1] 8) = 5 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u6_1 : value p1320 p3021 1 7 2 (.live [6, 1] 12) = 7 := by
  refine node p1320 p3021 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_7_2 (join4 p1320p3021q1n8d1m8u1_7_2 (join4 p1320p3021q1n8d1m8u2 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6 (join4 p1320p3021q1n8d1m8u7_6_1 doneSum4))))))))
theorem p1320p3021q1n6d3m6u1_5_4 : value p1320 p3021 1 6 3 (.live [1, 5, 4] 6) = 65 := by
  refine node p1320 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n7d2m12u0 (join4 p1320p3021q1n7d2m12u1 (join4 p1320p3021q1n7d2m12u2_1 (join4 p1320p3021q1n7d2m12u3_1 (join4 p1320p3021q1n7d2m12u4_1 (join4 p1320p3021q1n7d2m12u5_1 (join4 p1320p3021q1n7d2m12u6_1 doneSum4)))))))
theorem p1320p3021q1n8d1m8u0_4_3 : value p1320 p3021 1 8 1 (.live [0, 4, 3] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_4_3 : value p1320 p3021 1 8 1 (.live [1, 4, 3] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_4_3 : value p1320 p3021 1 8 1 (.live [2, 4, 3] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u4_3_2 : value p1320 p3021 1 8 1 (.live [4, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_3_2 : value p1320 p3021 1 8 1 (.live [5, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_3_2 : value p1320 p3021 1 8 1 (.live [6, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_3_2 : value p1320 p3021 1 8 1 (.live [7, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u3_2 : value p1320 p3021 1 7 2 (.live [3, 2] 12) = 16 := by
  refine node p1320 p3021 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 8), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_4_3 (join4 p1320p3021q1n8d1m8u1_4_3 (join4 p1320p3021q1n8d1m8u2_4_3 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4_3_2 (join4 p1320p3021q1n8d1m8u5_3_2 (join4 p1320p3021q1n8d1m8u6_3_2 (join4 p1320p3021q1n8d1m8u7_3_2 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_5_3 : value p1320 p3021 1 8 1 (.live [0, 5, 3] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_5_3 : value p1320 p3021 1 8 1 (.live [1, 5, 3] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_5_3 : value p1320 p3021 1 8 1 (.live [2, 5, 3] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_4_2 : value p1320 p3021 1 8 1 (.live [5, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_4_2 : value p1320 p3021 1 8 1 (.live [6, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_4_2 : value p1320 p3021 1 8 1 (.live [7, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u4_2 : value p1320 p3021 1 7 2 (.live [4, 2] 12) = 15 := by
  refine node p1320 p3021 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_5_3 (join4 p1320p3021q1n8d1m8u1_5_3 (join4 p1320p3021q1n8d1m8u2_5_3 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5_4_2 (join4 p1320p3021q1n8d1m8u6_4_2 (join4 p1320p3021q1n8d1m8u7_4_2 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_6_3 : value p1320 p3021 1 8 1 (.live [0, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_6_3 : value p1320 p3021 1 8 1 (.live [1, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_6_3 : value p1320 p3021 1 8 1 (.live [2, 6, 3] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_5_2 : value p1320 p3021 1 8 1 (.live [6, 5, 2] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_5_2 : value p1320 p3021 1 8 1 (.live [7, 5, 2] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u5_2 : value p1320 p3021 1 7 2 (.live [5, 2] 12) = 12 := by
  refine node p1320 p3021 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_6_3 (join4 p1320p3021q1n8d1m8u1_6_3 (join4 p1320p3021q1n8d1m8u2_6_3 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6_5_2 (join4 p1320p3021q1n8d1m8u7_5_2 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_7_3 : value p1320 p3021 1 8 1 (.live [0, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_7_3 : value p1320 p3021 1 8 1 (.live [1, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_7_3 : value p1320 p3021 1 8 1 (.live [2, 7, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_6_2 : value p1320 p3021 1 8 1 (.live [7, 6, 2] 8) = 4 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u6_2 : value p1320 p3021 1 7 2 (.live [6, 2] 12) = 7 := by
  refine node p1320 p3021 (states := [(.live [0, 7, 3] 8), (.live [1, 7, 3] 8), (.live [2, 7, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_7_3 (join4 p1320p3021q1n8d1m8u1_7_3 (join4 p1320p3021q1n8d1m8u2_7_3 (join4 p1320p3021q1n8d1m8u3 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6 (join4 p1320p3021q1n8d1m8u7_6_2 doneSum4))))))))
theorem p1320p3021q1n6d3m6u2_5_4 : value p1320 p3021 1 6 3 (.live [2, 5, 4] 6) = 50 := by
  refine node p1320 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n7d2m12u0 (join4 p1320p3021q1n7d2m12u1 (join4 p1320p3021q1n7d2m12u2 (join4 p1320p3021q1n7d2m12u3_2 (join4 p1320p3021q1n7d2m12u4_2 (join4 p1320p3021q1n7d2m12u5_2 (join4 p1320p3021q1n7d2m12u6_2 doneSum4)))))))
theorem p1320p3021q1n8d1m8u0_5_4 : value p1320 p3021 1 8 1 (.live [0, 5, 4] 8) = 3 := by
  decide +kernel
end Races.Cert
