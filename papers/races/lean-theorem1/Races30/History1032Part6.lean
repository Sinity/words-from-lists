import Races30.History1032Part5
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p0132q0n5d2m3u3_1 : value p1032 p0132 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1032 p0132 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0132q0n6d1m7u0_4_2 (join4 p1032p0132q0n6d1m7u1_4_2 (join4 p1032p0132q0n6d1m7u2 (join4 p1032p0132q0n6d1m7u3 (join4 p1032p0132q0n6d1m7u4_3 (join4 p1032p0132q0n6d1m7u5_3 doneSum4))))))
theorem p1032p0132q0n6d1m7u0_5_2 : value p1032 p0132 0 6 1 (.live [0, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1032p0132q0n6d1m7u1_5_2 : value p1032 p0132 0 6 1 (.live [1, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1032p0132q0n6d1m7u4 : value p1032 p0132 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1032p0132q0n6d1m7u5_4 : value p1032 p0132 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p0132q0n5d2m3u4_1 : value p1032 p0132 0 5 2 (.live [4, 1] 3) = 36 := by
  refine node p1032 p0132 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0132q0n6d1m7u0_5_2 (join4 p1032p0132q0n6d1m7u1_5_2 (join4 p1032p0132q0n6d1m7u2 (join4 p1032p0132q0n6d1m7u3 (join4 p1032p0132q0n6d1m7u4 (join4 p1032p0132q0n6d1m7u5_4 doneSum4))))))
theorem p1032p0132q0n4d3m1u1_0 : value p1032 p0132 0 4 3 (.live [1, 0] 1) = 178 := by
  refine node p1032 p0132 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p0132q0n5d2m3u0_2_1 (join4 p1032p0132q0n5d2m3u1 (join4 p1032p0132q0n5d2m3u2_1 (join4 p1032p0132q0n5d2m3u3_1 (join4 p1032p0132q0n5d2m3u4_1 doneSum4)))))
theorem p1032p0132p1032q0r3 : (dpRun 4 p1032 p0132 p1032 3).1 = 178 := by
  exact low_end p1032 p0132 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p0132q0n4d3m1u1_0
theorem beatp1032p0132 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p0132 p0132 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p0132 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p0132p0132q1r3 p1032p2103p2103q0r7 p1032p0132p1032q0r3 (by decide)
theorem p1032p0213q1n4d3m1u0_2_1 : value p1032 p0213 1 4 3 (.live [0, 2, 1] 1) = 210 :=
  forced_value p1032 p0213 1 4 3 1 [0, 2, 1] (by decide +kernel)
theorem p1032p0213p0213q1r3 : (dpRun 4 p1032 p0213 p0213 3).2 = 210 := by
  exact high_end p1032 p0213 p0213 3 (u := [0, 2, 1]) (by decide) (by decide +kernel) p1032p0213q1n4d3m1u0_2_1
theorem p1032p0213q0n5d2m2u0_2_1 : value p1032 p0213 0 5 2 (.live [0, 2, 1] 2) = 0 :=
  forced_value p1032 p0213 0 5 2 2 [0, 2, 1] (by decide +kernel)
theorem p1032p0213q0n6d1m7u0_2 : value p1032 p0213 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u1_2 : value p1032 p0213 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u2_1_3 : value p1032 p0213 0 6 1 (.live [2, 1, 3] 7) = 5 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u3_1 : value p1032 p0213 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u4_1 : value p1032 p0213 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u5_1 : value p1032 p0213 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n5d2m3u1_2 : value p1032 p0213 0 5 2 (.live [1, 2] 3) = 40 := by
  refine node p1032 p0213 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0213q0n6d1m7u0_2 (join4 p1032p0213q0n6d1m7u1_2 (join4 p1032p0213q0n6d1m7u2_1_3 (join4 p1032p0213q0n6d1m7u3_1 (join4 p1032p0213q0n6d1m7u4_1 (join4 p1032p0213q0n6d1m7u5_1 doneSum4))))))
theorem p1032p0213q0n6d1m7u0_3_2 : value p1032 p0213 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u1_3_2 : value p1032 p0213 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u2_3 : value p1032 p0213 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u3_2 : value p1032 p0213 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u4_2 : value p1032 p0213 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u5_2 : value p1032 p0213 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n5d2m3u2_1 : value p1032 p0213 0 5 2 (.live [2, 1] 3) = 39 := by
  refine node p1032 p0213 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0213q0n6d1m7u0_3_2 (join4 p1032p0213q0n6d1m7u1_3_2 (join4 p1032p0213q0n6d1m7u2_3 (join4 p1032p0213q0n6d1m7u3_2 (join4 p1032p0213q0n6d1m7u4_2 (join4 p1032p0213q0n6d1m7u5_2 doneSum4))))))
theorem p1032p0213q0n6d1m7u0_4_2 : value p1032 p0213 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u1_4_2 : value p1032 p0213 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u2_4 : value p1032 p0213 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u3_4 : value p1032 p0213 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u4_3 : value p1032 p0213 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u5_3 : value p1032 p0213 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n5d2m3u3_1 : value p1032 p0213 0 5 2 (.live [3, 1] 3) = 39 := by
  refine node p1032 p0213 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0213q0n6d1m7u0_4_2 (join4 p1032p0213q0n6d1m7u1_4_2 (join4 p1032p0213q0n6d1m7u2_4 (join4 p1032p0213q0n6d1m7u3_4 (join4 p1032p0213q0n6d1m7u4_3 (join4 p1032p0213q0n6d1m7u5_3 doneSum4))))))
theorem p1032p0213q0n6d1m7u0_5_2 : value p1032 p0213 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u1_5_2 : value p1032 p0213 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u2_5 : value p1032 p0213 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u3_5 : value p1032 p0213 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u4_5 : value p1032 p0213 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n6d1m7u5_4 : value p1032 p0213 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p0213q0n5d2m3u4_1 : value p1032 p0213 0 5 2 (.live [4, 1] 3) = 39 := by
  refine node p1032 p0213 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0213q0n6d1m7u0_5_2 (join4 p1032p0213q0n6d1m7u1_5_2 (join4 p1032p0213q0n6d1m7u2_5 (join4 p1032p0213q0n6d1m7u3_5 (join4 p1032p0213q0n6d1m7u4_5 (join4 p1032p0213q0n6d1m7u5_4 doneSum4))))))
theorem p1032p0213q0n4d3m1u1_0_3 : value p1032 p0213 0 4 3 (.live [1, 0, 3] 1) = 157 := by
  refine node p1032 p0213 (states := [(.live [0, 2, 1] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p0213q0n5d2m2u0_2_1 (join4 p1032p0213q0n5d2m3u1_2 (join4 p1032p0213q0n5d2m3u2_1 (join4 p1032p0213q0n5d2m3u3_1 (join4 p1032p0213q0n5d2m3u4_1 doneSum4)))))
theorem p1032p0213p1032q0r3 : (dpRun 4 p1032 p0213 p1032 3).1 = 157 := by
  exact low_end p1032 p0213 p1032 3 (u := [1, 0, 3]) (by decide) (by decide +kernel) p1032p0213q0n4d3m1u1_0_3
theorem beatp1032p0213 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p0213 p0213 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p0213 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p0213p0213q1r3 p1032p2103p2103q0r7 p1032p0213p1032q0r3 (by decide)
theorem p1032p0231q1n4d3m1u0 : value p1032 p0231 1 4 3 (.live [0] 1) = 210 :=
  forced_value p1032 p0231 1 4 3 1 [0] (by decide +kernel)
theorem p1032p0231p0231q1r3 : (dpRun 4 p1032 p0231 p0231 3).2 = 210 := by
  exact high_end p1032 p0231 p0231 3 (u := [0]) (by decide) (by decide +kernel) p1032p0231q1n4d3m1u0
theorem p1032p0231q0n6d1m7u0 : value p1032 p0231 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m6u1_0 : value p1032 p0231 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p0231 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p0231q0n6d1m7u2_0 : value p1032 p0231 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u3_0 : value p1032 p0231 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u4_0 : value p1032 p0231 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u5_0 : value p1032 p0231 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n5d2m3u0_2_1 : value p1032 p0231 0 5 2 (.live [0, 2, 1] 3) = 35 := by
  refine node p1032 p0231 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n6d1m7u0 (join4 p1032p0231q0n6d1m6u1_0 (join4 p1032p0231q0n6d1m7u2_0 (join4 p1032p0231q0n6d1m7u3_0 (join4 p1032p0231q0n6d1m7u4_0 (join4 p1032p0231q0n6d1m7u5_0 doneSum4))))))
theorem p1032p0231q0n6d1m6u0 : value p1032 p0231 0 6 1 (.live [0] 6) = 0 :=
  forced_value p1032 p0231 0 6 1 6 [0] (by decide +kernel)
theorem p1032p0231q0n6d1m7u1 : value p1032 p0231 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u2_1 : value p1032 p0231 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u3_1 : value p1032 p0231 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u4_1 : value p1032 p0231 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u5_1 : value p1032 p0231 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n5d2m3u1_2_0 : value p1032 p0231 0 5 2 (.live [1, 2, 0] 3) = 35 := by
  refine node p1032 p0231 (states := [(.live [0] 6), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n6d1m6u0 (join4 p1032p0231q0n6d1m7u1 (join4 p1032p0231q0n6d1m7u2_1 (join4 p1032p0231q0n6d1m7u3_1 (join4 p1032p0231q0n6d1m7u4_1 (join4 p1032p0231q0n6d1m7u5_1 doneSum4))))))
theorem p1032p0231q0n6d1m7u0_3_2 : value p1032 p0231 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u1_3_2 : value p1032 p0231 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u2_3_1 : value p1032 p0231 0 6 1 (.live [2, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u3_2 : value p1032 p0231 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u4_2 : value p1032 p0231 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u5_2 : value p1032 p0231 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n5d2m3u2_1 : value p1032 p0231 0 5 2 (.live [2, 1] 3) = 37 := by
  refine node p1032 p0231 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n6d1m7u0_3_2 (join4 p1032p0231q0n6d1m7u1_3_2 (join4 p1032p0231q0n6d1m7u2_3_1 (join4 p1032p0231q0n6d1m7u3_2 (join4 p1032p0231q0n6d1m7u4_2 (join4 p1032p0231q0n6d1m7u5_2 doneSum4))))))
theorem p1032p0231q0n6d1m7u0_4_2 : value p1032 p0231 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u1_4_2 : value p1032 p0231 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u2_4_1 : value p1032 p0231 0 6 1 (.live [2, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u3_4_1 : value p1032 p0231 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u4_3 : value p1032 p0231 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u5_3 : value p1032 p0231 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n5d2m3u3_1 : value p1032 p0231 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1032 p0231 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n6d1m7u0_4_2 (join4 p1032p0231q0n6d1m7u1_4_2 (join4 p1032p0231q0n6d1m7u2_4_1 (join4 p1032p0231q0n6d1m7u3_4_1 (join4 p1032p0231q0n6d1m7u4_3 (join4 p1032p0231q0n6d1m7u5_3 doneSum4))))))
theorem p1032p0231q0n6d1m7u0_5_2 : value p1032 p0231 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u1_5_2 : value p1032 p0231 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u2_5_1 : value p1032 p0231 0 6 1 (.live [2, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u3_5_1 : value p1032 p0231 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u4_5_1 : value p1032 p0231 0 6 1 (.live [4, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1032p0231q0n6d1m7u5_4 : value p1032 p0231 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p0231q0n5d2m3u4_1 : value p1032 p0231 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1032 p0231 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n6d1m7u0_5_2 (join4 p1032p0231q0n6d1m7u1_5_2 (join4 p1032p0231q0n6d1m7u2_5_1 (join4 p1032p0231q0n6d1m7u3_5_1 (join4 p1032p0231q0n6d1m7u4_5_1 (join4 p1032p0231q0n6d1m7u5_4 doneSum4))))))
theorem p1032p0231q0n4d3m1u1_0 : value p1032 p0231 0 4 3 (.live [1, 0] 1) = 175 := by
  refine node p1032 p0231 (states := [(.live [0, 2, 1] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p0231q0n5d2m3u0_2_1 (join4 p1032p0231q0n5d2m3u1_2_0 (join4 p1032p0231q0n5d2m3u2_1 (join4 p1032p0231q0n5d2m3u3_1 (join4 p1032p0231q0n5d2m3u4_1 doneSum4)))))
theorem p1032p0231p1032q0r3 : (dpRun 4 p1032 p0231 p1032 3).1 = 175 := by
  exact low_end p1032 p0231 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p0231q0n4d3m1u1_0
theorem beatp1032p0231 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p0231 p0231 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p0231 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p0231p0231q1r3 p1032p2103p2103q0r7 p1032p0231p1032q0r3 (by decide)
theorem p1032p1203q1n4d3m1u1_2 : value p1032 p1203 1 4 3 (.live [1, 2] 1) = 210 :=
  forced_value p1032 p1203 1 4 3 1 [1, 2] (by decide +kernel)
theorem p1032p1203p1203q1r3 : (dpRun 4 p1032 p1203 p1203 3).2 = 210 := by
  exact high_end p1032 p1203 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1032p1203q1n4d3m1u1_2
theorem p1032p1203q0n6d1m7u0_1 : value p1032 p1203 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m6u1_0_3 : value p1032 p1203 0 6 1 (.live [1, 0, 3] 6) = 0 :=
  forced_value p1032 p1203 0 6 1 6 [1, 0, 3] (by decide +kernel)
theorem p1032p1203q0n6d1m7u2_0_3 : value p1032 p1203 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u3_0 : value p1032 p1203 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u4_0 : value p1032 p1203 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u5_0 : value p1032 p1203 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n5d2m3u0_2_1 : value p1032 p1203 0 5 2 (.live [0, 2, 1] 3) = 33 := by
  refine node p1032 p1203 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 6), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1203q0n6d1m7u0_1 (join4 p1032p1203q0n6d1m6u1_0_3 (join4 p1032p1203q0n6d1m7u2_0_3 (join4 p1032p1203q0n6d1m7u3_0 (join4 p1032p1203q0n6d1m7u4_0 (join4 p1032p1203q0n6d1m7u5_0 doneSum4))))))
theorem p1032p1203q0n5d2m2u1_2 : value p1032 p1203 0 5 2 (.live [1, 2] 2) = 0 :=
  forced_value p1032 p1203 0 5 2 2 [1, 2] (by decide +kernel)
theorem p1032p1203q0n6d1m7u0_3_2 : value p1032 p1203 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u1_3_2 : value p1032 p1203 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u2_3 : value p1032 p1203 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u3_2 : value p1032 p1203 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u4_2 : value p1032 p1203 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u5_2 : value p1032 p1203 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n5d2m3u2_1 : value p1032 p1203 0 5 2 (.live [2, 1] 3) = 39 := by
  refine node p1032 p1203 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1203q0n6d1m7u0_3_2 (join4 p1032p1203q0n6d1m7u1_3_2 (join4 p1032p1203q0n6d1m7u2_3 (join4 p1032p1203q0n6d1m7u3_2 (join4 p1032p1203q0n6d1m7u4_2 (join4 p1032p1203q0n6d1m7u5_2 doneSum4))))))
theorem p1032p1203q0n6d1m7u0_4_2 : value p1032 p1203 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u1_4_2 : value p1032 p1203 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u2_4 : value p1032 p1203 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u3_4 : value p1032 p1203 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u4_3 : value p1032 p1203 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u5_3 : value p1032 p1203 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n5d2m3u3_1 : value p1032 p1203 0 5 2 (.live [3, 1] 3) = 39 := by
  refine node p1032 p1203 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1203q0n6d1m7u0_4_2 (join4 p1032p1203q0n6d1m7u1_4_2 (join4 p1032p1203q0n6d1m7u2_4 (join4 p1032p1203q0n6d1m7u3_4 (join4 p1032p1203q0n6d1m7u4_3 (join4 p1032p1203q0n6d1m7u5_3 doneSum4))))))
theorem p1032p1203q0n6d1m7u0_5_2 : value p1032 p1203 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u1_5_2 : value p1032 p1203 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u2_5 : value p1032 p1203 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u3_5 : value p1032 p1203 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u4_5 : value p1032 p1203 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n6d1m7u5_4 : value p1032 p1203 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p1203q0n5d2m3u4_1 : value p1032 p1203 0 5 2 (.live [4, 1] 3) = 39 := by
  refine node p1032 p1203 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1203q0n6d1m7u0_5_2 (join4 p1032p1203q0n6d1m7u1_5_2 (join4 p1032p1203q0n6d1m7u2_5 (join4 p1032p1203q0n6d1m7u3_5 (join4 p1032p1203q0n6d1m7u4_5 (join4 p1032p1203q0n6d1m7u5_4 doneSum4))))))
theorem p1032p1203q0n4d3m1u1_0_3 : value p1032 p1203 0 4 3 (.live [1, 0, 3] 1) = 150 := by
  refine node p1032 p1203 (states := [(.live [0, 2, 1] 3), (.live [1, 2] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p1203q0n5d2m3u0_2_1 (join4 p1032p1203q0n5d2m2u1_2 (join4 p1032p1203q0n5d2m3u2_1 (join4 p1032p1203q0n5d2m3u3_1 (join4 p1032p1203q0n5d2m3u4_1 doneSum4)))))
theorem p1032p1203p1032q0r3 : (dpRun 4 p1032 p1203 p1032 3).1 = 150 := by
  exact low_end p1032 p1203 p1032 3 (u := [1, 0, 3]) (by decide) (by decide +kernel) p1032p1203q0n4d3m1u1_0_3
theorem beatp1032p1203 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p1203 p1203 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p1203 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p1203p1203q1r3 p1032p2103p2103q0r7 p1032p1203p1032q0r3 (by decide)
theorem p1032p1230q1n4d3m1u1 : value p1032 p1230 1 4 3 (.live [1] 1) = 210 :=
  forced_value p1032 p1230 1 4 3 1 [1] (by decide +kernel)
theorem p1032p1230p1230q1r3 : (dpRun 4 p1032 p1230 p1230 3).2 = 210 := by
  exact high_end p1032 p1230 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1032p1230q1n4d3m1u1
theorem p1032p1230q0n6d1m7u0 : value p1032 p1230 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m6u1_0 : value p1032 p1230 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p1230 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p1230q0n6d1m7u2_0 : value p1032 p1230 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u3_0 : value p1032 p1230 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u4_0 : value p1032 p1230 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u5_0 : value p1032 p1230 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n5d2m3u0_2_1 : value p1032 p1230 0 5 2 (.live [0, 2, 1] 3) = 35 := by
  refine node p1032 p1230 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n6d1m7u0 (join4 p1032p1230q0n6d1m6u1_0 (join4 p1032p1230q0n6d1m7u2_0 (join4 p1032p1230q0n6d1m7u3_0 (join4 p1032p1230q0n6d1m7u4_0 (join4 p1032p1230q0n6d1m7u5_0 doneSum4))))))
theorem p1032p1230q0n6d1m6u1 : value p1032 p1230 0 6 1 (.live [1] 6) = 0 :=
  forced_value p1032 p1230 0 6 1 6 [1] (by decide +kernel)
theorem p1032p1230q0n6d1m7u2_1 : value p1032 p1230 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u3_1 : value p1032 p1230 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u4_1 : value p1032 p1230 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u5_1 : value p1032 p1230 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n5d2m3u1_2_0 : value p1032 p1230 0 5 2 (.live [1, 2, 0] 3) = 35 := by
  refine node p1032 p1230 (states := [(.live [0] 7), (.live [1] 6), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n6d1m7u0 (join4 p1032p1230q0n6d1m6u1 (join4 p1032p1230q0n6d1m7u2_1 (join4 p1032p1230q0n6d1m7u3_1 (join4 p1032p1230q0n6d1m7u4_1 (join4 p1032p1230q0n6d1m7u5_1 doneSum4))))))
theorem p1032p1230q0n6d1m7u0_3_2 : value p1032 p1230 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u1_3_2 : value p1032 p1230 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u2_3_1 : value p1032 p1230 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u3_2 : value p1032 p1230 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u4_2 : value p1032 p1230 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u5_2 : value p1032 p1230 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n5d2m3u2_1 : value p1032 p1230 0 5 2 (.live [2, 1] 3) = 38 := by
  refine node p1032 p1230 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n6d1m7u0_3_2 (join4 p1032p1230q0n6d1m7u1_3_2 (join4 p1032p1230q0n6d1m7u2_3_1 (join4 p1032p1230q0n6d1m7u3_2 (join4 p1032p1230q0n6d1m7u4_2 (join4 p1032p1230q0n6d1m7u5_2 doneSum4))))))
theorem p1032p1230q0n6d1m7u0_4_2 : value p1032 p1230 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u1_4_2 : value p1032 p1230 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u2_4_1 : value p1032 p1230 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u3_4_1 : value p1032 p1230 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u4_3 : value p1032 p1230 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u5_3 : value p1032 p1230 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n5d2m3u3_1 : value p1032 p1230 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1032 p1230 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n6d1m7u0_4_2 (join4 p1032p1230q0n6d1m7u1_4_2 (join4 p1032p1230q0n6d1m7u2_4_1 (join4 p1032p1230q0n6d1m7u3_4_1 (join4 p1032p1230q0n6d1m7u4_3 (join4 p1032p1230q0n6d1m7u5_3 doneSum4))))))
theorem p1032p1230q0n6d1m7u0_5_2 : value p1032 p1230 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u1_5_2 : value p1032 p1230 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u2_5_1 : value p1032 p1230 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u3_5_1 : value p1032 p1230 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u4_5_1 : value p1032 p1230 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1032p1230q0n6d1m7u5_4 : value p1032 p1230 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p1230q0n5d2m3u4_1 : value p1032 p1230 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1032 p1230 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n6d1m7u0_5_2 (join4 p1032p1230q0n6d1m7u1_5_2 (join4 p1032p1230q0n6d1m7u2_5_1 (join4 p1032p1230q0n6d1m7u3_5_1 (join4 p1032p1230q0n6d1m7u4_5_1 (join4 p1032p1230q0n6d1m7u5_4 doneSum4))))))
theorem p1032p1230q0n4d3m1u1_0 : value p1032 p1230 0 4 3 (.live [1, 0] 1) = 177 := by
  refine node p1032 p1230 (states := [(.live [0, 2, 1] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p1230q0n5d2m3u0_2_1 (join4 p1032p1230q0n5d2m3u1_2_0 (join4 p1032p1230q0n5d2m3u2_1 (join4 p1032p1230q0n5d2m3u3_1 (join4 p1032p1230q0n5d2m3u4_1 doneSum4)))))
theorem p1032p1230p1032q0r3 : (dpRun 4 p1032 p1230 p1032 3).1 = 177 := by
  exact low_end p1032 p1230 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p1230q0n4d3m1u1_0
theorem beatp1032p1230 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p1230 p1230 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p1230 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p1230p1230q1r3 p1032p2103p2103q0r7 p1032p1230p1032q0r3 (by decide)
theorem p1032p2031q1n4d3m1u2_0 : value p1032 p2031 1 4 3 (.live [2, 0] 1) = 210 :=
  forced_value p1032 p2031 1 4 3 1 [2, 0] (by decide +kernel)
theorem p1032p2031p2031q1r3 : (dpRun 4 p1032 p2031 p2031 3).2 = 210 := by
  exact high_end p1032 p2031 p2031 3 (u := [2, 0]) (by decide) (by decide +kernel) p1032p2031q1n4d3m1u2_0
theorem p1032p2031q0n6d1m7u0 : value p1032 p2031 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m6u1_0 : value p1032 p2031 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p2031 0 6 1 6 [1, 0] (by decide +kernel)
end Races.Cert
