import Races30.History1203Part3
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1203p2301p2301q1r3 : (dpRun 4 p1203 p2301 p2301 3).2 = 210 := by
  exact high_end p1203 p2301 p2301 3 (u := [2, 3]) (by decide) (by decide +kernel) p1203p2301q1n4d3m1u2_3
theorem p1203p2301q0n6d1m7u0_1 : value p1203 p2301 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u1_0_3 : value p1203 p2301 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u2_0_3 : value p1203 p2301 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u3_0_2 : value p1203 p2301 0 6 1 (.live [3, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u4_0_2 : value p1203 p2301 0 6 1 (.live [4, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u5_0_2 : value p1203 p2301 0 6 1 (.live [5, 0, 2] 7) = 4 := by
  decide +kernel
theorem p1203p2301q0n5d2m3u0_2 : value p1203 p2301 0 5 2 (.live [0, 2] 3) = 33 := by
  refine node p1203 p2301 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n6d1m7u0_1 (join4 p1203p2301q0n6d1m7u1_0_3 (join4 p1203p2301q0n6d1m7u2_0_3 (join4 p1203p2301q0n6d1m7u3_0_2 (join4 p1203p2301q0n6d1m7u4_0_2 (join4 p1203p2301q0n6d1m7u5_0_2 doneSum4))))))
theorem p1203p2301q0n6d1m7u0_2 : value p1203 p2301 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u1_2 : value p1203 p2301 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u2_1_3 : value p1203 p2301 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u3_1_2 : value p1203 p2301 0 6 1 (.live [3, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u4_1_2 : value p1203 p2301 0 6 1 (.live [4, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u5_1_2 : value p1203 p2301 0 6 1 (.live [5, 1, 2] 7) = 4 := by
  decide +kernel
theorem p1203p2301q0n5d2m3u1_2 : value p1203 p2301 0 5 2 (.live [1, 2] 3) = 35 := by
  refine node p1203 p2301 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n6d1m7u0_2 (join4 p1203p2301q0n6d1m7u1_2 (join4 p1203p2301q0n6d1m7u2_1_3 (join4 p1203p2301q0n6d1m7u3_1_2 (join4 p1203p2301q0n6d1m7u4_1_2 (join4 p1203p2301q0n6d1m7u5_1_2 doneSum4))))))
theorem p1203p2301q0n6d1m7u0_3 : value p1203 p2301 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u1_3 : value p1203 p2301 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m6u2_3 : value p1203 p2301 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p1203 p2301 0 6 1 6 [2, 3] (by decide +kernel)
theorem p1203p2301q0n6d1m7u3 : value p1203 p2301 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u4 : value p1203 p2301 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u5 : value p1203 p2301 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n5d2m3u2_1_3 : value p1203 p2301 0 5 2 (.live [2, 1, 3] 3) = 35 := by
  refine node p1203 p2301 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n6d1m7u0_3 (join4 p1203p2301q0n6d1m7u1_3 (join4 p1203p2301q0n6d1m6u2_3 (join4 p1203p2301q0n6d1m7u3 (join4 p1203p2301q0n6d1m7u4 (join4 p1203p2301q0n6d1m7u5 doneSum4))))))
theorem p1203p2301q0n6d1m7u0_4 : value p1203 p2301 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u1_4 : value p1203 p2301 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u2_4 : value p1203 p2301 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m6u3_4 : value p1203 p2301 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p1203 p2301 0 6 1 6 [3, 4] (by decide +kernel)
theorem p1203p2301q0n5d2m3u3_1_2 : value p1203 p2301 0 5 2 (.live [3, 1, 2] 3) = 35 := by
  refine node p1203 p2301 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 6), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n6d1m7u0_4 (join4 p1203p2301q0n6d1m7u1_4 (join4 p1203p2301q0n6d1m7u2_4 (join4 p1203p2301q0n6d1m6u3_4 (join4 p1203p2301q0n6d1m7u4 (join4 p1203p2301q0n6d1m7u5 doneSum4))))))
theorem p1203p2301q0n6d1m7u0_5 : value p1203 p2301 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u1_5 : value p1203 p2301 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m7u2_5 : value p1203 p2301 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1203p2301q0n6d1m6u3_5 : value p1203 p2301 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p1203 p2301 0 6 1 6 [3, 5] (by decide +kernel)
theorem p1203p2301q0n6d1m6u4_5 : value p1203 p2301 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p1203 p2301 0 6 1 6 [4, 5] (by decide +kernel)
theorem p1203p2301q0n5d2m3u4_1_2 : value p1203 p2301 0 5 2 (.live [4, 1, 2] 3) = 28 := by
  refine node p1203 p2301 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 6), (.live [4, 5] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n6d1m7u0_5 (join4 p1203p2301q0n6d1m7u1_5 (join4 p1203p2301q0n6d1m7u2_5 (join4 p1203p2301q0n6d1m6u3_5 (join4 p1203p2301q0n6d1m6u4_5 (join4 p1203p2301q0n6d1m7u5 doneSum4))))))
theorem p1203p2301q0n4d3m1u1_2 : value p1203 p2301 0 4 3 (.live [1, 2] 1) = 166 := by
  refine node p1203 p2301 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1, 2] 3), (.live [4, 1, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p2301q0n5d2m3u0_2 (join4 p1203p2301q0n5d2m3u1_2 (join4 p1203p2301q0n5d2m3u2_1_3 (join4 p1203p2301q0n5d2m3u3_1_2 (join4 p1203p2301q0n5d2m3u4_1_2 doneSum4)))))
theorem p1203p2301p1203q0r3 : (dpRun 4 p1203 p2301 p1203 3).1 = 166 := by
  exact low_end p1203 p2301 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1203p2301q0n4d3m1u1_2
theorem beatp1203p2301 :
    (dpRun 4 p1203 p3120 p1203 5).2 * (dpRun 4 p1203 p2301 p2301 3).2 <
    (dpRun 4 p1203 p3120 p3120 5).1 * (dpRun 4 p1203 p2301 p1203 3).1 := by
  exact strict p1203p3120p1203q1r5 p1203p2301p2301q1r3 p1203p3120p3120q0r5 p1203p2301p1203q0r3 (by decide)
theorem p1203p3012q1n4d3m1u3 : value p1203 p3012 1 4 3 (.live [3] 1) = 210 :=
  forced_value p1203 p3012 1 4 3 1 [3] (by decide +kernel)
theorem p1203p3012p3012q1r3 : (dpRun 4 p1203 p3012 p3012 3).2 = 210 := by
  exact high_end p1203 p3012 p3012 3 (u := [3]) (by decide) (by decide +kernel) p1203p3012q1n4d3m1u3
theorem p1203p3012q0n6d1m7u0_1_3 : value p1203 p3012 0 6 1 (.live [0, 1, 3] 7) = 4 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u1_0_3 : value p1203 p3012 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u2_0_3 : value p1203 p3012 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u3 : value p1203 p3012 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m6u4 : value p1203 p3012 0 6 1 (.live [4] 6) = 0 :=
  forced_value p1203 p3012 0 6 1 6 [4] (by decide +kernel)
theorem p1203p3012q0n6d1m6u5 : value p1203 p3012 0 6 1 (.live [5] 6) = 0 :=
  forced_value p1203 p3012 0 6 1 6 [5] (by decide +kernel)
theorem p1203p3012q0n5d2m3u0_2_3 : value p1203 p3012 0 5 2 (.live [0, 2, 3] 3) = 22 := by
  refine node p1203 p3012 (states := [(.live [0, 1, 3] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n6d1m7u0_1_3 (join4 p1203p3012q0n6d1m7u1_0_3 (join4 p1203p3012q0n6d1m7u2_0_3 (join4 p1203p3012q0n6d1m7u3 (join4 p1203p3012q0n6d1m6u4 (join4 p1203p3012q0n6d1m6u5 doneSum4))))))
theorem p1203p3012q0n6d1m7u0_2_3 : value p1203 p3012 0 6 1 (.live [0, 2, 3] 7) = 4 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u1_2_3 : value p1203 p3012 0 6 1 (.live [1, 2, 3] 7) = 4 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u2_1_3 : value p1203 p3012 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1203p3012q0n5d2m3u1_2_3 : value p1203 p3012 0 5 2 (.live [1, 2, 3] 3) = 21 := by
  refine node p1203 p3012 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1, 3] 7), (.live [3] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n6d1m7u0_2_3 (join4 p1203p3012q0n6d1m7u1_2_3 (join4 p1203p3012q0n6d1m7u2_1_3 (join4 p1203p3012q0n6d1m7u3 (join4 p1203p3012q0n6d1m6u4 (join4 p1203p3012q0n6d1m6u5 doneSum4))))))
theorem p1203p3012q0n6d1m7u0_3 : value p1203 p3012 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u1_3 : value p1203 p3012 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m6u2_3 : value p1203 p3012 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p1203 p3012 0 6 1 6 [2, 3] (by decide +kernel)
theorem p1203p3012q0n6d1m7u4 : value p1203 p3012 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u5 : value p1203 p3012 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n5d2m3u2_1_3 : value p1203 p3012 0 5 2 (.live [2, 1, 3] 3) = 35 := by
  refine node p1203 p3012 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n6d1m7u0_3 (join4 p1203p3012q0n6d1m7u1_3 (join4 p1203p3012q0n6d1m6u2_3 (join4 p1203p3012q0n6d1m7u3 (join4 p1203p3012q0n6d1m7u4 (join4 p1203p3012q0n6d1m7u5 doneSum4))))))
theorem p1203p3012q0n6d1m7u0_4 : value p1203 p3012 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u1_4 : value p1203 p3012 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u2_4 : value p1203 p3012 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u3_4 : value p1203 p3012 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n5d2m3u3 : value p1203 p3012 0 5 2 (.live [3] 3) = 42 := by
  refine node p1203 p3012 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n6d1m7u0_4 (join4 p1203p3012q0n6d1m7u1_4 (join4 p1203p3012q0n6d1m7u2_4 (join4 p1203p3012q0n6d1m7u3_4 (join4 p1203p3012q0n6d1m7u4 (join4 p1203p3012q0n6d1m7u5 doneSum4))))))
theorem p1203p3012q0n6d1m7u0_5 : value p1203 p3012 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u1_5 : value p1203 p3012 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u2_5 : value p1203 p3012 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u3_5 : value p1203 p3012 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n6d1m7u4_5 : value p1203 p3012 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3012q0n5d2m3u4 : value p1203 p3012 0 5 2 (.live [4] 3) = 42 := by
  refine node p1203 p3012 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n6d1m7u0_5 (join4 p1203p3012q0n6d1m7u1_5 (join4 p1203p3012q0n6d1m7u2_5 (join4 p1203p3012q0n6d1m7u3_5 (join4 p1203p3012q0n6d1m7u4_5 (join4 p1203p3012q0n6d1m7u5 doneSum4))))))
theorem p1203p3012q0n4d3m1u1_2 : value p1203 p3012 0 4 3 (.live [1, 2] 1) = 162 := by
  refine node p1203 p3012 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1, 3] 3), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p3012q0n5d2m3u0_2_3 (join4 p1203p3012q0n5d2m3u1_2_3 (join4 p1203p3012q0n5d2m3u2_1_3 (join4 p1203p3012q0n5d2m3u3 (join4 p1203p3012q0n5d2m3u4 doneSum4)))))
theorem p1203p3012p1203q0r3 : (dpRun 4 p1203 p3012 p1203 3).1 = 162 := by
  exact low_end p1203 p3012 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1203p3012q0n4d3m1u1_2
theorem beatp1203p3012 :
    (dpRun 4 p1203 p3120 p1203 5).2 * (dpRun 4 p1203 p3012 p3012 3).2 <
    (dpRun 4 p1203 p3120 p3120 5).1 * (dpRun 4 p1203 p3012 p1203 3).1 := by
  exact strict p1203p3120p1203q1r5 p1203p3012p3012q1r3 p1203p3120p3120q0r5 p1203p3012p1203q0r3 (by decide)
theorem p1203p3201q1n4d3m1u3 : value p1203 p3201 1 4 3 (.live [3] 1) = 210 :=
  forced_value p1203 p3201 1 4 3 1 [3] (by decide +kernel)
theorem p1203p3201p3201q1r3 : (dpRun 4 p1203 p3201 p3201 3).2 = 210 := by
  exact high_end p1203 p3201 p3201 3 (u := [3]) (by decide) (by decide +kernel) p1203p3201q1n4d3m1u3
theorem p1203p3201q0n6d1m7u0_1 : value p1203 p3201 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u1_0_3 : value p1203 p3201 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u2_0_3 : value p1203 p3201 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u3_0_2 : value p1203 p3201 0 6 1 (.live [3, 0, 2] 7) = 4 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u4_0_2 : value p1203 p3201 0 6 1 (.live [4, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u5_0_2 : value p1203 p3201 0 6 1 (.live [5, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1203p3201q0n5d2m3u0_2 : value p1203 p3201 0 5 2 (.live [0, 2] 3) = 33 := by
  refine node p1203 p3201 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n6d1m7u0_1 (join4 p1203p3201q0n6d1m7u1_0_3 (join4 p1203p3201q0n6d1m7u2_0_3 (join4 p1203p3201q0n6d1m7u3_0_2 (join4 p1203p3201q0n6d1m7u4_0_2 (join4 p1203p3201q0n6d1m7u5_0_2 doneSum4))))))
theorem p1203p3201q0n6d1m7u0_2 : value p1203 p3201 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u1_2 : value p1203 p3201 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u2_1_3 : value p1203 p3201 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u3_1_2 : value p1203 p3201 0 6 1 (.live [3, 1, 2] 7) = 4 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u4_1_2 : value p1203 p3201 0 6 1 (.live [4, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u5_1_2 : value p1203 p3201 0 6 1 (.live [5, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1203p3201q0n5d2m3u1_2 : value p1203 p3201 0 5 2 (.live [1, 2] 3) = 35 := by
  refine node p1203 p3201 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n6d1m7u0_2 (join4 p1203p3201q0n6d1m7u1_2 (join4 p1203p3201q0n6d1m7u2_1_3 (join4 p1203p3201q0n6d1m7u3_1_2 (join4 p1203p3201q0n6d1m7u4_1_2 (join4 p1203p3201q0n6d1m7u5_1_2 doneSum4))))))
theorem p1203p3201q0n6d1m7u0_3 : value p1203 p3201 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u1_3 : value p1203 p3201 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m6u2_3 : value p1203 p3201 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p1203 p3201 0 6 1 6 [2, 3] (by decide +kernel)
theorem p1203p3201q0n6d1m7u3 : value p1203 p3201 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u4 : value p1203 p3201 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u5 : value p1203 p3201 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n5d2m3u2_1_3 : value p1203 p3201 0 5 2 (.live [2, 1, 3] 3) = 35 := by
  refine node p1203 p3201 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n6d1m7u0_3 (join4 p1203p3201q0n6d1m7u1_3 (join4 p1203p3201q0n6d1m6u2_3 (join4 p1203p3201q0n6d1m7u3 (join4 p1203p3201q0n6d1m7u4 (join4 p1203p3201q0n6d1m7u5 doneSum4))))))
theorem p1203p3201q0n6d1m7u0_4 : value p1203 p3201 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u1_4 : value p1203 p3201 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u2_4 : value p1203 p3201 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u3_4 : value p1203 p3201 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m6u4 : value p1203 p3201 0 6 1 (.live [4] 6) = 0 :=
  forced_value p1203 p3201 0 6 1 6 [4] (by decide +kernel)
theorem p1203p3201q0n6d1m6u5 : value p1203 p3201 0 6 1 (.live [5] 6) = 0 :=
  forced_value p1203 p3201 0 6 1 6 [5] (by decide +kernel)
theorem p1203p3201q0n5d2m3u3_1_2 : value p1203 p3201 0 5 2 (.live [3, 1, 2] 3) = 28 := by
  refine node p1203 p3201 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n6d1m7u0_4 (join4 p1203p3201q0n6d1m7u1_4 (join4 p1203p3201q0n6d1m7u2_4 (join4 p1203p3201q0n6d1m7u3_4 (join4 p1203p3201q0n6d1m6u4 (join4 p1203p3201q0n6d1m6u5 doneSum4))))))
theorem p1203p3201q0n6d1m7u0_5 : value p1203 p3201 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u1_5 : value p1203 p3201 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u2_5 : value p1203 p3201 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u3_5 : value p1203 p3201 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n6d1m7u4_5 : value p1203 p3201 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1203p3201q0n5d2m3u4_1_2 : value p1203 p3201 0 5 2 (.live [4, 1, 2] 3) = 35 := by
  refine node p1203 p3201 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n6d1m7u0_5 (join4 p1203p3201q0n6d1m7u1_5 (join4 p1203p3201q0n6d1m7u2_5 (join4 p1203p3201q0n6d1m7u3_5 (join4 p1203p3201q0n6d1m7u4_5 (join4 p1203p3201q0n6d1m6u5 doneSum4))))))
theorem p1203p3201q0n4d3m1u1_2 : value p1203 p3201 0 4 3 (.live [1, 2] 1) = 166 := by
  refine node p1203 p3201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1, 2] 3), (.live [4, 1, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p3201q0n5d2m3u0_2 (join4 p1203p3201q0n5d2m3u1_2 (join4 p1203p3201q0n5d2m3u2_1_3 (join4 p1203p3201q0n5d2m3u3_1_2 (join4 p1203p3201q0n5d2m3u4_1_2 doneSum4)))))
theorem p1203p3201p1203q0r3 : (dpRun 4 p1203 p3201 p1203 3).1 = 166 := by
  exact low_end p1203 p3201 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1203p3201q0n4d3m1u1_2
theorem beatp1203p3201 :
    (dpRun 4 p1203 p3120 p1203 5).2 * (dpRun 4 p1203 p3201 p3201 3).2 <
    (dpRun 4 p1203 p3120 p3120 5).1 * (dpRun 4 p1203 p3201 p1203 3).1 := by
  exact strict p1203p3120p1203q1r5 p1203p3201p3201q1r3 p1203p3120p3120q0r5 p1203p3201p1203q0r3 (by decide)
#print axioms beatp1203p3201
end Races.Cert
