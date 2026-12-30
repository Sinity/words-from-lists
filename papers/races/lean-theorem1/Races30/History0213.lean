import Races30.History0213Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0213p1302q0n6d1m7u2 : value p0213 p1302 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u3 : value p0213 p1302 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u4 : value p0213 p1302 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u5 : value p0213 p1302 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n5d2m3u1_0_3 : value p0213 p1302 0 5 2 (.live [1, 0, 3] 3) = 35 := by
  refine node p0213 p1302 (states := [(.live [0, 2] 6), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n6d1m6u0_2 (join4 p0213p1302q0n6d1m7u1_2 (join4 p0213p1302q0n6d1m7u2 (join4 p0213p1302q0n6d1m7u3 (join4 p0213p1302q0n6d1m7u4 (join4 p0213p1302q0n6d1m7u5 doneSum4))))))
theorem p0213p1302q0n6d1m6u0_3 : value p0213 p1302 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [0, 3] (by decide +kernel)
theorem p0213p1302q0n6d1m7u1_3 : value p0213 p1302 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u2_3 : value p0213 p1302 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n5d2m3u2_0_3 : value p0213 p1302 0 5 2 (.live [2, 0, 3] 3) = 35 := by
  refine node p0213 p1302 (states := [(.live [0, 3] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n6d1m6u0_3 (join4 p0213p1302q0n6d1m7u1_3 (join4 p0213p1302q0n6d1m7u2_3 (join4 p0213p1302q0n6d1m7u3 (join4 p0213p1302q0n6d1m7u4 (join4 p0213p1302q0n6d1m7u5 doneSum4))))))
theorem p0213p1302q0n6d1m7u0_4 : value p0213 p1302 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m6u1_4 : value p0213 p1302 0 6 1 (.live [1, 4] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [1, 4] (by decide +kernel)
theorem p0213p1302q0n6d1m6u2_4 : value p0213 p1302 0 6 1 (.live [2, 4] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [2, 4] (by decide +kernel)
theorem p0213p1302q0n6d1m7u3_4 : value p0213 p1302 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n5d2m3u3_0_2 : value p0213 p1302 0 5 2 (.live [3, 0, 2] 3) = 28 := by
  refine node p0213 p1302 (states := [(.live [0, 4] 7), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n6d1m7u0_4 (join4 p0213p1302q0n6d1m6u1_4 (join4 p0213p1302q0n6d1m6u2_4 (join4 p0213p1302q0n6d1m7u3_4 (join4 p0213p1302q0n6d1m7u4 (join4 p0213p1302q0n6d1m7u5 doneSum4))))))
theorem p0213p1302q0n6d1m7u0_5 : value p0213 p1302 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m6u1_5 : value p0213 p1302 0 6 1 (.live [1, 5] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [1, 5] (by decide +kernel)
theorem p0213p1302q0n6d1m6u2_5 : value p0213 p1302 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p0213 p1302 0 6 1 6 [2, 5] (by decide +kernel)
theorem p0213p1302q0n6d1m7u3_5 : value p0213 p1302 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n6d1m7u4_5 : value p0213 p1302 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0213p1302q0n5d2m3u4_0_2 : value p0213 p1302 0 5 2 (.live [4, 0, 2] 3) = 28 := by
  refine node p0213 p1302 (states := [(.live [0, 5] 7), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n6d1m7u0_5 (join4 p0213p1302q0n6d1m6u1_5 (join4 p0213p1302q0n6d1m6u2_5 (join4 p0213p1302q0n6d1m7u3_5 (join4 p0213p1302q0n6d1m7u4_5 (join4 p0213p1302q0n6d1m7u5 doneSum4))))))
theorem p0213p1302q0n4d3m1u0_2 : value p0213 p1302 0 4 3 (.live [0, 2] 1) = 163 := by
  refine node p0213 p1302 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0, 2] 3), (.live [4, 0, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p1302q0n5d2m3u0_1 (join4 p0213p1302q0n5d2m3u1_0_3 (join4 p0213p1302q0n5d2m3u2_0_3 (join4 p0213p1302q0n5d2m3u3_0_2 (join4 p0213p1302q0n5d2m3u4_0_2 doneSum4)))))
theorem p0213p1302p0213q0r3 : (dpRun 4 p0213 p1302 p0213 3).1 = 163 := by
  exact low_end p0213 p1302 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p0213p1302q0n4d3m1u0_2
theorem beatp0213p1302 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p1302 p1302 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p1302 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p1302p1302q1r3 p0213p3021p3021q0r5 p0213p1302p0213q0r3 (by decide)
theorem p0213p2031q1n4d3m1u2_0_3 : value p0213 p2031 1 4 3 (.live [2, 0, 3] 1) = 210 :=
  forced_value p0213 p2031 1 4 3 1 [2, 0, 3] (by decide +kernel)
theorem p0213p2031p2031q1r3 : (dpRun 4 p0213 p2031 p2031 3).2 = 210 := by
  exact high_end p0213 p2031 p2031 3 (u := [2, 0, 3]) (by decide) (by decide +kernel) p0213p2031q1n4d3m1u2_0_3
theorem p0213p2031q0n6d1m7u0_1 : value p0213 p2031 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u1_0_2 : value p0213 p2031 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u2_0 : value p0213 p2031 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u3_0 : value p0213 p2031 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u4_0 : value p0213 p2031 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u5_0 : value p0213 p2031 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n5d2m3u0_1 : value p0213 p2031 0 5 2 (.live [0, 1] 3) = 41 := by
  refine node p0213 p2031 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2031q0n6d1m7u0_1 (join4 p0213p2031q0n6d1m7u1_0_2 (join4 p0213p2031q0n6d1m7u2_0 (join4 p0213p2031q0n6d1m7u3_0 (join4 p0213p2031q0n6d1m7u4_0 (join4 p0213p2031q0n6d1m7u5_0 doneSum4))))))
theorem p0213p2031q0n6d1m6u0_2_1 : value p0213 p2031 0 6 1 (.live [0, 2, 1] 6) = 0 :=
  forced_value p0213 p2031 0 6 1 6 [0, 2, 1] (by decide +kernel)
theorem p0213p2031q0n6d1m7u1_2 : value p0213 p2031 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u2_1 : value p0213 p2031 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u3_1 : value p0213 p2031 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u4_1 : value p0213 p2031 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u5_1 : value p0213 p2031 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n5d2m3u1_0_3 : value p0213 p2031 0 5 2 (.live [1, 0, 3] 3) = 35 := by
  refine node p0213 p2031 (states := [(.live [0, 2, 1] 6), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2031q0n6d1m6u0_2_1 (join4 p0213p2031q0n6d1m7u1_2 (join4 p0213p2031q0n6d1m7u2_1 (join4 p0213p2031q0n6d1m7u3_1 (join4 p0213p2031q0n6d1m7u4_1 (join4 p0213p2031q0n6d1m7u5_1 doneSum4))))))
theorem p0213p2031q0n5d2m2u2_0_3 : value p0213 p2031 0 5 2 (.live [2, 0, 3] 2) = 0 :=
  forced_value p0213 p2031 0 5 2 2 [2, 0, 3] (by decide +kernel)
theorem p0213p2031q0n6d1m7u0_4_1 : value p0213 p2031 0 6 1 (.live [0, 4, 1] 7) = 4 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u1_4 : value p0213 p2031 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u2_4 : value p0213 p2031 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u3_4 : value p0213 p2031 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u4_3 : value p0213 p2031 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u5_3 : value p0213 p2031 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n5d2m3u3_0 : value p0213 p2031 0 5 2 (.live [3, 0] 3) = 39 := by
  refine node p0213 p2031 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2031q0n6d1m7u0_4_1 (join4 p0213p2031q0n6d1m7u1_4 (join4 p0213p2031q0n6d1m7u2_4 (join4 p0213p2031q0n6d1m7u3_4 (join4 p0213p2031q0n6d1m7u4_3 (join4 p0213p2031q0n6d1m7u5_3 doneSum4))))))
theorem p0213p2031q0n6d1m7u0_5_1 : value p0213 p2031 0 6 1 (.live [0, 5, 1] 7) = 3 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u1_5 : value p0213 p2031 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u2_5 : value p0213 p2031 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u3_5 : value p0213 p2031 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u4_5 : value p0213 p2031 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n6d1m7u5_4 : value p0213 p2031 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2031q0n5d2m3u4_0 : value p0213 p2031 0 5 2 (.live [4, 0] 3) = 38 := by
  refine node p0213 p2031 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2031q0n6d1m7u0_5_1 (join4 p0213p2031q0n6d1m7u1_5 (join4 p0213p2031q0n6d1m7u2_5 (join4 p0213p2031q0n6d1m7u3_5 (join4 p0213p2031q0n6d1m7u4_5 (join4 p0213p2031q0n6d1m7u5_4 doneSum4))))))
theorem p0213p2031q0n4d3m1u0_2_1 : value p0213 p2031 0 4 3 (.live [0, 2, 1] 1) = 153 := by
  refine node p0213 p2031 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 2), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p2031q0n5d2m3u0_1 (join4 p0213p2031q0n5d2m3u1_0_3 (join4 p0213p2031q0n5d2m2u2_0_3 (join4 p0213p2031q0n5d2m3u3_0 (join4 p0213p2031q0n5d2m3u4_0 doneSum4)))))
theorem p0213p2031p0213q0r3 : (dpRun 4 p0213 p2031 p0213 3).1 = 153 := by
  exact low_end p0213 p2031 p0213 3 (u := [0, 2, 1]) (by decide) (by decide +kernel) p0213p2031q0n4d3m1u0_2_1
theorem beatp0213p2031 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p2031 p2031 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p2031 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p2031p2031q1r3 p0213p3021p3021q0r5 p0213p2031p0213q0r3 (by decide)
theorem p0213p2301q1n4d3m1u2_3 : value p0213 p2301 1 4 3 (.live [2, 3] 1) = 210 :=
  forced_value p0213 p2301 1 4 3 1 [2, 3] (by decide +kernel)
theorem p0213p2301p2301q1r3 : (dpRun 4 p0213 p2301 p2301 3).2 = 210 := by
  exact high_end p0213 p2301 p2301 3 (u := [2, 3]) (by decide) (by decide +kernel) p0213p2301q1n4d3m1u2_3
theorem p0213p2301q0n6d1m7u0_1 : value p0213 p2301 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u1_0_2 : value p0213 p2301 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u2_0_1 : value p0213 p2301 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u3_0_1 : value p0213 p2301 0 6 1 (.live [3, 0, 1] 7) = 5 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u4_0_1 : value p0213 p2301 0 6 1 (.live [4, 0, 1] 7) = 4 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u5_0_1 : value p0213 p2301 0 6 1 (.live [5, 0, 1] 7) = 3 := by
  decide +kernel
theorem p0213p2301q0n5d2m3u0_1 : value p0213 p2301 0 5 2 (.live [0, 1] 3) = 31 := by
  refine node p0213 p2301 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n6d1m7u0_1 (join4 p0213p2301q0n6d1m7u1_0_2 (join4 p0213p2301q0n6d1m7u2_0_1 (join4 p0213p2301q0n6d1m7u3_0_1 (join4 p0213p2301q0n6d1m7u4_0_1 (join4 p0213p2301q0n6d1m7u5_0_1 doneSum4))))))
theorem p0213p2301q0n6d1m6u0_2 : value p0213 p2301 0 6 1 (.live [0, 2] 6) = 0 :=
  forced_value p0213 p2301 0 6 1 6 [0, 2] (by decide +kernel)
theorem p0213p2301q0n6d1m7u1_2 : value p0213 p2301 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u2 : value p0213 p2301 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u3 : value p0213 p2301 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u4 : value p0213 p2301 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u5 : value p0213 p2301 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n5d2m3u1_0_3 : value p0213 p2301 0 5 2 (.live [1, 0, 3] 3) = 35 := by
  refine node p0213 p2301 (states := [(.live [0, 2] 6), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n6d1m6u0_2 (join4 p0213p2301q0n6d1m7u1_2 (join4 p0213p2301q0n6d1m7u2 (join4 p0213p2301q0n6d1m7u3 (join4 p0213p2301q0n6d1m7u4 (join4 p0213p2301q0n6d1m7u5 doneSum4))))))
theorem p0213p2301q0n6d1m6u0_3 : value p0213 p2301 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p0213 p2301 0 6 1 6 [0, 3] (by decide +kernel)
theorem p0213p2301q0n6d1m7u1_3 : value p0213 p2301 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u2_3 : value p0213 p2301 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n5d2m3u2_0_3 : value p0213 p2301 0 5 2 (.live [2, 0, 3] 3) = 35 := by
  refine node p0213 p2301 (states := [(.live [0, 3] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n6d1m6u0_3 (join4 p0213p2301q0n6d1m7u1_3 (join4 p0213p2301q0n6d1m7u2_3 (join4 p0213p2301q0n6d1m7u3 (join4 p0213p2301q0n6d1m7u4 (join4 p0213p2301q0n6d1m7u5 doneSum4))))))
theorem p0213p2301q0n6d1m7u0_4 : value p0213 p2301 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u1_4 : value p0213 p2301 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u2_4 : value p0213 p2301 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m6u3_4 : value p0213 p2301 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p0213 p2301 0 6 1 6 [3, 4] (by decide +kernel)
theorem p0213p2301q0n5d2m3u3_0_2 : value p0213 p2301 0 5 2 (.live [3, 0, 2] 3) = 35 := by
  refine node p0213 p2301 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 6), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n6d1m7u0_4 (join4 p0213p2301q0n6d1m7u1_4 (join4 p0213p2301q0n6d1m7u2_4 (join4 p0213p2301q0n6d1m6u3_4 (join4 p0213p2301q0n6d1m7u4 (join4 p0213p2301q0n6d1m7u5 doneSum4))))))
theorem p0213p2301q0n6d1m7u0_5 : value p0213 p2301 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u1_5 : value p0213 p2301 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m7u2_5 : value p0213 p2301 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0213p2301q0n6d1m6u3_5 : value p0213 p2301 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p0213 p2301 0 6 1 6 [3, 5] (by decide +kernel)
theorem p0213p2301q0n6d1m6u4_5 : value p0213 p2301 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p0213 p2301 0 6 1 6 [4, 5] (by decide +kernel)
theorem p0213p2301q0n5d2m3u4_0_2 : value p0213 p2301 0 5 2 (.live [4, 0, 2] 3) = 28 := by
  refine node p0213 p2301 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 6), (.live [4, 5] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n6d1m7u0_5 (join4 p0213p2301q0n6d1m7u1_5 (join4 p0213p2301q0n6d1m7u2_5 (join4 p0213p2301q0n6d1m6u3_5 (join4 p0213p2301q0n6d1m6u4_5 (join4 p0213p2301q0n6d1m7u5 doneSum4))))))
theorem p0213p2301q0n4d3m1u0_2 : value p0213 p2301 0 4 3 (.live [0, 2] 1) = 164 := by
  refine node p0213 p2301 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0, 2] 3), (.live [4, 0, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p2301q0n5d2m3u0_1 (join4 p0213p2301q0n5d2m3u1_0_3 (join4 p0213p2301q0n5d2m3u2_0_3 (join4 p0213p2301q0n5d2m3u3_0_2 (join4 p0213p2301q0n5d2m3u4_0_2 doneSum4)))))
theorem p0213p2301p0213q0r3 : (dpRun 4 p0213 p2301 p0213 3).1 = 164 := by
  exact low_end p0213 p2301 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p0213p2301q0n4d3m1u0_2
theorem beatp0213p2301 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p2301 p2301 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p2301 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p2301p2301q1r3 p0213p3021p3021q0r5 p0213p2301p0213q0r3 (by decide)
theorem p0213p3102q1n4d3m1u3 : value p0213 p3102 1 4 3 (.live [3] 1) = 210 :=
  forced_value p0213 p3102 1 4 3 1 [3] (by decide +kernel)
theorem p0213p3102p3102q1r3 : (dpRun 4 p0213 p3102 p3102 3).2 = 210 := by
  exact high_end p0213 p3102 p3102 3 (u := [3]) (by decide) (by decide +kernel) p0213p3102q1n4d3m1u3
theorem p0213p3102q0n6d1m7u0_1 : value p0213 p3102 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u1_0_2 : value p0213 p3102 0 6 1 (.live [1, 0, 2] 7) = 2 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u2 : value p0213 p3102 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u3 : value p0213 p3102 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u4 : value p0213 p3102 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u5 : value p0213 p3102 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n5d2m3u0_1 : value p0213 p3102 0 5 2 (.live [0, 1] 3) = 37 := by
  refine node p0213 p3102 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n6d1m7u0_1 (join4 p0213p3102q0n6d1m7u1_0_2 (join4 p0213p3102q0n6d1m7u2 (join4 p0213p3102q0n6d1m7u3 (join4 p0213p3102q0n6d1m7u4 (join4 p0213p3102q0n6d1m7u5 doneSum4))))))
theorem p0213p3102q0n6d1m6u0_2 : value p0213 p3102 0 6 1 (.live [0, 2] 6) = 0 :=
  forced_value p0213 p3102 0 6 1 6 [0, 2] (by decide +kernel)
theorem p0213p3102q0n6d1m7u1_2 : value p0213 p3102 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m6u4 : value p0213 p3102 0 6 1 (.live [4] 6) = 0 :=
  forced_value p0213 p3102 0 6 1 6 [4] (by decide +kernel)
theorem p0213p3102q0n6d1m6u5 : value p0213 p3102 0 6 1 (.live [5] 6) = 0 :=
  forced_value p0213 p3102 0 6 1 6 [5] (by decide +kernel)
theorem p0213p3102q0n5d2m3u1_0_3 : value p0213 p3102 0 5 2 (.live [1, 0, 3] 3) = 21 := by
  refine node p0213 p3102 (states := [(.live [0, 2] 6), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n6d1m6u0_2 (join4 p0213p3102q0n6d1m7u1_2 (join4 p0213p3102q0n6d1m7u2 (join4 p0213p3102q0n6d1m7u3 (join4 p0213p3102q0n6d1m6u4 (join4 p0213p3102q0n6d1m6u5 doneSum4))))))
theorem p0213p3102q0n6d1m6u0_3 : value p0213 p3102 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p0213 p3102 0 6 1 6 [0, 3] (by decide +kernel)
theorem p0213p3102q0n6d1m7u1_3 : value p0213 p3102 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u2_3 : value p0213 p3102 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n5d2m3u2_0_3 : value p0213 p3102 0 5 2 (.live [2, 0, 3] 3) = 21 := by
  refine node p0213 p3102 (states := [(.live [0, 3] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n6d1m6u0_3 (join4 p0213p3102q0n6d1m7u1_3 (join4 p0213p3102q0n6d1m7u2_3 (join4 p0213p3102q0n6d1m7u3 (join4 p0213p3102q0n6d1m6u4 (join4 p0213p3102q0n6d1m6u5 doneSum4))))))
theorem p0213p3102q0n6d1m7u0_4 : value p0213 p3102 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u1_4 : value p0213 p3102 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u2_4 : value p0213 p3102 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u3_4 : value p0213 p3102 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n5d2m3u3 : value p0213 p3102 0 5 2 (.live [3] 3) = 42 := by
  refine node p0213 p3102 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n6d1m7u0_4 (join4 p0213p3102q0n6d1m7u1_4 (join4 p0213p3102q0n6d1m7u2_4 (join4 p0213p3102q0n6d1m7u3_4 (join4 p0213p3102q0n6d1m7u4 (join4 p0213p3102q0n6d1m7u5 doneSum4))))))
theorem p0213p3102q0n6d1m7u0_5 : value p0213 p3102 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u1_5 : value p0213 p3102 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u2_5 : value p0213 p3102 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u3_5 : value p0213 p3102 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n6d1m7u4_5 : value p0213 p3102 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3102q0n5d2m3u4 : value p0213 p3102 0 5 2 (.live [4] 3) = 42 := by
  refine node p0213 p3102 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n6d1m7u0_5 (join4 p0213p3102q0n6d1m7u1_5 (join4 p0213p3102q0n6d1m7u2_5 (join4 p0213p3102q0n6d1m7u3_5 (join4 p0213p3102q0n6d1m7u4_5 (join4 p0213p3102q0n6d1m7u5 doneSum4))))))
theorem p0213p3102q0n4d3m1u0_2 : value p0213 p3102 0 4 3 (.live [0, 2] 1) = 163 := by
  refine node p0213 p3102 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p3102q0n5d2m3u0_1 (join4 p0213p3102q0n5d2m3u1_0_3 (join4 p0213p3102q0n5d2m3u2_0_3 (join4 p0213p3102q0n5d2m3u3 (join4 p0213p3102q0n5d2m3u4 doneSum4)))))
theorem p0213p3102p0213q0r3 : (dpRun 4 p0213 p3102 p0213 3).1 = 163 := by
  exact low_end p0213 p3102 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p0213p3102q0n4d3m1u0_2
theorem beatp0213p3102 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p3102 p3102 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p3102 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p3102p3102q1r3 p0213p3021p3021q0r5 p0213p3102p0213q0r3 (by decide)
theorem p0213p3201q1n4d3m1u3 : value p0213 p3201 1 4 3 (.live [3] 1) = 210 :=
  forced_value p0213 p3201 1 4 3 1 [3] (by decide +kernel)
theorem p0213p3201p3201q1r3 : (dpRun 4 p0213 p3201 p3201 3).2 = 210 := by
  exact high_end p0213 p3201 p3201 3 (u := [3]) (by decide) (by decide +kernel) p0213p3201q1n4d3m1u3
theorem p0213p3201q0n6d1m7u0_1 : value p0213 p3201 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u1_0_2 : value p0213 p3201 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u2_0_1 : value p0213 p3201 0 6 1 (.live [2, 0, 1] 7) = 3 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u3_0_1 : value p0213 p3201 0 6 1 (.live [3, 0, 1] 7) = 4 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u4_0_1 : value p0213 p3201 0 6 1 (.live [4, 0, 1] 7) = 5 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u5_0_1 : value p0213 p3201 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0213p3201q0n5d2m3u0_1 : value p0213 p3201 0 5 2 (.live [0, 1] 3) = 31 := by
  refine node p0213 p3201 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n6d1m7u0_1 (join4 p0213p3201q0n6d1m7u1_0_2 (join4 p0213p3201q0n6d1m7u2_0_1 (join4 p0213p3201q0n6d1m7u3_0_1 (join4 p0213p3201q0n6d1m7u4_0_1 (join4 p0213p3201q0n6d1m7u5_0_1 doneSum4))))))
theorem p0213p3201q0n6d1m6u0_2 : value p0213 p3201 0 6 1 (.live [0, 2] 6) = 0 :=
  forced_value p0213 p3201 0 6 1 6 [0, 2] (by decide +kernel)
theorem p0213p3201q0n6d1m7u1_2 : value p0213 p3201 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u2 : value p0213 p3201 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u3 : value p0213 p3201 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u4 : value p0213 p3201 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u5 : value p0213 p3201 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n5d2m3u1_0_3 : value p0213 p3201 0 5 2 (.live [1, 0, 3] 3) = 35 := by
  refine node p0213 p3201 (states := [(.live [0, 2] 6), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n6d1m6u0_2 (join4 p0213p3201q0n6d1m7u1_2 (join4 p0213p3201q0n6d1m7u2 (join4 p0213p3201q0n6d1m7u3 (join4 p0213p3201q0n6d1m7u4 (join4 p0213p3201q0n6d1m7u5 doneSum4))))))
theorem p0213p3201q0n6d1m6u0_3 : value p0213 p3201 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p0213 p3201 0 6 1 6 [0, 3] (by decide +kernel)
theorem p0213p3201q0n6d1m7u1_3 : value p0213 p3201 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u2_3 : value p0213 p3201 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n5d2m3u2_0_3 : value p0213 p3201 0 5 2 (.live [2, 0, 3] 3) = 35 := by
  refine node p0213 p3201 (states := [(.live [0, 3] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n6d1m6u0_3 (join4 p0213p3201q0n6d1m7u1_3 (join4 p0213p3201q0n6d1m7u2_3 (join4 p0213p3201q0n6d1m7u3 (join4 p0213p3201q0n6d1m7u4 (join4 p0213p3201q0n6d1m7u5 doneSum4))))))
theorem p0213p3201q0n6d1m7u0_4 : value p0213 p3201 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u1_4 : value p0213 p3201 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u2_4 : value p0213 p3201 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u3_4 : value p0213 p3201 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m6u4 : value p0213 p3201 0 6 1 (.live [4] 6) = 0 :=
  forced_value p0213 p3201 0 6 1 6 [4] (by decide +kernel)
theorem p0213p3201q0n6d1m6u5 : value p0213 p3201 0 6 1 (.live [5] 6) = 0 :=
  forced_value p0213 p3201 0 6 1 6 [5] (by decide +kernel)
theorem p0213p3201q0n5d2m3u3_0_2 : value p0213 p3201 0 5 2 (.live [3, 0, 2] 3) = 28 := by
  refine node p0213 p3201 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n6d1m7u0_4 (join4 p0213p3201q0n6d1m7u1_4 (join4 p0213p3201q0n6d1m7u2_4 (join4 p0213p3201q0n6d1m7u3_4 (join4 p0213p3201q0n6d1m6u4 (join4 p0213p3201q0n6d1m6u5 doneSum4))))))
theorem p0213p3201q0n6d1m7u0_5 : value p0213 p3201 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u1_5 : value p0213 p3201 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u2_5 : value p0213 p3201 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u3_5 : value p0213 p3201 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n6d1m7u4_5 : value p0213 p3201 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0213p3201q0n5d2m3u4_0_2 : value p0213 p3201 0 5 2 (.live [4, 0, 2] 3) = 35 := by
  refine node p0213 p3201 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n6d1m7u0_5 (join4 p0213p3201q0n6d1m7u1_5 (join4 p0213p3201q0n6d1m7u2_5 (join4 p0213p3201q0n6d1m7u3_5 (join4 p0213p3201q0n6d1m7u4_5 (join4 p0213p3201q0n6d1m6u5 doneSum4))))))
theorem p0213p3201q0n4d3m1u0_2 : value p0213 p3201 0 4 3 (.live [0, 2] 1) = 164 := by
  refine node p0213 p3201 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0, 2] 3), (.live [4, 0, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p0213p3201q0n5d2m3u0_1 (join4 p0213p3201q0n5d2m3u1_0_3 (join4 p0213p3201q0n5d2m3u2_0_3 (join4 p0213p3201q0n5d2m3u3_0_2 (join4 p0213p3201q0n5d2m3u4_0_2 doneSum4)))))
theorem p0213p3201p0213q0r3 : (dpRun 4 p0213 p3201 p0213 3).1 = 164 := by
  exact low_end p0213 p3201 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p0213p3201q0n4d3m1u0_2
theorem beatp0213p3201 :
    (dpRun 4 p0213 p3021 p0213 5).2 * (dpRun 4 p0213 p3201 p3201 3).2 <
    (dpRun 4 p0213 p3021 p3021 5).1 * (dpRun 4 p0213 p3201 p0213 3).1 := by
  exact strict p0213p3021p0213q1r5 p0213p3201p3201q1r3 p0213p3021p3021q0r5 p0213p3201p0213q0r3 (by decide)
#print axioms beatp0213p3201
end Races.Cert
