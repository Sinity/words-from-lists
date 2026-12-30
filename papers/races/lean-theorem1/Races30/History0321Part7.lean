import Races30.History0321Part6
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1302q0n6d1m7u1_0 : value p0321 p1302 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u2_0_1 : value p0321 p1302 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u3_0_1 : value p0321 p1302 0 6 1 (.live [3, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u4_0_1 : value p0321 p1302 0 6 1 (.live [4, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u5_0_1 : value p0321 p1302 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n5d2m3u0_1 : value p0321 p1302 0 5 2 (.live [0, 1] 3) = 38 := by
  refine node p0321 p1302 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n6d1m7u0_1 (join4 p0321p1302q0n6d1m7u1_0 (join4 p0321p1302q0n6d1m7u2_0_1 (join4 p0321p1302q0n6d1m7u3_0_1 (join4 p0321p1302q0n6d1m7u4_0_1 (join4 p0321p1302q0n6d1m7u5_0_1 doneSum4))))))
theorem p0321p1302q0n6d1m7u0_2 : value p0321 p1302 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u1_2 : value p0321 p1302 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u2_1_0 : value p0321 p1302 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u3_1_0 : value p0321 p1302 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u4_1_0 : value p0321 p1302 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u5_1_0 : value p0321 p1302 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n5d2m3u1_0 : value p0321 p1302 0 5 2 (.live [1, 0] 3) = 38 := by
  refine node p0321 p1302 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n6d1m7u0_2 (join4 p0321p1302q0n6d1m7u1_2 (join4 p0321p1302q0n6d1m7u2_1_0 (join4 p0321p1302q0n6d1m7u3_1_0 (join4 p0321p1302q0n6d1m7u4_1_0 (join4 p0321p1302q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p1302q0n6d1m7u0_3 : value p0321 p1302 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u1_3 : value p0321 p1302 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u2_3 : value p0321 p1302 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u3_2_0 : value p0321 p1302 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u4_2_0 : value p0321 p1302 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u5_2_0 : value p0321 p1302 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n5d2m3u2_0 : value p0321 p1302 0 5 2 (.live [2, 0] 3) = 39 := by
  refine node p0321 p1302 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n6d1m7u0_3 (join4 p0321p1302q0n6d1m7u1_3 (join4 p0321p1302q0n6d1m7u2_3 (join4 p0321p1302q0n6d1m7u3_2_0 (join4 p0321p1302q0n6d1m7u4_2_0 (join4 p0321p1302q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p1302q0n6d1m7u0_4 : value p0321 p1302 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u1_4 : value p0321 p1302 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u2_4 : value p0321 p1302 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u3_4 : value p0321 p1302 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u4_3_0 : value p0321 p1302 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u5_3_0 : value p0321 p1302 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n5d2m3u3_0 : value p0321 p1302 0 5 2 (.live [3, 0] 3) = 40 := by
  refine node p0321 p1302 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n6d1m7u0_4 (join4 p0321p1302q0n6d1m7u1_4 (join4 p0321p1302q0n6d1m7u2_4 (join4 p0321p1302q0n6d1m7u3_4 (join4 p0321p1302q0n6d1m7u4_3_0 (join4 p0321p1302q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p1302q0n6d1m7u0_5 : value p0321 p1302 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m6u1_5 : value p0321 p1302 0 6 1 (.live [1, 5] 6) = 0 :=
  forced_value p0321 p1302 0 6 1 6 [1, 5] (by decide +kernel)
theorem p0321p1302q0n6d1m6u2_5 : value p0321 p1302 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p0321 p1302 0 6 1 6 [2, 5] (by decide +kernel)
theorem p0321p1302q0n6d1m6u3_5 : value p0321 p1302 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p0321 p1302 0 6 1 6 [3, 5] (by decide +kernel)
theorem p0321p1302q0n6d1m7u4_5 : value p0321 p1302 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0321p1302q0n6d1m7u5_4_0 : value p0321 p1302 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p1302q0n5d2m3u4_0_3 : value p0321 p1302 0 5 2 (.live [4, 0, 3] 3) = 20 := by
  refine node p0321 p1302 (states := [(.live [0, 5] 7), (.live [1, 5] 6), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n6d1m7u0_5 (join4 p0321p1302q0n6d1m6u1_5 (join4 p0321p1302q0n6d1m6u2_5 (join4 p0321p1302q0n6d1m6u3_5 (join4 p0321p1302q0n6d1m7u4_5 (join4 p0321p1302q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p1302q0n4d3m1u0_3 : value p0321 p1302 0 4 3 (.live [0, 3] 1) = 175 := by
  refine node p0321 p1302 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1302q0n5d2m3u0_1 (join4 p0321p1302q0n5d2m3u1_0 (join4 p0321p1302q0n5d2m3u2_0 (join4 p0321p1302q0n5d2m3u3_0 (join4 p0321p1302q0n5d2m3u4_0_3 doneSum4)))))
theorem p0321p1302p0321q0r3 : (dpRun 4 p0321 p1302 p0321 3).1 = 175 := by
  exact low_end p0321 p1302 p0321 3 (u := [0, 3]) (by decide) (by decide +kernel) p0321p1302q0n4d3m1u0_3
theorem beatp0321p1302 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p1302 p1302 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p1302 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p1302p1302q1r3 p0321p1032p1032q0r7 p0321p1302p0321q0r3 (by decide)
theorem p0321p1320q1n4d3m1u1 : value p0321 p1320 1 4 3 (.live [1] 1) = 210 :=
  forced_value p0321 p1320 1 4 3 1 [1] (by decide +kernel)
theorem p0321p1320p1320q1r3 : (dpRun 4 p0321 p1320 p1320 3).2 = 210 := by
  exact high_end p0321 p1320 p1320 3 (u := [1]) (by decide) (by decide +kernel) p0321p1320q1n4d3m1u1
theorem p0321p1320q0n6d1m7u0 : value p0321 p1320 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u1_0 : value p0321 p1320 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u2_0 : value p0321 p1320 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u3_0 : value p0321 p1320 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u4_0 : value p0321 p1320 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u5_0 : value p0321 p1320 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n5d2m3u0 : value p0321 p1320 0 5 2 (.live [0] 3) = 42 := by
  refine node p0321 p1320 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n6d1m7u0 (join4 p0321p1320q0n6d1m7u1_0 (join4 p0321p1320q0n6d1m7u2_0 (join4 p0321p1320q0n6d1m7u3_0 (join4 p0321p1320q0n6d1m7u4_0 (join4 p0321p1320q0n6d1m7u5_0 doneSum4))))))
theorem p0321p1320q0n6d1m7u1 : value p0321 p1320 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u2_1_0 : value p0321 p1320 0 6 1 (.live [2, 1, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u3_1_0 : value p0321 p1320 0 6 1 (.live [3, 1, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u4_1_0 : value p0321 p1320 0 6 1 (.live [4, 1, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u5_1_0 : value p0321 p1320 0 6 1 (.live [5, 1, 0] 7) = 5 := by
  decide +kernel
theorem p0321p1320q0n5d2m3u1_0 : value p0321 p1320 0 5 2 (.live [1, 0] 3) = 34 := by
  refine node p0321 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n6d1m7u0 (join4 p0321p1320q0n6d1m7u1 (join4 p0321p1320q0n6d1m7u2_1_0 (join4 p0321p1320q0n6d1m7u3_1_0 (join4 p0321p1320q0n6d1m7u4_1_0 (join4 p0321p1320q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p1320q0n6d1m7u2 : value p0321 p1320 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u3_2_0 : value p0321 p1320 0 6 1 (.live [3, 2, 0] 7) = 4 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u4_2_0 : value p0321 p1320 0 6 1 (.live [4, 2, 0] 7) = 4 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u5_2_0 : value p0321 p1320 0 6 1 (.live [5, 2, 0] 7) = 4 := by
  decide +kernel
theorem p0321p1320q0n5d2m3u2_0 : value p0321 p1320 0 5 2 (.live [2, 0] 3) = 33 := by
  refine node p0321 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n6d1m7u0 (join4 p0321p1320q0n6d1m7u1 (join4 p0321p1320q0n6d1m7u2 (join4 p0321p1320q0n6d1m7u3_2_0 (join4 p0321p1320q0n6d1m7u4_2_0 (join4 p0321p1320q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p1320q0n6d1m7u3 : value p0321 p1320 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u4_3_0 : value p0321 p1320 0 6 1 (.live [4, 3, 0] 7) = 3 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u5_3_0 : value p0321 p1320 0 6 1 (.live [5, 3, 0] 7) = 3 := by
  decide +kernel
theorem p0321p1320q0n5d2m3u3_0 : value p0321 p1320 0 5 2 (.live [3, 0] 3) = 34 := by
  refine node p0321 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n6d1m7u0 (join4 p0321p1320q0n6d1m7u1 (join4 p0321p1320q0n6d1m7u2 (join4 p0321p1320q0n6d1m7u3 (join4 p0321p1320q0n6d1m7u4_3_0 (join4 p0321p1320q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p1320q0n6d1m7u4 : value p0321 p1320 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0321p1320q0n6d1m7u5_4_0 : value p0321 p1320 0 6 1 (.live [5, 4, 0] 7) = 2 := by
  decide +kernel
theorem p0321p1320q0n5d2m3u4_0 : value p0321 p1320 0 5 2 (.live [4, 0] 3) = 37 := by
  refine node p0321 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n6d1m7u0 (join4 p0321p1320q0n6d1m7u1 (join4 p0321p1320q0n6d1m7u2 (join4 p0321p1320q0n6d1m7u3 (join4 p0321p1320q0n6d1m7u4 (join4 p0321p1320q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p1320q0n4d3m1u0 : value p0321 p1320 0 4 3 (.live [0] 1) = 180 := by
  refine node p0321 p1320 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1320q0n5d2m3u0 (join4 p0321p1320q0n5d2m3u1_0 (join4 p0321p1320q0n5d2m3u2_0 (join4 p0321p1320q0n5d2m3u3_0 (join4 p0321p1320q0n5d2m3u4_0 doneSum4)))))
theorem p0321p1320p0321q0r3 : (dpRun 4 p0321 p1320 p0321 3).1 = 180 := by
  exact low_end p0321 p1320 p0321 3 (u := [0]) (by decide) (by decide +kernel) p0321p1320q0n4d3m1u0
theorem beatp0321p1320 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p1320 p1320 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p1320 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p1320p1320q1r3 p0321p1032p1032q0r7 p0321p1320p0321q0r3 (by decide)
theorem p0321p2013q1n4d3m1u2_0 : value p0321 p2013 1 4 3 (.live [2, 0] 1) = 210 :=
  forced_value p0321 p2013 1 4 3 1 [2, 0] (by decide +kernel)
theorem p0321p2013p2013q1r3 : (dpRun 4 p0321 p2013 p2013 3).2 = 210 := by
  exact high_end p0321 p2013 p2013 3 (u := [2, 0]) (by decide) (by decide +kernel) p0321p2013q1n4d3m1u2_0
theorem p0321p2013q0n6d1m7u0_1_2 : value p0321 p2013 0 6 1 (.live [0, 1, 2] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u1_0 : value p0321 p2013 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m6u2_0 : value p0321 p2013 0 6 1 (.live [2, 0] 6) = 0 :=
  forced_value p0321 p2013 0 6 1 6 [2, 0] (by decide +kernel)
theorem p0321p2013q0n6d1m6u3_0 : value p0321 p2013 0 6 1 (.live [3, 0] 6) = 0 :=
  forced_value p0321 p2013 0 6 1 6 [3, 0] (by decide +kernel)
theorem p0321p2013q0n6d1m6u4_0 : value p0321 p2013 0 6 1 (.live [4, 0] 6) = 0 :=
  forced_value p0321 p2013 0 6 1 6 [4, 0] (by decide +kernel)
theorem p0321p2013q0n6d1m7u5_0 : value p0321 p2013 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n5d2m3u0_1_4 : value p0321 p2013 0 5 2 (.live [0, 1, 4] 3) = 20 := by
  refine node p0321 p2013 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n6d1m7u0_1_2 (join4 p0321p2013q0n6d1m7u1_0 (join4 p0321p2013q0n6d1m6u2_0 (join4 p0321p2013q0n6d1m6u3_0 (join4 p0321p2013q0n6d1m6u4_0 (join4 p0321p2013q0n6d1m7u5_0 doneSum4))))))
theorem p0321p2013q0n6d1m7u0_2 : value p0321 p2013 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u1_2 : value p0321 p2013 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u2_1_0 : value p0321 p2013 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u3_1_0 : value p0321 p2013 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u4_1_0 : value p0321 p2013 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u5_1_0 : value p0321 p2013 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n5d2m3u1_0 : value p0321 p2013 0 5 2 (.live [1, 0] 3) = 38 := by
  refine node p0321 p2013 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n6d1m7u0_2 (join4 p0321p2013q0n6d1m7u1_2 (join4 p0321p2013q0n6d1m7u2_1_0 (join4 p0321p2013q0n6d1m7u3_1_0 (join4 p0321p2013q0n6d1m7u4_1_0 (join4 p0321p2013q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p2013q0n6d1m7u0_3 : value p0321 p2013 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u1_3 : value p0321 p2013 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u2_3 : value p0321 p2013 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u3_2_0 : value p0321 p2013 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u4_2_0 : value p0321 p2013 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u5_2_0 : value p0321 p2013 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n5d2m3u2_0 : value p0321 p2013 0 5 2 (.live [2, 0] 3) = 39 := by
  refine node p0321 p2013 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n6d1m7u0_3 (join4 p0321p2013q0n6d1m7u1_3 (join4 p0321p2013q0n6d1m7u2_3 (join4 p0321p2013q0n6d1m7u3_2_0 (join4 p0321p2013q0n6d1m7u4_2_0 (join4 p0321p2013q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p2013q0n6d1m7u0_4 : value p0321 p2013 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u1_4 : value p0321 p2013 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u2_4 : value p0321 p2013 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u3_4 : value p0321 p2013 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u4_3_0 : value p0321 p2013 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u5_3_0 : value p0321 p2013 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n5d2m3u3_0 : value p0321 p2013 0 5 2 (.live [3, 0] 3) = 40 := by
  refine node p0321 p2013 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n6d1m7u0_4 (join4 p0321p2013q0n6d1m7u1_4 (join4 p0321p2013q0n6d1m7u2_4 (join4 p0321p2013q0n6d1m7u3_4 (join4 p0321p2013q0n6d1m7u4_3_0 (join4 p0321p2013q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p2013q0n6d1m7u0_5 : value p0321 p2013 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u1_5 : value p0321 p2013 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u2_5 : value p0321 p2013 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u3_5 : value p0321 p2013 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u4_5 : value p0321 p2013 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2013q0n6d1m7u5_4_0 : value p0321 p2013 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2013q0n5d2m3u4_0 : value p0321 p2013 0 5 2 (.live [4, 0] 3) = 41 := by
  refine node p0321 p2013 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n6d1m7u0_5 (join4 p0321p2013q0n6d1m7u1_5 (join4 p0321p2013q0n6d1m7u2_5 (join4 p0321p2013q0n6d1m7u3_5 (join4 p0321p2013q0n6d1m7u4_5 (join4 p0321p2013q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p2013q0n4d3m1u0_3 : value p0321 p2013 0 4 3 (.live [0, 3] 1) = 178 := by
  refine node p0321 p2013 (states := [(.live [0, 1, 4] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2013q0n5d2m3u0_1_4 (join4 p0321p2013q0n5d2m3u1_0 (join4 p0321p2013q0n5d2m3u2_0 (join4 p0321p2013q0n5d2m3u3_0 (join4 p0321p2013q0n5d2m3u4_0 doneSum4)))))
theorem p0321p2013p0321q0r3 : (dpRun 4 p0321 p2013 p0321 3).1 = 178 := by
  exact low_end p0321 p2013 p0321 3 (u := [0, 3]) (by decide) (by decide +kernel) p0321p2013q0n4d3m1u0_3
theorem beatp0321p2013 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2013 p2013 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2013 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2013p2013q1r3 p0321p1032p1032q0r7 p0321p2013p0321q0r3 (by decide)
theorem p0321p2031q1n6d3m7u0 : value p0321 p2031 1 6 3 (.live [0] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [0] (by decide +kernel)
theorem p0321p2031q1n6d3m7u1_0 : value p0321 p2031 1 6 3 (.live [1, 0] 7) = 504 :=
  forced_value p0321 p2031 1 6 3 7 [1, 0] (by decide +kernel)
theorem p0321p2031q1n8d1m8u0 : value p0321 p2031 1 8 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u1_0 : value p0321 p2031 1 8 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m9u2_0 : value p0321 p2031 1 8 1 (.live [2, 0] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [2, 0] (by decide +kernel)
theorem p0321p2031q1n8d1m9u3_0 : value p0321 p2031 1 8 1 (.live [3, 0] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [3, 0] (by decide +kernel)
theorem p0321p2031q1n8d1m8u4_0 : value p0321 p2031 1 8 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_0 : value p0321 p2031 1 8 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_0 : value p0321 p2031 1 8 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_0 : value p0321 p2031 1 8 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u0_3_1 : value p0321 p2031 1 7 2 (.live [0, 3, 1] 12) = 18 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 9), (.live [3, 0] 9), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1_0 (join4 p0321p2031q1n8d1m9u2_0 (join4 p0321p2031q1n8d1m9u3_0 (join4 p0321p2031q1n8d1m8u4_0 (join4 p0321p2031q1n8d1m8u5_0 (join4 p0321p2031q1n8d1m8u6_0 (join4 p0321p2031q1n8d1m8u7_0 doneSum4))))))))
theorem p0321p2031q1n8d1m8u1 : value p0321 p2031 1 8 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_1 : value p0321 p2031 1 8 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_1 : value p0321 p2031 1 8 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_1 : value p0321 p2031 1 8 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_1 : value p0321 p2031 1 8 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_1 : value p0321 p2031 1 8 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_1 : value p0321 p2031 1 8 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u1 : value p0321 p2031 1 7 2 (.live [1] 12) = 0 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2_1 (join4 p0321p2031q1n8d1m8u3_1 (join4 p0321p2031q1n8d1m8u4_1 (join4 p0321p2031q1n8d1m8u5_1 (join4 p0321p2031q1n8d1m8u6_1 (join4 p0321p2031q1n8d1m8u7_1 doneSum4))))))))
theorem p0321p2031q1n8d1m8u2 : value p0321 p2031 1 8 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3_2 : value p0321 p2031 1 8 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_2 : value p0321 p2031 1 8 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_2 : value p0321 p2031 1 8 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_2 : value p0321 p2031 1 8 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_2 : value p0321 p2031 1 8 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u2 : value p0321 p2031 1 7 2 (.live [2] 12) = 0 := by
  refine node p0321 p2031 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m8u0 (join4 p0321p2031q1n8d1m8u1 (join4 p0321p2031q1n8d1m8u2 (join4 p0321p2031q1n8d1m8u3_2 (join4 p0321p2031q1n8d1m8u4_2 (join4 p0321p2031q1n8d1m8u5_2 (join4 p0321p2031q1n8d1m8u6_2 (join4 p0321p2031q1n8d1m8u7_2 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_4_3 : value p0321 p2031 1 8 1 (.live [0, 4, 3] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 4, 3] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_4_3 : value p0321 p2031 1 8 1 (.live [1, 4, 3] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_4_3 : value p0321 p2031 1 8 1 (.live [2, 4, 3] 8) = 1 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u3 : value p0321 p2031 1 8 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4_3_2 : value p0321 p2031 1 8 1 (.live [4, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_3_2 : value p0321 p2031 1 8 1 (.live [5, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_3_2 : value p0321 p2031 1 8 1 (.live [6, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_3_2 : value p0321 p2031 1 8 1 (.live [7, 3, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u3_2_0 : value p0321 p2031 1 7 2 (.live [3, 2, 0] 12) = 23 := by
  refine node p0321 p2031 (states := [(.live [0, 4, 3] 9), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3] 8), (.live [4, 3, 2] 8), (.live [5, 3, 2] 8), (.live [6, 3, 2] 8), (.live [7, 3, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_4_3 (join4 p0321p2031q1n8d1m8u1_4_3 (join4 p0321p2031q1n8d1m8u2_4_3 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4_3_2 (join4 p0321p2031q1n8d1m8u5_3_2 (join4 p0321p2031q1n8d1m8u6_3_2 (join4 p0321p2031q1n8d1m8u7_3_2 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_5_3 : value p0321 p2031 1 8 1 (.live [0, 5, 3] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 5, 3] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_5_3 : value p0321 p2031 1 8 1 (.live [1, 5, 3] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_5_3 : value p0321 p2031 1 8 1 (.live [2, 5, 3] 8) = 2 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u4 : value p0321 p2031 1 8 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5_4_2 : value p0321 p2031 1 8 1 (.live [5, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_4_2 : value p0321 p2031 1 8 1 (.live [6, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_4_2 : value p0321 p2031 1 8 1 (.live [7, 4, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u4_2_0 : value p0321 p2031 1 7 2 (.live [4, 2, 0] 12) = 22 := by
  refine node p0321 p2031 (states := [(.live [0, 5, 3] 9), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 2] 8), (.live [6, 4, 2] 8), (.live [7, 4, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_5_3 (join4 p0321p2031q1n8d1m8u1_5_3 (join4 p0321p2031q1n8d1m8u2_5_3 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5_4_2 (join4 p0321p2031q1n8d1m8u6_4_2 (join4 p0321p2031q1n8d1m8u7_4_2 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_6_3 : value p0321 p2031 1 8 1 (.live [0, 6, 3] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 6, 3] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_6_3 : value p0321 p2031 1 8 1 (.live [1, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_6_3 : value p0321 p2031 1 8 1 (.live [2, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u5 : value p0321 p2031 1 8 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u6_5_2 : value p0321 p2031 1 8 1 (.live [6, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u7_5_2 : value p0321 p2031 1 8 1 (.live [7, 5, 2] 8) = 3 := by
  decide +kernel
theorem p0321p2031q1n7d2m12u5_2_0 : value p0321 p2031 1 7 2 (.live [5, 2, 0] 12) = 21 := by
  refine node p0321 p2031 (states := [(.live [0, 6, 3] 9), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 2] 8), (.live [7, 5, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p2031q1n8d1m9u0_6_3 (join4 p0321p2031q1n8d1m8u1_6_3 (join4 p0321p2031q1n8d1m8u2_6_3 (join4 p0321p2031q1n8d1m8u3 (join4 p0321p2031q1n8d1m8u4 (join4 p0321p2031q1n8d1m8u5 (join4 p0321p2031q1n8d1m8u6_5_2 (join4 p0321p2031q1n8d1m8u7_5_2 doneSum4))))))))
theorem p0321p2031q1n8d1m9u0_7_3 : value p0321 p2031 1 8 1 (.live [0, 7, 3] 9) = 9 :=
  forced_value p0321 p2031 1 8 1 9 [0, 7, 3] (by decide +kernel)
theorem p0321p2031q1n8d1m8u1_7_3 : value p0321 p2031 1 8 1 (.live [1, 7, 3] 8) = 4 := by
  decide +kernel
theorem p0321p2031q1n8d1m8u2_7_3 : value p0321 p2031 1 8 1 (.live [2, 7, 3] 8) = 4 := by
  decide +kernel
end Races.Cert
