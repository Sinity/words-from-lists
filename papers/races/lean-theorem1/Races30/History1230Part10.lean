import Races30.History1230Part9
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p1032q0n6d1m7u2_4_1 : value p1230 p1032 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u3_4_1 : value p1230 p1032 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u4_3 : value p1230 p1032 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u5_3 : value p1230 p1032 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n5d2m3u3_1 : value p1230 p1032 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1230 p1032 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n6d1m7u0_4_2 (join4 p1230p1032q0n6d1m7u1_4_2 (join4 p1230p1032q0n6d1m7u2_4_1 (join4 p1230p1032q0n6d1m7u3_4_1 (join4 p1230p1032q0n6d1m7u4_3 (join4 p1230p1032q0n6d1m7u5_3 doneSum4))))))
theorem p1230p1032q0n6d1m7u0_5_2 : value p1230 p1032 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u1_5_2 : value p1230 p1032 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u2_5_1 : value p1230 p1032 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u3_5_1 : value p1230 p1032 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u4_5_1 : value p1230 p1032 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u5_4 : value p1230 p1032 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n5d2m3u4_1 : value p1230 p1032 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1230 p1032 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n6d1m7u0_5_2 (join4 p1230p1032q0n6d1m7u1_5_2 (join4 p1230p1032q0n6d1m7u2_5_1 (join4 p1230p1032q0n6d1m7u3_5_1 (join4 p1230p1032q0n6d1m7u4_5_1 (join4 p1230p1032q0n6d1m7u5_4 doneSum4))))))
theorem p1230p1032q0n4d3m1u1 : value p1230 p1032 0 4 3 (.live [1] 1) = 191 := by
  refine node p1230 p1032 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n5d2m3u0 (join4 p1230p1032q0n5d2m3u1 (join4 p1230p1032q0n5d2m3u2_1 (join4 p1230p1032q0n5d2m3u3_1 (join4 p1230p1032q0n5d2m3u4_1 doneSum4)))))
theorem p1230p1032p1230q0r3 : (dpRun 4 p1230 p1032 p1230 3).1 = 191 := by
  exact low_end p1230 p1032 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p1032q0n4d3m1u1
theorem beatp1230p1032 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p1032 p1032 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p1032 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p1032p1032q1r3 p1230p1023p1023q0r6 p1230p1032p1230q0r3 (by decide)
theorem p1230p1302q1n4d3m1u1_3_0 : value p1230 p1302 1 4 3 (.live [1, 3, 0] 1) = 210 :=
  forced_value p1230 p1302 1 4 3 1 [1, 3, 0] (by decide +kernel)
theorem p1230p1302p1302q1r3 : (dpRun 4 p1230 p1302 p1302 3).2 = 210 := by
  exact high_end p1230 p1302 p1302 3 (u := [1, 3, 0]) (by decide) (by decide +kernel) p1230p1302q1n4d3m1u1_3_0
theorem p1230p1302q0n6d1m7u0_1 : value p1230 p1302 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u1_0 : value p1230 p1302 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u2_0 : value p1230 p1302 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u3_0_2 : value p1230 p1302 0 6 1 (.live [3, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u4_0_2 : value p1230 p1302 0 6 1 (.live [4, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u5_0_2 : value p1230 p1302 0 6 1 (.live [5, 0, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1302q0n5d2m3u0_2 : value p1230 p1302 0 5 2 (.live [0, 2] 3) = 36 := by
  refine node p1230 p1302 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n6d1m7u0_1 (join4 p1230p1302q0n6d1m7u1_0 (join4 p1230p1302q0n6d1m7u2_0 (join4 p1230p1302q0n6d1m7u3_0_2 (join4 p1230p1302q0n6d1m7u4_0_2 (join4 p1230p1302q0n6d1m7u5_0_2 doneSum4))))))
theorem p1230p1302q0n6d1m7u0_2 : value p1230 p1302 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u1_2 : value p1230 p1302 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u2_1 : value p1230 p1302 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u3_1_2 : value p1230 p1302 0 6 1 (.live [3, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u4_1_2 : value p1230 p1302 0 6 1 (.live [4, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u5_1_2 : value p1230 p1302 0 6 1 (.live [5, 1, 2] 7) = 6 := by
  decide +kernel
theorem p1230p1302q0n5d2m3u1_2 : value p1230 p1302 0 5 2 (.live [1, 2] 3) = 39 := by
  refine node p1230 p1302 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n6d1m7u0_2 (join4 p1230p1302q0n6d1m7u1_2 (join4 p1230p1302q0n6d1m7u2_1 (join4 p1230p1302q0n6d1m7u3_1_2 (join4 p1230p1302q0n6d1m7u4_1_2 (join4 p1230p1302q0n6d1m7u5_1_2 doneSum4))))))
theorem p1230p1302q0n6d1m7u0_3 : value p1230 p1302 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u1_3 : value p1230 p1302 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u2_3_1 : value p1230 p1302 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u3_2 : value p1230 p1302 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u4_2 : value p1230 p1302 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u5_2 : value p1230 p1302 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n5d2m3u2_1 : value p1230 p1302 0 5 2 (.live [2, 1] 3) = 41 := by
  refine node p1230 p1302 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n6d1m7u0_3 (join4 p1230p1302q0n6d1m7u1_3 (join4 p1230p1302q0n6d1m7u2_3_1 (join4 p1230p1302q0n6d1m7u3_2 (join4 p1230p1302q0n6d1m7u4_2 (join4 p1230p1302q0n6d1m7u5_2 doneSum4))))))
theorem p1230p1302q0n6d1m7u0_4 : value p1230 p1302 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u1_4 : value p1230 p1302 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m6u2_4_1 : value p1230 p1302 0 6 1 (.live [2, 4, 1] 6) = 0 :=
  forced_value p1230 p1302 0 6 1 6 [2, 4, 1] (by decide +kernel)
theorem p1230p1302q0n6d1m7u3_4_1 : value p1230 p1302 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u4_3 : value p1230 p1302 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u5_3 : value p1230 p1302 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n5d2m3u3_1_2 : value p1230 p1302 0 5 2 (.live [3, 1, 2] 3) = 33 := by
  refine node p1230 p1302 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 6), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n6d1m7u0_4 (join4 p1230p1302q0n6d1m7u1_4 (join4 p1230p1302q0n6d1m6u2_4_1 (join4 p1230p1302q0n6d1m7u3_4_1 (join4 p1230p1302q0n6d1m7u4_3 (join4 p1230p1302q0n6d1m7u5_3 doneSum4))))))
theorem p1230p1302q0n6d1m7u0_5 : value p1230 p1302 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u1_5 : value p1230 p1302 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n6d1m6u2_5_1 : value p1230 p1302 0 6 1 (.live [2, 5, 1] 6) = 0 :=
  forced_value p1230 p1302 0 6 1 6 [2, 5, 1] (by decide +kernel)
theorem p1230p1302q0n6d1m7u3_5_1 : value p1230 p1302 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u4_5_1 : value p1230 p1302 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p1302q0n6d1m7u5_4 : value p1230 p1302 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p1302q0n5d2m3u4_1_2 : value p1230 p1302 0 5 2 (.live [4, 1, 2] 3) = 30 := by
  refine node p1230 p1302 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 6), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n6d1m7u0_5 (join4 p1230p1302q0n6d1m7u1_5 (join4 p1230p1302q0n6d1m6u2_5_1 (join4 p1230p1302q0n6d1m7u3_5_1 (join4 p1230p1302q0n6d1m7u4_5_1 (join4 p1230p1302q0n6d1m7u5_4 doneSum4))))))
theorem p1230p1302q0n4d3m1u1_2 : value p1230 p1302 0 4 3 (.live [1, 2] 1) = 179 := by
  refine node p1230 p1302 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1, 2] 3), (.live [4, 1, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p1302q0n5d2m3u0_2 (join4 p1230p1302q0n5d2m3u1_2 (join4 p1230p1302q0n5d2m3u2_1 (join4 p1230p1302q0n5d2m3u3_1_2 (join4 p1230p1302q0n5d2m3u4_1_2 doneSum4)))))
theorem p1230p1302p1230q0r3 : (dpRun 4 p1230 p1302 p1230 3).1 = 179 := by
  exact low_end p1230 p1302 p1230 3 (u := [1, 2]) (by decide) (by decide +kernel) p1230p1302q0n4d3m1u1_2
theorem beatp1230p1302 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p1302 p1302 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p1302 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p1302p1302q1r3 p1230p1023p1023q0r6 p1230p1302p1230q0r3 (by decide)
theorem p1230p1320q1n4d3m1u1 : value p1230 p1320 1 4 3 (.live [1] 1) = 210 :=
  forced_value p1230 p1320 1 4 3 1 [1] (by decide +kernel)
theorem p1230p1320p1320q1r3 : (dpRun 4 p1230 p1320 p1320 3).2 = 210 := by
  exact high_end p1230 p1320 p1320 3 (u := [1]) (by decide) (by decide +kernel) p1230p1320q1n4d3m1u1
theorem p1230p1320q0n6d1m7u0 : value p1230 p1320 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u1_0 : value p1230 p1320 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u2_0 : value p1230 p1320 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u3_0 : value p1230 p1320 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u4_0 : value p1230 p1320 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u5_0 : value p1230 p1320 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n5d2m3u0 : value p1230 p1320 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p1320 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n6d1m7u0 (join4 p1230p1320q0n6d1m7u1_0 (join4 p1230p1320q0n6d1m7u2_0 (join4 p1230p1320q0n6d1m7u3_0 (join4 p1230p1320q0n6d1m7u4_0 (join4 p1230p1320q0n6d1m7u5_0 doneSum4))))))
theorem p1230p1320q0n6d1m7u1 : value p1230 p1320 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u2_1 : value p1230 p1320 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u3_1 : value p1230 p1320 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u4_1 : value p1230 p1320 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u5_1 : value p1230 p1320 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1320q0n5d2m3u1 : value p1230 p1320 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n6d1m7u0 (join4 p1230p1320q0n6d1m7u1 (join4 p1230p1320q0n6d1m7u2_1 (join4 p1230p1320q0n6d1m7u3_1 (join4 p1230p1320q0n6d1m7u4_1 (join4 p1230p1320q0n6d1m7u5_1 doneSum4))))))
theorem p1230p1320q0n6d1m7u2_3_1 : value p1230 p1320 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u3_2_1 : value p1230 p1320 0 6 1 (.live [3, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u4_2_1 : value p1230 p1320 0 6 1 (.live [4, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u5_2_1 : value p1230 p1320 0 6 1 (.live [5, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n5d2m3u2_1 : value p1230 p1320 0 5 2 (.live [2, 1] 3) = 38 := by
  refine node p1230 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 3, 1] 7), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n6d1m7u0 (join4 p1230p1320q0n6d1m7u1 (join4 p1230p1320q0n6d1m7u2_3_1 (join4 p1230p1320q0n6d1m7u3_2_1 (join4 p1230p1320q0n6d1m7u4_2_1 (join4 p1230p1320q0n6d1m7u5_2_1 doneSum4))))))
theorem p1230p1320q0n6d1m7u2_4_1 : value p1230 p1320 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u3_4_1 : value p1230 p1320 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u4_3_1 : value p1230 p1320 0 6 1 (.live [4, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u5_3_1 : value p1230 p1320 0 6 1 (.live [5, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1320q0n5d2m3u3_1 : value p1230 p1320 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1230 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n6d1m7u0 (join4 p1230p1320q0n6d1m7u1 (join4 p1230p1320q0n6d1m7u2_4_1 (join4 p1230p1320q0n6d1m7u3_4_1 (join4 p1230p1320q0n6d1m7u4_3_1 (join4 p1230p1320q0n6d1m7u5_3_1 doneSum4))))))
theorem p1230p1320q0n6d1m7u2_5_1 : value p1230 p1320 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u3_5_1 : value p1230 p1320 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u4_5_1 : value p1230 p1320 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p1320q0n6d1m7u5_4_1 : value p1230 p1320 0 6 1 (.live [5, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1230p1320q0n5d2m3u4_1 : value p1230 p1320 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1230 p1320 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n6d1m7u0 (join4 p1230p1320q0n6d1m7u1 (join4 p1230p1320q0n6d1m7u2_5_1 (join4 p1230p1320q0n6d1m7u3_5_1 (join4 p1230p1320q0n6d1m7u4_5_1 (join4 p1230p1320q0n6d1m7u5_4_1 doneSum4))))))
theorem p1230p1320q0n4d3m1u1 : value p1230 p1320 0 4 3 (.live [1] 1) = 190 := by
  refine node p1230 p1320 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p1320q0n5d2m3u0 (join4 p1230p1320q0n5d2m3u1 (join4 p1230p1320q0n5d2m3u2_1 (join4 p1230p1320q0n5d2m3u3_1 (join4 p1230p1320q0n5d2m3u4_1 doneSum4)))))
theorem p1230p1320p1230q0r3 : (dpRun 4 p1230 p1320 p1230 3).1 = 190 := by
  exact low_end p1230 p1320 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p1320q0n4d3m1u1
theorem beatp1230p1320 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p1320 p1320 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p1320 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p1320p1320q1r3 p1230p1023p1023q0r6 p1230p1320p1230q0r3 (by decide)
theorem p1230p2013q1n9d1m8u0_1_4 : value p1230 p2013 1 9 1 (.live [0, 1, 4] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_0 : value p1230 p2013 1 9 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_0 : value p1230 p2013 1 9 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_0 : value p1230 p2013 1 9 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_0 : value p1230 p2013 1 9 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_0 : value p1230 p2013 1 9 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_0 : value p1230 p2013 1 9 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_0 : value p1230 p2013 1 9 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_0 : value p1230 p2013 1 9 1 (.live [8, 0] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u0_3 : value p1230 p2013 1 8 2 (.live [0, 3] 12) = 3 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_1_4 (join4 p1230p2013q1n9d1m8u1_0 (join4 p1230p2013q1n9d1m8u2_0 (join4 p1230p2013q1n9d1m8u3_0 (join4 p1230p2013q1n9d1m8u4_0 (join4 p1230p2013q1n9d1m8u5_0 (join4 p1230p2013q1n9d1m8u6_0 (join4 p1230p2013q1n9d1m8u7_0 (join4 p1230p2013q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_2_4 : value p1230 p2013 1 9 1 (.live [0, 2, 4] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u1_2_4 : value p1230 p2013 1 9 1 (.live [1, 2, 4] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [1, 2, 4] (by decide +kernel)
theorem p1230p2013q1n9d1m8u2_1 : value p1230 p2013 1 9 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_1 : value p1230 p2013 1 9 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_1 : value p1230 p2013 1 9 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_1 : value p1230 p2013 1 9 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_1 : value p1230 p2013 1 9 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_1 : value p1230 p2013 1 9 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_1 : value p1230 p2013 1 9 1 (.live [8, 1] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u1_3_0 : value p1230 p2013 1 8 2 (.live [1, 3, 0] 12) = 12 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_2_4 (join4 p1230p2013q1n9d1m9u1_2_4 (join4 p1230p2013q1n9d1m8u2_1 (join4 p1230p2013q1n9d1m8u3_1 (join4 p1230p2013q1n9d1m8u4_1 (join4 p1230p2013q1n9d1m8u5_1 (join4 p1230p2013q1n9d1m8u6_1 (join4 p1230p2013q1n9d1m8u7_1 (join4 p1230p2013q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_3_4 : value p1230 p2013 1 9 1 (.live [0, 3, 4] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u1_3_4 : value p1230 p2013 1 9 1 (.live [1, 3, 4] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [1, 3, 4] (by decide +kernel)
theorem p1230p2013q1n9d1m9u2_3_4 : value p1230 p2013 1 9 1 (.live [2, 3, 4] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [2, 3, 4] (by decide +kernel)
theorem p1230p2013q1n9d1m8u3_2 : value p1230 p2013 1 9 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_2 : value p1230 p2013 1 9 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_2 : value p1230 p2013 1 9 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_2 : value p1230 p2013 1 9 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_2 : value p1230 p2013 1 9 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_2 : value p1230 p2013 1 9 1 (.live [8, 2] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u2_3_0 : value p1230 p2013 1 8 2 (.live [2, 3, 0] 12) = 21 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 9), (.live [2, 3, 4] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_3_4 (join4 p1230p2013q1n9d1m9u1_3_4 (join4 p1230p2013q1n9d1m9u2_3_4 (join4 p1230p2013q1n9d1m8u3_2 (join4 p1230p2013q1n9d1m8u4_2 (join4 p1230p2013q1n9d1m8u5_2 (join4 p1230p2013q1n9d1m8u6_2 (join4 p1230p2013q1n9d1m8u7_2 (join4 p1230p2013q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_4 : value p1230 p2013 1 9 1 (.live [0, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_4 : value p1230 p2013 1 9 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_4 : value p1230 p2013 1 9 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_4_2 : value p1230 p2013 1 9 1 (.live [3, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_3 : value p1230 p2013 1 9 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_3 : value p1230 p2013 1 9 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_3 : value p1230 p2013 1 9 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_3 : value p1230 p2013 1 9 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_3 : value p1230 p2013 1 9 1 (.live [8, 3] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u3_2 : value p1230 p2013 1 8 2 (.live [3, 2] 12) = 1 := by
  refine node p1230 p2013 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_4 (join4 p1230p2013q1n9d1m8u1_4 (join4 p1230p2013q1n9d1m8u2_4 (join4 p1230p2013q1n9d1m8u3_4_2 (join4 p1230p2013q1n9d1m8u4_3 (join4 p1230p2013q1n9d1m8u5_3 (join4 p1230p2013q1n9d1m8u6_3 (join4 p1230p2013q1n9d1m8u7_3 (join4 p1230p2013q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_5 : value p1230 p2013 1 9 1 (.live [0, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_5 : value p1230 p2013 1 9 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_5 : value p1230 p2013 1 9 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_5_2 : value p1230 p2013 1 9 1 (.live [3, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_5_2 : value p1230 p2013 1 9 1 (.live [4, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_4 : value p1230 p2013 1 9 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_4 : value p1230 p2013 1 9 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_4 : value p1230 p2013 1 9 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_4 : value p1230 p2013 1 9 1 (.live [8, 4] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u4_2 : value p1230 p2013 1 8 2 (.live [4, 2] 12) = 3 := by
  refine node p1230 p2013 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_5 (join4 p1230p2013q1n9d1m8u1_5 (join4 p1230p2013q1n9d1m8u2_5 (join4 p1230p2013q1n9d1m8u3_5_2 (join4 p1230p2013q1n9d1m8u4_5_2 (join4 p1230p2013q1n9d1m8u5_4 (join4 p1230p2013q1n9d1m8u6_4 (join4 p1230p2013q1n9d1m8u7_4 (join4 p1230p2013q1n9d1m8u8_4 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_6 : value p1230 p2013 1 9 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_6 : value p1230 p2013 1 9 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_6 : value p1230 p2013 1 9 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_6_2 : value p1230 p2013 1 9 1 (.live [3, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_6_2 : value p1230 p2013 1 9 1 (.live [4, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_6_2 : value p1230 p2013 1 9 1 (.live [5, 6, 2] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_5 : value p1230 p2013 1 9 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_5 : value p1230 p2013 1 9 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_5 : value p1230 p2013 1 9 1 (.live [8, 5] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u5_2 : value p1230 p2013 1 8 2 (.live [5, 2] 12) = 6 := by
  refine node p1230 p2013 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_6 (join4 p1230p2013q1n9d1m8u1_6 (join4 p1230p2013q1n9d1m8u2_6 (join4 p1230p2013q1n9d1m8u3_6_2 (join4 p1230p2013q1n9d1m8u4_6_2 (join4 p1230p2013q1n9d1m8u5_6_2 (join4 p1230p2013q1n9d1m8u6_5 (join4 p1230p2013q1n9d1m8u7_5 (join4 p1230p2013q1n9d1m8u8_5 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_7 : value p1230 p2013 1 9 1 (.live [0, 7] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_7 : value p1230 p2013 1 9 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_7 : value p1230 p2013 1 9 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_7_2 : value p1230 p2013 1 9 1 (.live [3, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_7_2 : value p1230 p2013 1 9 1 (.live [4, 7, 2] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u5_7_2 : value p1230 p2013 1 9 1 (.live [5, 7, 2] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u6_7_2 : value p1230 p2013 1 9 1 (.live [6, 7, 2] 8) = 4 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u7_6 : value p1230 p2013 1 9 1 (.live [7, 6] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u8_6 : value p1230 p2013 1 9 1 (.live [8, 6] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u6_2 : value p1230 p2013 1 8 2 (.live [6, 2] 12) = 10 := by
  refine node p1230 p2013 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_7 (join4 p1230p2013q1n9d1m8u1_7 (join4 p1230p2013q1n9d1m8u2_7 (join4 p1230p2013q1n9d1m8u3_7_2 (join4 p1230p2013q1n9d1m8u4_7_2 (join4 p1230p2013q1n9d1m8u5_7_2 (join4 p1230p2013q1n9d1m8u6_7_2 (join4 p1230p2013q1n9d1m8u7_6 (join4 p1230p2013q1n9d1m8u8_6 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u0_8 : value p1230 p2013 1 9 1 (.live [0, 8] 8) = 0 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u1_8 : value p1230 p2013 1 9 1 (.live [1, 8] 8) = 0 := by
  decide +kernel
end Races.Cert
