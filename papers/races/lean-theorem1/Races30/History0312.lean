import Races30.History0312Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0312p1032q0n5d2m3u4_0_3 : value p0312 p1032 0 5 2 (.live [4, 0, 3] 3) = 35 := by
  refine node p0312 p1032 (states := [(.live [0, 5, 1] 6), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1032q0n6d1m6u0_5_1 (join4 p0312p1032q0n6d1m7u1_5 (join4 p0312p1032q0n6d1m7u2_5 (join4 p0312p1032q0n6d1m7u3_5 (join4 p0312p1032q0n6d1m7u4_5 (join4 p0312p1032q0n6d1m7u5_4 doneSum4))))))
theorem p0312p1032q0n4d3m1u0_3_1 : value p0312 p1032 0 4 3 (.live [0, 3, 1] 1) = 155 := by
  refine node p0312 p1032 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0312p1032q0n5d2m3u0_1 (join4 p0312p1032q0n5d2m2u1_0 (join4 p0312p1032q0n5d2m3u2_0 (join4 p0312p1032q0n5d2m3u3_0 (join4 p0312p1032q0n5d2m3u4_0_3 doneSum4)))))
theorem p0312p1032p0312q0r3 : (dpRun 4 p0312 p1032 p0312 3).1 = 155 := by
  exact low_end p0312 p1032 p0312 3 (u := [0, 3, 1]) (by decide) (by decide +kernel) p0312p1032q0n4d3m1u0_3_1
theorem beatp0312p1032 :
    (dpRun 4 p0312 p2031 p0312 5).2 * (dpRun 4 p0312 p1032 p1032 3).2 <
    (dpRun 4 p0312 p2031 p2031 5).1 * (dpRun 4 p0312 p1032 p0312 3).1 := by
  exact strict p0312p2031p0312q1r5 p0312p1032p1032q1r3 p0312p2031p2031q0r5 p0312p1032p0312q0r3 (by decide)
theorem p0312p1203q1n4d3m1u1_2 : value p0312 p1203 1 4 3 (.live [1, 2] 1) = 210 :=
  forced_value p0312 p1203 1 4 3 1 [1, 2] (by decide +kernel)
theorem p0312p1203p1203q1r3 : (dpRun 4 p0312 p1203 p1203 3).2 = 210 := by
  exact high_end p0312 p1203 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p0312p1203q1n4d3m1u1_2
theorem p0312p1203q0n6d1m7u0_1 : value p0312 p1203 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u1_0_2 : value p0312 p1203 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u2_0_1 : value p0312 p1203 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u3_0_1 : value p0312 p1203 0 6 1 (.live [3, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u4_0_1 : value p0312 p1203 0 6 1 (.live [4, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u5_0_1 : value p0312 p1203 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p1203q0n5d2m3u0_1 : value p0312 p1203 0 5 2 (.live [0, 1] 3) = 37 := by
  refine node p0312 p1203 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n6d1m7u0_1 (join4 p0312p1203q0n6d1m7u1_0_2 (join4 p0312p1203q0n6d1m7u2_0_1 (join4 p0312p1203q0n6d1m7u3_0_1 (join4 p0312p1203q0n6d1m7u4_0_1 (join4 p0312p1203q0n6d1m7u5_0_1 doneSum4))))))
theorem p0312p1203q0n6d1m7u0_2 : value p0312 p1203 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m6u1_2 : value p0312 p1203 0 6 1 (.live [1, 2] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [1, 2] (by decide +kernel)
theorem p0312p1203q0n6d1m7u2 : value p0312 p1203 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u3 : value p0312 p1203 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u4 : value p0312 p1203 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u5 : value p0312 p1203 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n5d2m3u1_0_4 : value p0312 p1203 0 5 2 (.live [1, 0, 4] 3) = 35 := by
  refine node p0312 p1203 (states := [(.live [0, 2] 7), (.live [1, 2] 6), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n6d1m7u0_2 (join4 p0312p1203q0n6d1m6u1_2 (join4 p0312p1203q0n6d1m7u2 (join4 p0312p1203q0n6d1m7u3 (join4 p0312p1203q0n6d1m7u4 (join4 p0312p1203q0n6d1m7u5 doneSum4))))))
theorem p0312p1203q0n6d1m7u0_3 : value p0312 p1203 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m6u1_3 : value p0312 p1203 0 6 1 (.live [1, 3] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [1, 3] (by decide +kernel)
theorem p0312p1203q0n6d1m6u2_3 : value p0312 p1203 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [2, 3] (by decide +kernel)
theorem p0312p1203q0n5d2m3u2_0_4 : value p0312 p1203 0 5 2 (.live [2, 0, 4] 3) = 28 := by
  refine node p0312 p1203 (states := [(.live [0, 3] 7), (.live [1, 3] 6), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n6d1m7u0_3 (join4 p0312p1203q0n6d1m6u1_3 (join4 p0312p1203q0n6d1m6u2_3 (join4 p0312p1203q0n6d1m7u3 (join4 p0312p1203q0n6d1m7u4 (join4 p0312p1203q0n6d1m7u5 doneSum4))))))
theorem p0312p1203q0n6d1m7u0_4 : value p0312 p1203 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m6u1_4 : value p0312 p1203 0 6 1 (.live [1, 4] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [1, 4] (by decide +kernel)
theorem p0312p1203q0n6d1m6u2_4 : value p0312 p1203 0 6 1 (.live [2, 4] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [2, 4] (by decide +kernel)
theorem p0312p1203q0n6d1m6u3_4 : value p0312 p1203 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [3, 4] (by decide +kernel)
theorem p0312p1203q0n5d2m3u3_0_4 : value p0312 p1203 0 5 2 (.live [3, 0, 4] 3) = 21 := by
  refine node p0312 p1203 (states := [(.live [0, 4] 7), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n6d1m7u0_4 (join4 p0312p1203q0n6d1m6u1_4 (join4 p0312p1203q0n6d1m6u2_4 (join4 p0312p1203q0n6d1m6u3_4 (join4 p0312p1203q0n6d1m7u4 (join4 p0312p1203q0n6d1m7u5 doneSum4))))))
theorem p0312p1203q0n6d1m6u0_5 : value p0312 p1203 0 6 1 (.live [0, 5] 6) = 0 :=
  forced_value p0312 p1203 0 6 1 6 [0, 5] (by decide +kernel)
theorem p0312p1203q0n6d1m7u1_5 : value p0312 p1203 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u2_5 : value p0312 p1203 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u3_5 : value p0312 p1203 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n6d1m7u4_5 : value p0312 p1203 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0312p1203q0n5d2m3u4_0_3 : value p0312 p1203 0 5 2 (.live [4, 0, 3] 3) = 35 := by
  refine node p0312 p1203 (states := [(.live [0, 5] 6), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n6d1m6u0_5 (join4 p0312p1203q0n6d1m7u1_5 (join4 p0312p1203q0n6d1m7u2_5 (join4 p0312p1203q0n6d1m7u3_5 (join4 p0312p1203q0n6d1m7u4_5 (join4 p0312p1203q0n6d1m7u5 doneSum4))))))
theorem p0312p1203q0n4d3m1u0_3 : value p0312 p1203 0 4 3 (.live [0, 3] 1) = 156 := by
  refine node p0312 p1203 (states := [(.live [0, 1] 3), (.live [1, 0, 4] 3), (.live [2, 0, 4] 3), (.live [3, 0, 4] 3), (.live [4, 0, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0312p1203q0n5d2m3u0_1 (join4 p0312p1203q0n5d2m3u1_0_4 (join4 p0312p1203q0n5d2m3u2_0_4 (join4 p0312p1203q0n5d2m3u3_0_4 (join4 p0312p1203q0n5d2m3u4_0_3 doneSum4)))))
theorem p0312p1203p0312q0r3 : (dpRun 4 p0312 p1203 p0312 3).1 = 156 := by
  exact low_end p0312 p1203 p0312 3 (u := [0, 3]) (by decide) (by decide +kernel) p0312p1203q0n4d3m1u0_3
theorem beatp0312p1203 :
    (dpRun 4 p0312 p2031 p0312 5).2 * (dpRun 4 p0312 p1203 p1203 3).2 <
    (dpRun 4 p0312 p2031 p2031 5).1 * (dpRun 4 p0312 p1203 p0312 3).1 := by
  exact strict p0312p2031p0312q1r5 p0312p1203p1203q1r3 p0312p2031p2031q0r5 p0312p1203p0312q0r3 (by decide)
theorem p0312p2103q1n4d3m1u2 : value p0312 p2103 1 4 3 (.live [2] 1) = 210 :=
  forced_value p0312 p2103 1 4 3 1 [2] (by decide +kernel)
theorem p0312p2103p2103q1r3 : (dpRun 4 p0312 p2103 p2103 3).2 = 210 := by
  exact high_end p0312 p2103 p2103 3 (u := [2]) (by decide) (by decide +kernel) p0312p2103q1n4d3m1u2
theorem p0312p2103q0n6d1m7u0_1 : value p0312 p2103 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u1_0_2 : value p0312 p2103 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u2_0_1 : value p0312 p2103 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u3_0_1 : value p0312 p2103 0 6 1 (.live [3, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u4_0_1 : value p0312 p2103 0 6 1 (.live [4, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u5_0_1 : value p0312 p2103 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p2103q0n5d2m3u0_1 : value p0312 p2103 0 5 2 (.live [0, 1] 3) = 37 := by
  refine node p0312 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n6d1m7u0_1 (join4 p0312p2103q0n6d1m7u1_0_2 (join4 p0312p2103q0n6d1m7u2_0_1 (join4 p0312p2103q0n6d1m7u3_0_1 (join4 p0312p2103q0n6d1m7u4_0_1 (join4 p0312p2103q0n6d1m7u5_0_1 doneSum4))))))
theorem p0312p2103q0n6d1m7u0_2 : value p0312 p2103 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u1_2 : value p0312 p2103 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m6u2 : value p0312 p2103 0 6 1 (.live [2] 6) = 0 :=
  forced_value p0312 p2103 0 6 1 6 [2] (by decide +kernel)
theorem p0312p2103q0n6d1m6u3 : value p0312 p2103 0 6 1 (.live [3] 6) = 0 :=
  forced_value p0312 p2103 0 6 1 6 [3] (by decide +kernel)
theorem p0312p2103q0n6d1m6u4 : value p0312 p2103 0 6 1 (.live [4] 6) = 0 :=
  forced_value p0312 p2103 0 6 1 6 [4] (by decide +kernel)
theorem p0312p2103q0n6d1m7u5 : value p0312 p2103 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n5d2m3u1_0_4 : value p0312 p2103 0 5 2 (.live [1, 0, 4] 3) = 21 := by
  refine node p0312 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n6d1m7u0_2 (join4 p0312p2103q0n6d1m7u1_2 (join4 p0312p2103q0n6d1m6u2 (join4 p0312p2103q0n6d1m6u3 (join4 p0312p2103q0n6d1m6u4 (join4 p0312p2103q0n6d1m7u5 doneSum4))))))
theorem p0312p2103q0n6d1m7u0_3 : value p0312 p2103 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u1_3 : value p0312 p2103 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u2_3 : value p0312 p2103 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n5d2m3u2_0_4 : value p0312 p2103 0 5 2 (.live [2, 0, 4] 3) = 28 := by
  refine node p0312 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 6), (.live [4] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n6d1m7u0_3 (join4 p0312p2103q0n6d1m7u1_3 (join4 p0312p2103q0n6d1m7u2_3 (join4 p0312p2103q0n6d1m6u3 (join4 p0312p2103q0n6d1m6u4 (join4 p0312p2103q0n6d1m7u5 doneSum4))))))
theorem p0312p2103q0n6d1m7u0_4 : value p0312 p2103 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u1_4 : value p0312 p2103 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u2_4 : value p0312 p2103 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u3_4 : value p0312 p2103 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n5d2m3u3_0_4 : value p0312 p2103 0 5 2 (.live [3, 0, 4] 3) = 35 := by
  refine node p0312 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n6d1m7u0_4 (join4 p0312p2103q0n6d1m7u1_4 (join4 p0312p2103q0n6d1m7u2_4 (join4 p0312p2103q0n6d1m7u3_4 (join4 p0312p2103q0n6d1m6u4 (join4 p0312p2103q0n6d1m7u5 doneSum4))))))
theorem p0312p2103q0n6d1m6u0_5 : value p0312 p2103 0 6 1 (.live [0, 5] 6) = 0 :=
  forced_value p0312 p2103 0 6 1 6 [0, 5] (by decide +kernel)
theorem p0312p2103q0n6d1m7u1_5 : value p0312 p2103 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u2_5 : value p0312 p2103 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u3_5 : value p0312 p2103 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n6d1m7u4_5 : value p0312 p2103 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0312p2103q0n5d2m3u4_0_3 : value p0312 p2103 0 5 2 (.live [4, 0, 3] 3) = 35 := by
  refine node p0312 p2103 (states := [(.live [0, 5] 6), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n6d1m6u0_5 (join4 p0312p2103q0n6d1m7u1_5 (join4 p0312p2103q0n6d1m7u2_5 (join4 p0312p2103q0n6d1m7u3_5 (join4 p0312p2103q0n6d1m7u4_5 (join4 p0312p2103q0n6d1m7u5 doneSum4))))))
theorem p0312p2103q0n4d3m1u0_3 : value p0312 p2103 0 4 3 (.live [0, 3] 1) = 156 := by
  refine node p0312 p2103 (states := [(.live [0, 1] 3), (.live [1, 0, 4] 3), (.live [2, 0, 4] 3), (.live [3, 0, 4] 3), (.live [4, 0, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0312p2103q0n5d2m3u0_1 (join4 p0312p2103q0n5d2m3u1_0_4 (join4 p0312p2103q0n5d2m3u2_0_4 (join4 p0312p2103q0n5d2m3u3_0_4 (join4 p0312p2103q0n5d2m3u4_0_3 doneSum4)))))
theorem p0312p2103p0312q0r3 : (dpRun 4 p0312 p2103 p0312 3).1 = 156 := by
  exact low_end p0312 p2103 p0312 3 (u := [0, 3]) (by decide) (by decide +kernel) p0312p2103q0n4d3m1u0_3
theorem beatp0312p2103 :
    (dpRun 4 p0312 p2031 p0312 5).2 * (dpRun 4 p0312 p2103 p2103 3).2 <
    (dpRun 4 p0312 p2031 p2031 5).1 * (dpRun 4 p0312 p2103 p0312 3).1 := by
  exact strict p0312p2031p0312q1r5 p0312p2103p2103q1r3 p0312p2031p2031q0r5 p0312p2103p0312q0r3 (by decide)
theorem p0312p3021q1n4d3m1u3_0_2 : value p0312 p3021 1 4 3 (.live [3, 0, 2] 1) = 210 :=
  forced_value p0312 p3021 1 4 3 1 [3, 0, 2] (by decide +kernel)
theorem p0312p3021p3021q1r3 : (dpRun 4 p0312 p3021 p3021 3).2 = 210 := by
  exact high_end p0312 p3021 p3021 3 (u := [3, 0, 2]) (by decide) (by decide +kernel) p0312p3021q1n4d3m1u3_0_2
theorem p0312p3021q0n6d1m7u0_1 : value p0312 p3021 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u1_0 : value p0312 p3021 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u2_0_1 : value p0312 p3021 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u3_0_1 : value p0312 p3021 0 6 1 (.live [3, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u4_0_1 : value p0312 p3021 0 6 1 (.live [4, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u5_0_1 : value p0312 p3021 0 6 1 (.live [5, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0312p3021q0n5d2m3u0_1 : value p0312 p3021 0 5 2 (.live [0, 1] 3) = 38 := by
  refine node p0312 p3021 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p3021q0n6d1m7u0_1 (join4 p0312p3021q0n6d1m7u1_0 (join4 p0312p3021q0n6d1m7u2_0_1 (join4 p0312p3021q0n6d1m7u3_0_1 (join4 p0312p3021q0n6d1m7u4_0_1 (join4 p0312p3021q0n6d1m7u5_0_1 doneSum4))))))
theorem p0312p3021q0n6d1m7u0_2_1 : value p0312 p3021 0 6 1 (.live [0, 2, 1] 7) = 3 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u1_2 : value p0312 p3021 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u2_1 : value p0312 p3021 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u3_1 : value p0312 p3021 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u4_1 : value p0312 p3021 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u5_1 : value p0312 p3021 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n5d2m3u1_0 : value p0312 p3021 0 5 2 (.live [1, 0] 3) = 38 := by
  refine node p0312 p3021 (states := [(.live [0, 2, 1] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p3021q0n6d1m7u0_2_1 (join4 p0312p3021q0n6d1m7u1_2 (join4 p0312p3021q0n6d1m7u2_1 (join4 p0312p3021q0n6d1m7u3_1 (join4 p0312p3021q0n6d1m7u4_1 (join4 p0312p3021q0n6d1m7u5_1 doneSum4))))))
theorem p0312p3021q0n6d1m7u0_3_1 : value p0312 p3021 0 6 1 (.live [0, 3, 1] 7) = 4 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u1_3 : value p0312 p3021 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u2_3 : value p0312 p3021 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u3_2 : value p0312 p3021 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u4_2 : value p0312 p3021 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u5_2 : value p0312 p3021 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n5d2m3u2_0 : value p0312 p3021 0 5 2 (.live [2, 0] 3) = 39 := by
  refine node p0312 p3021 (states := [(.live [0, 3, 1] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p3021q0n6d1m7u0_3_1 (join4 p0312p3021q0n6d1m7u1_3 (join4 p0312p3021q0n6d1m7u2_3 (join4 p0312p3021q0n6d1m7u3_2 (join4 p0312p3021q0n6d1m7u4_2 (join4 p0312p3021q0n6d1m7u5_2 doneSum4))))))
theorem p0312p3021q0n6d1m7u0_4_1 : value p0312 p3021 0 6 1 (.live [0, 4, 1] 7) = 5 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u1_4 : value p0312 p3021 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u2_4 : value p0312 p3021 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u3_4 : value p0312 p3021 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u4_3 : value p0312 p3021 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n6d1m7u5_3 : value p0312 p3021 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0312p3021q0n5d2m3u3_0 : value p0312 p3021 0 5 2 (.live [3, 0] 3) = 40 := by
  refine node p0312 p3021 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0312p3021q0n6d1m7u0_4_1 (join4 p0312p3021q0n6d1m7u1_4 (join4 p0312p3021q0n6d1m7u2_4 (join4 p0312p3021q0n6d1m7u3_4 (join4 p0312p3021q0n6d1m7u4_3 (join4 p0312p3021q0n6d1m7u5_3 doneSum4))))))
theorem p0312p3021q0n5d2m2u4_0_3 : value p0312 p3021 0 5 2 (.live [4, 0, 3] 2) = 0 :=
  forced_value p0312 p3021 0 5 2 2 [4, 0, 3] (by decide +kernel)
theorem p0312p3021q0n4d3m1u0_3_1 : value p0312 p3021 0 4 3 (.live [0, 3, 1] 1) = 155 := by
  refine node p0312 p3021 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0, 3] 2)]) (by decide +kernel) ?_
  exact (join4 p0312p3021q0n5d2m3u0_1 (join4 p0312p3021q0n5d2m3u1_0 (join4 p0312p3021q0n5d2m3u2_0 (join4 p0312p3021q0n5d2m3u3_0 (join4 p0312p3021q0n5d2m2u4_0_3 doneSum4)))))
theorem p0312p3021p0312q0r3 : (dpRun 4 p0312 p3021 p0312 3).1 = 155 := by
  exact low_end p0312 p3021 p0312 3 (u := [0, 3, 1]) (by decide) (by decide +kernel) p0312p3021q0n4d3m1u0_3_1
theorem beatp0312p3021 :
    (dpRun 4 p0312 p2031 p0312 5).2 * (dpRun 4 p0312 p3021 p3021 3).2 <
    (dpRun 4 p0312 p2031 p2031 5).1 * (dpRun 4 p0312 p3021 p0312 3).1 := by
  exact strict p0312p2031p0312q1r5 p0312p3021p3021q1r3 p0312p2031p2031q0r5 p0312p3021p0312q0r3 (by decide)
#print axioms beatp0312p3021
end Races.Cert
