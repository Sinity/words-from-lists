import Races30.History0321Part8
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p2103q0n6d1m7u5_2_0 : value p0321 p2103 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2103q0n5d2m3u2_0_4 : value p0321 p2103 0 5 2 (.live [2, 0, 4] 3) = 27 := by
  refine node p0321 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 0] 6), (.live [4, 2, 0] 6), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n6d1m7u0_3 (join4 p0321p2103q0n6d1m7u1_3 (join4 p0321p2103q0n6d1m7u2_3 (join4 p0321p2103q0n6d1m6u3_2_0 (join4 p0321p2103q0n6d1m6u4_2_0 (join4 p0321p2103q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p2103q0n6d1m7u0_4 : value p0321 p2103 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u1_4 : value p0321 p2103 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u2_4 : value p0321 p2103 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u3_4 : value p0321 p2103 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m6u4_3_0 : value p0321 p2103 0 6 1 (.live [4, 3, 0] 6) = 0 :=
  forced_value p0321 p2103 0 6 1 6 [4, 3, 0] (by decide +kernel)
theorem p0321p2103q0n6d1m7u5_3_0 : value p0321 p2103 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2103q0n5d2m3u3_0_4 : value p0321 p2103 0 5 2 (.live [3, 0, 4] 3) = 34 := by
  refine node p0321 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 0] 6), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n6d1m7u0_4 (join4 p0321p2103q0n6d1m7u1_4 (join4 p0321p2103q0n6d1m7u2_4 (join4 p0321p2103q0n6d1m7u3_4 (join4 p0321p2103q0n6d1m6u4_3_0 (join4 p0321p2103q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p2103q0n6d1m7u0_5 : value p0321 p2103 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u1_5 : value p0321 p2103 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u2_5 : value p0321 p2103 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u3_5 : value p0321 p2103 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u4_5 : value p0321 p2103 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2103q0n6d1m7u5_4_0 : value p0321 p2103 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2103q0n5d2m3u4_0 : value p0321 p2103 0 5 2 (.live [4, 0] 3) = 41 := by
  refine node p0321 p2103 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n6d1m7u0_5 (join4 p0321p2103q0n6d1m7u1_5 (join4 p0321p2103q0n6d1m7u2_5 (join4 p0321p2103q0n6d1m7u3_5 (join4 p0321p2103q0n6d1m7u4_5 (join4 p0321p2103q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p2103q0n4d3m1u0_3 : value p0321 p2103 0 4 3 (.live [0, 3] 1) = 163 := by
  refine node p0321 p2103 (states := [(.live [0, 1] 3), (.live [1, 0, 4] 3), (.live [2, 0, 4] 3), (.live [3, 0, 4] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2103q0n5d2m3u0_1 (join4 p0321p2103q0n5d2m3u1_0_4 (join4 p0321p2103q0n5d2m3u2_0_4 (join4 p0321p2103q0n5d2m3u3_0_4 (join4 p0321p2103q0n5d2m3u4_0 doneSum4)))))
theorem p0321p2103p0321q0r3 : (dpRun 4 p0321 p2103 p0321 3).1 = 163 := by
  exact low_end p0321 p2103 p0321 3 (u := [0, 3]) (by decide) (by decide +kernel) p0321p2103q0n4d3m1u0_3
theorem beatp0321p2103 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2103 p2103 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2103 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2103p2103q1r3 p0321p1032p1032q0r7 p0321p2103p0321q0r3 (by decide)
theorem p0321p2130q1n4d3m1u2_1 : value p0321 p2130 1 4 3 (.live [2, 1] 1) = 210 :=
  forced_value p0321 p2130 1 4 3 1 [2, 1] (by decide +kernel)
theorem p0321p2130p2130q1r3 : (dpRun 4 p0321 p2130 p2130 3).2 = 210 := by
  exact high_end p0321 p2130 p2130 3 (u := [2, 1]) (by decide) (by decide +kernel) p0321p2130q1n4d3m1u2_1
theorem p0321p2130q0n6d1m7u0 : value p0321 p2130 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u1_0 : value p0321 p2130 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u2_0 : value p0321 p2130 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u3_0 : value p0321 p2130 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u4_0 : value p0321 p2130 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u5_0 : value p0321 p2130 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2130q0n5d2m3u0 : value p0321 p2130 0 5 2 (.live [0] 3) = 42 := by
  refine node p0321 p2130 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n6d1m7u0 (join4 p0321p2130q0n6d1m7u1_0 (join4 p0321p2130q0n6d1m7u2_0 (join4 p0321p2130q0n6d1m7u3_0 (join4 p0321p2130q0n6d1m7u4_0 (join4 p0321p2130q0n6d1m7u5_0 doneSum4))))))
theorem p0321p2130q0n6d1m7u1_2_0 : value p0321 p2130 0 6 1 (.live [1, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u2_1_0 : value p0321 p2130 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u3_1_0 : value p0321 p2130 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u4_1_0 : value p0321 p2130 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u5_1_0 : value p0321 p2130 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n5d2m3u1_0 : value p0321 p2130 0 5 2 (.live [1, 0] 3) = 37 := by
  refine node p0321 p2130 (states := [(.live [0] 7), (.live [1, 2, 0] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n6d1m7u0 (join4 p0321p2130q0n6d1m7u1_2_0 (join4 p0321p2130q0n6d1m7u2_1_0 (join4 p0321p2130q0n6d1m7u3_1_0 (join4 p0321p2130q0n6d1m7u4_1_0 (join4 p0321p2130q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p2130q0n6d1m7u1_3_0 : value p0321 p2130 0 6 1 (.live [1, 3, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u2_3_0 : value p0321 p2130 0 6 1 (.live [2, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u3_2_0 : value p0321 p2130 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u4_2_0 : value p0321 p2130 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u5_2_0 : value p0321 p2130 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n5d2m3u2_0 : value p0321 p2130 0 5 2 (.live [2, 0] 3) = 36 := by
  refine node p0321 p2130 (states := [(.live [0] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n6d1m7u0 (join4 p0321p2130q0n6d1m7u1_3_0 (join4 p0321p2130q0n6d1m7u2_3_0 (join4 p0321p2130q0n6d1m7u3_2_0 (join4 p0321p2130q0n6d1m7u4_2_0 (join4 p0321p2130q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p2130q0n6d1m7u1_4_0 : value p0321 p2130 0 6 1 (.live [1, 4, 0] 7) = 4 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u2_4_0 : value p0321 p2130 0 6 1 (.live [2, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u3_4_0 : value p0321 p2130 0 6 1 (.live [3, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u4_3_0 : value p0321 p2130 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u5_3_0 : value p0321 p2130 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n5d2m3u3_0 : value p0321 p2130 0 5 2 (.live [3, 0] 3) = 34 := by
  refine node p0321 p2130 (states := [(.live [0] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n6d1m7u0 (join4 p0321p2130q0n6d1m7u1_4_0 (join4 p0321p2130q0n6d1m7u2_4_0 (join4 p0321p2130q0n6d1m7u3_4_0 (join4 p0321p2130q0n6d1m7u4_3_0 (join4 p0321p2130q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p2130q0n6d1m7u1_5_0 : value p0321 p2130 0 6 1 (.live [1, 5, 0] 7) = 3 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u2_5_0 : value p0321 p2130 0 6 1 (.live [2, 5, 0] 7) = 4 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u3_5_0 : value p0321 p2130 0 6 1 (.live [3, 5, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u4_5_0 : value p0321 p2130 0 6 1 (.live [4, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n6d1m7u5_4_0 : value p0321 p2130 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2130q0n5d2m3u4_0 : value p0321 p2130 0 5 2 (.live [4, 0] 3) = 31 := by
  refine node p0321 p2130 (states := [(.live [0] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n6d1m7u0 (join4 p0321p2130q0n6d1m7u1_5_0 (join4 p0321p2130q0n6d1m7u2_5_0 (join4 p0321p2130q0n6d1m7u3_5_0 (join4 p0321p2130q0n6d1m7u4_5_0 (join4 p0321p2130q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p2130q0n4d3m1u0 : value p0321 p2130 0 4 3 (.live [0] 1) = 180 := by
  refine node p0321 p2130 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2130q0n5d2m3u0 (join4 p0321p2130q0n5d2m3u1_0 (join4 p0321p2130q0n5d2m3u2_0 (join4 p0321p2130q0n5d2m3u3_0 (join4 p0321p2130q0n5d2m3u4_0 doneSum4)))))
theorem p0321p2130p0321q0r3 : (dpRun 4 p0321 p2130 p0321 3).1 = 180 := by
  exact low_end p0321 p2130 p0321 3 (u := [0]) (by decide) (by decide +kernel) p0321p2130q0n4d3m1u0
theorem beatp0321p2130 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2130 p2130 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2130 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2130p2130q1r3 p0321p1032p1032q0r7 p0321p2130p0321q0r3 (by decide)
theorem p0321p2301q1n4d3m1u2_3 : value p0321 p2301 1 4 3 (.live [2, 3] 1) = 210 :=
  forced_value p0321 p2301 1 4 3 1 [2, 3] (by decide +kernel)
theorem p0321p2301p2301q1r3 : (dpRun 4 p0321 p2301 p2301 3).2 = 210 := by
  exact high_end p0321 p2301 p2301 3 (u := [2, 3]) (by decide) (by decide +kernel) p0321p2301q1n4d3m1u2_3
theorem p0321p2301q0n6d1m7u0_1 : value p0321 p2301 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u1_0 : value p0321 p2301 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u2_0_1 : value p0321 p2301 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u3_0_1 : value p0321 p2301 0 6 1 (.live [3, 0, 1] 7) = 5 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u4_0_1 : value p0321 p2301 0 6 1 (.live [4, 0, 1] 7) = 4 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u5_0_1 : value p0321 p2301 0 6 1 (.live [5, 0, 1] 7) = 3 := by
  decide +kernel
theorem p0321p2301q0n5d2m3u0_1 : value p0321 p2301 0 5 2 (.live [0, 1] 3) = 32 := by
  refine node p0321 p2301 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n6d1m7u0_1 (join4 p0321p2301q0n6d1m7u1_0 (join4 p0321p2301q0n6d1m7u2_0_1 (join4 p0321p2301q0n6d1m7u3_0_1 (join4 p0321p2301q0n6d1m7u4_0_1 (join4 p0321p2301q0n6d1m7u5_0_1 doneSum4))))))
theorem p0321p2301q0n6d1m7u0_2 : value p0321 p2301 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u1_2 : value p0321 p2301 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u2_1_0 : value p0321 p2301 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u3_1_0 : value p0321 p2301 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u4_1_0 : value p0321 p2301 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u5_1_0 : value p0321 p2301 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n5d2m3u1_0 : value p0321 p2301 0 5 2 (.live [1, 0] 3) = 38 := by
  refine node p0321 p2301 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n6d1m7u0_2 (join4 p0321p2301q0n6d1m7u1_2 (join4 p0321p2301q0n6d1m7u2_1_0 (join4 p0321p2301q0n6d1m7u3_1_0 (join4 p0321p2301q0n6d1m7u4_1_0 (join4 p0321p2301q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p2301q0n6d1m7u0_3 : value p0321 p2301 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u1_3 : value p0321 p2301 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u2_3 : value p0321 p2301 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u3_2_0 : value p0321 p2301 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u4_2_0 : value p0321 p2301 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u5_2_0 : value p0321 p2301 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n5d2m3u2_0 : value p0321 p2301 0 5 2 (.live [2, 0] 3) = 39 := by
  refine node p0321 p2301 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n6d1m7u0_3 (join4 p0321p2301q0n6d1m7u1_3 (join4 p0321p2301q0n6d1m7u2_3 (join4 p0321p2301q0n6d1m7u3_2_0 (join4 p0321p2301q0n6d1m7u4_2_0 (join4 p0321p2301q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p2301q0n6d1m7u0_4 : value p0321 p2301 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u1_4 : value p0321 p2301 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u2_4 : value p0321 p2301 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u3_4 : value p0321 p2301 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u4_3_0 : value p0321 p2301 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u5_3_0 : value p0321 p2301 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n5d2m3u3_0 : value p0321 p2301 0 5 2 (.live [3, 0] 3) = 40 := by
  refine node p0321 p2301 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n6d1m7u0_4 (join4 p0321p2301q0n6d1m7u1_4 (join4 p0321p2301q0n6d1m7u2_4 (join4 p0321p2301q0n6d1m7u3_4 (join4 p0321p2301q0n6d1m7u4_3_0 (join4 p0321p2301q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p2301q0n6d1m7u0_5 : value p0321 p2301 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u1_5 : value p0321 p2301 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u2_5 : value p0321 p2301 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m7u3_5 : value p0321 p2301 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0321p2301q0n6d1m6u4_5 : value p0321 p2301 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p0321 p2301 0 6 1 6 [4, 5] (by decide +kernel)
theorem p0321p2301q0n6d1m7u5_4_0 : value p0321 p2301 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p2301q0n5d2m3u4_0_3 : value p0321 p2301 0 5 2 (.live [4, 0, 3] 3) = 34 := by
  refine node p0321 p2301 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 6), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n6d1m7u0_5 (join4 p0321p2301q0n6d1m7u1_5 (join4 p0321p2301q0n6d1m7u2_5 (join4 p0321p2301q0n6d1m7u3_5 (join4 p0321p2301q0n6d1m6u4_5 (join4 p0321p2301q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p2301q0n4d3m1u0_3 : value p0321 p2301 0 4 3 (.live [0, 3] 1) = 183 := by
  refine node p0321 p2301 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2301q0n5d2m3u0_1 (join4 p0321p2301q0n5d2m3u1_0 (join4 p0321p2301q0n5d2m3u2_0 (join4 p0321p2301q0n5d2m3u3_0 (join4 p0321p2301q0n5d2m3u4_0_3 doneSum4)))))
theorem p0321p2301p0321q0r3 : (dpRun 4 p0321 p2301 p0321 3).1 = 183 := by
  exact low_end p0321 p2301 p0321 3 (u := [0, 3]) (by decide) (by decide +kernel) p0321p2301q0n4d3m1u0_3
theorem beatp0321p2301 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2301 p2301 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2301 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2301p2301q1r3 p0321p1032p1032q0r7 p0321p2301p0321q0r3 (by decide)
theorem p0321p2310q1n4d3m1u2 : value p0321 p2310 1 4 3 (.live [2] 1) = 210 :=
  forced_value p0321 p2310 1 4 3 1 [2] (by decide +kernel)
theorem p0321p2310p2310q1r3 : (dpRun 4 p0321 p2310 p2310 3).2 = 210 := by
  exact high_end p0321 p2310 p2310 3 (u := [2]) (by decide) (by decide +kernel) p0321p2310q1n4d3m1u2
theorem p0321p2310q0n6d1m7u0 : value p0321 p2310 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u1_0 : value p0321 p2310 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u2_0 : value p0321 p2310 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u3_0 : value p0321 p2310 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u4_0 : value p0321 p2310 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u5_0 : value p0321 p2310 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n5d2m3u0 : value p0321 p2310 0 5 2 (.live [0] 3) = 42 := by
  refine node p0321 p2310 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n6d1m7u0 (join4 p0321p2310q0n6d1m7u1_0 (join4 p0321p2310q0n6d1m7u2_0 (join4 p0321p2310q0n6d1m7u3_0 (join4 p0321p2310q0n6d1m7u4_0 (join4 p0321p2310q0n6d1m7u5_0 doneSum4))))))
theorem p0321p2310q0n6d1m7u1 : value p0321 p2310 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u2_1_0 : value p0321 p2310 0 6 1 (.live [2, 1, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u3_1_0 : value p0321 p2310 0 6 1 (.live [3, 1, 0] 7) = 4 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u4_1_0 : value p0321 p2310 0 6 1 (.live [4, 1, 0] 7) = 3 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u5_1_0 : value p0321 p2310 0 6 1 (.live [5, 1, 0] 7) = 2 := by
  decide +kernel
theorem p0321p2310q0n5d2m3u1_0 : value p0321 p2310 0 5 2 (.live [1, 0] 3) = 28 := by
  refine node p0321 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n6d1m7u0 (join4 p0321p2310q0n6d1m7u1 (join4 p0321p2310q0n6d1m7u2_1_0 (join4 p0321p2310q0n6d1m7u3_1_0 (join4 p0321p2310q0n6d1m7u4_1_0 (join4 p0321p2310q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p2310q0n6d1m7u2 : value p0321 p2310 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u3_2_0 : value p0321 p2310 0 6 1 (.live [3, 2, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u4_2_0 : value p0321 p2310 0 6 1 (.live [4, 2, 0] 7) = 4 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u5_2_0 : value p0321 p2310 0 6 1 (.live [5, 2, 0] 7) = 3 := by
  decide +kernel
theorem p0321p2310q0n5d2m3u2_0 : value p0321 p2310 0 5 2 (.live [2, 0] 3) = 33 := by
  refine node p0321 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n6d1m7u0 (join4 p0321p2310q0n6d1m7u1 (join4 p0321p2310q0n6d1m7u2 (join4 p0321p2310q0n6d1m7u3_2_0 (join4 p0321p2310q0n6d1m7u4_2_0 (join4 p0321p2310q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p2310q0n6d1m7u3 : value p0321 p2310 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u4_3_0 : value p0321 p2310 0 6 1 (.live [4, 3, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u5_3_0 : value p0321 p2310 0 6 1 (.live [5, 3, 0] 7) = 4 := by
  decide +kernel
theorem p0321p2310q0n5d2m3u3_0 : value p0321 p2310 0 5 2 (.live [3, 0] 3) = 37 := by
  refine node p0321 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n6d1m7u0 (join4 p0321p2310q0n6d1m7u1 (join4 p0321p2310q0n6d1m7u2 (join4 p0321p2310q0n6d1m7u3 (join4 p0321p2310q0n6d1m7u4_3_0 (join4 p0321p2310q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p2310q0n6d1m7u4 : value p0321 p2310 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0321p2310q0n6d1m7u5_4_0 : value p0321 p2310 0 6 1 (.live [5, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p2310q0n5d2m3u4_0 : value p0321 p2310 0 5 2 (.live [4, 0] 3) = 40 := by
  refine node p0321 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n6d1m7u0 (join4 p0321p2310q0n6d1m7u1 (join4 p0321p2310q0n6d1m7u2 (join4 p0321p2310q0n6d1m7u3 (join4 p0321p2310q0n6d1m7u4 (join4 p0321p2310q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p2310q0n4d3m1u0 : value p0321 p2310 0 4 3 (.live [0] 1) = 180 := by
  refine node p0321 p2310 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p2310q0n5d2m3u0 (join4 p0321p2310q0n5d2m3u1_0 (join4 p0321p2310q0n5d2m3u2_0 (join4 p0321p2310q0n5d2m3u3_0 (join4 p0321p2310q0n5d2m3u4_0 doneSum4)))))
theorem p0321p2310p0321q0r3 : (dpRun 4 p0321 p2310 p0321 3).1 = 180 := by
  exact low_end p0321 p2310 p0321 3 (u := [0]) (by decide) (by decide +kernel) p0321p2310q0n4d3m1u0
theorem beatp0321p2310 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p2310 p2310 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p2310 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p2310p2310q1r3 p0321p1032p1032q0r7 p0321p2310p0321q0r3 (by decide)
theorem p0321p3021q1n6d4m7u0 : value p0321 p3021 1 6 4 (.live [0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u1_0 : value p0321 p3021 1 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u2_0 : value p0321 p3021 1 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u3_0 : value p0321 p3021 1 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u4_0 : value p0321 p3021 1 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n8d2m8u0 : value p0321 p3021 1 8 2 (.live [0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u1_0 : value p0321 p3021 1 8 2 (.live [1, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u2_0 : value p0321 p3021 1 8 2 (.live [2, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u3_0 : value p0321 p3021 1 8 2 (.live [3, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u4_0 : value p0321 p3021 1 8 2 (.live [4, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u5_0 : value p0321 p3021 1 8 2 (.live [5, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_0 : value p0321 p3021 1 8 2 (.live [6, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m9u7_0 : value p0321 p3021 1 8 2 (.live [7, 0] 9) = 90 :=
  forced_value p0321 p3021 1 8 2 9 [7, 0] (by decide +kernel)
theorem p0321p3021q1n7d3m12u0_6_1 : value p0321 p3021 1 7 3 (.live [0, 6, 1] 12) = 90 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1_0 (join4 p0321p3021q1n8d2m8u2_0 (join4 p0321p3021q1n8d2m8u3_0 (join4 p0321p3021q1n8d2m8u4_0 (join4 p0321p3021q1n8d2m8u5_0 (join4 p0321p3021q1n8d2m8u6_0 (join4 p0321p3021q1n8d2m9u7_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u1 : value p0321 p3021 1 8 2 (.live [1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u2_1 : value p0321 p3021 1 8 2 (.live [2, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u3_1 : value p0321 p3021 1 8 2 (.live [3, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u4_1 : value p0321 p3021 1 8 2 (.live [4, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u5_1 : value p0321 p3021 1 8 2 (.live [5, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_1 : value p0321 p3021 1 8 2 (.live [6, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_1 : value p0321 p3021 1 8 2 (.live [7, 1] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u1 : value p0321 p3021 1 7 3 (.live [1] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2_1 (join4 p0321p3021q1n8d2m8u3_1 (join4 p0321p3021q1n8d2m8u4_1 (join4 p0321p3021q1n8d2m8u5_1 (join4 p0321p3021q1n8d2m8u6_1 (join4 p0321p3021q1n8d2m8u7_1 doneSum4))))))))
theorem p0321p3021q1n8d2m8u2 : value p0321 p3021 1 8 2 (.live [2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u3_2 : value p0321 p3021 1 8 2 (.live [3, 2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u4_2 : value p0321 p3021 1 8 2 (.live [4, 2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u5_2 : value p0321 p3021 1 8 2 (.live [5, 2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_2 : value p0321 p3021 1 8 2 (.live [6, 2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_2 : value p0321 p3021 1 8 2 (.live [7, 2] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u2 : value p0321 p3021 1 7 3 (.live [2] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3_2 (join4 p0321p3021q1n8d2m8u4_2 (join4 p0321p3021q1n8d2m8u5_2 (join4 p0321p3021q1n8d2m8u6_2 (join4 p0321p3021q1n8d2m8u7_2 doneSum4))))))))
theorem p0321p3021q1n8d2m8u3 : value p0321 p3021 1 8 2 (.live [3] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u4_3 : value p0321 p3021 1 8 2 (.live [4, 3] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u5_3 : value p0321 p3021 1 8 2 (.live [5, 3] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_3 : value p0321 p3021 1 8 2 (.live [6, 3] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_3 : value p0321 p3021 1 8 2 (.live [7, 3] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u3 : value p0321 p3021 1 7 3 (.live [3] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4_3 (join4 p0321p3021q1n8d2m8u5_3 (join4 p0321p3021q1n8d2m8u6_3 (join4 p0321p3021q1n8d2m8u7_3 doneSum4))))))))
end Races.Cert
