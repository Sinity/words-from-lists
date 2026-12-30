import Races30.History1032Part9
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p3120q0n6d1m7u2_5_1 : value p1032 p3120 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u3_5_1 : value p1032 p3120 0 6 1 (.live [3, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u4_5_1 : value p1032 p3120 0 6 1 (.live [4, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u5_4 : value p1032 p3120 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n5d2m3u4_1 : value p1032 p3120 0 5 2 (.live [4, 1] 3) = 36 := by
  refine node p1032 p3120 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n6d1m7u0_5_2 (join4 p1032p3120q0n6d1m7u1_5_2 (join4 p1032p3120q0n6d1m7u2_5_1 (join4 p1032p3120q0n6d1m7u3_5_1 (join4 p1032p3120q0n6d1m7u4_5_1 (join4 p1032p3120q0n6d1m7u5_4 doneSum4))))))
theorem p1032p3120q0n4d3m1u1_0 : value p1032 p3120 0 4 3 (.live [1, 0] 1) = 163 := by
  refine node p1032 p3120 (states := [(.live [0, 2, 1] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n5d2m3u0_2_1 (join4 p1032p3120q0n5d2m3u1_2_0 (join4 p1032p3120q0n5d2m3u2_1 (join4 p1032p3120q0n5d2m3u3_1 (join4 p1032p3120q0n5d2m3u4_1 doneSum4)))))
theorem p1032p3120p1032q0r3 : (dpRun 4 p1032 p3120 p1032 3).1 = 163 := by
  exact low_end p1032 p3120 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p3120q0n4d3m1u1_0
theorem beatp1032p3120 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p3120 p3120 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p3120 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p3120p3120q1r3 p1032p2103p2103q0r7 p1032p3120p1032q0r3 (by decide)
theorem p1032p3210q1n4d3m1u3_2_1 : value p1032 p3210 1 4 3 (.live [3, 2, 1] 1) = 210 :=
  forced_value p1032 p3210 1 4 3 1 [3, 2, 1] (by decide +kernel)
theorem p1032p3210p3210q1r3 : (dpRun 4 p1032 p3210 p3210 3).2 = 210 := by
  exact high_end p1032 p3210 p3210 3 (u := [3, 2, 1]) (by decide) (by decide +kernel) p1032p3210q1n4d3m1u3_2_1
theorem p1032p3210q0n6d1m7u0 : value p1032 p3210 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m6u1_0 : value p1032 p3210 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p3210q0n6d1m7u2_0 : value p1032 p3210 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u3_0 : value p1032 p3210 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u4_0 : value p1032 p3210 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u5_0 : value p1032 p3210 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n5d2m3u0_2_1 : value p1032 p3210 0 5 2 (.live [0, 2, 1] 3) = 35 := by
  refine node p1032 p3210 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n6d1m7u0 (join4 p1032p3210q0n6d1m6u1_0 (join4 p1032p3210q0n6d1m7u2_0 (join4 p1032p3210q0n6d1m7u3_0 (join4 p1032p3210q0n6d1m7u4_0 (join4 p1032p3210q0n6d1m7u5_0 doneSum4))))))
theorem p1032p3210q0n6d1m7u1 : value p1032 p3210 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u2_1 : value p1032 p3210 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u3_1 : value p1032 p3210 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u4_1 : value p1032 p3210 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u5_1 : value p1032 p3210 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n5d2m3u1 : value p1032 p3210 0 5 2 (.live [1] 3) = 42 := by
  refine node p1032 p3210 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n6d1m7u0 (join4 p1032p3210q0n6d1m7u1 (join4 p1032p3210q0n6d1m7u2_1 (join4 p1032p3210q0n6d1m7u3_1 (join4 p1032p3210q0n6d1m7u4_1 (join4 p1032p3210q0n6d1m7u5_1 doneSum4))))))
theorem p1032p3210q0n6d1m7u0_3_2 : value p1032 p3210 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u1_3_2 : value p1032 p3210 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u2 : value p1032 p3210 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m6u3_2_1 : value p1032 p3210 0 6 1 (.live [3, 2, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [3, 2, 1] (by decide +kernel)
theorem p1032p3210q0n6d1m6u4_2_1 : value p1032 p3210 0 6 1 (.live [4, 2, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [4, 2, 1] (by decide +kernel)
theorem p1032p3210q0n6d1m6u5_2_1 : value p1032 p3210 0 6 1 (.live [5, 2, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [5, 2, 1] (by decide +kernel)
theorem p1032p3210q0n5d2m3u2_1_0 : value p1032 p3210 0 5 2 (.live [2, 1, 0] 3) = 18 := by
  refine node p1032 p3210 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2, 1] 6), (.live [4, 2, 1] 6), (.live [5, 2, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n6d1m7u0_3_2 (join4 p1032p3210q0n6d1m7u1_3_2 (join4 p1032p3210q0n6d1m7u2 (join4 p1032p3210q0n6d1m6u3_2_1 (join4 p1032p3210q0n6d1m6u4_2_1 (join4 p1032p3210q0n6d1m6u5_2_1 doneSum4))))))
theorem p1032p3210q0n6d1m7u0_4_2 : value p1032 p3210 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u1_4_2 : value p1032 p3210 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u3 : value p1032 p3210 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m6u4_3_1 : value p1032 p3210 0 6 1 (.live [4, 3, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [4, 3, 1] (by decide +kernel)
theorem p1032p3210q0n6d1m6u5_3_1 : value p1032 p3210 0 6 1 (.live [5, 3, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [5, 3, 1] (by decide +kernel)
theorem p1032p3210q0n5d2m3u3_1_0 : value p1032 p3210 0 5 2 (.live [3, 1, 0] 3) = 25 := by
  refine node p1032 p3210 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 1] 6), (.live [5, 3, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n6d1m7u0_4_2 (join4 p1032p3210q0n6d1m7u1_4_2 (join4 p1032p3210q0n6d1m7u2 (join4 p1032p3210q0n6d1m7u3 (join4 p1032p3210q0n6d1m6u4_3_1 (join4 p1032p3210q0n6d1m6u5_3_1 doneSum4))))))
theorem p1032p3210q0n6d1m7u0_5_2 : value p1032 p3210 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u1_5_2 : value p1032 p3210 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3210q0n6d1m7u4 : value p1032 p3210 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1032p3210q0n6d1m6u5_4_1 : value p1032 p3210 0 6 1 (.live [5, 4, 1] 6) = 0 :=
  forced_value p1032 p3210 0 6 1 6 [5, 4, 1] (by decide +kernel)
theorem p1032p3210q0n5d2m3u4_1_0 : value p1032 p3210 0 5 2 (.live [4, 1, 0] 3) = 32 := by
  refine node p1032 p3210 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n6d1m7u0_5_2 (join4 p1032p3210q0n6d1m7u1_5_2 (join4 p1032p3210q0n6d1m7u2 (join4 p1032p3210q0n6d1m7u3 (join4 p1032p3210q0n6d1m7u4 (join4 p1032p3210q0n6d1m6u5_4_1 doneSum4))))))
theorem p1032p3210q0n4d3m1u1_0 : value p1032 p3210 0 4 3 (.live [1, 0] 1) = 152 := by
  refine node p1032 p3210 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1, 0] 3), (.live [3, 1, 0] 3), (.live [4, 1, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p3210q0n5d2m3u0_2_1 (join4 p1032p3210q0n5d2m3u1 (join4 p1032p3210q0n5d2m3u2_1_0 (join4 p1032p3210q0n5d2m3u3_1_0 (join4 p1032p3210q0n5d2m3u4_1_0 doneSum4)))))
theorem p1032p3210p1032q0r3 : (dpRun 4 p1032 p3210 p1032 3).1 = 152 := by
  exact low_end p1032 p3210 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p3210q0n4d3m1u1_0
theorem beatp1032p3210 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p3210 p3210 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p3210 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p3210p3210q1r3 p1032p2103p2103q0r7 p1032p3210p1032q0r3 (by decide)
#print axioms beatp1032p3210
end Races.Cert
