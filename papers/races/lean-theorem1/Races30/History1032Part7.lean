import Races30.History1032Part6
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2031q0n6d1m6u2_0 : value p1032 p2031 0 6 1 (.live [2, 0] 6) = 0 :=
  forced_value p1032 p2031 0 6 1 6 [2, 0] (by decide +kernel)
theorem p1032p2031q0n6d1m7u3_0 : value p1032 p2031 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u4_0 : value p1032 p2031 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u5_0 : value p1032 p2031 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n5d2m3u0_2_1 : value p1032 p2031 0 5 2 (.live [0, 2, 1] 3) = 28 := by
  refine node p1032 p2031 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n6d1m7u0 (join4 p1032p2031q0n6d1m6u1_0 (join4 p1032p2031q0n6d1m6u2_0 (join4 p1032p2031q0n6d1m7u3_0 (join4 p1032p2031q0n6d1m7u4_0 (join4 p1032p2031q0n6d1m7u5_0 doneSum4))))))
theorem p1032p2031q0n6d1m7u1 : value p1032 p2031 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u2_1 : value p1032 p2031 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u3_1 : value p1032 p2031 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u4_1 : value p1032 p2031 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u5_1 : value p1032 p2031 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n5d2m3u1 : value p1032 p2031 0 5 2 (.live [1] 3) = 42 := by
  refine node p1032 p2031 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n6d1m7u0 (join4 p1032p2031q0n6d1m7u1 (join4 p1032p2031q0n6d1m7u2_1 (join4 p1032p2031q0n6d1m7u3_1 (join4 p1032p2031q0n6d1m7u4_1 (join4 p1032p2031q0n6d1m7u5_1 doneSum4))))))
theorem p1032p2031q0n6d1m7u0_3_2 : value p1032 p2031 0 6 1 (.live [0, 3, 2] 7) = 4 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u1_3_2 : value p1032 p2031 0 6 1 (.live [1, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u2 : value p1032 p2031 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u3_2 : value p1032 p2031 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u4_2 : value p1032 p2031 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u5_2 : value p1032 p2031 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n5d2m3u2_1 : value p1032 p2031 0 5 2 (.live [2, 1] 3) = 37 := by
  refine node p1032 p2031 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n6d1m7u0_3_2 (join4 p1032p2031q0n6d1m7u1_3_2 (join4 p1032p2031q0n6d1m7u2 (join4 p1032p2031q0n6d1m7u3_2 (join4 p1032p2031q0n6d1m7u4_2 (join4 p1032p2031q0n6d1m7u5_2 doneSum4))))))
theorem p1032p2031q0n6d1m7u0_4_2 : value p1032 p2031 0 6 1 (.live [0, 4, 2] 7) = 3 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u1_4_2 : value p1032 p2031 0 6 1 (.live [1, 4, 2] 7) = 4 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u3 : value p1032 p2031 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u4_3 : value p1032 p2031 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u5_3 : value p1032 p2031 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n5d2m3u3_1 : value p1032 p2031 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1032 p2031 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n6d1m7u0_4_2 (join4 p1032p2031q0n6d1m7u1_4_2 (join4 p1032p2031q0n6d1m7u2 (join4 p1032p2031q0n6d1m7u3 (join4 p1032p2031q0n6d1m7u4_3 (join4 p1032p2031q0n6d1m7u5_3 doneSum4))))))
theorem p1032p2031q0n6d1m7u0_5_2 : value p1032 p2031 0 6 1 (.live [0, 5, 2] 7) = 2 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u1_5_2 : value p1032 p2031 0 6 1 (.live [1, 5, 2] 7) = 3 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u4 : value p1032 p2031 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n6d1m7u5_4 : value p1032 p2031 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2031q0n5d2m3u4_1 : value p1032 p2031 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1032 p2031 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n6d1m7u0_5_2 (join4 p1032p2031q0n6d1m7u1_5_2 (join4 p1032p2031q0n6d1m7u2 (join4 p1032p2031q0n6d1m7u3 (join4 p1032p2031q0n6d1m7u4 (join4 p1032p2031q0n6d1m7u5_4 doneSum4))))))
theorem p1032p2031q0n4d3m1u1_0 : value p1032 p2031 0 4 3 (.live [1, 0] 1) = 175 := by
  refine node p1032 p2031 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2031q0n5d2m3u0_2_1 (join4 p1032p2031q0n5d2m3u1 (join4 p1032p2031q0n5d2m3u2_1 (join4 p1032p2031q0n5d2m3u3_1 (join4 p1032p2031q0n5d2m3u4_1 doneSum4)))))
theorem p1032p2031p1032q0r3 : (dpRun 4 p1032 p2031 p1032 3).1 = 175 := by
  exact low_end p1032 p2031 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p2031q0n4d3m1u1_0
theorem beatp1032p2031 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p2031 p2031 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p2031 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p2031p2031q1r3 p1032p2103p2103q0r7 p1032p2031p1032q0r3 (by decide)
theorem p1032p2130q1n4d3m1u2_1 : value p1032 p2130 1 4 3 (.live [2, 1] 1) = 210 :=
  forced_value p1032 p2130 1 4 3 1 [2, 1] (by decide +kernel)
theorem p1032p2130p2130q1r3 : (dpRun 4 p1032 p2130 p2130 3).2 = 210 := by
  exact high_end p1032 p2130 p2130 3 (u := [2, 1]) (by decide) (by decide +kernel) p1032p2130q1n4d3m1u2_1
theorem p1032p2130q0n6d1m7u0 : value p1032 p2130 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m6u1_0 : value p1032 p2130 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p2130 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p2130q0n6d1m7u2_0 : value p1032 p2130 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u3_0 : value p1032 p2130 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u4_0 : value p1032 p2130 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u5_0 : value p1032 p2130 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n5d2m3u0_2_1 : value p1032 p2130 0 5 2 (.live [0, 2, 1] 3) = 35 := by
  refine node p1032 p2130 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n6d1m7u0 (join4 p1032p2130q0n6d1m6u1_0 (join4 p1032p2130q0n6d1m7u2_0 (join4 p1032p2130q0n6d1m7u3_0 (join4 p1032p2130q0n6d1m7u4_0 (join4 p1032p2130q0n6d1m7u5_0 doneSum4))))))
theorem p1032p2130q0n6d1m7u1 : value p1032 p2130 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m6u2_1 : value p1032 p2130 0 6 1 (.live [2, 1] 6) = 0 :=
  forced_value p1032 p2130 0 6 1 6 [2, 1] (by decide +kernel)
theorem p1032p2130q0n6d1m7u3_1 : value p1032 p2130 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u4_1 : value p1032 p2130 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u5_1 : value p1032 p2130 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n5d2m3u1_2_0 : value p1032 p2130 0 5 2 (.live [1, 2, 0] 3) = 35 := by
  refine node p1032 p2130 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 6), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n6d1m7u0 (join4 p1032p2130q0n6d1m7u1 (join4 p1032p2130q0n6d1m6u2_1 (join4 p1032p2130q0n6d1m7u3_1 (join4 p1032p2130q0n6d1m7u4_1 (join4 p1032p2130q0n6d1m7u5_1 doneSum4))))))
theorem p1032p2130q0n6d1m7u0_3_2 : value p1032 p2130 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u1_3_2 : value p1032 p2130 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u2_3_1 : value p1032 p2130 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u3_2 : value p1032 p2130 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u4_2 : value p1032 p2130 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u5_2 : value p1032 p2130 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n5d2m3u2_1 : value p1032 p2130 0 5 2 (.live [2, 1] 3) = 38 := by
  refine node p1032 p2130 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n6d1m7u0_3_2 (join4 p1032p2130q0n6d1m7u1_3_2 (join4 p1032p2130q0n6d1m7u2_3_1 (join4 p1032p2130q0n6d1m7u3_2 (join4 p1032p2130q0n6d1m7u4_2 (join4 p1032p2130q0n6d1m7u5_2 doneSum4))))))
theorem p1032p2130q0n6d1m7u0_4_2 : value p1032 p2130 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u1_4_2 : value p1032 p2130 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u2_4_1 : value p1032 p2130 0 6 1 (.live [2, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u3_4_1 : value p1032 p2130 0 6 1 (.live [3, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u4_3 : value p1032 p2130 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u5_3 : value p1032 p2130 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n5d2m3u3_1 : value p1032 p2130 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1032 p2130 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n6d1m7u0_4_2 (join4 p1032p2130q0n6d1m7u1_4_2 (join4 p1032p2130q0n6d1m7u2_4_1 (join4 p1032p2130q0n6d1m7u3_4_1 (join4 p1032p2130q0n6d1m7u4_3 (join4 p1032p2130q0n6d1m7u5_3 doneSum4))))))
theorem p1032p2130q0n6d1m7u0_5_2 : value p1032 p2130 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u1_5_2 : value p1032 p2130 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u2_5_1 : value p1032 p2130 0 6 1 (.live [2, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u3_5_1 : value p1032 p2130 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u4_5_1 : value p1032 p2130 0 6 1 (.live [4, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1032p2130q0n6d1m7u5_4 : value p1032 p2130 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p2130q0n5d2m3u4_1 : value p1032 p2130 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1032 p2130 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n6d1m7u0_5_2 (join4 p1032p2130q0n6d1m7u1_5_2 (join4 p1032p2130q0n6d1m7u2_5_1 (join4 p1032p2130q0n6d1m7u3_5_1 (join4 p1032p2130q0n6d1m7u4_5_1 (join4 p1032p2130q0n6d1m7u5_4 doneSum4))))))
theorem p1032p2130q0n4d3m1u1_0 : value p1032 p2130 0 4 3 (.live [1, 0] 1) = 177 := by
  refine node p1032 p2130 (states := [(.live [0, 2, 1] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2130q0n5d2m3u0_2_1 (join4 p1032p2130q0n5d2m3u1_2_0 (join4 p1032p2130q0n5d2m3u2_1 (join4 p1032p2130q0n5d2m3u3_1 (join4 p1032p2130q0n5d2m3u4_1 doneSum4)))))
theorem p1032p2130p1032q0r3 : (dpRun 4 p1032 p2130 p1032 3).1 = 177 := by
  exact low_end p1032 p2130 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p2130q0n4d3m1u1_0
theorem beatp1032p2130 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p2130 p2130 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p2130 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p2130p2130q1r3 p1032p2103p2103q0r7 p1032p2130p1032q0r3 (by decide)
theorem p1032p2310q1n6d4m7u0 : value p1032 p2310 1 6 4 (.live [0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u1_0 : value p1032 p2310 1 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u2_0 : value p1032 p2310 1 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u3_0 : value p1032 p2310 1 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u4_0 : value p1032 p2310 1 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u5_0 : value p1032 p2310 1 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n5d5m3u0 : value p1032 p2310 1 5 5 (.live [0] 3) = 30240 := by
  refine node p1032 p2310 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n6d4m7u0 (join4 p1032p2310q1n6d4m7u1_0 (join4 p1032p2310q1n6d4m7u2_0 (join4 p1032p2310q1n6d4m7u3_0 (join4 p1032p2310q1n6d4m7u4_0 (join4 p1032p2310q1n6d4m7u5_0 doneSum4))))))
theorem p1032p2310q1n6d4m7u1 : value p1032 p2310 1 6 4 (.live [1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u2_1 : value p1032 p2310 1 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u3_1 : value p1032 p2310 1 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u4_1 : value p1032 p2310 1 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u5_1 : value p1032 p2310 1 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n5d5m3u1 : value p1032 p2310 1 5 5 (.live [1] 3) = 30240 := by
  refine node p1032 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n6d4m7u0 (join4 p1032p2310q1n6d4m7u1 (join4 p1032p2310q1n6d4m7u2_1 (join4 p1032p2310q1n6d4m7u3_1 (join4 p1032p2310q1n6d4m7u4_1 (join4 p1032p2310q1n6d4m7u5_1 doneSum4))))))
theorem p1032p2310q1n6d4m7u2 : value p1032 p2310 1 6 4 (.live [2] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u3_2 : value p1032 p2310 1 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u4_2 : value p1032 p2310 1 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u5_2 : value p1032 p2310 1 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n5d5m3u2 : value p1032 p2310 1 5 5 (.live [2] 3) = 30240 := by
  refine node p1032 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n6d4m7u0 (join4 p1032p2310q1n6d4m7u1 (join4 p1032p2310q1n6d4m7u2 (join4 p1032p2310q1n6d4m7u3_2 (join4 p1032p2310q1n6d4m7u4_2 (join4 p1032p2310q1n6d4m7u5_2 doneSum4))))))
theorem p1032p2310q1n9d1m8u0 : value p1032 p2310 1 9 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u1_0 : value p1032 p2310 1 9 1 (.live [1, 0] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [1, 0] (by decide +kernel)
theorem p1032p2310q1n9d1m8u2_0 : value p1032 p2310 1 9 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_0 : value p1032 p2310 1 9 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_0 : value p1032 p2310 1 9 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_0 : value p1032 p2310 1 9 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_0 : value p1032 p2310 1 9 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_0 : value p1032 p2310 1 9 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_0 : value p1032 p2310 1 9 1 (.live [8, 0] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u0_2_1 : value p1032 p2310 1 8 2 (.live [0, 2, 1] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m8u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u1 : value p1032 p2310 1 9 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_1 : value p1032 p2310 1 9 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_1 : value p1032 p2310 1 9 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_1 : value p1032 p2310 1 9 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_1 : value p1032 p2310 1 9 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_1 : value p1032 p2310 1 9 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_1 : value p1032 p2310 1 9 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_1 : value p1032 p2310 1 9 1 (.live [8, 1] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u1 : value p1032 p2310 1 8 2 (.live [1] 12) = 0 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m8u1 (join4 p1032p2310q1n9d1m8u2_1 (join4 p1032p2310q1n9d1m8u3_1 (join4 p1032p2310q1n9d1m8u4_1 (join4 p1032p2310q1n9d1m8u5_1 (join4 p1032p2310q1n9d1m8u6_1 (join4 p1032p2310q1n9d1m8u7_1 (join4 p1032p2310q1n9d1m8u8_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_3_2 : value p1032 p2310 1 9 1 (.live [0, 3, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_3_2 : value p1032 p2310 1 9 1 (.live [1, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u2 : value p1032 p2310 1 9 1 (.live [2] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [2] (by decide +kernel)
theorem p1032p2310q1n9d1m8u3_2_1 : value p1032 p2310 1 9 1 (.live [3, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_2_1 : value p1032 p2310 1 9 1 (.live [4, 2, 1] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_2_1 : value p1032 p2310 1 9 1 (.live [5, 2, 1] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_2_1 : value p1032 p2310 1 9 1 (.live [6, 2, 1] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_2_1 : value p1032 p2310 1 9 1 (.live [7, 2, 1] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_2_1 : value p1032 p2310 1 9 1 (.live [8, 2, 1] 8) = 6 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u2_1_0 : value p1032 p2310 1 8 2 (.live [2, 1, 0] 12) = 34 := by
  refine node p1032 p2310 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2] 9), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8), (.live [7, 2, 1] 8), (.live [8, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_3_2 (join4 p1032p2310q1n9d1m8u1_3_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m8u3_2_1 (join4 p1032p2310q1n9d1m8u4_2_1 (join4 p1032p2310q1n9d1m8u5_2_1 (join4 p1032p2310q1n9d1m8u6_2_1 (join4 p1032p2310q1n9d1m8u7_2_1 (join4 p1032p2310q1n9d1m8u8_2_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_4_2 : value p1032 p2310 1 9 1 (.live [0, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_4_2 : value p1032 p2310 1 9 1 (.live [1, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u3 : value p1032 p2310 1 9 1 (.live [3] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [3] (by decide +kernel)
theorem p1032p2310q1n9d1m8u4_3_1 : value p1032 p2310 1 9 1 (.live [4, 3, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_3_1 : value p1032 p2310 1 9 1 (.live [5, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_3_1 : value p1032 p2310 1 9 1 (.live [6, 3, 1] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_3_1 : value p1032 p2310 1 9 1 (.live [7, 3, 1] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_3_1 : value p1032 p2310 1 9 1 (.live [8, 3, 1] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u3_1_0 : value p1032 p2310 1 8 2 (.live [3, 1, 0] 12) = 38 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2] 9), (.live [3] 9), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8), (.live [7, 3, 1] 8), (.live [8, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_4_2 (join4 p1032p2310q1n9d1m8u1_4_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m8u4_3_1 (join4 p1032p2310q1n9d1m8u5_3_1 (join4 p1032p2310q1n9d1m8u6_3_1 (join4 p1032p2310q1n9d1m8u7_3_1 (join4 p1032p2310q1n9d1m8u8_3_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_5_2 : value p1032 p2310 1 9 1 (.live [0, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_5_2 : value p1032 p2310 1 9 1 (.live [1, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u4 : value p1032 p2310 1 9 1 (.live [4] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [4] (by decide +kernel)
theorem p1032p2310q1n9d1m8u5_4_1 : value p1032 p2310 1 9 1 (.live [5, 4, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_4_1 : value p1032 p2310 1 9 1 (.live [6, 4, 1] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_4_1 : value p1032 p2310 1 9 1 (.live [7, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_4_1 : value p1032 p2310 1 9 1 (.live [8, 4, 1] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u4_1_0 : value p1032 p2310 1 8 2 (.live [4, 1, 0] 12) = 43 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2] 9), (.live [3] 9), (.live [4] 9), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8), (.live [7, 4, 1] 8), (.live [8, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_5_2 (join4 p1032p2310q1n9d1m8u1_5_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m8u5_4_1 (join4 p1032p2310q1n9d1m8u6_4_1 (join4 p1032p2310q1n9d1m8u7_4_1 (join4 p1032p2310q1n9d1m8u8_4_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_6_2 : value p1032 p2310 1 9 1 (.live [0, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_6_2 : value p1032 p2310 1 9 1 (.live [1, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u5 : value p1032 p2310 1 9 1 (.live [5] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [5] (by decide +kernel)
theorem p1032p2310q1n9d1m8u6_5_1 : value p1032 p2310 1 9 1 (.live [6, 5, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u7_5_1 : value p1032 p2310 1 9 1 (.live [7, 5, 1] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_5_1 : value p1032 p2310 1 9 1 (.live [8, 5, 1] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u5_1_0 : value p1032 p2310 1 8 2 (.live [5, 1, 0] 12) = 49 := by
  refine node p1032 p2310 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2] 9), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6, 5, 1] 8), (.live [7, 5, 1] 8), (.live [8, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_6_2 (join4 p1032p2310q1n9d1m8u1_6_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m8u6_5_1 (join4 p1032p2310q1n9d1m8u7_5_1 (join4 p1032p2310q1n9d1m8u8_5_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_7_2 : value p1032 p2310 1 9 1 (.live [0, 7, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_7_2 : value p1032 p2310 1 9 1 (.live [1, 7, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u6 : value p1032 p2310 1 9 1 (.live [6] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [6] (by decide +kernel)
theorem p1032p2310q1n9d1m8u7_6_1 : value p1032 p2310 1 9 1 (.live [7, 6, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_6_1 : value p1032 p2310 1 9 1 (.live [8, 6, 1] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u6_1_0 : value p1032 p2310 1 8 2 (.live [6, 1, 0] 12) = 56 := by
  refine node p1032 p2310 (states := [(.live [0, 7, 2] 8), (.live [1, 7, 2] 8), (.live [2] 9), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7, 6, 1] 8), (.live [8, 6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_7_2 (join4 p1032p2310q1n9d1m8u1_7_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m8u7_6_1 (join4 p1032p2310q1n9d1m8u8_6_1 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u0_8_2 : value p1032 p2310 1 9 1 (.live [0, 8, 2] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_8_2 : value p1032 p2310 1 9 1 (.live [1, 8, 2] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m9u7 : value p1032 p2310 1 9 1 (.live [7] 9) = 10 :=
  forced_value p1032 p2310 1 9 1 9 [7] (by decide +kernel)
theorem p1032p2310q1n9d1m8u8_7_1 : value p1032 p2310 1 9 1 (.live [8, 7, 1] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u7_1_0 : value p1032 p2310 1 8 2 (.live [7, 1, 0] 12) = 64 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 2] 8), (.live [1, 8, 2] 8), (.live [2] 9), (.live [3] 9), (.live [4] 9), (.live [5] 9), (.live [6] 9), (.live [7] 9), (.live [8, 7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_2 (join4 p1032p2310q1n9d1m8u1_8_2 (join4 p1032p2310q1n9d1m9u2 (join4 p1032p2310q1n9d1m9u3 (join4 p1032p2310q1n9d1m9u4 (join4 p1032p2310q1n9d1m9u5 (join4 p1032p2310q1n9d1m9u6 (join4 p1032p2310q1n9d1m9u7 (join4 p1032p2310q1n9d1m8u8_7_1 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u1_0 : value p1032 p2310 1 7 3 (.live [1, 0] 14) = 294 := by
  refine node p1032 p2310 (states := [(.live [0, 2, 1] 12), (.live [1] 12), (.live [2, 1, 0] 12), (.live [3, 1, 0] 12), (.live [4, 1, 0] 12), (.live [5, 1, 0] 12), (.live [6, 1, 0] 12), (.live [7, 1, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0_2_1 (join4 p1032p2310q1n8d2m12u1 (join4 p1032p2310q1n8d2m12u2_1_0 (join4 p1032p2310q1n8d2m12u3_1_0 (join4 p1032p2310q1n8d2m12u4_1_0 (join4 p1032p2310q1n8d2m12u5_1_0 (join4 p1032p2310q1n8d2m12u6_1_0 (join4 p1032p2310q1n8d2m12u7_1_0 doneSum4))))))))
theorem p1032p2310q1n8d2m12u0_3_1 : value p1032 p2310 1 8 2 (.live [0, 3, 1] 12) = 10 := by
  refine node p1032 p2310 (states := [(.live [0] 8), (.live [1, 0] 9), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0 (join4 p1032p2310q1n9d1m9u1_0 (join4 p1032p2310q1n9d1m8u2_0 (join4 p1032p2310q1n9d1m8u3_0 (join4 p1032p2310q1n9d1m8u4_0 (join4 p1032p2310q1n9d1m8u5_0 (join4 p1032p2310q1n9d1m8u6_0 (join4 p1032p2310q1n9d1m8u7_0 (join4 p1032p2310q1n9d1m8u8_0 doneSum4)))))))))
theorem p1032p2310q1n9d1m8u2 : value p1032 p2310 1 9 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_2 : value p1032 p2310 1 9 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_2 : value p1032 p2310 1 9 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_2 : value p1032 p2310 1 9 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u6_2 : value p1032 p2310 1 9 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
end Races.Cert
