import Races30.History1023Part2
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1023p2103q0n6d1m7u1_5 : value p1023 p2103 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u2_5 : value p1023 p2103 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u3_5 : value p1023 p2103 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u4_5 : value p1023 p2103 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n5d2m3u4 : value p1023 p2103 0 5 2 (.live [4] 3) = 42 := by
  refine node p1023 p2103 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2103q0n6d1m7u0_5 (join4 p1023p2103q0n6d1m7u1_5 (join4 p1023p2103q0n6d1m7u2_5 (join4 p1023p2103q0n6d1m7u3_5 (join4 p1023p2103q0n6d1m7u4_5 (join4 p1023p2103q0n6d1m7u5 doneSum4))))))
theorem p1023p2103q0n4d3m1u1_0_2 : value p1023 p2103 0 4 3 (.live [1, 0, 2] 1) = 160 := by
  refine node p1023 p2103 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 2), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p1023p2103q0n5d2m3u0_2 (join4 p1023p2103q0n5d2m3u1_2 (join4 p1023p2103q0n5d2m2u2 (join4 p1023p2103q0n5d2m3u3 (join4 p1023p2103q0n5d2m3u4 doneSum4)))))
theorem p1023p2103p1023q0r3 : (dpRun 4 p1023 p2103 p1023 3).1 = 160 := by
  exact low_end p1023 p2103 p1023 3 (u := [1, 0, 2]) (by decide) (by decide +kernel) p1023p2103q0n4d3m1u1_0_2
theorem beatp1023p2103 :
    (dpRun 4 p1023 p3102 p1023 6).2 * (dpRun 4 p1023 p2103 p2103 3).2 <
    (dpRun 4 p1023 p3102 p3102 6).1 * (dpRun 4 p1023 p2103 p1023 3).1 := by
  exact strict p1023p3102p1023q1r6 p1023p2103p2103q1r3 p1023p3102p3102q0r6 p1023p2103p1023q0r3 (by decide)
theorem p1023p2310q1n4d3m1u2_3 : value p1023 p2310 1 4 3 (.live [2, 3] 1) = 210 :=
  forced_value p1023 p2310 1 4 3 1 [2, 3] (by decide +kernel)
theorem p1023p2310p2310q1r3 : (dpRun 4 p1023 p2310 p2310 3).2 = 210 := by
  exact high_end p1023 p2310 p2310 3 (u := [2, 3]) (by decide) (by decide +kernel) p1023p2310q1n4d3m1u2_3
theorem p1023p2310q0n6d1m7u0_1_3 : value p1023 p2310 0 6 1 (.live [0, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u1_0 : value p1023 p2310 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u2_0 : value p1023 p2310 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u3_0 : value p1023 p2310 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u4_0 : value p1023 p2310 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u5_0 : value p1023 p2310 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n5d2m3u0_2 : value p1023 p2310 0 5 2 (.live [0, 2] 3) = 41 := by
  refine node p1023 p2310 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n6d1m7u0_1_3 (join4 p1023p2310q0n6d1m7u1_0 (join4 p1023p2310q0n6d1m7u2_0 (join4 p1023p2310q0n6d1m7u3_0 (join4 p1023p2310q0n6d1m7u4_0 (join4 p1023p2310q0n6d1m7u5_0 doneSum4))))))
theorem p1023p2310q0n6d1m7u0_2_3 : value p1023 p2310 0 6 1 (.live [0, 2, 3] 7) = 5 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u1_2_3 : value p1023 p2310 0 6 1 (.live [1, 2, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u2_1 : value p1023 p2310 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u3_1 : value p1023 p2310 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u4_1 : value p1023 p2310 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u5_1 : value p1023 p2310 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n5d2m3u1_2 : value p1023 p2310 0 5 2 (.live [1, 2] 3) = 39 := by
  refine node p1023 p2310 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n6d1m7u0_2_3 (join4 p1023p2310q0n6d1m7u1_2_3 (join4 p1023p2310q0n6d1m7u2_1 (join4 p1023p2310q0n6d1m7u3_1 (join4 p1023p2310q0n6d1m7u4_1 (join4 p1023p2310q0n6d1m7u5_1 doneSum4))))))
theorem p1023p2310q0n6d1m7u0_3 : value p1023 p2310 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u1_3 : value p1023 p2310 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m6u2_3 : value p1023 p2310 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [2, 3] (by decide +kernel)
theorem p1023p2310q0n6d1m7u3_2_1 : value p1023 p2310 0 6 1 (.live [3, 2, 1] 7) = 6 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u4_2_1 : value p1023 p2310 0 6 1 (.live [4, 2, 1] 7) = 5 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u5_2_1 : value p1023 p2310 0 6 1 (.live [5, 2, 1] 7) = 4 := by
  decide +kernel
theorem p1023p2310q0n5d2m3u2_1_0 : value p1023 p2310 0 5 2 (.live [2, 1, 0] 3) = 29 := by
  refine node p1023 p2310 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n6d1m7u0_3 (join4 p1023p2310q0n6d1m7u1_3 (join4 p1023p2310q0n6d1m6u2_3 (join4 p1023p2310q0n6d1m7u3_2_1 (join4 p1023p2310q0n6d1m7u4_2_1 (join4 p1023p2310q0n6d1m7u5_2_1 doneSum4))))))
theorem p1023p2310q0n6d1m7u0_4 : value p1023 p2310 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u1_4 : value p1023 p2310 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m6u2_4 : value p1023 p2310 0 6 1 (.live [2, 4] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [2, 4] (by decide +kernel)
theorem p1023p2310q0n6d1m6u3_4 : value p1023 p2310 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [3, 4] (by decide +kernel)
theorem p1023p2310q0n6d1m7u4_3_1 : value p1023 p2310 0 6 1 (.live [4, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u5_3_1 : value p1023 p2310 0 6 1 (.live [5, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1023p2310q0n5d2m3u3_1_0 : value p1023 p2310 0 5 2 (.live [3, 1, 0] 3) = 25 := by
  refine node p1023 p2310 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 6), (.live [3, 4] 6), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n6d1m7u0_4 (join4 p1023p2310q0n6d1m7u1_4 (join4 p1023p2310q0n6d1m6u2_4 (join4 p1023p2310q0n6d1m6u3_4 (join4 p1023p2310q0n6d1m7u4_3_1 (join4 p1023p2310q0n6d1m7u5_3_1 doneSum4))))))
theorem p1023p2310q0n6d1m7u0_5 : value p1023 p2310 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m7u1_5 : value p1023 p2310 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1023p2310q0n6d1m6u2_5 : value p1023 p2310 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [2, 5] (by decide +kernel)
theorem p1023p2310q0n6d1m6u3_5 : value p1023 p2310 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [3, 5] (by decide +kernel)
theorem p1023p2310q0n6d1m6u4_5 : value p1023 p2310 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p1023 p2310 0 6 1 6 [4, 5] (by decide +kernel)
theorem p1023p2310q0n6d1m7u5_4_1 : value p1023 p2310 0 6 1 (.live [5, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1023p2310q0n5d2m3u4_1_0 : value p1023 p2310 0 5 2 (.live [4, 1, 0] 3) = 20 := by
  refine node p1023 p2310 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n6d1m7u0_5 (join4 p1023p2310q0n6d1m7u1_5 (join4 p1023p2310q0n6d1m6u2_5 (join4 p1023p2310q0n6d1m6u3_5 (join4 p1023p2310q0n6d1m6u4_5 (join4 p1023p2310q0n6d1m7u5_4_1 doneSum4))))))
theorem p1023p2310q0n4d3m1u1_0 : value p1023 p2310 0 4 3 (.live [1, 0] 1) = 154 := by
  refine node p1023 p2310 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 0] 3), (.live [3, 1, 0] 3), (.live [4, 1, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1023p2310q0n5d2m3u0_2 (join4 p1023p2310q0n5d2m3u1_2 (join4 p1023p2310q0n5d2m3u2_1_0 (join4 p1023p2310q0n5d2m3u3_1_0 (join4 p1023p2310q0n5d2m3u4_1_0 doneSum4)))))
theorem p1023p2310p1023q0r3 : (dpRun 4 p1023 p2310 p1023 3).1 = 154 := by
  exact low_end p1023 p2310 p1023 3 (u := [1, 0]) (by decide) (by decide +kernel) p1023p2310q0n4d3m1u1_0
theorem beatp1023p2310 :
    (dpRun 4 p1023 p3102 p1023 6).2 * (dpRun 4 p1023 p2310 p2310 3).2 <
    (dpRun 4 p1023 p3102 p3102 6).1 * (dpRun 4 p1023 p2310 p1023 3).1 := by
  exact strict p1023p3102p1023q1r6 p1023p2310p2310q1r3 p1023p3102p3102q0r6 p1023p2310p1023q0r3 (by decide)
#print axioms beatp1023p2310
end Races.Cert
