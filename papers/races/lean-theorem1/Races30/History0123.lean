import Races30.History0123Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0123p2013q0n6d1m7u2_4 : value p0123 p2013 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u3_4 : value p0123 p2013 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n5d2m3u3 : value p0123 p2013 0 5 2 (.live [3] 3) = 42 := by
  refine node p0123 p2013 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2013q0n6d1m7u0_4 (join4 p0123p2013q0n6d1m7u1_4 (join4 p0123p2013q0n6d1m7u2_4 (join4 p0123p2013q0n6d1m7u3_4 (join4 p0123p2013q0n6d1m7u4 (join4 p0123p2013q0n6d1m7u5 doneSum4))))))
theorem p0123p2013q0n6d1m7u0_5 : value p0123 p2013 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u1_5 : value p0123 p2013 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u2_5 : value p0123 p2013 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u3_5 : value p0123 p2013 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u4_5 : value p0123 p2013 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n5d2m3u4 : value p0123 p2013 0 5 2 (.live [4] 3) = 42 := by
  refine node p0123 p2013 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2013q0n6d1m7u0_5 (join4 p0123p2013q0n6d1m7u1_5 (join4 p0123p2013q0n6d1m7u2_5 (join4 p0123p2013q0n6d1m7u3_5 (join4 p0123p2013q0n6d1m7u4_5 (join4 p0123p2013q0n6d1m7u5 doneSum4))))))
theorem p0123p2013q0n4d3m1u0_1_2 : value p0123 p2013 0 4 3 (.live [0, 1, 2] 1) = 126 := by
  refine node p0123 p2013 (states := [(.live [0, 1, 2] 2), (.live [1] 3), (.live [2] 2), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p0123p2013q0n5d2m2u0_1_2 (join4 p0123p2013q0n5d2m3u1 (join4 p0123p2013q0n5d2m2u2 (join4 p0123p2013q0n5d2m3u3 (join4 p0123p2013q0n5d2m3u4 doneSum4)))))
theorem p0123p2013p0123q0r3 : (dpRun 4 p0123 p2013 p0123 3).1 = 126 := by
  exact low_end p0123 p2013 p0123 3 (u := [0, 1, 2]) (by decide) (by decide +kernel) p0123p2013q0n4d3m1u0_1_2
theorem beatp0123p2013 :
    (dpRun 4 p0123 p3012 p0123 4).2 * (dpRun 4 p0123 p2013 p2013 3).2 <
    (dpRun 4 p0123 p3012 p3012 4).1 * (dpRun 4 p0123 p2013 p0123 3).1 := by
  exact strict p0123p3012p0123q1r4 p0123p2013p2013q1r3 p0123p3012p3012q0r4 p0123p2013p0123q0r3 (by decide)
theorem p0123p2301q1n4d3m1u2_3 : value p0123 p2301 1 4 3 (.live [2, 3] 1) = 210 :=
  forced_value p0123 p2301 1 4 3 1 [2, 3] (by decide +kernel)
theorem p0123p2301p2301q1r3 : (dpRun 4 p0123 p2301 p2301 3).2 = 210 := by
  exact high_end p0123 p2301 p2301 3 (u := [2, 3]) (by decide) (by decide +kernel) p0123p2301q1n4d3m1u2_3
theorem p0123p2301q0n5d2m2u0_1_2 : value p0123 p2301 0 5 2 (.live [0, 1, 2] 2) = 0 :=
  forced_value p0123 p2301 0 5 2 2 [0, 1, 2] (by decide +kernel)
theorem p0123p2301q0n6d1m7u0_2 : value p0123 p2301 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u1_2 : value p0123 p2301 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u2 : value p0123 p2301 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u3 : value p0123 p2301 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u4 : value p0123 p2301 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u5 : value p0123 p2301 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n5d2m3u1 : value p0123 p2301 0 5 2 (.live [1] 3) = 42 := by
  refine node p0123 p2301 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2301q0n6d1m7u0_2 (join4 p0123p2301q0n6d1m7u1_2 (join4 p0123p2301q0n6d1m7u2 (join4 p0123p2301q0n6d1m7u3 (join4 p0123p2301q0n6d1m7u4 (join4 p0123p2301q0n6d1m7u5 doneSum4))))))
theorem p0123p2301q0n6d1m7u0_3 : value p0123 p2301 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u1_3 : value p0123 p2301 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m6u2_3 : value p0123 p2301 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [2, 3] (by decide +kernel)
theorem p0123p2301q0n5d2m3u2_0_1 : value p0123 p2301 0 5 2 (.live [2, 0, 1] 3) = 35 := by
  refine node p0123 p2301 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2301q0n6d1m7u0_3 (join4 p0123p2301q0n6d1m7u1_3 (join4 p0123p2301q0n6d1m6u2_3 (join4 p0123p2301q0n6d1m7u3 (join4 p0123p2301q0n6d1m7u4 (join4 p0123p2301q0n6d1m7u5 doneSum4))))))
theorem p0123p2301q0n6d1m7u0_4 : value p0123 p2301 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u1_4 : value p0123 p2301 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m6u2_4 : value p0123 p2301 0 6 1 (.live [2, 4] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [2, 4] (by decide +kernel)
theorem p0123p2301q0n6d1m6u3_4 : value p0123 p2301 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [3, 4] (by decide +kernel)
theorem p0123p2301q0n5d2m3u3_0_1 : value p0123 p2301 0 5 2 (.live [3, 0, 1] 3) = 28 := by
  refine node p0123 p2301 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 6), (.live [3, 4] 6), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2301q0n6d1m7u0_4 (join4 p0123p2301q0n6d1m7u1_4 (join4 p0123p2301q0n6d1m6u2_4 (join4 p0123p2301q0n6d1m6u3_4 (join4 p0123p2301q0n6d1m7u4 (join4 p0123p2301q0n6d1m7u5 doneSum4))))))
theorem p0123p2301q0n6d1m7u0_5 : value p0123 p2301 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m7u1_5 : value p0123 p2301 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0123p2301q0n6d1m6u2_5 : value p0123 p2301 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [2, 5] (by decide +kernel)
theorem p0123p2301q0n6d1m6u3_5 : value p0123 p2301 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [3, 5] (by decide +kernel)
theorem p0123p2301q0n6d1m6u4_5 : value p0123 p2301 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p0123 p2301 0 6 1 6 [4, 5] (by decide +kernel)
theorem p0123p2301q0n5d2m3u4_0_1 : value p0123 p2301 0 5 2 (.live [4, 0, 1] 3) = 21 := by
  refine node p0123 p2301 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2301q0n6d1m7u0_5 (join4 p0123p2301q0n6d1m7u1_5 (join4 p0123p2301q0n6d1m6u2_5 (join4 p0123p2301q0n6d1m6u3_5 (join4 p0123p2301q0n6d1m6u4_5 (join4 p0123p2301q0n6d1m7u5 doneSum4))))))
theorem p0123p2301q0n4d3m1u0_1_2 : value p0123 p2301 0 4 3 (.live [0, 1, 2] 1) = 126 := by
  refine node p0123 p2301 (states := [(.live [0, 1, 2] 2), (.live [1] 3), (.live [2, 0, 1] 3), (.live [3, 0, 1] 3), (.live [4, 0, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0123p2301q0n5d2m2u0_1_2 (join4 p0123p2301q0n5d2m3u1 (join4 p0123p2301q0n5d2m3u2_0_1 (join4 p0123p2301q0n5d2m3u3_0_1 (join4 p0123p2301q0n5d2m3u4_0_1 doneSum4)))))
theorem p0123p2301p0123q0r3 : (dpRun 4 p0123 p2301 p0123 3).1 = 126 := by
  exact low_end p0123 p2301 p0123 3 (u := [0, 1, 2]) (by decide) (by decide +kernel) p0123p2301q0n4d3m1u0_1_2
theorem beatp0123p2301 :
    (dpRun 4 p0123 p3012 p0123 4).2 * (dpRun 4 p0123 p2301 p2301 3).2 <
    (dpRun 4 p0123 p3012 p3012 4).1 * (dpRun 4 p0123 p2301 p0123 3).1 := by
  exact strict p0123p3012p0123q1r4 p0123p2301p2301q1r3 p0123p3012p3012q0r4 p0123p2301p0123q0r3 (by decide)
theorem p0123p3201q1n4d3m1u3 : value p0123 p3201 1 4 3 (.live [3] 1) = 210 :=
  forced_value p0123 p3201 1 4 3 1 [3] (by decide +kernel)
theorem p0123p3201p3201q1r3 : (dpRun 4 p0123 p3201 p3201 3).2 = 210 := by
  exact high_end p0123 p3201 p3201 3 (u := [3]) (by decide) (by decide +kernel) p0123p3201q1n4d3m1u3
theorem p0123p3201q0n5d2m2u0_1_2 : value p0123 p3201 0 5 2 (.live [0, 1, 2] 2) = 0 :=
  forced_value p0123 p3201 0 5 2 2 [0, 1, 2] (by decide +kernel)
theorem p0123p3201q0n6d1m7u0_2 : value p0123 p3201 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u1_2 : value p0123 p3201 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u2 : value p0123 p3201 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u3 : value p0123 p3201 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u4 : value p0123 p3201 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u5 : value p0123 p3201 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n5d2m3u1 : value p0123 p3201 0 5 2 (.live [1] 3) = 42 := by
  refine node p0123 p3201 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3201q0n6d1m7u0_2 (join4 p0123p3201q0n6d1m7u1_2 (join4 p0123p3201q0n6d1m7u2 (join4 p0123p3201q0n6d1m7u3 (join4 p0123p3201q0n6d1m7u4 (join4 p0123p3201q0n6d1m7u5 doneSum4))))))
theorem p0123p3201q0n6d1m7u0_3 : value p0123 p3201 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u1_3 : value p0123 p3201 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u2_3 : value p0123 p3201 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m6u3 : value p0123 p3201 0 6 1 (.live [3] 6) = 0 :=
  forced_value p0123 p3201 0 6 1 6 [3] (by decide +kernel)
theorem p0123p3201q0n6d1m6u4 : value p0123 p3201 0 6 1 (.live [4] 6) = 0 :=
  forced_value p0123 p3201 0 6 1 6 [4] (by decide +kernel)
theorem p0123p3201q0n6d1m6u5 : value p0123 p3201 0 6 1 (.live [5] 6) = 0 :=
  forced_value p0123 p3201 0 6 1 6 [5] (by decide +kernel)
theorem p0123p3201q0n5d2m3u2_0_1 : value p0123 p3201 0 5 2 (.live [2, 0, 1] 3) = 21 := by
  refine node p0123 p3201 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 6), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0123p3201q0n6d1m7u0_3 (join4 p0123p3201q0n6d1m7u1_3 (join4 p0123p3201q0n6d1m7u2_3 (join4 p0123p3201q0n6d1m6u3 (join4 p0123p3201q0n6d1m6u4 (join4 p0123p3201q0n6d1m6u5 doneSum4))))))
theorem p0123p3201q0n6d1m7u0_4 : value p0123 p3201 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u1_4 : value p0123 p3201 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u2_4 : value p0123 p3201 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u3_4 : value p0123 p3201 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n5d2m3u3_0_1 : value p0123 p3201 0 5 2 (.live [3, 0, 1] 3) = 28 := by
  refine node p0123 p3201 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 6), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0123p3201q0n6d1m7u0_4 (join4 p0123p3201q0n6d1m7u1_4 (join4 p0123p3201q0n6d1m7u2_4 (join4 p0123p3201q0n6d1m7u3_4 (join4 p0123p3201q0n6d1m6u4 (join4 p0123p3201q0n6d1m6u5 doneSum4))))))
theorem p0123p3201q0n6d1m7u0_5 : value p0123 p3201 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u1_5 : value p0123 p3201 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u2_5 : value p0123 p3201 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u3_5 : value p0123 p3201 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n6d1m7u4_5 : value p0123 p3201 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0123p3201q0n5d2m3u4_0_1 : value p0123 p3201 0 5 2 (.live [4, 0, 1] 3) = 35 := by
  refine node p0123 p3201 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 6)]) (by decide +kernel) ?_
  exact (join4 p0123p3201q0n6d1m7u0_5 (join4 p0123p3201q0n6d1m7u1_5 (join4 p0123p3201q0n6d1m7u2_5 (join4 p0123p3201q0n6d1m7u3_5 (join4 p0123p3201q0n6d1m7u4_5 (join4 p0123p3201q0n6d1m6u5 doneSum4))))))
theorem p0123p3201q0n4d3m1u0_1_2 : value p0123 p3201 0 4 3 (.live [0, 1, 2] 1) = 126 := by
  refine node p0123 p3201 (states := [(.live [0, 1, 2] 2), (.live [1] 3), (.live [2, 0, 1] 3), (.live [3, 0, 1] 3), (.live [4, 0, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0123p3201q0n5d2m2u0_1_2 (join4 p0123p3201q0n5d2m3u1 (join4 p0123p3201q0n5d2m3u2_0_1 (join4 p0123p3201q0n5d2m3u3_0_1 (join4 p0123p3201q0n5d2m3u4_0_1 doneSum4)))))
theorem p0123p3201p0123q0r3 : (dpRun 4 p0123 p3201 p0123 3).1 = 126 := by
  exact low_end p0123 p3201 p0123 3 (u := [0, 1, 2]) (by decide) (by decide +kernel) p0123p3201q0n4d3m1u0_1_2
theorem beatp0123p3201 :
    (dpRun 4 p0123 p3012 p0123 4).2 * (dpRun 4 p0123 p3201 p3201 3).2 <
    (dpRun 4 p0123 p3012 p3012 4).1 * (dpRun 4 p0123 p3201 p0123 3).1 := by
  exact strict p0123p3012p0123q1r4 p0123p3201p3201q1r3 p0123p3012p3012q0r4 p0123p3201p0123q0r3 (by decide)
#print axioms beatp0123p3201
end Races.Cert
