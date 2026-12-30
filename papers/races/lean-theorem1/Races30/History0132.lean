import Races30.History0132Part3
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0132p3201q0n5d2m3u3_0_1 : value p0132 p3201 0 5 2 (.live [3, 0, 1] 3) = 27 := by
  refine node p0132 p3201 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 6), (.live [5, 3] 6)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n6d1m7u0_4_1 (join4 p0132p3201q0n6d1m7u1_4 (join4 p0132p3201q0n6d1m7u2_4 (join4 p0132p3201q0n6d1m7u3_4 (join4 p0132p3201q0n6d1m6u4_3 (join4 p0132p3201q0n6d1m6u5_3 doneSum4))))))
theorem p0132p3201q0n6d1m7u0_5_1 : value p0132 p3201 0 6 1 (.live [0, 5, 1] 7) = 6 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u1_5 : value p0132 p3201 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u2_5 : value p0132 p3201 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u3_5 : value p0132 p3201 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m7u4_5 : value p0132 p3201 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0132p3201q0n6d1m6u5_4 : value p0132 p3201 0 6 1 (.live [5, 4] 6) = 0 :=
  forced_value p0132 p3201 0 6 1 6 [5, 4] (by decide +kernel)
theorem p0132p3201q0n5d2m3u4_0_1 : value p0132 p3201 0 5 2 (.live [4, 0, 1] 3) = 34 := by
  refine node p0132 p3201 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 6)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n6d1m7u0_5_1 (join4 p0132p3201q0n6d1m7u1_5 (join4 p0132p3201q0n6d1m7u2_5 (join4 p0132p3201q0n6d1m7u3_5 (join4 p0132p3201q0n6d1m7u4_5 (join4 p0132p3201q0n6d1m6u5_4 doneSum4))))))
theorem p0132p3201q0n4d3m1u0_1 : value p0132 p3201 0 4 3 (.live [0, 1] 1) = 154 := by
  refine node p0132 p3201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0, 1] 3), (.live [3, 0, 1] 3), (.live [4, 0, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p3201q0n5d2m3u0_1 (join4 p0132p3201q0n5d2m3u1_0 (join4 p0132p3201q0n5d2m3u2_0_1 (join4 p0132p3201q0n5d2m3u3_0_1 (join4 p0132p3201q0n5d2m3u4_0_1 doneSum4)))))
theorem p0132p3201p0132q0r3 : (dpRun 4 p0132 p3201 p0132 3).1 = 154 := by
  exact low_end p0132 p3201 p0132 3 (u := [0, 1]) (by decide) (by decide +kernel) p0132p3201q0n4d3m1u0_1
theorem beatp0132p3201 :
    (dpRun 4 p0132 p2013 p0132 4).2 * (dpRun 4 p0132 p3201 p3201 3).2 <
    (dpRun 4 p0132 p2013 p2013 4).1 * (dpRun 4 p0132 p3201 p0132 3).1 := by
  exact strict p0132p2013p0132q1r4 p0132p3201p3201q1r3 p0132p2013p2013q0r4 p0132p3201p0132q0r3 (by decide)
#print axioms beatp0132p3201
end Races.Cert
