import Races30.History1230Part8
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p0213q0n6d1m7u1_2 : value p1230 p0213 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u2_1_3 : value p1230 p0213 0 6 1 (.live [2, 1, 3] 7) = 5 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u3_1 : value p1230 p0213 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u4_1 : value p1230 p0213 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u5_1 : value p1230 p0213 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n5d2m3u1_2 : value p1230 p0213 0 5 2 (.live [1, 2] 3) = 40 := by
  refine node p1230 p0213 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n6d1m7u0_2 (join4 p1230p0213q0n6d1m7u1_2 (join4 p1230p0213q0n6d1m7u2_1_3 (join4 p1230p0213q0n6d1m7u3_1 (join4 p1230p0213q0n6d1m7u4_1 (join4 p1230p0213q0n6d1m7u5_1 doneSum4))))))
theorem p1230p0213q0n6d1m6u0_3 : value p1230 p0213 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p1230 p0213 0 6 1 6 [0, 3] (by decide +kernel)
theorem p1230p0213q0n6d1m6u1_3 : value p1230 p0213 0 6 1 (.live [1, 3] 6) = 0 :=
  forced_value p1230 p0213 0 6 1 6 [1, 3] (by decide +kernel)
theorem p1230p0213q0n6d1m7u2_3_1 : value p1230 p0213 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u3_2 : value p1230 p0213 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u4_2 : value p1230 p0213 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u5_2 : value p1230 p0213 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n5d2m3u2_1_3 : value p1230 p0213 0 5 2 (.live [2, 1, 3] 3) = 27 := by
  refine node p1230 p0213 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n6d1m6u0_3 (join4 p1230p0213q0n6d1m6u1_3 (join4 p1230p0213q0n6d1m7u2_3_1 (join4 p1230p0213q0n6d1m7u3_2 (join4 p1230p0213q0n6d1m7u4_2 (join4 p1230p0213q0n6d1m7u5_2 doneSum4))))))
theorem p1230p0213q0n6d1m7u0_4 : value p1230 p0213 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u1_4 : value p1230 p0213 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u2_4_1 : value p1230 p0213 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u3_4_1 : value p1230 p0213 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u4_3 : value p1230 p0213 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u5_3 : value p1230 p0213 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n5d2m3u3_1 : value p1230 p0213 0 5 2 (.live [3, 1] 3) = 39 := by
  refine node p1230 p0213 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n6d1m7u0_4 (join4 p1230p0213q0n6d1m7u1_4 (join4 p1230p0213q0n6d1m7u2_4_1 (join4 p1230p0213q0n6d1m7u3_4_1 (join4 p1230p0213q0n6d1m7u4_3 (join4 p1230p0213q0n6d1m7u5_3 doneSum4))))))
theorem p1230p0213q0n6d1m7u0_5 : value p1230 p0213 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u1_5 : value p1230 p0213 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u2_5_1 : value p1230 p0213 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u3_5_1 : value p1230 p0213 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u4_5_1 : value p1230 p0213 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u5_4 : value p1230 p0213 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n5d2m3u4_1 : value p1230 p0213 0 5 2 (.live [4, 1] 3) = 36 := by
  refine node p1230 p0213 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n6d1m7u0_5 (join4 p1230p0213q0n6d1m7u1_5 (join4 p1230p0213q0n6d1m7u2_5_1 (join4 p1230p0213q0n6d1m7u3_5_1 (join4 p1230p0213q0n6d1m7u4_5_1 (join4 p1230p0213q0n6d1m7u5_4 doneSum4))))))
theorem p1230p0213q0n4d3m1u1_2 : value p1230 p0213 0 4 3 (.live [1, 2] 1) = 182 := by
  refine node p1230 p0213 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n5d2m3u0_2 (join4 p1230p0213q0n5d2m3u1_2 (join4 p1230p0213q0n5d2m3u2_1_3 (join4 p1230p0213q0n5d2m3u3_1 (join4 p1230p0213q0n5d2m3u4_1 doneSum4)))))
theorem p1230p0213p1230q0r3 : (dpRun 4 p1230 p0213 p1230 3).1 = 182 := by
  exact low_end p1230 p0213 p1230 3 (u := [1, 2]) (by decide) (by decide +kernel) p1230p0213q0n4d3m1u1_2
theorem beatp1230p0213 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0213 p0213 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0213 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0213p0213q1r3 p1230p1023p1023q0r6 p1230p0213p1230q0r3 (by decide)
theorem p1230p0231q1n4d3m1u0 : value p1230 p0231 1 4 3 (.live [0] 1) = 210 :=
  forced_value p1230 p0231 1 4 3 1 [0] (by decide +kernel)
theorem p1230p0231p0231q1r3 : (dpRun 4 p1230 p0231 p0231 3).2 = 210 := by
  exact high_end p1230 p0231 p0231 3 (u := [0]) (by decide) (by decide +kernel) p1230p0231q1n4d3m1u0
theorem p1230p0231q0n6d1m7u0 : value p1230 p0231 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u1_0 : value p1230 p0231 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u2_0 : value p1230 p0231 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u3_0 : value p1230 p0231 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u4_0 : value p1230 p0231 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u5_0 : value p1230 p0231 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n5d2m3u0 : value p1230 p0231 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p0231 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n6d1m7u0 (join4 p1230p0231q0n6d1m7u1_0 (join4 p1230p0231q0n6d1m7u2_0 (join4 p1230p0231q0n6d1m7u3_0 (join4 p1230p0231q0n6d1m7u4_0 (join4 p1230p0231q0n6d1m7u5_0 doneSum4))))))
theorem p1230p0231q0n6d1m7u1 : value p1230 p0231 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u2_1 : value p1230 p0231 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u3_1 : value p1230 p0231 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u4_1 : value p1230 p0231 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u5_1 : value p1230 p0231 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n5d2m3u1 : value p1230 p0231 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p0231 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n6d1m7u0 (join4 p1230p0231q0n6d1m7u1 (join4 p1230p0231q0n6d1m7u2_1 (join4 p1230p0231q0n6d1m7u3_1 (join4 p1230p0231q0n6d1m7u4_1 (join4 p1230p0231q0n6d1m7u5_1 doneSum4))))))
theorem p1230p0231q0n6d1m7u2_3_1 : value p1230 p0231 0 6 1 (.live [2, 3, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u3_2 : value p1230 p0231 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u4_2 : value p1230 p0231 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u5_2 : value p1230 p0231 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n5d2m3u2_1 : value p1230 p0231 0 5 2 (.live [2, 1] 3) = 39 := by
  refine node p1230 p0231 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n6d1m7u0 (join4 p1230p0231q0n6d1m7u1 (join4 p1230p0231q0n6d1m7u2_3_1 (join4 p1230p0231q0n6d1m7u3_2 (join4 p1230p0231q0n6d1m7u4_2 (join4 p1230p0231q0n6d1m7u5_2 doneSum4))))))
theorem p1230p0231q0n6d1m7u2_4_1 : value p1230 p0231 0 6 1 (.live [2, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u3_4_1 : value p1230 p0231 0 6 1 (.live [3, 4, 1] 7) = 3 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u4_3 : value p1230 p0231 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u5_3 : value p1230 p0231 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n5d2m3u3_1 : value p1230 p0231 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1230 p0231 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n6d1m7u0 (join4 p1230p0231q0n6d1m7u1 (join4 p1230p0231q0n6d1m7u2_4_1 (join4 p1230p0231q0n6d1m7u3_4_1 (join4 p1230p0231q0n6d1m7u4_3 (join4 p1230p0231q0n6d1m7u5_3 doneSum4))))))
theorem p1230p0231q0n6d1m7u2_5_1 : value p1230 p0231 0 6 1 (.live [2, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u3_5_1 : value p1230 p0231 0 6 1 (.live [3, 5, 1] 7) = 3 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u4_5_1 : value p1230 p0231 0 6 1 (.live [4, 5, 1] 7) = 2 := by
  decide +kernel
theorem p1230p0231q0n6d1m7u5_4 : value p1230 p0231 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0231q0n5d2m3u4_1 : value p1230 p0231 0 5 2 (.live [4, 1] 3) = 30 := by
  refine node p1230 p0231 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n6d1m7u0 (join4 p1230p0231q0n6d1m7u1 (join4 p1230p0231q0n6d1m7u2_5_1 (join4 p1230p0231q0n6d1m7u3_5_1 (join4 p1230p0231q0n6d1m7u4_5_1 (join4 p1230p0231q0n6d1m7u5_4 doneSum4))))))
theorem p1230p0231q0n4d3m1u1 : value p1230 p0231 0 4 3 (.live [1] 1) = 188 := by
  refine node p1230 p0231 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0231q0n5d2m3u0 (join4 p1230p0231q0n5d2m3u1 (join4 p1230p0231q0n5d2m3u2_1 (join4 p1230p0231q0n5d2m3u3_1 (join4 p1230p0231q0n5d2m3u4_1 doneSum4)))))
theorem p1230p0231p1230q0r3 : (dpRun 4 p1230 p0231 p1230 3).1 = 188 := by
  exact low_end p1230 p0231 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p0231q0n4d3m1u1
theorem beatp1230p0231 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0231 p0231 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0231 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0231p0231q1r3 p1230p1023p1023q0r6 p1230p0231p1230q0r3 (by decide)
theorem p1230p0312q1n4d3m1u0_3 : value p1230 p0312 1 4 3 (.live [0, 3] 1) = 210 :=
  forced_value p1230 p0312 1 4 3 1 [0, 3] (by decide +kernel)
theorem p1230p0312p0312q1r3 : (dpRun 4 p1230 p0312 p0312 3).2 = 210 := by
  exact high_end p1230 p0312 p0312 3 (u := [0, 3]) (by decide) (by decide +kernel) p1230p0312q1n4d3m1u0_3
theorem p1230p0312q0n6d1m7u0_1 : value p1230 p0312 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u1_0 : value p1230 p0312 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u2_0 : value p1230 p0312 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u3_0_2 : value p1230 p0312 0 6 1 (.live [3, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u4_0_2 : value p1230 p0312 0 6 1 (.live [4, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u5_0_2 : value p1230 p0312 0 6 1 (.live [5, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n5d2m3u0_2 : value p1230 p0312 0 5 2 (.live [0, 2] 3) = 39 := by
  refine node p1230 p0312 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n6d1m7u0_1 (join4 p1230p0312q0n6d1m7u1_0 (join4 p1230p0312q0n6d1m7u2_0 (join4 p1230p0312q0n6d1m7u3_0_2 (join4 p1230p0312q0n6d1m7u4_0_2 (join4 p1230p0312q0n6d1m7u5_0_2 doneSum4))))))
theorem p1230p0312q0n6d1m7u0_2 : value p1230 p0312 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u1_2 : value p1230 p0312 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u2_1 : value p1230 p0312 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u3_1_2 : value p1230 p0312 0 6 1 (.live [3, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u4_1_2 : value p1230 p0312 0 6 1 (.live [4, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u5_1_2 : value p1230 p0312 0 6 1 (.live [5, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0312q0n5d2m3u1_2 : value p1230 p0312 0 5 2 (.live [1, 2] 3) = 36 := by
  refine node p1230 p0312 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n6d1m7u0_2 (join4 p1230p0312q0n6d1m7u1_2 (join4 p1230p0312q0n6d1m7u2_1 (join4 p1230p0312q0n6d1m7u3_1_2 (join4 p1230p0312q0n6d1m7u4_1_2 (join4 p1230p0312q0n6d1m7u5_1_2 doneSum4))))))
theorem p1230p0312q0n6d1m7u0_3 : value p1230 p0312 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u1_3 : value p1230 p0312 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u2_3_1 : value p1230 p0312 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u3_2 : value p1230 p0312 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u4_2 : value p1230 p0312 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u5_2 : value p1230 p0312 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n5d2m3u2_1 : value p1230 p0312 0 5 2 (.live [2, 1] 3) = 41 := by
  refine node p1230 p0312 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n6d1m7u0_3 (join4 p1230p0312q0n6d1m7u1_3 (join4 p1230p0312q0n6d1m7u2_3_1 (join4 p1230p0312q0n6d1m7u3_2 (join4 p1230p0312q0n6d1m7u4_2 (join4 p1230p0312q0n6d1m7u5_2 doneSum4))))))
theorem p1230p0312q0n6d1m6u0_4 : value p1230 p0312 0 6 1 (.live [0, 4] 6) = 0 :=
  forced_value p1230 p0312 0 6 1 6 [0, 4] (by decide +kernel)
theorem p1230p0312q0n6d1m6u1_4 : value p1230 p0312 0 6 1 (.live [1, 4] 6) = 0 :=
  forced_value p1230 p0312 0 6 1 6 [1, 4] (by decide +kernel)
theorem p1230p0312q0n6d1m7u2_4_1 : value p1230 p0312 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u3_4_1 : value p1230 p0312 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u4_3 : value p1230 p0312 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u5_3 : value p1230 p0312 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n5d2m3u3_1_2 : value p1230 p0312 0 5 2 (.live [3, 1, 2] 3) = 25 := by
  refine node p1230 p0312 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n6d1m6u0_4 (join4 p1230p0312q0n6d1m6u1_4 (join4 p1230p0312q0n6d1m7u2_4_1 (join4 p1230p0312q0n6d1m7u3_4_1 (join4 p1230p0312q0n6d1m7u4_3 (join4 p1230p0312q0n6d1m7u5_3 doneSum4))))))
theorem p1230p0312q0n6d1m6u0_5 : value p1230 p0312 0 6 1 (.live [0, 5] 6) = 0 :=
  forced_value p1230 p0312 0 6 1 6 [0, 5] (by decide +kernel)
theorem p1230p0312q0n6d1m6u1_5 : value p1230 p0312 0 6 1 (.live [1, 5] 6) = 0 :=
  forced_value p1230 p0312 0 6 1 6 [1, 5] (by decide +kernel)
theorem p1230p0312q0n6d1m7u2_5_1 : value p1230 p0312 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u3_5_1 : value p1230 p0312 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u4_5_1 : value p1230 p0312 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0312q0n6d1m7u5_4 : value p1230 p0312 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0312q0n5d2m3u4_1_2 : value p1230 p0312 0 5 2 (.live [4, 1, 2] 3) = 22 := by
  refine node p1230 p0312 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n6d1m6u0_5 (join4 p1230p0312q0n6d1m6u1_5 (join4 p1230p0312q0n6d1m7u2_5_1 (join4 p1230p0312q0n6d1m7u3_5_1 (join4 p1230p0312q0n6d1m7u4_5_1 (join4 p1230p0312q0n6d1m7u5_4 doneSum4))))))
theorem p1230p0312q0n4d3m1u1_2 : value p1230 p0312 0 4 3 (.live [1, 2] 1) = 163 := by
  refine node p1230 p0312 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1, 2] 3), (.live [4, 1, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0312q0n5d2m3u0_2 (join4 p1230p0312q0n5d2m3u1_2 (join4 p1230p0312q0n5d2m3u2_1 (join4 p1230p0312q0n5d2m3u3_1_2 (join4 p1230p0312q0n5d2m3u4_1_2 doneSum4)))))
theorem p1230p0312p1230q0r3 : (dpRun 4 p1230 p0312 p1230 3).1 = 163 := by
  exact low_end p1230 p0312 p1230 3 (u := [1, 2]) (by decide) (by decide +kernel) p1230p0312q0n4d3m1u1_2
theorem beatp1230p0312 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0312 p0312 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0312 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0312p0312q1r3 p1230p1023p1023q0r6 p1230p0312p1230q0r3 (by decide)
theorem p1230p0321q1n4d3m1u0 : value p1230 p0321 1 4 3 (.live [0] 1) = 210 :=
  forced_value p1230 p0321 1 4 3 1 [0] (by decide +kernel)
theorem p1230p0321p0321q1r3 : (dpRun 4 p1230 p0321 p0321 3).2 = 210 := by
  exact high_end p1230 p0321 p0321 3 (u := [0]) (by decide) (by decide +kernel) p1230p0321q1n4d3m1u0
theorem p1230p0321q0n6d1m7u0 : value p1230 p0321 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u1_0 : value p1230 p0321 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u2_0 : value p1230 p0321 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u3_0 : value p1230 p0321 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u4_0 : value p1230 p0321 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u5_0 : value p1230 p0321 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n5d2m3u0 : value p1230 p0321 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p0321 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n6d1m7u0 (join4 p1230p0321q0n6d1m7u1_0 (join4 p1230p0321q0n6d1m7u2_0 (join4 p1230p0321q0n6d1m7u3_0 (join4 p1230p0321q0n6d1m7u4_0 (join4 p1230p0321q0n6d1m7u5_0 doneSum4))))))
theorem p1230p0321q0n6d1m7u1 : value p1230 p0321 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u2_1 : value p1230 p0321 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u3_1 : value p1230 p0321 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u4_1 : value p1230 p0321 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u5_1 : value p1230 p0321 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0321q0n5d2m3u1 : value p1230 p0321 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p0321 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n6d1m7u0 (join4 p1230p0321q0n6d1m7u1 (join4 p1230p0321q0n6d1m7u2_1 (join4 p1230p0321q0n6d1m7u3_1 (join4 p1230p0321q0n6d1m7u4_1 (join4 p1230p0321q0n6d1m7u5_1 doneSum4))))))
theorem p1230p0321q0n6d1m7u2_3_1 : value p1230 p0321 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u3_2_1 : value p1230 p0321 0 6 1 (.live [3, 2, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u4_2_1 : value p1230 p0321 0 6 1 (.live [4, 2, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u5_2_1 : value p1230 p0321 0 6 1 (.live [5, 2, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n5d2m3u2_1 : value p1230 p0321 0 5 2 (.live [2, 1] 3) = 35 := by
  refine node p1230 p0321 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 3, 1] 7), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n6d1m7u0 (join4 p1230p0321q0n6d1m7u1 (join4 p1230p0321q0n6d1m7u2_3_1 (join4 p1230p0321q0n6d1m7u3_2_1 (join4 p1230p0321q0n6d1m7u4_2_1 (join4 p1230p0321q0n6d1m7u5_2_1 doneSum4))))))
theorem p1230p0321q0n6d1m7u2_4_1 : value p1230 p0321 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u3_4_1 : value p1230 p0321 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u4_3_1 : value p1230 p0321 0 6 1 (.live [4, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u5_3_1 : value p1230 p0321 0 6 1 (.live [5, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n5d2m3u3_1 : value p1230 p0321 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1230 p0321 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n6d1m7u0 (join4 p1230p0321q0n6d1m7u1 (join4 p1230p0321q0n6d1m7u2_4_1 (join4 p1230p0321q0n6d1m7u3_4_1 (join4 p1230p0321q0n6d1m7u4_3_1 (join4 p1230p0321q0n6d1m7u5_3_1 doneSum4))))))
theorem p1230p0321q0n6d1m7u2_5_1 : value p1230 p0321 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u3_5_1 : value p1230 p0321 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u4_5_1 : value p1230 p0321 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0321q0n6d1m7u5_4_1 : value p1230 p0321 0 6 1 (.live [5, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0321q0n5d2m3u4_1 : value p1230 p0321 0 5 2 (.live [4, 1] 3) = 34 := by
  refine node p1230 p0321 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n6d1m7u0 (join4 p1230p0321q0n6d1m7u1 (join4 p1230p0321q0n6d1m7u2_5_1 (join4 p1230p0321q0n6d1m7u3_5_1 (join4 p1230p0321q0n6d1m7u4_5_1 (join4 p1230p0321q0n6d1m7u5_4_1 doneSum4))))))
theorem p1230p0321q0n4d3m1u1 : value p1230 p0321 0 4 3 (.live [1] 1) = 188 := by
  refine node p1230 p0321 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0321q0n5d2m3u0 (join4 p1230p0321q0n5d2m3u1 (join4 p1230p0321q0n5d2m3u2_1 (join4 p1230p0321q0n5d2m3u3_1 (join4 p1230p0321q0n5d2m3u4_1 doneSum4)))))
theorem p1230p0321p1230q0r3 : (dpRun 4 p1230 p0321 p1230 3).1 = 188 := by
  exact low_end p1230 p0321 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p0321q0n4d3m1u1
theorem beatp1230p0321 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0321 p0321 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0321 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0321p0321q1r3 p1230p1023p1023q0r6 p1230p0321p1230q0r3 (by decide)
theorem p1230p1032q1n4d3m1u1_0 : value p1230 p1032 1 4 3 (.live [1, 0] 1) = 210 :=
  forced_value p1230 p1032 1 4 3 1 [1, 0] (by decide +kernel)
theorem p1230p1032p1032q1r3 : (dpRun 4 p1230 p1032 p1032 3).2 = 210 := by
  exact high_end p1230 p1032 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1230p1032q1n4d3m1u1_0
theorem p1230p1032q0n6d1m7u0 : value p1230 p1032 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u1_0 : value p1230 p1032 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u2_0 : value p1230 p1032 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u3_0 : value p1230 p1032 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u4_0 : value p1230 p1032 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u5_0 : value p1230 p1032 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n5d2m3u0 : value p1230 p1032 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n6d1m7u0 (join4 p1230p1032q0n6d1m7u1_0 (join4 p1230p1032q0n6d1m7u2_0 (join4 p1230p1032q0n6d1m7u3_0 (join4 p1230p1032q0n6d1m7u4_0 (join4 p1230p1032q0n6d1m7u5_0 doneSum4))))))
theorem p1230p1032q0n6d1m7u1 : value p1230 p1032 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u2_1 : value p1230 p1032 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u3_1 : value p1230 p1032 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u4_1 : value p1230 p1032 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u5_1 : value p1230 p1032 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n5d2m3u1 : value p1230 p1032 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n6d1m7u0 (join4 p1230p1032q0n6d1m7u1 (join4 p1230p1032q0n6d1m7u2_1 (join4 p1230p1032q0n6d1m7u3_1 (join4 p1230p1032q0n6d1m7u4_1 (join4 p1230p1032q0n6d1m7u5_1 doneSum4))))))
theorem p1230p1032q0n6d1m7u0_3_2 : value p1230 p1032 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u1_3_2 : value p1230 p1032 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u2_3_1 : value p1230 p1032 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u3_2 : value p1230 p1032 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u4_2 : value p1230 p1032 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u5_2 : value p1230 p1032 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p1032q0n5d2m3u2_1 : value p1230 p1032 0 5 2 (.live [2, 1] 3) = 38 := by
  refine node p1230 p1032 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1032q0n6d1m7u0_3_2 (join4 p1230p1032q0n6d1m7u1_3_2 (join4 p1230p1032q0n6d1m7u2_3_1 (join4 p1230p1032q0n6d1m7u3_2 (join4 p1230p1032q0n6d1m7u4_2 (join4 p1230p1032q0n6d1m7u5_2 doneSum4))))))
theorem p1230p1032q0n6d1m7u0_4_2 : value p1230 p1032 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p1032q0n6d1m7u1_4_2 : value p1230 p1032 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
end Races.Cert
