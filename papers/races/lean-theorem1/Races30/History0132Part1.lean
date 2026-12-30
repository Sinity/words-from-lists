import Races30.History0132Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0132p1023q0n6d1m7u3_5 : value p0132 p1023 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u4_5 : value p0132 p1023 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u5_4 : value p0132 p1023 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n5d2m3u4_0 : value p0132 p1023 0 5 2 (.live [4, 0] 3) = 41 := by
  refine node p0132 p1023 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p1023q0n6d1m7u0_5_1 (join4 p0132p1023q0n6d1m7u1_5 (join4 p0132p1023q0n6d1m7u2_5 (join4 p0132p1023q0n6d1m7u3_5 (join4 p0132p1023q0n6d1m7u4_5 (join4 p0132p1023q0n6d1m7u5_4 doneSum4))))))
theorem p0132p1023q0n4d3m1u0_1_3 : value p0132 p1023 0 4 3 (.live [0, 1, 3] 1) = 157 := by
  refine node p0132 p1023 (states := [(.live [0, 1, 2] 3), (.live [1, 0] 2), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p1023q0n5d2m3u0_1_2 (join4 p0132p1023q0n5d2m2u1_0 (join4 p0132p1023q0n5d2m3u2_0 (join4 p0132p1023q0n5d2m3u3_0 (join4 p0132p1023q0n5d2m3u4_0 doneSum4)))))
theorem p0132p1023p0132q0r3 : (dpRun 4 p0132 p1023 p0132 3).1 = 157 := by
  exact low_end p0132 p1023 p0132 3 (u := [0, 1, 3]) (by decide) (by decide +kernel) p0132p1023q0n4d3m1u0_1_3
theorem beatp0132p1023 :
    (dpRun 4 p0132 p2013 p0132 4).2 * (dpRun 4 p0132 p1023 p1023 3).2 <
    (dpRun 4 p0132 p2013 p2013 4).1 * (dpRun 4 p0132 p1023 p0132 3).1 := by
  exact strict p0132p2013p0132q1r4 p0132p1023p1023q1r3 p0132p2013p2013q0r4 p0132p1023p0132q0r3 (by decide)
theorem p0132p2301q1n4d3m1u2_3 : value p0132 p2301 1 4 3 (.live [2, 3] 1) = 210 :=
  forced_value p0132 p2301 1 4 3 1 [2, 3] (by decide +kernel)
theorem p0132p2301p2301q1r3 : (dpRun 4 p0132 p2301 p2301 3).2 = 210 := by
  exact high_end p0132 p2301 p2301 3 (u := [2, 3]) (by decide) (by decide +kernel) p0132p2301q1n4d3m1u2_3
theorem p0132p2301q0n6d1m7u0_1 : value p0132 p2301 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u1_0 : value p0132 p2301 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u2_0_1 : value p0132 p2301 0 6 1 (.live [2, 0, 1] 7) = 6 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u3_0_1 : value p0132 p2301 0 6 1 (.live [3, 0, 1] 7) = 5 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u4_0_1 : value p0132 p2301 0 6 1 (.live [4, 0, 1] 7) = 4 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u5_0_1 : value p0132 p2301 0 6 1 (.live [5, 0, 1] 7) = 3 := by
  decide +kernel
theorem p0132p2301q0n5d2m3u0_1 : value p0132 p2301 0 5 2 (.live [0, 1] 3) = 32 := by
  refine node p0132 p2301 (states := [(.live [0, 1] 7), (.live [1, 0] 7), (.live [2, 0, 1] 7), (.live [3, 0, 1] 7), (.live [4, 0, 1] 7), (.live [5, 0, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n6d1m7u0_1 (join4 p0132p2301q0n6d1m7u1_0 (join4 p0132p2301q0n6d1m7u2_0_1 (join4 p0132p2301q0n6d1m7u3_0_1 (join4 p0132p2301q0n6d1m7u4_0_1 (join4 p0132p2301q0n6d1m7u5_0_1 doneSum4))))))
theorem p0132p2301q0n6d1m7u0_2_1 : value p0132 p2301 0 6 1 (.live [0, 2, 1] 7) = 6 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u1_2 : value p0132 p2301 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u2_1 : value p0132 p2301 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u3_1 : value p0132 p2301 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u4_1 : value p0132 p2301 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u5_1 : value p0132 p2301 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n5d2m3u1_0 : value p0132 p2301 0 5 2 (.live [1, 0] 3) = 41 := by
  refine node p0132 p2301 (states := [(.live [0, 2, 1] 7), (.live [1, 2] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n6d1m7u0_2_1 (join4 p0132p2301q0n6d1m7u1_2 (join4 p0132p2301q0n6d1m7u2_1 (join4 p0132p2301q0n6d1m7u3_1 (join4 p0132p2301q0n6d1m7u4_1 (join4 p0132p2301q0n6d1m7u5_1 doneSum4))))))
theorem p0132p2301q0n6d1m7u0_3_1 : value p0132 p2301 0 6 1 (.live [0, 3, 1] 7) = 6 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u1_3 : value p0132 p2301 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m6u2_3 : value p0132 p2301 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [2, 3] (by decide +kernel)
theorem p0132p2301q0n6d1m7u3_2 : value p0132 p2301 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u4_2 : value p0132 p2301 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u5_2 : value p0132 p2301 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n5d2m3u2_0_1 : value p0132 p2301 0 5 2 (.live [2, 0, 1] 3) = 34 := by
  refine node p0132 p2301 (states := [(.live [0, 3, 1] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n6d1m7u0_3_1 (join4 p0132p2301q0n6d1m7u1_3 (join4 p0132p2301q0n6d1m6u2_3 (join4 p0132p2301q0n6d1m7u3_2 (join4 p0132p2301q0n6d1m7u4_2 (join4 p0132p2301q0n6d1m7u5_2 doneSum4))))))
theorem p0132p2301q0n6d1m7u0_4_1 : value p0132 p2301 0 6 1 (.live [0, 4, 1] 7) = 6 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u1_4 : value p0132 p2301 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m6u2_4 : value p0132 p2301 0 6 1 (.live [2, 4] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [2, 4] (by decide +kernel)
theorem p0132p2301q0n6d1m6u3_4 : value p0132 p2301 0 6 1 (.live [3, 4] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [3, 4] (by decide +kernel)
theorem p0132p2301q0n6d1m7u4_3 : value p0132 p2301 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u5_3 : value p0132 p2301 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n5d2m3u3_0_1 : value p0132 p2301 0 5 2 (.live [3, 0, 1] 3) = 27 := by
  refine node p0132 p2301 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 6), (.live [3, 4] 6), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n6d1m7u0_4_1 (join4 p0132p2301q0n6d1m7u1_4 (join4 p0132p2301q0n6d1m6u2_4 (join4 p0132p2301q0n6d1m6u3_4 (join4 p0132p2301q0n6d1m7u4_3 (join4 p0132p2301q0n6d1m7u5_3 doneSum4))))))
theorem p0132p2301q0n6d1m7u0_5_1 : value p0132 p2301 0 6 1 (.live [0, 5, 1] 7) = 6 := by
  decide +kernel
theorem p0132p2301q0n6d1m7u1_5 : value p0132 p2301 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n6d1m6u2_5 : value p0132 p2301 0 6 1 (.live [2, 5] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [2, 5] (by decide +kernel)
theorem p0132p2301q0n6d1m6u3_5 : value p0132 p2301 0 6 1 (.live [3, 5] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [3, 5] (by decide +kernel)
theorem p0132p2301q0n6d1m6u4_5 : value p0132 p2301 0 6 1 (.live [4, 5] 6) = 0 :=
  forced_value p0132 p2301 0 6 1 6 [4, 5] (by decide +kernel)
theorem p0132p2301q0n6d1m7u5_4 : value p0132 p2301 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p0132p2301q0n5d2m3u4_0_1 : value p0132 p2301 0 5 2 (.live [4, 0, 1] 3) = 20 := by
  refine node p0132 p2301 (states := [(.live [0, 5, 1] 7), (.live [1, 5] 7), (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n6d1m7u0_5_1 (join4 p0132p2301q0n6d1m7u1_5 (join4 p0132p2301q0n6d1m6u2_5 (join4 p0132p2301q0n6d1m6u3_5 (join4 p0132p2301q0n6d1m6u4_5 (join4 p0132p2301q0n6d1m7u5_4 doneSum4))))))
theorem p0132p2301q0n4d3m1u0_1 : value p0132 p2301 0 4 3 (.live [0, 1] 1) = 154 := by
  refine node p0132 p2301 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0, 1] 3), (.live [3, 0, 1] 3), (.live [4, 0, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p2301q0n5d2m3u0_1 (join4 p0132p2301q0n5d2m3u1_0 (join4 p0132p2301q0n5d2m3u2_0_1 (join4 p0132p2301q0n5d2m3u3_0_1 (join4 p0132p2301q0n5d2m3u4_0_1 doneSum4)))))
theorem p0132p2301p0132q0r3 : (dpRun 4 p0132 p2301 p0132 3).1 = 154 := by
  exact low_end p0132 p2301 p0132 3 (u := [0, 1]) (by decide) (by decide +kernel) p0132p2301q0n4d3m1u0_1
theorem beatp0132p2301 :
    (dpRun 4 p0132 p2013 p0132 4).2 * (dpRun 4 p0132 p2301 p2301 3).2 <
    (dpRun 4 p0132 p2013 p2013 4).1 * (dpRun 4 p0132 p2301 p0132 3).1 := by
  exact strict p0132p2013p0132q1r4 p0132p2301p2301q1r3 p0132p2013p2013q0r4 p0132p2301p0132q0r3 (by decide)
theorem p0132p3012q1n9d1m1u3_0 : value p0132 p3012 1 9 1 (.live [3, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [3, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m1u4_0 : value p0132 p3012 1 9 1 (.live [4, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [4, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m1u5_0 : value p0132 p3012 1 9 1 (.live [5, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [5, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m1u6_0 : value p0132 p3012 1 9 1 (.live [6, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [6, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m1u7_0 : value p0132 p3012 1 9 1 (.live [7, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [7, 0] (by decide +kernel)
theorem p0132p3012q1n9d1m1u8_0 : value p0132 p3012 1 9 1 (.live [8, 0] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [8, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_1_2 : value p0132 p3012 1 8 2 (.live [0, 1, 2] 8) = 60 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 p0132p3012q1n9d1m1u3_0 (join4 p0132p3012q1n9d1m1u4_0 (join4 p0132p3012q1n9d1m1u5_0 (join4 p0132p3012q1n9d1m1u6_0 (join4 p0132p3012q1n9d1m1u7_0 (join4 p0132p3012q1n9d1m1u8_0 doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_0 : value p0132 p3012 1 8 2 (.live [1, 0] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_0 : value p0132 p3012 1 8 2 (.live [2, 0] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m9u3_0 : value p0132 p3012 1 8 2 (.live [3, 0] 9) = 90 :=
  forced_value p0132 p3012 1 8 2 9 [3, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m9u4_0 : value p0132 p3012 1 8 2 (.live [4, 0] 9) = 90 :=
  forced_value p0132 p3012 1 8 2 9 [4, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m9u5_0 : value p0132 p3012 1 8 2 (.live [5, 0] 9) = 90 :=
  forced_value p0132 p3012 1 8 2 9 [5, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m9u6_0 : value p0132 p3012 1 8 2 (.live [6, 0] 9) = 90 :=
  forced_value p0132 p3012 1 8 2 9 [6, 0] (by decide +kernel)
theorem p0132p3012q1n8d2m9u7_0 : value p0132 p3012 1 8 2 (.live [7, 0] 9) = 90 :=
  forced_value p0132 p3012 1 8 2 9 [7, 0] (by decide +kernel)
theorem p0132p3012q1n7d3m12u0_1_2 : value p0132 p3012 1 7 3 (.live [0, 1, 2] 12) = 510 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_1_2 (join4 p0132p3012q1n8d2m8u1_0 (join4 p0132p3012q1n8d2m8u2_0 (join4 p0132p3012q1n8d2m9u3_0 (join4 p0132p3012q1n8d2m9u4_0 (join4 p0132p3012q1n8d2m9u5_0 (join4 p0132p3012q1n8d2m9u6_0 (join4 p0132p3012q1n8d2m9u7_0 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_3 : value p0132 p3012 1 9 1 (.live [0, 1, 3] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 3] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_2_1 : value p0132 p3012 1 8 2 (.live [0, 2, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_3 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_2 : value p0132 p3012 1 8 2 (.live [1, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_1 : value p0132 p3012 1 8 2 (.live [2, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_1 : value p0132 p3012 1 8 2 (.live [3, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_1 : value p0132 p3012 1 8 2 (.live [4, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_1 : value p0132 p3012 1 8 2 (.live [5, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_1 : value p0132 p3012 1 8 2 (.live [6, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_1 : value p0132 p3012 1 8 2 (.live [7, 1] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u1_0 : value p0132 p3012 1 7 3 (.live [1, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 1] 8), (.live [1, 2] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_2_1 (join4 p0132p3012q1n8d2m8u1_2 (join4 p0132p3012q1n8d2m8u2_1 (join4 p0132p3012q1n8d2m8u3_1 (join4 p0132p3012q1n8d2m8u4_1 (join4 p0132p3012q1n8d2m8u5_1 (join4 p0132p3012q1n8d2m8u6_1 (join4 p0132p3012q1n8d2m8u7_1 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_4 : value p0132 p3012 1 9 1 (.live [0, 1, 4] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 4] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_3_1 : value p0132 p3012 1 8 2 (.live [0, 3, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_4 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_3 : value p0132 p3012 1 8 2 (.live [1, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_3 : value p0132 p3012 1 8 2 (.live [2, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_2 : value p0132 p3012 1 8 2 (.live [3, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_2 : value p0132 p3012 1 8 2 (.live [4, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_2 : value p0132 p3012 1 8 2 (.live [5, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_2 : value p0132 p3012 1 8 2 (.live [6, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_2 : value p0132 p3012 1 8 2 (.live [7, 2] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u2_0 : value p0132 p3012 1 7 3 (.live [2, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 1] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_3_1 (join4 p0132p3012q1n8d2m8u1_3 (join4 p0132p3012q1n8d2m8u2_3 (join4 p0132p3012q1n8d2m8u3_2 (join4 p0132p3012q1n8d2m8u4_2 (join4 p0132p3012q1n8d2m8u5_2 (join4 p0132p3012q1n8d2m8u6_2 (join4 p0132p3012q1n8d2m8u7_2 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_5 : value p0132 p3012 1 9 1 (.live [0, 1, 5] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 5] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_4_1 : value p0132 p3012 1 8 2 (.live [0, 4, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_5 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_4 : value p0132 p3012 1 8 2 (.live [1, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_4 : value p0132 p3012 1 8 2 (.live [2, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_4 : value p0132 p3012 1 8 2 (.live [3, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_3 : value p0132 p3012 1 8 2 (.live [4, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_3 : value p0132 p3012 1 8 2 (.live [5, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_3 : value p0132 p3012 1 8 2 (.live [6, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_3 : value p0132 p3012 1 8 2 (.live [7, 3] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u3_0 : value p0132 p3012 1 7 3 (.live [3, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 4, 1] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_4_1 (join4 p0132p3012q1n8d2m8u1_4 (join4 p0132p3012q1n8d2m8u2_4 (join4 p0132p3012q1n8d2m8u3_4 (join4 p0132p3012q1n8d2m8u4_3 (join4 p0132p3012q1n8d2m8u5_3 (join4 p0132p3012q1n8d2m8u6_3 (join4 p0132p3012q1n8d2m8u7_3 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_6 : value p0132 p3012 1 9 1 (.live [0, 1, 6] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 6] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_5_1 : value p0132 p3012 1 8 2 (.live [0, 5, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_6 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_5 : value p0132 p3012 1 8 2 (.live [1, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_5 : value p0132 p3012 1 8 2 (.live [2, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_5 : value p0132 p3012 1 8 2 (.live [3, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_5 : value p0132 p3012 1 8 2 (.live [4, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_4 : value p0132 p3012 1 8 2 (.live [5, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_4 : value p0132 p3012 1 8 2 (.live [6, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_4 : value p0132 p3012 1 8 2 (.live [7, 4] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u4_0 : value p0132 p3012 1 7 3 (.live [4, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 5, 1] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_5_1 (join4 p0132p3012q1n8d2m8u1_5 (join4 p0132p3012q1n8d2m8u2_5 (join4 p0132p3012q1n8d2m8u3_5 (join4 p0132p3012q1n8d2m8u4_5 (join4 p0132p3012q1n8d2m8u5_4 (join4 p0132p3012q1n8d2m8u6_4 (join4 p0132p3012q1n8d2m8u7_4 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_7 : value p0132 p3012 1 9 1 (.live [0, 1, 7] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 7] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_6_1 : value p0132 p3012 1 8 2 (.live [0, 6, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_7 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_6 : value p0132 p3012 1 8 2 (.live [1, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_6 : value p0132 p3012 1 8 2 (.live [2, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_6 : value p0132 p3012 1 8 2 (.live [3, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_6 : value p0132 p3012 1 8 2 (.live [4, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_6 : value p0132 p3012 1 8 2 (.live [5, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_5 : value p0132 p3012 1 8 2 (.live [6, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_5 : value p0132 p3012 1 8 2 (.live [7, 5] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u5_0 : value p0132 p3012 1 7 3 (.live [5, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 6, 1] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_6_1 (join4 p0132p3012q1n8d2m8u1_6 (join4 p0132p3012q1n8d2m8u2_6 (join4 p0132p3012q1n8d2m8u3_6 (join4 p0132p3012q1n8d2m8u4_6 (join4 p0132p3012q1n8d2m8u5_6 (join4 p0132p3012q1n8d2m8u6_5 (join4 p0132p3012q1n8d2m8u7_5 doneSum4))))))))
theorem p0132p3012q1n9d1m1u0_1_8 : value p0132 p3012 1 9 1 (.live [0, 1, 8] 1) = 10 :=
  forced_value p0132 p3012 1 9 1 1 [0, 1, 8] (by decide +kernel)
theorem p0132p3012q1n8d2m8u0_7_1 : value p0132 p3012 1 8 2 (.live [0, 7, 1] 8) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m1u0_1_8 (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u1_7 : value p0132 p3012 1 8 2 (.live [1, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u2_7 : value p0132 p3012 1 8 2 (.live [2, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u3_7 : value p0132 p3012 1 8 2 (.live [3, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u4_7 : value p0132 p3012 1 8 2 (.live [4, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u5_7 : value p0132 p3012 1 8 2 (.live [5, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u6_7 : value p0132 p3012 1 8 2 (.live [6, 7] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n8d2m8u7_6 : value p0132 p3012 1 8 2 (.live [7, 6] 8) = 0 := by
  refine node p0132 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) (join4 (dead p0132 p3012 1 9 1) doneSum4)))))))))
theorem p0132p3012q1n7d3m12u6_0 : value p0132 p3012 1 7 3 (.live [6, 0] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 7, 1] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n8d2m8u0_7_1 (join4 p0132p3012q1n8d2m8u1_7 (join4 p0132p3012q1n8d2m8u2_7 (join4 p0132p3012q1n8d2m8u3_7 (join4 p0132p3012q1n8d2m8u4_7 (join4 p0132p3012q1n8d2m8u5_7 (join4 p0132p3012q1n8d2m8u6_7 (join4 p0132p3012q1n8d2m8u7_6 doneSum4))))))))
theorem p0132p3012q1n6d4m6u0_1_5 : value p0132 p3012 1 6 4 (.live [0, 1, 5] 6) = 570 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 2] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n7d3m12u0_1_2 (join4 p0132p3012q1n7d3m12u1_0 (join4 p0132p3012q1n7d3m12u2_0 (join4 p0132p3012q1n7d3m12u3_0 (join4 p0132p3012q1n7d3m12u4_0 (join4 p0132p3012q1n7d3m12u5_0 (join4 p0132p3012q1n7d3m12u6_0 doneSum4)))))))
theorem p0132p3012q1n6d4m7u1_0 : value p0132 p3012 1 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u2_0 : value p0132 p3012 1 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u3_0 : value p0132 p3012 1 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u4_0 : value p0132 p3012 1 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n6d4m7u5_0 : value p0132 p3012 1 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p0132 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) (join4 (full p0132 p3012 1 7 3) doneSum4)))))))
theorem p0132p3012q1n5d5m3u0_4_1 : value p0132 p3012 1 5 5 (.live [0, 4, 1] 3) = 25770 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 5] 6), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n6d4m6u0_1_5 (join4 p0132p3012q1n6d4m7u1_0 (join4 p0132p3012q1n6d4m7u2_0 (join4 p0132p3012q1n6d4m7u3_0 (join4 p0132p3012q1n6d4m7u4_0 (join4 p0132p3012q1n6d4m7u5_0 doneSum4))))))
theorem p0132p3012q1n9d1m9u0_1_8 : value p0132 p3012 1 9 1 (.live [0, 1, 8] 9) = 10 :=
  forced_value p0132 p3012 1 9 1 9 [0, 1, 8] (by decide +kernel)
theorem p0132p3012q1n9d1m8u1_0 : value p0132 p3012 1 9 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_0 : value p0132 p3012 1 9 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_0 : value p0132 p3012 1 9 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_0 : value p0132 p3012 1 9 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_0 : value p0132 p3012 1 9 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_0 : value p0132 p3012 1 9 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_0 : value p0132 p3012 1 9 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_0 : value p0132 p3012 1 9 1 (.live [8, 0] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u0_7_1 : value p0132 p3012 1 8 2 (.live [0, 7, 1] 12) = 10 := by
  refine node p0132 p3012 (states := [(.live [0, 1, 8] 9), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m9u0_1_8 (join4 p0132p3012q1n9d1m8u1_0 (join4 p0132p3012q1n9d1m8u2_0 (join4 p0132p3012q1n9d1m8u3_0 (join4 p0132p3012q1n9d1m8u4_0 (join4 p0132p3012q1n9d1m8u5_0 (join4 p0132p3012q1n9d1m8u6_0 (join4 p0132p3012q1n9d1m8u7_0 (join4 p0132p3012q1n9d1m8u8_0 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_2_8 : value p0132 p3012 1 9 1 (.live [0, 2, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_2_8 : value p0132 p3012 1 9 1 (.live [1, 2, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_1 : value p0132 p3012 1 9 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_1 : value p0132 p3012 1 9 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_1 : value p0132 p3012 1 9 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_1 : value p0132 p3012 1 9 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_1 : value p0132 p3012 1 9 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_1 : value p0132 p3012 1 9 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_1 : value p0132 p3012 1 9 1 (.live [8, 1] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u1_7 : value p0132 p3012 1 8 2 (.live [1, 7] 12) = 2 := by
  refine node p0132 p3012 (states := [(.live [0, 2, 8] 8), (.live [1, 2, 8] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_2_8 (join4 p0132p3012q1n9d1m8u1_2_8 (join4 p0132p3012q1n9d1m8u2_1 (join4 p0132p3012q1n9d1m8u3_1 (join4 p0132p3012q1n9d1m8u4_1 (join4 p0132p3012q1n9d1m8u5_1 (join4 p0132p3012q1n9d1m8u6_1 (join4 p0132p3012q1n9d1m8u7_1 (join4 p0132p3012q1n9d1m8u8_1 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_3_8 : value p0132 p3012 1 9 1 (.live [0, 3, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u1_3_8 : value p0132 p3012 1 9 1 (.live [1, 3, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u2_3_8 : value p0132 p3012 1 9 1 (.live [2, 3, 8] 8) = 1 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u3_2 : value p0132 p3012 1 9 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u4_2 : value p0132 p3012 1 9 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u5_2 : value p0132 p3012 1 9 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u6_2 : value p0132 p3012 1 9 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u7_2 : value p0132 p3012 1 9 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n9d1m8u8_2 : value p0132 p3012 1 9 1 (.live [8, 2] 8) = 0 := by
  decide +kernel
theorem p0132p3012q1n8d2m12u2_7 : value p0132 p3012 1 8 2 (.live [2, 7] 12) = 3 := by
  refine node p0132 p3012 (states := [(.live [0, 3, 8] 8), (.live [1, 3, 8] 8), (.live [2, 3, 8] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p3012q1n9d1m8u0_3_8 (join4 p0132p3012q1n9d1m8u1_3_8 (join4 p0132p3012q1n9d1m8u2_3_8 (join4 p0132p3012q1n9d1m8u3_2 (join4 p0132p3012q1n9d1m8u4_2 (join4 p0132p3012q1n9d1m8u5_2 (join4 p0132p3012q1n9d1m8u6_2 (join4 p0132p3012q1n9d1m8u7_2 (join4 p0132p3012q1n9d1m8u8_2 doneSum4)))))))))
theorem p0132p3012q1n9d1m8u0_4_8 : value p0132 p3012 1 9 1 (.live [0, 4, 8] 8) = 1 := by
  decide +kernel
end Races.Cert
