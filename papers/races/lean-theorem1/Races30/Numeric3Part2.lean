import Races30.Numeric3Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p012p120q0n4d2m3u3_0 : value p012 p120 0 4 2 (.live [3, 0] 3) = 12 := by
  refine node p012 p120 (states := [.full, (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), .full]) (by decide +kernel) ?_
  exact (join (full p012 p120 0 5 1) (join p012p120q0n5d1m6u1_4 (join p012p120q0n5d1m6u2_4 (join p012p120q0n5d1m6u3_4 (join (full p012 p120 0 5 1) doneSum)))))
theorem p012p120q0n3d3m1u0_1 : value p012 p120 0 3 3 (.live [0, 1] 1) = 54 := by
  refine node p012 p120 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p012p120q0n4d2m2u0_1 (join p012p120q0n4d2m3u1_0 (join p012p120q0n4d2m3u2_0 (join p012p120q0n4d2m3u3_0 doneSum))))
theorem p012p120p012q0r3 : (dpRun 3 p012 p120 p012 3).1 = 54 := by
  exact low_end p012 p120 p012 3 (u := [0, 1]) (by decide) (by decide +kernel) p012p120q0n3d3m1u0_1
theorem beatp012p120 :
    (dpRun 3 p012 p201 p012 6).2 * (dpRun 3 p012 p120 p120 3).2 <
    (dpRun 3 p012 p201 p201 6).1 * (dpRun 3 p012 p120 p012 3).1 := by
  exact strict p012p201p012q1r6 p012p120p120q1r3 p012p201p201q0r6 p012p120p012q0r3 (by decide)
theorem p012p210q1n6d1m5u0_1 : value p012 p210 1 6 1 (.live [0, 1] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [0, 1] (by decide +kernel)
theorem p012p210q1n6d1m4u1_0 : value p012 p210 1 6 1 (.live [1, 0] 4) = 5 := by
  decide +kernel
theorem p012p210q1n6d1m4u2_0 : value p012 p210 1 6 1 (.live [2, 0] 4) = 4 := by
  decide +kernel
theorem p012p210q1n6d1m4u3_0 : value p012 p210 1 6 1 (.live [3, 0] 4) = 3 := by
  decide +kernel
theorem p012p210q1n6d1m4u4_0 : value p012 p210 1 6 1 (.live [4, 0] 4) = 2 := by
  decide +kernel
theorem p012p210q1n6d1m4u5_0 : value p012 p210 1 6 1 (.live [5, 0] 4) = 1 := by
  decide +kernel
theorem p012p210q1n5d2m6u0_1 : value p012 p210 1 5 2 (.live [0, 1] 6) = 22 := by
  refine node p012 p210 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_1 (join p012p210q1n6d1m4u1_0 (join p012p210q1n6d1m4u2_0 (join p012p210q1n6d1m4u3_0 (join p012p210q1n6d1m4u4_0 (join p012p210q1n6d1m4u5_0 doneSum))))))
theorem p012p210q1n4d3m3u0_3 : value p012 p210 1 4 3 (.live [0, 3] 3) = 190 := by
  refine node p012 p210 (states := [(.live [0, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p012p210q1n5d2m6u0_1 (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) doneSum)))))
theorem p012p210q1n5d2m6u0_2 : value p012 p210 1 5 2 (.live [0, 2] 6) = 22 := by
  refine node p012 p210 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_1 (join p012p210q1n6d1m4u1_0 (join p012p210q1n6d1m4u2_0 (join p012p210q1n6d1m4u3_0 (join p012p210q1n6d1m4u4_0 (join p012p210q1n6d1m4u5_0 doneSum))))))
theorem p012p210q1n6d1m5u0_2 : value p012 p210 1 6 1 (.live [0, 2] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [0, 2] (by decide +kernel)
theorem p012p210q1n6d1m5u1_2 : value p012 p210 1 6 1 (.live [1, 2] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [1, 2] (by decide +kernel)
theorem p012p210q1n6d1m4u2_1 : value p012 p210 1 6 1 (.live [2, 1] 4) = 4 := by
  decide +kernel
theorem p012p210q1n6d1m4u3_1 : value p012 p210 1 6 1 (.live [3, 1] 4) = 3 := by
  decide +kernel
theorem p012p210q1n6d1m4u4_1 : value p012 p210 1 6 1 (.live [4, 1] 4) = 2 := by
  decide +kernel
theorem p012p210q1n6d1m4u5_1 : value p012 p210 1 6 1 (.live [5, 1] 4) = 1 := by
  decide +kernel
theorem p012p210q1n5d2m6u1_2 : value p012 p210 1 5 2 (.live [1, 2] 6) = 24 := by
  refine node p012 p210 (states := [(.live [0, 2] 5), (.live [1, 2] 5), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_2 (join p012p210q1n6d1m5u1_2 (join p012p210q1n6d1m4u2_1 (join p012p210q1n6d1m4u3_1 (join p012p210q1n6d1m4u4_1 (join p012p210q1n6d1m4u5_1 doneSum))))))
theorem p012p210q1n4d3m3u1_3 : value p012 p210 1 4 3 (.live [1, 3] 3) = 172 := by
  refine node p012 p210 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p012p210q1n5d2m6u0_2 (join p012p210q1n5d2m6u1_2 (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) doneSum)))))
theorem p012p210q1n5d2m6u0_3 : value p012 p210 1 5 2 (.live [0, 3] 6) = 22 := by
  refine node p012 p210 (states := [(.live [0, 1] 5), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_1 (join p012p210q1n6d1m4u1_0 (join p012p210q1n6d1m4u2_0 (join p012p210q1n6d1m4u3_0 (join p012p210q1n6d1m4u4_0 (join p012p210q1n6d1m4u5_0 doneSum))))))
theorem p012p210q1n5d2m6u1_3 : value p012 p210 1 5 2 (.live [1, 3] 6) = 24 := by
  refine node p012 p210 (states := [(.live [0, 2] 5), (.live [1, 2] 5), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_2 (join p012p210q1n6d1m5u1_2 (join p012p210q1n6d1m4u2_1 (join p012p210q1n6d1m4u3_1 (join p012p210q1n6d1m4u4_1 (join p012p210q1n6d1m4u5_1 doneSum))))))
theorem p012p210q1n6d1m5u0_3 : value p012 p210 1 6 1 (.live [0, 3] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [0, 3] (by decide +kernel)
theorem p012p210q1n6d1m5u1_3 : value p012 p210 1 6 1 (.live [1, 3] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [1, 3] (by decide +kernel)
theorem p012p210q1n6d1m5u2_3 : value p012 p210 1 6 1 (.live [2, 3] 5) = 7 :=
  forced_value p012 p210 1 6 1 5 [2, 3] (by decide +kernel)
theorem p012p210q1n6d1m4u3_2 : value p012 p210 1 6 1 (.live [3, 2] 4) = 3 := by
  decide +kernel
theorem p012p210q1n6d1m4u4_2 : value p012 p210 1 6 1 (.live [4, 2] 4) = 2 := by
  decide +kernel
theorem p012p210q1n6d1m4u5_2 : value p012 p210 1 6 1 (.live [5, 2] 4) = 1 := by
  decide +kernel
theorem p012p210q1n5d2m6u2_3 : value p012 p210 1 5 2 (.live [2, 3] 6) = 27 := by
  refine node p012 p210 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 5), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m5u0_3 (join p012p210q1n6d1m5u1_3 (join p012p210q1n6d1m5u2_3 (join p012p210q1n6d1m4u3_2 (join p012p210q1n6d1m4u4_2 (join p012p210q1n6d1m4u5_2 doneSum))))))
theorem p012p210q1n4d3m3u2_3 : value p012 p210 1 4 3 (.live [2, 3] 3) = 157 := by
  refine node p012 p210 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p012p210q1n5d2m6u0_3 (join p012p210q1n5d2m6u1_3 (join p012p210q1n5d2m6u2_3 (join (full p012 p210 1 5 2) (join (full p012 p210 1 5 2) doneSum)))))
theorem p012p210q1n6d1m1u0_1 : value p012 p210 1 6 1 (.live [0, 1] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [0, 1] (by decide +kernel)
theorem p012p210q1n5d2m4u0_4 : value p012 p210 1 5 2 (.live [0, 4] 4) = 7 := by
  refine node p012 p210 (states := [(.live [0, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m1u0_1 (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) doneSum))))))
theorem p012p210q1n6d1m1u0_2 : value p012 p210 1 6 1 (.live [0, 2] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [0, 2] (by decide +kernel)
theorem p012p210q1n6d1m1u1_2 : value p012 p210 1 6 1 (.live [1, 2] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [1, 2] (by decide +kernel)
theorem p012p210q1n5d2m4u1_4 : value p012 p210 1 5 2 (.live [1, 4] 4) = 14 := by
  refine node p012 p210 (states := [(.live [0, 2] 1), (.live [1, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m1u0_2 (join p012p210q1n6d1m1u1_2 (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) doneSum))))))
theorem p012p210q1n6d1m1u0_3 : value p012 p210 1 6 1 (.live [0, 3] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [0, 3] (by decide +kernel)
theorem p012p210q1n6d1m1u1_3 : value p012 p210 1 6 1 (.live [1, 3] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [1, 3] (by decide +kernel)
theorem p012p210q1n6d1m1u2_3 : value p012 p210 1 6 1 (.live [2, 3] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [2, 3] (by decide +kernel)
theorem p012p210q1n5d2m4u2_4 : value p012 p210 1 5 2 (.live [2, 4] 4) = 21 := by
  refine node p012 p210 (states := [(.live [0, 3] 1), (.live [1, 3] 1), (.live [2, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m1u0_3 (join p012p210q1n6d1m1u1_3 (join p012p210q1n6d1m1u2_3 (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) doneSum))))))
theorem p012p210q1n6d1m1u0_4 : value p012 p210 1 6 1 (.live [0, 4] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [0, 4] (by decide +kernel)
theorem p012p210q1n6d1m1u1_4 : value p012 p210 1 6 1 (.live [1, 4] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [1, 4] (by decide +kernel)
theorem p012p210q1n6d1m1u2_4 : value p012 p210 1 6 1 (.live [2, 4] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [2, 4] (by decide +kernel)
theorem p012p210q1n6d1m1u3_4 : value p012 p210 1 6 1 (.live [3, 4] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [3, 4] (by decide +kernel)
theorem p012p210q1n5d2m4u3_4 : value p012 p210 1 5 2 (.live [3, 4] 4) = 28 := by
  refine node p012 p210 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), (.live [3, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p012p210q1n6d1m1u0_4 (join p012p210q1n6d1m1u1_4 (join p012p210q1n6d1m1u2_4 (join p012p210q1n6d1m1u3_4 (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) doneSum))))))
theorem p012p210q1n6d1m1u5_4 : value p012 p210 1 6 1 (.live [5, 4] 1) = 7 :=
  forced_value p012 p210 1 6 1 1 [5, 4] (by decide +kernel)
theorem p012p210q1n5d2m4u4_3 : value p012 p210 1 5 2 (.live [4, 3] 4) = 7 := by
  refine node p012 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join (dead p012 p210 1 6 1) (join p012p210q1n6d1m1u5_4 doneSum))))))
theorem p012p210q1n4d3m2u3_2 : value p012 p210 1 4 3 (.live [3, 2] 2) = 77 := by
  refine node p012 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4)]) (by decide +kernel) ?_
  exact (join p012p210q1n5d2m4u0_4 (join p012p210q1n5d2m4u1_4 (join p012p210q1n5d2m4u2_4 (join p012p210q1n5d2m4u3_4 (join p012p210q1n5d2m4u4_3 doneSum)))))
theorem p012p210q1n3d4m1u2_1 : value p012 p210 1 3 4 (.live [2, 1] 1) = 596 := by
  refine node p012 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2)]) (by decide +kernel) ?_
  exact (join p012p210q1n4d3m3u0_3 (join p012p210q1n4d3m3u1_3 (join p012p210q1n4d3m3u2_3 (join p012p210q1n4d3m2u3_2 doneSum))))
theorem p012p210p210q1r4 : (dpRun 3 p012 p210 p210 4).2 = 596 := by
  exact high_end p012 p210 p210 4 (u := [2, 1]) (by decide) (by decide +kernel) p012p210q1n3d4m1u2_1
theorem p012p210q0n4d3m2u0_1 : value p012 p210 0 4 3 (.live [0, 1] 2) = 0 :=
  forced_value p012 p210 0 4 3 2 [0, 1] (by decide +kernel)
theorem p012p210q0n5d2m6u2_1 : value p012 p210 0 5 2 (.live [2, 1] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [2, 1] (by decide +kernel)
theorem p012p210q0n5d2m6u3_1 : value p012 p210 0 5 2 (.live [3, 1] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [3, 1] (by decide +kernel)
theorem p012p210q0n5d2m6u4_1 : value p012 p210 0 5 2 (.live [4, 1] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [4, 1] (by decide +kernel)
theorem p012p210q0n4d3m3u1_0 : value p012 p210 0 4 3 (.live [1, 0] 3) = 84 := by
  refine node p012 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6)]) (by decide +kernel) ?_
  exact (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join p012p210q0n5d2m6u2_1 (join p012p210q0n5d2m6u3_1 (join p012p210q0n5d2m6u4_1 doneSum)))))
theorem p012p210q0n5d2m6u3_2 : value p012 p210 0 5 2 (.live [3, 2] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [3, 2] (by decide +kernel)
theorem p012p210q0n5d2m6u4_2 : value p012 p210 0 5 2 (.live [4, 2] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [4, 2] (by decide +kernel)
theorem p012p210q0n4d3m3u2_0 : value p012 p210 0 4 3 (.live [2, 0] 3) = 126 := by
  refine node p012 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6)]) (by decide +kernel) ?_
  exact (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join p012p210q0n5d2m6u3_2 (join p012p210q0n5d2m6u4_2 doneSum)))))
theorem p012p210q0n5d2m6u4_3 : value p012 p210 0 5 2 (.live [4, 3] 6) = 0 :=
  forced_value p012 p210 0 5 2 6 [4, 3] (by decide +kernel)
theorem p012p210q0n4d3m3u3_0 : value p012 p210 0 4 3 (.live [3, 0] 3) = 168 := by
  refine node p012 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join (full p012 p210 0 5 2) (join p012p210q0n5d2m6u4_3 doneSum)))))
theorem p012p210q0n3d4m1u0_1 : value p012 p210 0 3 4 (.live [0, 1] 1) = 378 := by
  refine node p012 p210 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p012p210q0n4d3m2u0_1 (join p012p210q0n4d3m3u1_0 (join p012p210q0n4d3m3u2_0 (join p012p210q0n4d3m3u3_0 doneSum))))
theorem p012p210p012q0r4 : (dpRun 3 p012 p210 p012 4).1 = 378 := by
  exact low_end p012 p210 p012 4 (u := [0, 1]) (by decide) (by decide +kernel) p012p210q0n3d4m1u0_1
theorem beatp012p210 :
    (dpRun 3 p012 p201 p012 6).2 * (dpRun 3 p012 p210 p210 4).2 <
    (dpRun 3 p012 p201 p201 6).1 * (dpRun 3 p012 p210 p012 4).1 := by
  exact strict p012p201p012q1r6 p012p210p210q1r4 p012p201p201q0r6 p012p210p012q0r4 (by decide)
theorem p021p102q1n9d2m5u0_2 : value p021 p102 1 9 2 (.live [0, 2] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [0, 2] (by decide +kernel)
theorem p021p102q1n10d1m1u2_1 : value p021 p102 1 10 1 (.live [2, 1] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 1] (by decide +kernel)
theorem p021p102q1n9d2m4u1_2 : value p021 p102 1 9 2 (.live [1, 2] 4) = 11 := by
  refine node p021 p102 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u2_1 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_3 : value p021 p102 1 10 1 (.live [0, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 3] (by decide +kernel)
theorem p021p102q1n10d1m1u1_3 : value p021 p102 1 10 1 (.live [1, 3] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 3] (by decide +kernel)
theorem p021p102q1n9d2m4u2_1 : value p021 p102 1 9 2 (.live [2, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_3 (join p021p102q1n10d1m1u1_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_4 : value p021 p102 1 10 1 (.live [0, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 4] (by decide +kernel)
theorem p021p102q1n10d1m1u1_4 : value p021 p102 1 10 1 (.live [1, 4] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 4] (by decide +kernel)
theorem p021p102q1n9d2m4u3_1 : value p021 p102 1 9 2 (.live [3, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_4 (join p021p102q1n10d1m1u1_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_5 : value p021 p102 1 10 1 (.live [0, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 5] (by decide +kernel)
theorem p021p102q1n10d1m1u1_5 : value p021 p102 1 10 1 (.live [1, 5] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 5] (by decide +kernel)
theorem p021p102q1n9d2m4u4_1 : value p021 p102 1 9 2 (.live [4, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_5 (join p021p102q1n10d1m1u1_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_6 : value p021 p102 1 10 1 (.live [0, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 6] (by decide +kernel)
theorem p021p102q1n10d1m1u1_6 : value p021 p102 1 10 1 (.live [1, 6] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 6] (by decide +kernel)
theorem p021p102q1n9d2m4u5_1 : value p021 p102 1 9 2 (.live [5, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_6 (join p021p102q1n10d1m1u1_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_7 : value p021 p102 1 10 1 (.live [0, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 7] (by decide +kernel)
theorem p021p102q1n10d1m1u1_7 : value p021 p102 1 10 1 (.live [1, 7] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 7] (by decide +kernel)
theorem p021p102q1n9d2m4u6_1 : value p021 p102 1 9 2 (.live [6, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), (.live [1, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join p021p102q1n10d1m1u1_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_8 : value p021 p102 1 10 1 (.live [0, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 8] (by decide +kernel)
theorem p021p102q1n10d1m1u1_8 : value p021 p102 1 10 1 (.live [1, 8] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 8] (by decide +kernel)
theorem p021p102q1n9d2m4u7_1 : value p021 p102 1 9 2 (.live [7, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), (.live [1, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join p021p102q1n10d1m1u1_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n10d1m1u0_9 : value p021 p102 1 10 1 (.live [0, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 9] (by decide +kernel)
theorem p021p102q1n10d1m1u1_9 : value p021 p102 1 10 1 (.live [1, 9] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 9] (by decide +kernel)
theorem p021p102q1n9d2m4u8_1 : value p021 p102 1 9 2 (.live [8, 1] 4) = 22 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), (.live [1, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join p021p102q1n10d1m1u1_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m6u1_0 : value p021 p102 1 8 3 (.live [1, 0] 6) = 275 := by
  refine node p021 p102 (states := [(.live [0, 2] 5), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m5u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m4u2_1 (join p021p102q1n9d2m4u3_1 (join p021p102q1n9d2m4u4_1 (join p021p102q1n9d2m4u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n7d4m3u0_1 : value p021 p102 1 7 4 (.live [0, 1] 3) = 7205 := by
  refine node p021 p102 (states := [.full, (.live [1, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 8 3) (join p021p102q1n8d3m6u1_0 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n10d1m1u1_0 : value p021 p102 1 10 1 (.live [1, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [1, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_1 : value p021 p102 1 9 2 (.live [0, 1] 4) = 11 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m5u1_0 : value p021 p102 1 9 2 (.live [1, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [1, 0] (by decide +kernel)
theorem p021p102q1n9d2m5u2_0 : value p021 p102 1 9 2 (.live [2, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [2, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u3_0 : value p021 p102 1 9 2 (.live [3, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_4 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u4_0 : value p021 p102 1 9 2 (.live [4, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_5 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u5_0 : value p021 p102 1 9 2 (.live [5, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_6 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u6_0 : value p021 p102 1 9 2 (.live [6, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_7 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u7_0 : value p021 p102 1 9 2 (.live [7, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_8 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u8_0 : value p021 p102 1 9 2 (.live [8, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 9] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_9 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m6u0_2 : value p021 p102 1 8 3 (.live [0, 2] 6) = 297 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m4u3_0 (join p021p102q1n9d2m4u4_0 (join p021p102q1n9d2m4u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u1_0 : value p021 p102 1 7 4 (.live [1, 0] 3) = 7227 := by
  refine node p021 p102 (states := [(.live [0, 2] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_2 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u3_0 : value p021 p102 1 9 2 (.live [3, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [3, 0] (by decide +kernel)
theorem p021p102q1n8d3m6u0_3 : value p021 p102 1 8 3 (.live [0, 3] 6) = 396 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m5u3_0 (join p021p102q1n9d2m4u4_0 (join p021p102q1n9d2m4u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u2_0 : value p021 p102 1 7 4 (.live [2, 0] 3) = 7326 := by
  refine node p021 p102 (states := [(.live [0, 3] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_3 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u4_0 : value p021 p102 1 9 2 (.live [4, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [4, 0] (by decide +kernel)
theorem p021p102q1n8d3m6u0_4 : value p021 p102 1 8 3 (.live [0, 4] 6) = 495 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m5u3_0 (join p021p102q1n9d2m5u4_0 (join p021p102q1n9d2m4u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u3_0 : value p021 p102 1 7 4 (.live [3, 0] 3) = 7425 := by
  refine node p021 p102 (states := [(.live [0, 4] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_4 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u5_0 : value p021 p102 1 9 2 (.live [5, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [5, 0] (by decide +kernel)
theorem p021p102q1n8d3m6u0_5 : value p021 p102 1 8 3 (.live [0, 5] 6) = 594 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m5u3_0 (join p021p102q1n9d2m5u4_0 (join p021p102q1n9d2m5u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u4_0 : value p021 p102 1 7 4 (.live [4, 0] 3) = 7524 := by
  refine node p021 p102 (states := [(.live [0, 5] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_5 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u6_0 : value p021 p102 1 9 2 (.live [6, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [6, 0] (by decide +kernel)
theorem p021p102q1n8d3m6u0_6 : value p021 p102 1 8 3 (.live [0, 6] 6) = 693 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m5u3_0 (join p021p102q1n9d2m5u4_0 (join p021p102q1n9d2m5u5_0 (join p021p102q1n9d2m5u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u5_0 : value p021 p102 1 7 4 (.live [5, 0] 3) = 7623 := by
  refine node p021 p102 (states := [(.live [0, 6] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_6 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n9d2m5u7_0 : value p021 p102 1 9 2 (.live [7, 0] 5) = 110 :=
  forced_value p021 p102 1 9 2 5 [7, 0] (by decide +kernel)
theorem p021p102q1n8d3m6u0_7 : value p021 p102 1 8 3 (.live [0, 7] 6) = 792 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 5), (.live [6, 0] 5), (.live [7, 0] 5), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m5u1_0 (join p021p102q1n9d2m5u2_0 (join p021p102q1n9d2m5u3_0 (join p021p102q1n9d2m5u4_0 (join p021p102q1n9d2m5u5_0 (join p021p102q1n9d2m5u6_0 (join p021p102q1n9d2m5u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n7d4m3u6_0 : value p021 p102 1 7 4 (.live [6, 0] 3) = 7722 := by
  refine node p021 p102 (states := [(.live [0, 7] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p102q1n8d3m6u0_7 (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) (join (full p021 p102 1 8 3) doneSum))))))))
theorem p021p102q1n6d5m5u0_2 : value p021 p102 1 6 5 (.live [0, 2] 5) = 52052 := by
  refine node p021 p102 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p102q1n7d4m3u0_1 (join p021p102q1n7d4m3u1_0 (join p021p102q1n7d4m3u2_0 (join p021p102q1n7d4m3u3_0 (join p021p102q1n7d4m3u4_0 (join p021p102q1n7d4m3u5_0 (join p021p102q1n7d4m3u6_0 doneSum)))))))
theorem p021p102q1n10d1m1u0_2 : value p021 p102 1 10 1 (.live [0, 2] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [0, 2] (by decide +kernel)
theorem p021p102q1n9d2m4u1_0 : value p021 p102 1 9 2 (.live [1, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_2 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n9d2m4u2_0 : value p021 p102 1 9 2 (.live [2, 0] 4) = 11 := by
  refine node p021 p102 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m1u0_3 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u0_3 : value p021 p102 1 8 3 (.live [0, 3] 2) = 99 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_1 (join p021p102q1n9d2m4u1_0 (join p021p102q1n9d2m4u2_0 (join p021p102q1n9d2m4u3_0 (join p021p102q1n9d2m4u4_0 (join p021p102q1n9d2m4u5_0 (join p021p102q1n9d2m4u6_0 (join p021p102q1n9d2m4u7_0 (join p021p102q1n9d2m4u8_0 doneSum)))))))))
theorem p021p102q1n10d1m1u2_0 : value p021 p102 1 10 1 (.live [2, 0] 1) = 11 :=
  forced_value p021 p102 1 10 1 1 [2, 0] (by decide +kernel)
theorem p021p102q1n9d2m4u0_2 : value p021 p102 1 9 2 (.live [0, 2] 4) = 22 := by
  refine node p021 p102 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p102 1 10 1) (join p021p102q1n10d1m1u1_0 (join p021p102q1n10d1m1u2_0 (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) (join (dead p021 p102 1 10 1) doneSum))))))))))
theorem p021p102q1n8d3m2u1_3 : value p021 p102 1 8 3 (.live [1, 3] 2) = 187 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n9d2m4u0_2 (join p021p102q1n9d2m4u1_2 (join p021p102q1n9d2m4u2_1 (join p021p102q1n9d2m4u3_1 (join p021p102q1n9d2m4u4_1 (join p021p102q1n9d2m4u5_1 (join p021p102q1n9d2m4u6_1 (join p021p102q1n9d2m4u7_1 (join p021p102q1n9d2m4u8_1 doneSum)))))))))
theorem p021p102q1n10d1m5u0_4 : value p021 p102 1 10 1 (.live [0, 4] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [0, 4] (by decide +kernel)
theorem p021p102q1n10d1m5u1_4 : value p021 p102 1 10 1 (.live [1, 4] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [1, 4] (by decide +kernel)
theorem p021p102q1n10d1m5u2_4 : value p021 p102 1 10 1 (.live [2, 4] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [2, 4] (by decide +kernel)
theorem p021p102q1n10d1m4u3_4 : value p021 p102 1 10 1 (.live [3, 4] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m4u4_3 : value p021 p102 1 10 1 (.live [4, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n10d1m4u5_3 : value p021 p102 1 10 1 (.live [5, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n10d1m4u6_3 : value p021 p102 1 10 1 (.live [6, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n10d1m4u7_3 : value p021 p102 1 10 1 (.live [7, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n10d1m4u8_3 : value p021 p102 1 10 1 (.live [8, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n10d1m4u9_3 : value p021 p102 1 10 1 (.live [9, 3] 4) = 4 := by
  decide +kernel
theorem p021p102q1n9d2m6u3_2 : value p021 p102 1 9 2 (.live [3, 2] 6) = 58 := by
  refine node p021 p102 (states := [(.live [0, 4] 5), (.live [1, 4] 5), (.live [2, 4] 5), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4), (.live [9, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m5u0_4 (join p021p102q1n10d1m5u1_4 (join p021p102q1n10d1m5u2_4 (join p021p102q1n10d1m4u3_4 (join p021p102q1n10d1m4u4_3 (join p021p102q1n10d1m4u5_3 (join p021p102q1n10d1m4u6_3 (join p021p102q1n10d1m4u7_3 (join p021p102q1n10d1m4u8_3 (join p021p102q1n10d1m4u9_3 doneSum))))))))))
theorem p021p102q1n8d3m3u2_3 : value p021 p102 1 8 3 (.live [2, 3] 3) = 938 := by
  refine node p021 p102 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join p021p102q1n9d2m6u3_2 (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) (join (full p021 p102 1 9 2) doneSum)))))))))
theorem p021p102q1n10d1m4u0_1 : value p021 p102 1 10 1 (.live [0, 1] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m5u1_0 : value p021 p102 1 10 1 (.live [1, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [1, 0] (by decide +kernel)
theorem p021p102q1n10d1m5u2_0 : value p021 p102 1 10 1 (.live [2, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [2, 0] (by decide +kernel)
theorem p021p102q1n10d1m5u3_0 : value p021 p102 1 10 1 (.live [3, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [3, 0] (by decide +kernel)
theorem p021p102q1n10d1m5u4_0 : value p021 p102 1 10 1 (.live [4, 0] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [4, 0] (by decide +kernel)
theorem p021p102q1n10d1m4u5_0 : value p021 p102 1 10 1 (.live [5, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m4u6_0 : value p021 p102 1 10 1 (.live [6, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m4u7_0 : value p021 p102 1 10 1 (.live [7, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m4u8_0 : value p021 p102 1 10 1 (.live [8, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m4u9_0 : value p021 p102 1 10 1 (.live [9, 0] 4) = 1 := by
  decide +kernel
theorem p021p102q1n9d2m6u0_4 : value p021 p102 1 9 2 (.live [0, 4] 6) = 50 := by
  refine node p021 p102 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_1 (join p021p102q1n10d1m5u1_0 (join p021p102q1n10d1m5u2_0 (join p021p102q1n10d1m5u3_0 (join p021p102q1n10d1m5u4_0 (join p021p102q1n10d1m4u5_0 (join p021p102q1n10d1m4u6_0 (join p021p102q1n10d1m4u7_0 (join p021p102q1n10d1m4u8_0 (join p021p102q1n10d1m4u9_0 doneSum))))))))))
theorem p021p102q1n10d1m4u0_2 : value p021 p102 1 10 1 (.live [0, 2] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u1_2 : value p021 p102 1 10 1 (.live [1, 2] 4) = 1 := by
  decide +kernel
theorem p021p102q1n10d1m5u2_1 : value p021 p102 1 10 1 (.live [2, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [2, 1] (by decide +kernel)
theorem p021p102q1n10d1m5u3_1 : value p021 p102 1 10 1 (.live [3, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [3, 1] (by decide +kernel)
theorem p021p102q1n10d1m5u4_1 : value p021 p102 1 10 1 (.live [4, 1] 5) = 11 :=
  forced_value p021 p102 1 10 1 5 [4, 1] (by decide +kernel)
theorem p021p102q1n10d1m4u5_1 : value p021 p102 1 10 1 (.live [5, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u6_1 : value p021 p102 1 10 1 (.live [6, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u7_1 : value p021 p102 1 10 1 (.live [7, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u8_1 : value p021 p102 1 10 1 (.live [8, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n10d1m4u9_1 : value p021 p102 1 10 1 (.live [9, 1] 4) = 2 := by
  decide +kernel
theorem p021p102q1n9d2m6u1_4 : value p021 p102 1 9 2 (.live [1, 4] 6) = 46 := by
  refine node p021 p102 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p102q1n10d1m4u0_2 (join p021p102q1n10d1m4u1_2 (join p021p102q1n10d1m5u2_1 (join p021p102q1n10d1m5u3_1 (join p021p102q1n10d1m5u4_1 (join p021p102q1n10d1m4u5_1 (join p021p102q1n10d1m4u6_1 (join p021p102q1n10d1m4u7_1 (join p021p102q1n10d1m4u8_1 (join p021p102q1n10d1m4u9_1 doneSum))))))))))
theorem p021p102q1n10d1m4u0_3 : value p021 p102 1 10 1 (.live [0, 3] 4) = 3 := by
  decide +kernel
theorem p021p102q1n10d1m4u1_3 : value p021 p102 1 10 1 (.live [1, 3] 4) = 2 := by
  decide +kernel
end Races.Cert
