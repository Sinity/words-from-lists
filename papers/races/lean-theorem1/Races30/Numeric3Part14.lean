import Races30.Numeric3Part13
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p201q0n4d5m2u3_0 : value p021 p201 0 4 5 (.live [3, 0] 2) = 2052 := by
  refine node p021 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p201q0n5d4m4u0_4 (join p021p201q0n5d4m4u1_4 (join p021p201q0n5d4m4u2_4 (join p021p201q0n5d4m4u3_4 (join p021p201q0n5d4m4u4_3 doneSum)))))
theorem p021p201q0n3d6m1u0_2 : value p021 p201 0 3 6 (.live [0, 2] 1) = 37040 := by
  refine node p021 p201 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 2)]) (by decide +kernel) ?_
  exact (join p021p201q0n4d5m3u0_1 (join p021p201q0n4d5m3u1_0 (join p021p201q0n4d5m3u2_0 (join p021p201q0n4d5m2u3_0 doneSum))))
theorem p021p201p021q0r6 : (dpRun 3 p021 p201 p021 6).1 = 37040 := by
  exact low_end p021 p201 p021 6 (u := [0, 2]) (by decide) (by decide +kernel) p021p201q0n3d6m1u0_2
theorem beatp021p201 :
    (dpRun 3 p021 p102 p021 8).2 * (dpRun 3 p021 p201 p201 6).2 <
    (dpRun 3 p021 p102 p102 8).1 * (dpRun 3 p021 p201 p021 6).1 := by
  exact strict p021p102p021q1r8 p021p201p201q1r6 p021p102p102q0r8 p021p201p021q0r6 (by decide)
theorem p021p210q1n5d1m4u0 : value p021 p210 1 5 1 (.live [0] 4) = 0 := by
  decide +kernel
theorem p021p210q1n5d1m4u1_0 : value p021 p210 1 5 1 (.live [1, 0] 4) = 5 := by
  decide +kernel
theorem p021p210q1n5d1m4u2_0 : value p021 p210 1 5 1 (.live [2, 0] 4) = 4 := by
  decide +kernel
theorem p021p210q1n5d1m4u3_0 : value p021 p210 1 5 1 (.live [3, 0] 4) = 3 := by
  decide +kernel
theorem p021p210q1n5d1m4u4_0 : value p021 p210 1 5 1 (.live [4, 0] 4) = 2 := by
  decide +kernel
theorem p021p210q1n4d2m2u0 : value p021 p210 1 4 2 (.live [0] 2) = 14 := by
  refine node p021 p210 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p210q1n5d1m4u0 (join p021p210q1n5d1m4u1_0 (join p021p210q1n5d1m4u2_0 (join p021p210q1n5d1m4u3_0 (join p021p210q1n5d1m4u4_0 doneSum)))))
theorem p021p210q1n5d1m4u1 : value p021 p210 1 5 1 (.live [1] 4) = 0 := by
  decide +kernel
theorem p021p210q1n5d1m4u2_1 : value p021 p210 1 5 1 (.live [2, 1] 4) = 5 := by
  decide +kernel
theorem p021p210q1n5d1m4u3_1 : value p021 p210 1 5 1 (.live [3, 1] 4) = 4 := by
  decide +kernel
theorem p021p210q1n5d1m4u4_1 : value p021 p210 1 5 1 (.live [4, 1] 4) = 3 := by
  decide +kernel
theorem p021p210q1n4d2m2u1 : value p021 p210 1 4 2 (.live [1] 2) = 12 := by
  refine node p021 p210 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p210q1n5d1m4u0 (join p021p210q1n5d1m4u1 (join p021p210q1n5d1m4u2_1 (join p021p210q1n5d1m4u3_1 (join p021p210q1n5d1m4u4_1 doneSum)))))
theorem p021p210q1n4d2m3u2 : value p021 p210 1 4 2 (.live [2] 3) = 30 :=
  forced_value p021 p210 1 4 2 3 [2] (by decide +kernel)
theorem p021p210q1n5d1m4u2 : value p021 p210 1 5 1 (.live [2] 4) = 0 := by
  decide +kernel
theorem p021p210q1n5d1m4u3 : value p021 p210 1 5 1 (.live [3] 4) = 0 := by
  decide +kernel
theorem p021p210q1n5d1m4u4_3 : value p021 p210 1 5 1 (.live [4, 3] 4) = 5 := by
  decide +kernel
theorem p021p210q1n4d2m2u3_2 : value p021 p210 1 4 2 (.live [3, 2] 2) = 5 := by
  refine node p021 p210 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p210q1n5d1m4u0 (join p021p210q1n5d1m4u1 (join p021p210q1n5d1m4u2 (join p021p210q1n5d1m4u3 (join p021p210q1n5d1m4u4_3 doneSum)))))
theorem p021p210q1n3d3m1u2_1 : value p021 p210 1 3 3 (.live [2, 1] 1) = 61 := by
  refine node p021 p210 (states := [(.live [0] 2), (.live [1] 2), (.live [2] 3), (.live [3, 2] 2)]) (by decide +kernel) ?_
  exact (join p021p210q1n4d2m2u0 (join p021p210q1n4d2m2u1 (join p021p210q1n4d2m3u2 (join p021p210q1n4d2m2u3_2 doneSum))))
theorem p021p210p210q1r3 : (dpRun 3 p021 p210 p210 3).2 = 61 := by
  exact high_end p021 p210 p210 3 (u := [2, 1]) (by decide) (by decide +kernel) p021p210q1n3d3m1u2_1
theorem p021p210q0n4d2m3u0 : value p021 p210 0 4 2 (.live [0] 3) = 30 := by
  refine node p021 p210 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) doneSum)))))
theorem p021p210q0n5d1m6u0 : value p021 p210 0 5 1 (.live [0] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [0] (by decide +kernel)
theorem p021p210q0n5d1m6u2_1 : value p021 p210 0 5 1 (.live [2, 1] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [2, 1] (by decide +kernel)
theorem p021p210q0n5d1m6u3_1 : value p021 p210 0 5 1 (.live [3, 1] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [3, 1] (by decide +kernel)
theorem p021p210q0n5d1m6u4_1 : value p021 p210 0 5 1 (.live [4, 1] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [4, 1] (by decide +kernel)
theorem p021p210q0n4d2m3u1_0 : value p021 p210 0 4 2 (.live [1, 0] 3) = 6 := by
  refine node p021 p210 (states := [(.live [0] 6), .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6)]) (by decide +kernel) ?_
  exact (join p021p210q0n5d1m6u0 (join (full p021 p210 0 5 1) (join p021p210q0n5d1m6u2_1 (join p021p210q0n5d1m6u3_1 (join p021p210q0n5d1m6u4_1 doneSum)))))
theorem p021p210q0n5d1m6u3_2 : value p021 p210 0 5 1 (.live [3, 2] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [3, 2] (by decide +kernel)
theorem p021p210q0n5d1m6u4_2 : value p021 p210 0 5 1 (.live [4, 2] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [4, 2] (by decide +kernel)
theorem p021p210q0n4d2m3u2_0 : value p021 p210 0 4 2 (.live [2, 0] 3) = 12 := by
  refine node p021 p210 (states := [(.live [0] 6), .full, .full, (.live [3, 2] 6), (.live [4, 2] 6)]) (by decide +kernel) ?_
  exact (join p021p210q0n5d1m6u0 (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join p021p210q0n5d1m6u3_2 (join p021p210q0n5d1m6u4_2 doneSum)))))
theorem p021p210q0n5d1m6u4_3 : value p021 p210 0 5 1 (.live [4, 3] 6) = 0 :=
  forced_value p021 p210 0 5 1 6 [4, 3] (by decide +kernel)
theorem p021p210q0n4d2m3u3_0 : value p021 p210 0 4 2 (.live [3, 0] 3) = 18 := by
  refine node p021 p210 (states := [(.live [0] 6), .full, .full, .full, (.live [4, 3] 6)]) (by decide +kernel) ?_
  exact (join p021p210q0n5d1m6u0 (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join (full p021 p210 0 5 1) (join p021p210q0n5d1m6u4_3 doneSum)))))
theorem p021p210q0n3d3m1u0 : value p021 p210 0 3 3 (.live [0] 1) = 66 := by
  refine node p021 p210 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p210q0n4d2m3u0 (join p021p210q0n4d2m3u1_0 (join p021p210q0n4d2m3u2_0 (join p021p210q0n4d2m3u3_0 doneSum))))
theorem p021p210p021q0r3 : (dpRun 3 p021 p210 p021 3).1 = 66 := by
  exact low_end p021 p210 p021 3 (u := [0]) (by decide) (by decide +kernel) p021p210q0n3d3m1u0
theorem beatp021p210 :
    (dpRun 3 p021 p102 p021 8).2 * (dpRun 3 p021 p210 p210 3).2 <
    (dpRun 3 p021 p102 p102 8).1 * (dpRun 3 p021 p210 p021 3).1 := by
  exact strict p021p102p021q1r8 p021p210p210q1r3 p021p102p102q0r8 p021p210p021q0r3 (by decide)
theorem p102p210q1n8d2m3u0_2 : value p102 p210 1 8 2 (.live [0, 2] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [0, 2] (by decide +kernel)
theorem p102p210q1n8d2m3u1_2 : value p102 p210 1 8 2 (.live [1, 2] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [1, 2] (by decide +kernel)
theorem p102p210q1n9d1m4u0_3 : value p102 p210 1 9 1 (.live [0, 3] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_3 : value p102 p210 1 9 1 (.live [1, 3] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_3 : value p102 p210 1 9 1 (.live [2, 3] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_2 : value p102 p210 1 9 1 (.live [3, 2] 4) = 6 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_2 : value p102 p210 1 9 1 (.live [4, 2] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_2 : value p102 p210 1 9 1 (.live [5, 2] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_2 : value p102 p210 1 9 1 (.live [6, 2] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_2 : value p102 p210 1 9 1 (.live [7, 2] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_2 : value p102 p210 1 9 1 (.live [8, 2] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u2_1 : value p102 p210 1 8 2 (.live [2, 1] 2) = 27 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_3 (join p102p210q1n9d1m4u1_3 (join p102p210q1n9d1m4u2_3 (join p102p210q1n9d1m4u3_2 (join p102p210q1n9d1m4u4_2 (join p102p210q1n9d1m4u5_2 (join p102p210q1n9d1m4u6_2 (join p102p210q1n9d1m4u7_2 (join p102p210q1n9d1m4u8_2 doneSum)))))))))
theorem p102p210q1n9d1m4u0_4 : value p102 p210 1 9 1 (.live [0, 4] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_4 : value p102 p210 1 9 1 (.live [1, 4] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_4 : value p102 p210 1 9 1 (.live [2, 4] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_4 : value p102 p210 1 9 1 (.live [3, 4] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_3 : value p102 p210 1 9 1 (.live [4, 3] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_3 : value p102 p210 1 9 1 (.live [5, 3] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_3 : value p102 p210 1 9 1 (.live [6, 3] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_3 : value p102 p210 1 9 1 (.live [7, 3] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_3 : value p102 p210 1 9 1 (.live [8, 3] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u3_1 : value p102 p210 1 8 2 (.live [3, 1] 2) = 25 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_4 (join p102p210q1n9d1m4u1_4 (join p102p210q1n9d1m4u2_4 (join p102p210q1n9d1m4u3_4 (join p102p210q1n9d1m4u4_3 (join p102p210q1n9d1m4u5_3 (join p102p210q1n9d1m4u6_3 (join p102p210q1n9d1m4u7_3 (join p102p210q1n9d1m4u8_3 doneSum)))))))))
theorem p102p210q1n9d1m4u0_5 : value p102 p210 1 9 1 (.live [0, 5] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_5 : value p102 p210 1 9 1 (.live [1, 5] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_5 : value p102 p210 1 9 1 (.live [2, 5] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_5 : value p102 p210 1 9 1 (.live [3, 5] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_5 : value p102 p210 1 9 1 (.live [4, 5] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_4 : value p102 p210 1 9 1 (.live [5, 4] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_4 : value p102 p210 1 9 1 (.live [6, 4] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_4 : value p102 p210 1 9 1 (.live [7, 4] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_4 : value p102 p210 1 9 1 (.live [8, 4] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u4_1 : value p102 p210 1 8 2 (.live [4, 1] 2) = 25 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m4u5_4 (join p102p210q1n9d1m4u6_4 (join p102p210q1n9d1m4u7_4 (join p102p210q1n9d1m4u8_4 doneSum)))))))))
theorem p102p210q1n9d1m4u0_6 : value p102 p210 1 9 1 (.live [0, 6] 4) = 6 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_6 : value p102 p210 1 9 1 (.live [1, 6] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_6 : value p102 p210 1 9 1 (.live [2, 6] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_6 : value p102 p210 1 9 1 (.live [3, 6] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_6 : value p102 p210 1 9 1 (.live [4, 6] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_6 : value p102 p210 1 9 1 (.live [5, 6] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_5 : value p102 p210 1 9 1 (.live [6, 5] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_5 : value p102 p210 1 9 1 (.live [7, 5] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_5 : value p102 p210 1 9 1 (.live [8, 5] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u5_1 : value p102 p210 1 8 2 (.live [5, 1] 2) = 27 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m4u6_5 (join p102p210q1n9d1m4u7_5 (join p102p210q1n9d1m4u8_5 doneSum)))))))))
theorem p102p210q1n9d1m4u0_7 : value p102 p210 1 9 1 (.live [0, 7] 4) = 7 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_7 : value p102 p210 1 9 1 (.live [1, 7] 4) = 6 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_7 : value p102 p210 1 9 1 (.live [2, 7] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_7 : value p102 p210 1 9 1 (.live [3, 7] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_7 : value p102 p210 1 9 1 (.live [4, 7] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_7 : value p102 p210 1 9 1 (.live [5, 7] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_7 : value p102 p210 1 9 1 (.live [6, 7] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_6 : value p102 p210 1 9 1 (.live [7, 6] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_6 : value p102 p210 1 9 1 (.live [8, 6] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u6_1 : value p102 p210 1 8 2 (.live [6, 1] 2) = 31 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m4u7_6 (join p102p210q1n9d1m4u8_6 doneSum)))))))))
theorem p102p210q1n9d1m4u0_8 : value p102 p210 1 9 1 (.live [0, 8] 4) = 8 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_8 : value p102 p210 1 9 1 (.live [1, 8] 4) = 7 := by
  decide +kernel
theorem p102p210q1n9d1m4u2_8 : value p102 p210 1 9 1 (.live [2, 8] 4) = 6 := by
  decide +kernel
theorem p102p210q1n9d1m4u3_8 : value p102 p210 1 9 1 (.live [3, 8] 4) = 5 := by
  decide +kernel
theorem p102p210q1n9d1m4u4_8 : value p102 p210 1 9 1 (.live [4, 8] 4) = 4 := by
  decide +kernel
theorem p102p210q1n9d1m4u5_8 : value p102 p210 1 9 1 (.live [5, 8] 4) = 3 := by
  decide +kernel
theorem p102p210q1n9d1m4u6_8 : value p102 p210 1 9 1 (.live [6, 8] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u7_8 : value p102 p210 1 9 1 (.live [7, 8] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m4u8_7 : value p102 p210 1 9 1 (.live [8, 7] 4) = 1 := by
  decide +kernel
theorem p102p210q1n8d2m2u7_1 : value p102 p210 1 8 2 (.live [7, 1] 2) = 37 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m4u8_7 doneSum)))))))))
theorem p102p210q1n7d3m1u1_0 : value p102 p210 1 7 3 (.live [1, 0] 1) = 352 := by
  refine node p102 p210 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_2 (join p102p210q1n8d2m3u1_2 (join p102p210q1n8d2m2u2_1 (join p102p210q1n8d2m2u3_1 (join p102p210q1n8d2m2u4_1 (join p102p210q1n8d2m2u5_1 (join p102p210q1n8d2m2u6_1 (join p102p210q1n8d2m2u7_1 doneSum))))))))
theorem p102p210q1n8d2m3u0_3 : value p102 p210 1 8 2 (.live [0, 3] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [0, 3] (by decide +kernel)
theorem p102p210q1n8d2m3u1_3 : value p102 p210 1 8 2 (.live [1, 3] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [1, 3] (by decide +kernel)
theorem p102p210q1n8d2m3u2_3 : value p102 p210 1 8 2 (.live [2, 3] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [2, 3] (by decide +kernel)
theorem p102p210q1n8d2m2u3_2 : value p102 p210 1 8 2 (.live [3, 2] 2) = 25 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_4 (join p102p210q1n9d1m4u1_4 (join p102p210q1n9d1m4u2_4 (join p102p210q1n9d1m4u3_4 (join p102p210q1n9d1m4u4_3 (join p102p210q1n9d1m4u5_3 (join p102p210q1n9d1m4u6_3 (join p102p210q1n9d1m4u7_3 (join p102p210q1n9d1m4u8_3 doneSum)))))))))
theorem p102p210q1n8d2m2u4_2 : value p102 p210 1 8 2 (.live [4, 2] 2) = 25 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m4u5_4 (join p102p210q1n9d1m4u6_4 (join p102p210q1n9d1m4u7_4 (join p102p210q1n9d1m4u8_4 doneSum)))))))))
theorem p102p210q1n8d2m2u5_2 : value p102 p210 1 8 2 (.live [5, 2] 2) = 27 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m4u6_5 (join p102p210q1n9d1m4u7_5 (join p102p210q1n9d1m4u8_5 doneSum)))))))))
theorem p102p210q1n8d2m2u6_2 : value p102 p210 1 8 2 (.live [6, 2] 2) = 31 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m4u7_6 (join p102p210q1n9d1m4u8_6 doneSum)))))))))
theorem p102p210q1n8d2m2u7_2 : value p102 p210 1 8 2 (.live [7, 2] 2) = 37 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m4u8_7 doneSum)))))))))
theorem p102p210q1n7d3m1u2_0 : value p102 p210 1 7 3 (.live [2, 0] 1) = 415 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_3 (join p102p210q1n8d2m3u1_3 (join p102p210q1n8d2m3u2_3 (join p102p210q1n8d2m2u3_2 (join p102p210q1n8d2m2u4_2 (join p102p210q1n8d2m2u5_2 (join p102p210q1n8d2m2u6_2 (join p102p210q1n8d2m2u7_2 doneSum))))))))
theorem p102p210q1n6d4m4u0_2 : value p102 p210 1 6 4 (.live [0, 2] 4) = 767 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 7 3) (join p102p210q1n7d3m1u1_0 (join p102p210q1n7d3m1u2_0 (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) doneSum)))))))
theorem p102p210q1n7d3m1u2_1 : value p102 p210 1 7 3 (.live [2, 1] 1) = 415 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_3 (join p102p210q1n8d2m3u1_3 (join p102p210q1n8d2m3u2_3 (join p102p210q1n8d2m2u3_2 (join p102p210q1n8d2m2u4_2 (join p102p210q1n8d2m2u5_2 (join p102p210q1n8d2m2u6_2 (join p102p210q1n8d2m2u7_2 doneSum))))))))
theorem p102p210q1n6d4m4u1_2 : value p102 p210 1 6 4 (.live [1, 2] 4) = 415 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join p102p210q1n7d3m1u2_1 (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) doneSum)))))))
theorem p102p210q1n9d1m4u0_2 : value p102 p210 1 9 1 (.live [0, 2] 4) = 2 := by
  decide +kernel
theorem p102p210q1n9d1m4u1_2 : value p102 p210 1 9 1 (.live [1, 2] 4) = 1 := by
  decide +kernel
theorem p102p210q1n9d1m5u2_1 : value p102 p210 1 9 1 (.live [2, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [2, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u3_1 : value p102 p210 1 9 1 (.live [3, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [3, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u4_1 : value p102 p210 1 9 1 (.live [4, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [4, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u5_1 : value p102 p210 1 9 1 (.live [5, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [5, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u6_1 : value p102 p210 1 9 1 (.live [6, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [6, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u7_1 : value p102 p210 1 9 1 (.live [7, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 1] (by decide +kernel)
theorem p102p210q1n9d1m5u8_1 : value p102 p210 1 9 1 (.live [8, 1] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 1] (by decide +kernel)
theorem p102p210q1n8d2m6u1_0 : value p102 p210 1 8 2 (.live [1, 0] 6) = 73 := by
  refine node p102 p210 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5), (.live [6, 1] 5), (.live [7, 1] 5), (.live [8, 1] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_2 (join p102p210q1n9d1m4u1_2 (join p102p210q1n9d1m5u2_1 (join p102p210q1n9d1m5u3_1 (join p102p210q1n9d1m5u4_1 (join p102p210q1n9d1m5u5_1 (join p102p210q1n9d1m5u6_1 (join p102p210q1n9d1m5u7_1 (join p102p210q1n9d1m5u8_1 doneSum)))))))))
theorem p102p210q1n9d1m5u3_2 : value p102 p210 1 9 1 (.live [3, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [3, 2] (by decide +kernel)
theorem p102p210q1n9d1m5u4_2 : value p102 p210 1 9 1 (.live [4, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [4, 2] (by decide +kernel)
theorem p102p210q1n9d1m5u5_2 : value p102 p210 1 9 1 (.live [5, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [5, 2] (by decide +kernel)
theorem p102p210q1n9d1m5u6_2 : value p102 p210 1 9 1 (.live [6, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [6, 2] (by decide +kernel)
theorem p102p210q1n9d1m5u7_2 : value p102 p210 1 9 1 (.live [7, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 2] (by decide +kernel)
theorem p102p210q1n9d1m5u8_2 : value p102 p210 1 9 1 (.live [8, 2] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 2] (by decide +kernel)
theorem p102p210q1n8d2m6u2_0 : value p102 p210 1 8 2 (.live [2, 0] 6) = 66 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_3 (join p102p210q1n9d1m4u1_3 (join p102p210q1n9d1m4u2_3 (join p102p210q1n9d1m5u3_2 (join p102p210q1n9d1m5u4_2 (join p102p210q1n9d1m5u5_2 (join p102p210q1n9d1m5u6_2 (join p102p210q1n9d1m5u7_2 (join p102p210q1n9d1m5u8_2 doneSum)))))))))
theorem p102p210q1n9d1m5u4_3 : value p102 p210 1 9 1 (.live [4, 3] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [4, 3] (by decide +kernel)
theorem p102p210q1n9d1m5u5_3 : value p102 p210 1 9 1 (.live [5, 3] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [5, 3] (by decide +kernel)
theorem p102p210q1n9d1m5u6_3 : value p102 p210 1 9 1 (.live [6, 3] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [6, 3] (by decide +kernel)
theorem p102p210q1n9d1m5u7_3 : value p102 p210 1 9 1 (.live [7, 3] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 3] (by decide +kernel)
theorem p102p210q1n9d1m5u8_3 : value p102 p210 1 9 1 (.live [8, 3] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 3] (by decide +kernel)
theorem p102p210q1n8d2m6u3_0 : value p102 p210 1 8 2 (.live [3, 0] 6) = 60 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_4 (join p102p210q1n9d1m4u1_4 (join p102p210q1n9d1m4u2_4 (join p102p210q1n9d1m4u3_4 (join p102p210q1n9d1m5u4_3 (join p102p210q1n9d1m5u5_3 (join p102p210q1n9d1m5u6_3 (join p102p210q1n9d1m5u7_3 (join p102p210q1n9d1m5u8_3 doneSum)))))))))
theorem p102p210q1n7d3m3u0_3 : value p102 p210 1 7 3 (.live [0, 3] 3) = 649 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u1_0 (join p102p210q1n8d2m6u2_0 (join p102p210q1n8d2m6u3_0 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u2_1 : value p102 p210 1 8 2 (.live [2, 1] 6) = 66 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_3 (join p102p210q1n9d1m4u1_3 (join p102p210q1n9d1m4u2_3 (join p102p210q1n9d1m5u3_2 (join p102p210q1n9d1m5u4_2 (join p102p210q1n9d1m5u5_2 (join p102p210q1n9d1m5u6_2 (join p102p210q1n9d1m5u7_2 (join p102p210q1n9d1m5u8_2 doneSum)))))))))
theorem p102p210q1n8d2m6u3_1 : value p102 p210 1 8 2 (.live [3, 1] 6) = 60 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_4 (join p102p210q1n9d1m4u1_4 (join p102p210q1n9d1m4u2_4 (join p102p210q1n9d1m4u3_4 (join p102p210q1n9d1m5u4_3 (join p102p210q1n9d1m5u5_3 (join p102p210q1n9d1m5u6_3 (join p102p210q1n9d1m5u7_3 (join p102p210q1n9d1m5u8_3 doneSum)))))))))
theorem p102p210q1n7d3m3u1_3 : value p102 p210 1 7 3 (.live [1, 3] 3) = 666 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u2_1 (join p102p210q1n8d2m6u3_1 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u3_2 : value p102 p210 1 8 2 (.live [3, 2] 6) = 60 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_4 (join p102p210q1n9d1m4u1_4 (join p102p210q1n9d1m4u2_4 (join p102p210q1n9d1m4u3_4 (join p102p210q1n9d1m5u4_3 (join p102p210q1n9d1m5u5_3 (join p102p210q1n9d1m5u6_3 (join p102p210q1n9d1m5u7_3 (join p102p210q1n9d1m5u8_3 doneSum)))))))))
theorem p102p210q1n7d3m3u2_3 : value p102 p210 1 7 3 (.live [2, 3] 3) = 690 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u3_2 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n9d1m5u5_4 : value p102 p210 1 9 1 (.live [5, 4] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [5, 4] (by decide +kernel)
theorem p102p210q1n9d1m5u6_4 : value p102 p210 1 9 1 (.live [6, 4] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [6, 4] (by decide +kernel)
theorem p102p210q1n9d1m5u7_4 : value p102 p210 1 9 1 (.live [7, 4] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 4] (by decide +kernel)
theorem p102p210q1n9d1m5u8_4 : value p102 p210 1 9 1 (.live [8, 4] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 4] (by decide +kernel)
theorem p102p210q1n8d2m6u4_3 : value p102 p210 1 8 2 (.live [4, 3] 6) = 55 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m5u5_4 (join p102p210q1n9d1m5u6_4 (join p102p210q1n9d1m5u7_4 (join p102p210q1n9d1m5u8_4 doneSum)))))))))
theorem p102p210q1n9d1m5u6_5 : value p102 p210 1 9 1 (.live [6, 5] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [6, 5] (by decide +kernel)
theorem p102p210q1n9d1m5u7_5 : value p102 p210 1 9 1 (.live [7, 5] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 5] (by decide +kernel)
theorem p102p210q1n9d1m5u8_5 : value p102 p210 1 9 1 (.live [8, 5] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 5] (by decide +kernel)
theorem p102p210q1n8d2m6u5_3 : value p102 p210 1 8 2 (.live [5, 3] 6) = 51 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m5u6_5 (join p102p210q1n9d1m5u7_5 (join p102p210q1n9d1m5u8_5 doneSum)))))))))
theorem p102p210q1n9d1m5u7_6 : value p102 p210 1 9 1 (.live [7, 6] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [7, 6] (by decide +kernel)
theorem p102p210q1n9d1m5u8_6 : value p102 p210 1 9 1 (.live [8, 6] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 6] (by decide +kernel)
theorem p102p210q1n8d2m6u6_3 : value p102 p210 1 8 2 (.live [6, 3] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
theorem p102p210q1n9d1m5u8_7 : value p102 p210 1 9 1 (.live [8, 7] 5) = 10 :=
  forced_value p102 p210 1 9 1 5 [8, 7] (by decide +kernel)
theorem p102p210q1n8d2m6u7_3 : value p102 p210 1 8 2 (.live [7, 3] 6) = 46 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m5u8_7 doneSum)))))))))
theorem p102p210q1n7d3m3u3_2 : value p102 p210 1 7 3 (.live [3, 2] 3) = 560 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), (.live [6, 3] 6), (.live [7, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u4_3 (join p102p210q1n8d2m6u5_3 (join p102p210q1n8d2m6u6_3 (join p102p210q1n8d2m6u7_3 doneSum))))))))
theorem p102p210q1n8d2m6u5_4 : value p102 p210 1 8 2 (.live [5, 4] 6) = 51 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m5u6_5 (join p102p210q1n9d1m5u7_5 (join p102p210q1n9d1m5u8_5 doneSum)))))))))
theorem p102p210q1n8d2m6u6_4 : value p102 p210 1 8 2 (.live [6, 4] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
theorem p102p210q1n8d2m6u7_4 : value p102 p210 1 8 2 (.live [7, 4] 6) = 46 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m5u8_7 doneSum)))))))))
theorem p102p210q1n7d3m3u4_2 : value p102 p210 1 7 3 (.live [4, 2] 3) = 595 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u5_4 (join p102p210q1n8d2m6u6_4 (join p102p210q1n8d2m6u7_4 doneSum))))))))
theorem p102p210q1n8d2m6u6_5 : value p102 p210 1 8 2 (.live [6, 5] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
end Races.Cert
