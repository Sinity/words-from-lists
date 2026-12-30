import Races30.Numeric3Part17
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p021q0n7d1m3u3_4 : value p102 p021 0 7 1 (.live [3, 4] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u4_3 : value p102 p021 0 7 1 (.live [4, 3] 3) = 4 := by
  decide +kernel
theorem p102p021q0n7d1m3u5_3 : value p102 p021 0 7 1 (.live [5, 3] 3) = 4 := by
  decide +kernel
theorem p102p021q0n7d1m3u6_3 : value p102 p021 0 7 1 (.live [6, 3] 3) = 4 := by
  decide +kernel
theorem p102p021q0n6d2m5u3_0 : value p102 p021 0 6 2 (.live [3, 0] 5) = 34 := by
  refine node p102 p021 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_4 (join p102p021q0n7d1m3u1_4 (join p102p021q0n7d1m3u2_4 (join p102p021q0n7d1m3u3_4 (join p102p021q0n7d1m3u4_3 (join p102p021q0n7d1m3u5_3 (join p102p021q0n7d1m3u6_3 doneSum)))))))
theorem p102p021q0n6d2m4u4_0 : value p102 p021 0 6 2 (.live [4, 0] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [4, 0] (by decide +kernel)
theorem p102p021q0n6d2m4u5_0 : value p102 p021 0 6 2 (.live [5, 0] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [5, 0] (by decide +kernel)
theorem p102p021q0n5d3m6u0_3 : value p102 p021 0 5 3 (.live [0, 3] 6) = 115 := by
  refine node p102 p021 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m4u0_1 (join p102p021q0n6d2m5u1_0 (join p102p021q0n6d2m5u2_0 (join p102p021q0n6d2m5u3_0 (join p102p021q0n6d2m4u4_0 (join p102p021q0n6d2m4u5_0 doneSum))))))
theorem p102p021q0n6d2m4u0_2 : value p102 p021 0 6 2 (.live [0, 2] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [0, 2] (by decide +kernel)
theorem p102p021q0n6d2m4u1_2 : value p102 p021 0 6 2 (.live [1, 2] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [1, 2] (by decide +kernel)
theorem p102p021q0n6d2m5u2_1 : value p102 p021 0 6 2 (.live [2, 1] 5) = 38 := by
  refine node p102 p021 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_3 (join p102p021q0n7d1m3u1_3 (join p102p021q0n7d1m3u2_3 (join p102p021q0n7d1m3u3_2 (join p102p021q0n7d1m3u4_2 (join p102p021q0n7d1m3u5_2 (join p102p021q0n7d1m3u6_2 doneSum)))))))
theorem p102p021q0n6d2m5u3_1 : value p102 p021 0 6 2 (.live [3, 1] 5) = 34 := by
  refine node p102 p021 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_4 (join p102p021q0n7d1m3u1_4 (join p102p021q0n7d1m3u2_4 (join p102p021q0n7d1m3u3_4 (join p102p021q0n7d1m3u4_3 (join p102p021q0n7d1m3u5_3 (join p102p021q0n7d1m3u6_3 doneSum)))))))
theorem p102p021q0n6d2m4u4_1 : value p102 p021 0 6 2 (.live [4, 1] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [4, 1] (by decide +kernel)
theorem p102p021q0n6d2m4u5_1 : value p102 p021 0 6 2 (.live [5, 1] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [5, 1] (by decide +kernel)
theorem p102p021q0n5d3m6u1_3 : value p102 p021 0 5 3 (.live [1, 3] 6) = 72 := by
  refine node p102 p021 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m4u0_2 (join p102p021q0n6d2m4u1_2 (join p102p021q0n6d2m5u2_1 (join p102p021q0n6d2m5u3_1 (join p102p021q0n6d2m4u4_1 (join p102p021q0n6d2m4u5_1 doneSum))))))
theorem p102p021q0n4d4m3u2_1 : value p102 p021 0 4 4 (.live [2, 1] 3) = 1195 := by
  refine node p102 p021 (states := [(.live [0, 3] 6), (.live [1, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p102p021q0n5d3m6u0_3 (join p102p021q0n5d3m6u1_3 (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) doneSum)))))
theorem p102p021q0n7d1m3u0_5 : value p102 p021 0 7 1 (.live [0, 5] 3) = 3 := by
  decide +kernel
theorem p102p021q0n7d1m3u1_5 : value p102 p021 0 7 1 (.live [1, 5] 3) = 4 := by
  decide +kernel
theorem p102p021q0n7d1m3u2_5 : value p102 p021 0 7 1 (.live [2, 5] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u3_5 : value p102 p021 0 7 1 (.live [3, 5] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u4_5 : value p102 p021 0 7 1 (.live [4, 5] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u5_4 : value p102 p021 0 7 1 (.live [5, 4] 3) = 3 := by
  decide +kernel
theorem p102p021q0n7d1m3u6_4 : value p102 p021 0 7 1 (.live [6, 4] 3) = 3 := by
  decide +kernel
theorem p102p021q0n6d2m5u4_0 : value p102 p021 0 6 2 (.live [4, 0] 5) = 31 := by
  refine node p102 p021 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_5 (join p102p021q0n7d1m3u1_5 (join p102p021q0n7d1m3u2_5 (join p102p021q0n7d1m3u3_5 (join p102p021q0n7d1m3u4_5 (join p102p021q0n7d1m3u5_4 (join p102p021q0n7d1m3u6_4 doneSum)))))))
theorem p102p021q0n5d3m6u0_4 : value p102 p021 0 5 3 (.live [0, 4] 6) = 146 := by
  refine node p102 p021 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m4u0_1 (join p102p021q0n6d2m5u1_0 (join p102p021q0n6d2m5u2_0 (join p102p021q0n6d2m5u3_0 (join p102p021q0n6d2m5u4_0 (join p102p021q0n6d2m4u5_0 doneSum))))))
theorem p102p021q0n6d2m5u4_1 : value p102 p021 0 6 2 (.live [4, 1] 5) = 31 := by
  refine node p102 p021 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_5 (join p102p021q0n7d1m3u1_5 (join p102p021q0n7d1m3u2_5 (join p102p021q0n7d1m3u3_5 (join p102p021q0n7d1m3u4_5 (join p102p021q0n7d1m3u5_4 (join p102p021q0n7d1m3u6_4 doneSum)))))))
theorem p102p021q0n5d3m6u1_4 : value p102 p021 0 5 3 (.live [1, 4] 6) = 103 := by
  refine node p102 p021 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m4u0_2 (join p102p021q0n6d2m4u1_2 (join p102p021q0n6d2m5u2_1 (join p102p021q0n6d2m5u3_1 (join p102p021q0n6d2m5u4_1 (join p102p021q0n6d2m4u5_1 doneSum))))))
theorem p102p021q0n4d4m3u3_1 : value p102 p021 0 4 4 (.live [3, 1] 3) = 1257 := by
  refine node p102 p021 (states := [(.live [0, 4] 6), (.live [1, 4] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p102p021q0n5d3m6u0_4 (join p102p021q0n5d3m6u1_4 (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) doneSum)))))
theorem p102p021q0n3d5m1u1_0 : value p102 p021 0 3 5 (.live [1, 0] 1) = 4023 := by
  refine node p102 p021 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n4d4m2u0_2 (join p102p021q0n4d4m3u1_2 (join p102p021q0n4d4m3u2_1 (join p102p021q0n4d4m3u3_1 doneSum))))
theorem p102p021p102q0r5 : (dpRun 3 p102 p021 p102 5).1 = 4023 := by
  exact low_end p102 p021 p102 5 (u := [1, 0]) (by decide) (by decide +kernel) p102p021q0n3d5m1u1_0
theorem beatp102p021 :
    (dpRun 3 p102 p210 p102 7).2 * (dpRun 3 p102 p021 p021 5).2 <
    (dpRun 3 p102 p210 p210 7).1 * (dpRun 3 p102 p021 p102 5).1 := by
  exact strict p102p210p102q1r7 p102p021p021q1r5 p102p210p210q0r7 p102p021p102q0r5 (by decide)
theorem p102p120q1n8d2m3u0_2 : value p102 p120 1 8 2 (.live [0, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [0, 2] (by decide +kernel)
theorem p102p120q1n9d1m4u0_2 : value p102 p120 1 9 1 (.live [0, 2] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_2 : value p102 p120 1 9 1 (.live [1, 2] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_1 : value p102 p120 1 9 1 (.live [2, 1] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_1 : value p102 p120 1 9 1 (.live [3, 1] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u4_1 : value p102 p120 1 9 1 (.live [4, 1] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u5_1 : value p102 p120 1 9 1 (.live [5, 1] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u6_1 : value p102 p120 1 9 1 (.live [6, 1] 4) = 5 := by
  decide +kernel
theorem p102p120q1n9d1m4u7_1 : value p102 p120 1 9 1 (.live [7, 1] 4) = 6 := by
  decide +kernel
theorem p102p120q1n9d1m4u8_1 : value p102 p120 1 9 1 (.live [8, 1] 4) = 7 := by
  decide +kernel
theorem p102p120q1n8d2m2u1_2 : value p102 p120 1 8 2 (.live [1, 2] 2) = 31 := by
  refine node p102 p120 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_2 (join p102p120q1n9d1m4u1_2 (join p102p120q1n9d1m4u2_1 (join p102p120q1n9d1m4u3_1 (join p102p120q1n9d1m4u4_1 (join p102p120q1n9d1m4u5_1 (join p102p120q1n9d1m4u6_1 (join p102p120q1n9d1m4u7_1 (join p102p120q1n9d1m4u8_1 doneSum)))))))))
theorem p102p120q1n8d2m3u2_1 : value p102 p120 1 8 2 (.live [2, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [2, 1] (by decide +kernel)
theorem p102p120q1n8d2m3u3_1 : value p102 p120 1 8 2 (.live [3, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [3, 1] (by decide +kernel)
theorem p102p120q1n8d2m3u4_1 : value p102 p120 1 8 2 (.live [4, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [4, 1] (by decide +kernel)
theorem p102p120q1n8d2m3u5_1 : value p102 p120 1 8 2 (.live [5, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [5, 1] (by decide +kernel)
theorem p102p120q1n8d2m3u6_1 : value p102 p120 1 8 2 (.live [6, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [6, 1] (by decide +kernel)
theorem p102p120q1n8d2m3u7_1 : value p102 p120 1 8 2 (.live [7, 1] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [7, 1] (by decide +kernel)
theorem p102p120q1n7d3m1u1_0 : value p102 p120 1 7 3 (.live [1, 0] 1) = 661 := by
  refine node p102 p120 (states := [(.live [0, 2] 3), (.live [1, 2] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_2 (join p102p120q1n8d2m2u1_2 (join p102p120q1n8d2m3u2_1 (join p102p120q1n8d2m3u3_1 (join p102p120q1n8d2m3u4_1 (join p102p120q1n8d2m3u5_1 (join p102p120q1n8d2m3u6_1 (join p102p120q1n8d2m3u7_1 doneSum))))))))
theorem p102p120q1n8d2m3u0_3 : value p102 p120 1 8 2 (.live [0, 3] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [0, 3] (by decide +kernel)
theorem p102p120q1n8d2m2u1_3 : value p102 p120 1 8 2 (.live [1, 3] 2) = 31 := by
  refine node p102 p120 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_2 (join p102p120q1n9d1m4u1_2 (join p102p120q1n9d1m4u2_1 (join p102p120q1n9d1m4u3_1 (join p102p120q1n9d1m4u4_1 (join p102p120q1n9d1m4u5_1 (join p102p120q1n9d1m4u6_1 (join p102p120q1n9d1m4u7_1 (join p102p120q1n9d1m4u8_1 doneSum)))))))))
theorem p102p120q1n9d1m4u0_3 : value p102 p120 1 9 1 (.live [0, 3] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_3 : value p102 p120 1 9 1 (.live [1, 3] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_3 : value p102 p120 1 9 1 (.live [2, 3] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_2 : value p102 p120 1 9 1 (.live [3, 2] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m4u4_2 : value p102 p120 1 9 1 (.live [4, 2] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u5_2 : value p102 p120 1 9 1 (.live [5, 2] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u6_2 : value p102 p120 1 9 1 (.live [6, 2] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u7_2 : value p102 p120 1 9 1 (.live [7, 2] 4) = 5 := by
  decide +kernel
theorem p102p120q1n9d1m4u8_2 : value p102 p120 1 9 1 (.live [8, 2] 4) = 6 := by
  decide +kernel
theorem p102p120q1n8d2m2u2_3 : value p102 p120 1 8 2 (.live [2, 3] 2) = 27 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m4u3_2 (join p102p120q1n9d1m4u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n8d2m3u3_2 : value p102 p120 1 8 2 (.live [3, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [3, 2] (by decide +kernel)
theorem p102p120q1n8d2m3u4_2 : value p102 p120 1 8 2 (.live [4, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [4, 2] (by decide +kernel)
theorem p102p120q1n8d2m3u5_2 : value p102 p120 1 8 2 (.live [5, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [5, 2] (by decide +kernel)
theorem p102p120q1n8d2m3u6_2 : value p102 p120 1 8 2 (.live [6, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [6, 2] (by decide +kernel)
theorem p102p120q1n8d2m3u7_2 : value p102 p120 1 8 2 (.live [7, 2] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [7, 2] (by decide +kernel)
theorem p102p120q1n7d3m1u2_0 : value p102 p120 1 7 3 (.live [2, 0] 1) = 598 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_3 (join p102p120q1n8d2m2u1_3 (join p102p120q1n8d2m2u2_3 (join p102p120q1n8d2m3u3_2 (join p102p120q1n8d2m3u4_2 (join p102p120q1n8d2m3u5_2 (join p102p120q1n8d2m3u6_2 (join p102p120q1n8d2m3u7_2 doneSum))))))))
theorem p102p120q1n6d4m4u0_2 : value p102 p120 1 6 4 (.live [0, 2] 4) = 1259 := by
  refine node p102 p120 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u1_0 (join p102p120q1n7d3m1u2_0 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n9d1m5u1_2 : value p102 p120 1 9 1 (.live [1, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [1, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u1_0 : value p102 p120 1 8 2 (.live [1, 0] 6) = 40 := by
  refine node p102 p120 (states := [(.live [0, 2] 4), (.live [1, 2] 5), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_2 (join p102p120q1n9d1m5u1_2 (join p102p120q1n9d1m4u2_1 (join p102p120q1n9d1m4u3_1 (join p102p120q1n9d1m4u4_1 (join p102p120q1n9d1m4u5_1 (join p102p120q1n9d1m4u6_1 (join p102p120q1n9d1m4u7_1 (join p102p120q1n9d1m4u8_1 doneSum)))))))))
theorem p102p120q1n9d1m5u1_3 : value p102 p120 1 9 1 (.live [1, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [1, 3] (by decide +kernel)
theorem p102p120q1n9d1m5u2_3 : value p102 p120 1 9 1 (.live [2, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [2, 3] (by decide +kernel)
theorem p102p120q1n8d2m6u2_0 : value p102 p120 1 8 2 (.live [2, 0] 6) = 44 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 5), (.live [2, 3] 5), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m5u1_3 (join p102p120q1n9d1m5u2_3 (join p102p120q1n9d1m4u3_2 (join p102p120q1n9d1m4u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n7d3m3u0_2 : value p102 p120 1 7 3 (.live [0, 2] 3) = 624 := by
  refine node p102 p120 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u1_0 (join p102p120q1n8d2m6u2_0 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n8d2m6u2_1 : value p102 p120 1 8 2 (.live [2, 1] 6) = 36 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 5), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m5u2_3 (join p102p120q1n9d1m4u3_2 (join p102p120q1n9d1m4u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n7d3m3u1_2 : value p102 p120 1 7 3 (.live [1, 2] 3) = 666 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_1 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n9d1m5u3_2 : value p102 p120 1 9 1 (.live [3, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [3, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u2_3 : value p102 p120 1 8 2 (.live [2, 3] 6) = 36 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m5u3_2 (join p102p120q1n9d1m4u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n7d3m3u2_1 : value p102 p120 1 7 3 (.live [2, 1] 3) = 666 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_3 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n9d1m5u4_2 : value p102 p120 1 9 1 (.live [4, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [4, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u2_4 : value p102 p120 1 8 2 (.live [2, 4] 6) = 44 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m5u3_2 (join p102p120q1n9d1m5u4_2 (join p102p120q1n9d1m4u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n9d1m4u0_4 : value p102 p120 1 9 1 (.live [0, 4] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_4 : value p102 p120 1 9 1 (.live [1, 4] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_4 : value p102 p120 1 9 1 (.live [2, 4] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_4 : value p102 p120 1 9 1 (.live [3, 4] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m5u4_3 : value p102 p120 1 9 1 (.live [4, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [4, 3] (by decide +kernel)
theorem p102p120q1n9d1m4u5_3 : value p102 p120 1 9 1 (.live [5, 3] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u6_3 : value p102 p120 1 9 1 (.live [6, 3] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u7_3 : value p102 p120 1 9 1 (.live [7, 3] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u8_3 : value p102 p120 1 9 1 (.live [8, 3] 4) = 5 := by
  decide +kernel
theorem p102p120q1n8d2m6u3_4 : value p102 p120 1 8 2 (.live [3, 4] 6) = 34 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m5u4_3 (join p102p120q1n9d1m4u5_3 (join p102p120q1n9d1m4u6_3 (join p102p120q1n9d1m4u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n7d3m3u3_1 : value p102 p120 1 7 3 (.live [3, 1] 3) = 618 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 4] 6), (.live [3, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_4 (join p102p120q1n8d2m6u3_4 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n9d1m5u5_2 : value p102 p120 1 9 1 (.live [5, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [5, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u2_5 : value p102 p120 1 8 2 (.live [2, 5] 6) = 51 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m5u3_2 (join p102p120q1n9d1m5u4_2 (join p102p120q1n9d1m5u5_2 (join p102p120q1n9d1m4u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n9d1m5u5_3 : value p102 p120 1 9 1 (.live [5, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [5, 3] (by decide +kernel)
theorem p102p120q1n8d2m6u3_5 : value p102 p120 1 8 2 (.live [3, 5] 6) = 42 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m5u4_3 (join p102p120q1n9d1m5u5_3 (join p102p120q1n9d1m4u6_3 (join p102p120q1n9d1m4u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n9d1m4u0_5 : value p102 p120 1 9 1 (.live [0, 5] 4) = 5 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_5 : value p102 p120 1 9 1 (.live [1, 5] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_5 : value p102 p120 1 9 1 (.live [2, 5] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_5 : value p102 p120 1 9 1 (.live [3, 5] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u4_5 : value p102 p120 1 9 1 (.live [4, 5] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m5u5_4 : value p102 p120 1 9 1 (.live [5, 4] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [5, 4] (by decide +kernel)
theorem p102p120q1n9d1m4u6_4 : value p102 p120 1 9 1 (.live [6, 4] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u7_4 : value p102 p120 1 9 1 (.live [7, 4] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u8_4 : value p102 p120 1 9 1 (.live [8, 4] 4) = 4 := by
  decide +kernel
theorem p102p120q1n8d2m6u4_5 : value p102 p120 1 8 2 (.live [4, 5] 6) = 34 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m5u5_4 (join p102p120q1n9d1m4u6_4 (join p102p120q1n9d1m4u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n7d3m3u4_1 : value p102 p120 1 7 3 (.live [4, 1] 3) = 577 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 5] 6), (.live [3, 5] 6), (.live [4, 5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_5 (join p102p120q1n8d2m6u3_5 (join p102p120q1n8d2m6u4_5 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n9d1m5u6_2 : value p102 p120 1 9 1 (.live [6, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [6, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u2_6 : value p102 p120 1 8 2 (.live [2, 6] 6) = 57 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 4), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m5u3_2 (join p102p120q1n9d1m5u4_2 (join p102p120q1n9d1m5u5_2 (join p102p120q1n9d1m5u6_2 (join p102p120q1n9d1m4u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n9d1m5u6_3 : value p102 p120 1 9 1 (.live [6, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [6, 3] (by decide +kernel)
theorem p102p120q1n8d2m6u3_6 : value p102 p120 1 8 2 (.live [3, 6] 6) = 49 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m5u4_3 (join p102p120q1n9d1m5u5_3 (join p102p120q1n9d1m5u6_3 (join p102p120q1n9d1m4u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n9d1m5u6_4 : value p102 p120 1 9 1 (.live [6, 4] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [6, 4] (by decide +kernel)
theorem p102p120q1n8d2m6u4_6 : value p102 p120 1 8 2 (.live [4, 6] 6) = 42 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m5u5_4 (join p102p120q1n9d1m5u6_4 (join p102p120q1n9d1m4u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n9d1m4u0_6 : value p102 p120 1 9 1 (.live [0, 6] 4) = 6 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_6 : value p102 p120 1 9 1 (.live [1, 6] 4) = 5 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_6 : value p102 p120 1 9 1 (.live [2, 6] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_6 : value p102 p120 1 9 1 (.live [3, 6] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u4_6 : value p102 p120 1 9 1 (.live [4, 6] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u5_6 : value p102 p120 1 9 1 (.live [5, 6] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m5u6_5 : value p102 p120 1 9 1 (.live [6, 5] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [6, 5] (by decide +kernel)
theorem p102p120q1n9d1m4u7_5 : value p102 p120 1 9 1 (.live [7, 5] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u8_5 : value p102 p120 1 9 1 (.live [8, 5] 4) = 3 := by
  decide +kernel
theorem p102p120q1n8d2m6u5_6 : value p102 p120 1 8 2 (.live [5, 6] 6) = 36 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m4u2_6 (join p102p120q1n9d1m4u3_6 (join p102p120q1n9d1m4u4_6 (join p102p120q1n9d1m4u5_6 (join p102p120q1n9d1m5u6_5 (join p102p120q1n9d1m4u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n7d3m3u5_1 : value p102 p120 1 7 3 (.live [5, 1] 3) = 544 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 6] 6), (.live [3, 6] 6), (.live [4, 6] 6), (.live [5, 6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_6 (join p102p120q1n8d2m6u3_6 (join p102p120q1n8d2m6u4_6 (join p102p120q1n8d2m6u5_6 (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n9d1m5u7_2 : value p102 p120 1 9 1 (.live [7, 2] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [7, 2] (by decide +kernel)
theorem p102p120q1n8d2m6u2_7 : value p102 p120 1 8 2 (.live [2, 7] 6) = 62 := by
  refine node p102 p120 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5), (.live [6, 2] 5), (.live [7, 2] 5), (.live [8, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_3 (join p102p120q1n9d1m4u1_3 (join p102p120q1n9d1m4u2_3 (join p102p120q1n9d1m5u3_2 (join p102p120q1n9d1m5u4_2 (join p102p120q1n9d1m5u5_2 (join p102p120q1n9d1m5u6_2 (join p102p120q1n9d1m5u7_2 (join p102p120q1n9d1m4u8_2 doneSum)))))))))
theorem p102p120q1n9d1m5u7_3 : value p102 p120 1 9 1 (.live [7, 3] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [7, 3] (by decide +kernel)
theorem p102p120q1n8d2m6u3_7 : value p102 p120 1 8 2 (.live [3, 7] 6) = 55 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5), (.live [6, 3] 5), (.live [7, 3] 5), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m5u4_3 (join p102p120q1n9d1m5u5_3 (join p102p120q1n9d1m5u6_3 (join p102p120q1n9d1m5u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n9d1m5u7_4 : value p102 p120 1 9 1 (.live [7, 4] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [7, 4] (by decide +kernel)
theorem p102p120q1n8d2m6u4_7 : value p102 p120 1 8 2 (.live [4, 7] 6) = 49 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m5u5_4 (join p102p120q1n9d1m5u6_4 (join p102p120q1n9d1m5u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n9d1m5u7_5 : value p102 p120 1 9 1 (.live [7, 5] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [7, 5] (by decide +kernel)
theorem p102p120q1n8d2m6u5_7 : value p102 p120 1 8 2 (.live [5, 7] 6) = 44 := by
  refine node p102 p120 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_6 (join p102p120q1n9d1m4u1_6 (join p102p120q1n9d1m4u2_6 (join p102p120q1n9d1m4u3_6 (join p102p120q1n9d1m4u4_6 (join p102p120q1n9d1m4u5_6 (join p102p120q1n9d1m5u6_5 (join p102p120q1n9d1m5u7_5 (join p102p120q1n9d1m4u8_5 doneSum)))))))))
theorem p102p120q1n9d1m4u0_7 : value p102 p120 1 9 1 (.live [0, 7] 4) = 7 := by
  decide +kernel
theorem p102p120q1n9d1m4u1_7 : value p102 p120 1 9 1 (.live [1, 7] 4) = 6 := by
  decide +kernel
theorem p102p120q1n9d1m4u2_7 : value p102 p120 1 9 1 (.live [2, 7] 4) = 5 := by
  decide +kernel
theorem p102p120q1n9d1m4u3_7 : value p102 p120 1 9 1 (.live [3, 7] 4) = 4 := by
  decide +kernel
theorem p102p120q1n9d1m4u4_7 : value p102 p120 1 9 1 (.live [4, 7] 4) = 3 := by
  decide +kernel
theorem p102p120q1n9d1m4u5_7 : value p102 p120 1 9 1 (.live [5, 7] 4) = 2 := by
  decide +kernel
theorem p102p120q1n9d1m4u6_7 : value p102 p120 1 9 1 (.live [6, 7] 4) = 1 := by
  decide +kernel
theorem p102p120q1n9d1m5u7_6 : value p102 p120 1 9 1 (.live [7, 6] 5) = 10 :=
  forced_value p102 p120 1 9 1 5 [7, 6] (by decide +kernel)
theorem p102p120q1n9d1m4u8_6 : value p102 p120 1 9 1 (.live [8, 6] 4) = 2 := by
  decide +kernel
theorem p102p120q1n8d2m6u6_7 : value p102 p120 1 8 2 (.live [6, 7] 6) = 40 := by
  refine node p102 p120 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_7 (join p102p120q1n9d1m4u1_7 (join p102p120q1n9d1m4u2_7 (join p102p120q1n9d1m4u3_7 (join p102p120q1n9d1m4u4_7 (join p102p120q1n9d1m4u5_7 (join p102p120q1n9d1m4u6_7 (join p102p120q1n9d1m5u7_6 (join p102p120q1n9d1m4u8_6 doneSum)))))))))
theorem p102p120q1n7d3m3u6_1 : value p102 p120 1 7 3 (.live [6, 1] 3) = 520 := by
  refine node p102 p120 (states := [.full, .full, (.live [2, 7] 6), (.live [3, 7] 6), (.live [4, 7] 6), (.live [5, 7] 6), (.live [6, 7] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p120 1 8 2) (join (full p102 p120 1 8 2) (join p102p120q1n8d2m6u2_7 (join p102p120q1n8d2m6u3_7 (join p102p120q1n8d2m6u4_7 (join p102p120q1n8d2m6u5_7 (join p102p120q1n8d2m6u6_7 (join (full p102 p120 1 8 2) doneSum))))))))
theorem p102p120q1n6d4m5u1_2 : value p102 p120 1 6 4 (.live [1, 2] 5) = 4215 := by
  refine node p102 p120 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n7d3m3u0_2 (join p102p120q1n7d3m3u1_2 (join p102p120q1n7d3m3u2_1 (join p102p120q1n7d3m3u3_1 (join p102p120q1n7d3m3u4_1 (join p102p120q1n7d3m3u5_1 (join p102p120q1n7d3m3u6_1 doneSum)))))))
theorem p102p120q1n8d2m3u1_3 : value p102 p120 1 8 2 (.live [1, 3] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [1, 3] (by decide +kernel)
theorem p102p120q1n8d2m3u2_3 : value p102 p120 1 8 2 (.live [2, 3] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [2, 3] (by decide +kernel)
theorem p102p120q1n9d1m4u4_3 : value p102 p120 1 9 1 (.live [4, 3] 4) = 1 := by
  decide +kernel
theorem p102p120q1n8d2m2u3_2 : value p102 p120 1 8 2 (.live [3, 2] 2) = 25 := by
  refine node p102 p120 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_4 (join p102p120q1n9d1m4u1_4 (join p102p120q1n9d1m4u2_4 (join p102p120q1n9d1m4u3_4 (join p102p120q1n9d1m4u4_3 (join p102p120q1n9d1m4u5_3 (join p102p120q1n9d1m4u6_3 (join p102p120q1n9d1m4u7_3 (join p102p120q1n9d1m4u8_3 doneSum)))))))))
theorem p102p120q1n7d3m1u2_3 : value p102 p120 1 7 3 (.live [2, 3] 1) = 655 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_3 (join p102p120q1n8d2m3u1_3 (join p102p120q1n8d2m3u2_3 (join p102p120q1n8d2m2u3_2 (join p102p120q1n8d2m3u4_2 (join p102p120q1n8d2m3u5_2 (join p102p120q1n8d2m3u6_2 (join p102p120q1n8d2m3u7_2 doneSum))))))))
theorem p102p120q1n6d4m4u2_1 : value p102 p120 1 6 4 (.live [2, 1] 4) = 655 := by
  refine node p102 p120 (states := [.dead, .dead, (.live [2, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join p102p120q1n7d3m1u2_3 (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) (join (dead p102 p120 1 7 3) doneSum)))))))
theorem p102p120q1n9d1m4u5_4 : value p102 p120 1 9 1 (.live [5, 4] 4) = 1 := by
  decide +kernel
theorem p102p120q1n8d2m2u4_2 : value p102 p120 1 8 2 (.live [4, 2] 2) = 25 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m4u5_4 (join p102p120q1n9d1m4u6_4 (join p102p120q1n9d1m4u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n7d3m1u2_4 : value p102 p120 1 7 3 (.live [2, 4] 1) = 590 := by
  refine node p102 p120 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p120q1n8d2m3u0_3 (join p102p120q1n8d2m3u1_3 (join p102p120q1n8d2m3u2_3 (join p102p120q1n8d2m2u3_2 (join p102p120q1n8d2m2u4_2 (join p102p120q1n8d2m3u5_2 (join p102p120q1n8d2m3u6_2 (join p102p120q1n8d2m3u7_2 doneSum))))))))
theorem p102p120q1n8d2m3u0_4 : value p102 p120 1 8 2 (.live [0, 4] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [0, 4] (by decide +kernel)
theorem p102p120q1n8d2m3u1_4 : value p102 p120 1 8 2 (.live [1, 4] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [1, 4] (by decide +kernel)
theorem p102p120q1n8d2m3u2_4 : value p102 p120 1 8 2 (.live [2, 4] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [2, 4] (by decide +kernel)
theorem p102p120q1n8d2m3u3_4 : value p102 p120 1 8 2 (.live [3, 4] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [3, 4] (by decide +kernel)
theorem p102p120q1n8d2m2u4_3 : value p102 p120 1 8 2 (.live [4, 3] 2) = 25 := by
  refine node p102 p120 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p120q1n9d1m4u0_5 (join p102p120q1n9d1m4u1_5 (join p102p120q1n9d1m4u2_5 (join p102p120q1n9d1m4u3_5 (join p102p120q1n9d1m4u4_5 (join p102p120q1n9d1m4u5_4 (join p102p120q1n9d1m4u6_4 (join p102p120q1n9d1m4u7_4 (join p102p120q1n9d1m4u8_4 doneSum)))))))))
theorem p102p120q1n8d2m3u5_3 : value p102 p120 1 8 2 (.live [5, 3] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [5, 3] (by decide +kernel)
theorem p102p120q1n8d2m3u6_3 : value p102 p120 1 8 2 (.live [6, 3] 3) = 90 :=
  forced_value p102 p120 1 8 2 3 [6, 3] (by decide +kernel)
end Races.Cert
