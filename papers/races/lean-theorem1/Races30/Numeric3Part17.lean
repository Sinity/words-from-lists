import Races30.Numeric3Part16
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p210q0n4d6m3u0_3 : value p102 p210 0 4 6 (.live [0, 3] 3) = 95190 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 5 5) (join p102p210q0n5d5m6u1_0 (join p102p210q0n5d5m6u2_0 (join p102p210q0n5d5m6u3_0 (join (full p102 p210 0 5 5) doneSum)))))
theorem p102p210q0n5d5m6u2_1 : value p102 p210 0 5 5 (.live [2, 1] 6) = 11430 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_3 (join p102p210q0n6d4m4u1_3 (join p102p210q0n6d4m4u2_3 (join p102p210q0n6d4m5u3_2 (join p102p210q0n6d4m5u4_2 (join p102p210q0n6d4m5u5_2 doneSum))))))
theorem p102p210q0n5d5m6u3_1 : value p102 p210 0 5 5 (.live [3, 1] 6) = 9030 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_4 (join p102p210q0n6d4m4u1_4 (join p102p210q0n6d4m4u2_4 (join p102p210q0n6d4m4u3_4 (join p102p210q0n6d4m5u4_3 (join p102p210q0n6d4m5u5_3 doneSum))))))
theorem p102p210q0n4d6m3u1_3 : value p102 p210 0 4 6 (.live [1, 3] 3) = 111180 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 5 5) (join (full p102 p210 0 5 5) (join p102p210q0n5d5m6u2_1 (join p102p210q0n5d5m6u3_1 (join (full p102 p210 0 5 5) doneSum)))))
theorem p102p210q0n5d5m6u3_2 : value p102 p210 0 5 5 (.live [3, 2] 6) = 9030 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_4 (join p102p210q0n6d4m4u1_4 (join p102p210q0n6d4m4u2_4 (join p102p210q0n6d4m4u3_4 (join p102p210q0n6d4m5u4_3 (join p102p210q0n6d4m5u5_3 doneSum))))))
theorem p102p210q0n4d6m3u2_3 : value p102 p210 0 4 6 (.live [2, 3] 3) = 129990 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 5 5) (join (full p102 p210 0 5 5) (join (full p102 p210 0 5 5) (join p102p210q0n5d5m6u3_2 (join (full p102 p210 0 5 5) doneSum)))))
theorem p102p210q0n7d3m3u0_2 : value p102 p210 0 7 3 (.live [0, 2] 3) = 540 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u1_0 (join p102p210q0n8d2m6u2_0 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u1_2 : value p102 p210 0 7 3 (.live [1, 2] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u2_1 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m2u2_1 : value p102 p210 0 7 3 (.live [2, 1] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [2, 1] (by decide +kernel)
theorem p102p210q0n7d3m2u3_1 : value p102 p210 0 7 3 (.live [3, 1] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [3, 1] (by decide +kernel)
theorem p102p210q0n7d3m2u4_1 : value p102 p210 0 7 3 (.live [4, 1] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [4, 1] (by decide +kernel)
theorem p102p210q0n7d3m2u5_1 : value p102 p210 0 7 3 (.live [5, 1] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [5, 1] (by decide +kernel)
theorem p102p210q0n7d3m2u6_1 : value p102 p210 0 7 3 (.live [6, 1] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [6, 1] (by decide +kernel)
theorem p102p210q0n6d4m1u1_0 : value p102 p210 0 6 4 (.live [1, 0] 1) = 1170 := by
  refine node p102 p210 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_2 (join p102p210q0n7d3m3u1_2 (join p102p210q0n7d3m2u2_1 (join p102p210q0n7d3m2u3_1 (join p102p210q0n7d3m2u4_1 (join p102p210q0n7d3m2u5_1 (join p102p210q0n7d3m2u6_1 doneSum)))))))
theorem p102p210q0n7d3m2u3_2 : value p102 p210 0 7 3 (.live [3, 2] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [3, 2] (by decide +kernel)
theorem p102p210q0n7d3m2u4_2 : value p102 p210 0 7 3 (.live [4, 2] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [4, 2] (by decide +kernel)
theorem p102p210q0n7d3m2u5_2 : value p102 p210 0 7 3 (.live [5, 2] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [5, 2] (by decide +kernel)
theorem p102p210q0n7d3m2u6_2 : value p102 p210 0 7 3 (.live [6, 2] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [6, 2] (by decide +kernel)
theorem p102p210q0n6d4m1u2_0 : value p102 p210 0 6 4 (.live [2, 0] 1) = 1620 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_3 (join p102p210q0n7d3m3u1_3 (join p102p210q0n7d3m3u2_3 (join p102p210q0n7d3m2u3_2 (join p102p210q0n7d3m2u4_2 (join p102p210q0n7d3m2u5_2 (join p102p210q0n7d3m2u6_2 doneSum)))))))
theorem p102p210q0n7d3m2u4_3 : value p102 p210 0 7 3 (.live [4, 3] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [4, 3] (by decide +kernel)
theorem p102p210q0n7d3m2u5_3 : value p102 p210 0 7 3 (.live [5, 3] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [5, 3] (by decide +kernel)
theorem p102p210q0n7d3m2u6_3 : value p102 p210 0 7 3 (.live [6, 3] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [6, 3] (by decide +kernel)
theorem p102p210q0n6d4m1u3_0 : value p102 p210 0 6 4 (.live [3, 0] 1) = 1980 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_4 (join p102p210q0n7d3m3u1_4 (join p102p210q0n7d3m3u2_4 (join p102p210q0n7d3m3u3_4 (join p102p210q0n7d3m2u4_3 (join p102p210q0n7d3m2u5_3 (join p102p210q0n7d3m2u6_3 doneSum)))))))
theorem p102p210q0n7d3m2u5_4 : value p102 p210 0 7 3 (.live [5, 4] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [5, 4] (by decide +kernel)
theorem p102p210q0n7d3m2u6_4 : value p102 p210 0 7 3 (.live [6, 4] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [6, 4] (by decide +kernel)
theorem p102p210q0n6d4m1u4_0 : value p102 p210 0 6 4 (.live [4, 0] 1) = 2250 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m2u5_4 (join p102p210q0n7d3m2u6_4 doneSum)))))))
theorem p102p210q0n5d5m4u0_4 : value p102 p210 0 5 5 (.live [0, 4] 4) = 7020 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 6 4) (join p102p210q0n6d4m1u1_0 (join p102p210q0n6d4m1u2_0 (join p102p210q0n6d4m1u3_0 (join p102p210q0n6d4m1u4_0 (join (dead p102 p210 0 6 4) doneSum))))))
theorem p102p210q0n6d4m1u2_1 : value p102 p210 0 6 4 (.live [2, 1] 1) = 1620 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_3 (join p102p210q0n7d3m3u1_3 (join p102p210q0n7d3m3u2_3 (join p102p210q0n7d3m2u3_2 (join p102p210q0n7d3m2u4_2 (join p102p210q0n7d3m2u5_2 (join p102p210q0n7d3m2u6_2 doneSum)))))))
theorem p102p210q0n6d4m1u3_1 : value p102 p210 0 6 4 (.live [3, 1] 1) = 1980 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_4 (join p102p210q0n7d3m3u1_4 (join p102p210q0n7d3m3u2_4 (join p102p210q0n7d3m3u3_4 (join p102p210q0n7d3m2u4_3 (join p102p210q0n7d3m2u5_3 (join p102p210q0n7d3m2u6_3 doneSum)))))))
theorem p102p210q0n6d4m1u4_1 : value p102 p210 0 6 4 (.live [4, 1] 1) = 2250 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m2u5_4 (join p102p210q0n7d3m2u6_4 doneSum)))))))
theorem p102p210q0n5d5m4u1_4 : value p102 p210 0 5 5 (.live [1, 4] 4) = 5850 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join p102p210q0n6d4m1u2_1 (join p102p210q0n6d4m1u3_1 (join p102p210q0n6d4m1u4_1 (join (dead p102 p210 0 6 4) doneSum))))))
theorem p102p210q0n6d4m1u3_2 : value p102 p210 0 6 4 (.live [3, 2] 1) = 1980 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_4 (join p102p210q0n7d3m3u1_4 (join p102p210q0n7d3m3u2_4 (join p102p210q0n7d3m3u3_4 (join p102p210q0n7d3m2u4_3 (join p102p210q0n7d3m2u5_3 (join p102p210q0n7d3m2u6_3 doneSum)))))))
theorem p102p210q0n6d4m1u4_2 : value p102 p210 0 6 4 (.live [4, 2] 1) = 2250 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m2u5_4 (join p102p210q0n7d3m2u6_4 doneSum)))))))
theorem p102p210q0n5d5m4u2_4 : value p102 p210 0 5 5 (.live [2, 4] 4) = 4230 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join p102p210q0n6d4m1u3_2 (join p102p210q0n6d4m1u4_2 (join (dead p102 p210 0 6 4) doneSum))))))
theorem p102p210q0n6d4m1u4_3 : value p102 p210 0 6 4 (.live [4, 3] 1) = 2250 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m2u5_4 (join p102p210q0n7d3m2u6_4 doneSum)))))))
theorem p102p210q0n5d5m4u3_4 : value p102 p210 0 5 5 (.live [3, 4] 4) = 2250 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join p102p210q0n6d4m1u4_3 (join (dead p102 p210 0 6 4) doneSum))))))
theorem p102p210q0n7d3m2u6_5 : value p102 p210 0 7 3 (.live [6, 5] 2) = 0 :=
  forced_value p102 p210 0 7 3 2 [6, 5] (by decide +kernel)
theorem p102p210q0n6d4m1u5_4 : value p102 p210 0 6 4 (.live [5, 4] 1) = 2430 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_6 (join p102p210q0n7d3m3u1_6 (join p102p210q0n7d3m3u2_6 (join p102p210q0n7d3m3u3_6 (join p102p210q0n7d3m3u4_6 (join p102p210q0n7d3m3u5_6 (join p102p210q0n7d3m2u6_5 doneSum)))))))
theorem p102p210q0n5d5m4u4_3 : value p102 p210 0 5 5 (.live [4, 3] 4) = 2430 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join (dead p102 p210 0 6 4) (join p102p210q0n6d4m1u5_4 doneSum))))))
theorem p102p210q0n4d6m2u3_2 : value p102 p210 0 4 6 (.live [3, 2] 2) = 21780 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q0n5d5m4u0_4 (join p102p210q0n5d5m4u1_4 (join p102p210q0n5d5m4u2_4 (join p102p210q0n5d5m4u3_4 (join p102p210q0n5d5m4u4_3 doneSum)))))
theorem p102p210q0n3d7m1u2_1 : value p102 p210 0 3 7 (.live [2, 1] 1) = 358140 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n4d6m3u0_3 (join p102p210q0n4d6m3u1_3 (join p102p210q0n4d6m3u2_3 (join p102p210q0n4d6m2u3_2 doneSum))))
theorem p102p210p210q0r7 : (dpRun 3 p102 p210 p210 7).1 = 358140 := by
  exact low_end p102 p210 p210 7 (u := [2, 1]) (by decide) (by decide +kernel) p102p210q0n3d7m1u2_1
theorem p102p012q0n5d1m6u0_1 : value p102 p012 0 5 1 (.live [0, 1] 6) = 0 :=
  forced_value p102 p012 0 5 1 6 [0, 1] (by decide +kernel)
theorem p102p012q0n5d1m6u1 : value p102 p012 0 5 1 (.live [1] 6) = 0 :=
  forced_value p102 p012 0 5 1 6 [1] (by decide +kernel)
theorem p102p012q0n5d1m6u2 : value p102 p012 0 5 1 (.live [2] 6) = 0 :=
  forced_value p102 p012 0 5 1 6 [2] (by decide +kernel)
theorem p102p012q0n4d2m3u0_2 : value p102 p012 0 4 2 (.live [0, 2] 3) = 12 := by
  refine node p102 p012 (states := [(.live [0, 1] 6), (.live [1] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p102p012q0n5d1m6u0_1 (join p102p012q0n5d1m6u1 (join p102p012q0n5d1m6u2 (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) doneSum)))))
theorem p102p012q0n5d1m6u0_2 : value p102 p012 0 5 1 (.live [0, 2] 6) = 0 :=
  forced_value p102 p012 0 5 1 6 [0, 2] (by decide +kernel)
theorem p102p012q0n5d1m6u1_2 : value p102 p012 0 5 1 (.live [1, 2] 6) = 0 :=
  forced_value p102 p012 0 5 1 6 [1, 2] (by decide +kernel)
theorem p102p012q0n4d2m3u1_2 : value p102 p012 0 4 2 (.live [1, 2] 3) = 12 := by
  refine node p102 p012 (states := [(.live [0, 2] 6), (.live [1, 2] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p102p012q0n5d1m6u0_2 (join p102p012q0n5d1m6u1_2 (join p102p012q0n5d1m6u2 (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) doneSum)))))
theorem p102p012q0n4d2m3u2 : value p102 p012 0 4 2 (.live [2] 3) = 30 := by
  refine node p102 p012 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) doneSum)))))
theorem p102p012q0n4d2m3u3 : value p102 p012 0 4 2 (.live [3] 3) = 30 := by
  refine node p102 p012 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) (join (full p102 p012 0 5 1) doneSum)))))
theorem p102p012q0n3d3m1u1 : value p102 p012 0 3 3 (.live [1] 1) = 84 := by
  refine node p102 p012 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p102p012q0n4d2m3u0_2 (join p102p012q0n4d2m3u1_2 (join p102p012q0n4d2m3u2 (join p102p012q0n4d2m3u3 doneSum))))
theorem p102p012p102q0r3 : (dpRun 3 p102 p012 p102 3).1 = 84 := by
  exact low_end p102 p012 p102 3 (u := [1]) (by decide) (by decide +kernel) p102p012q0n3d3m1u1
theorem beatp102p012 :
    (dpRun 3 p102 p210 p102 7).2 * (dpRun 3 p102 p012 p012 3).2 <
    (dpRun 3 p102 p210 p210 7).1 * (dpRun 3 p102 p012 p102 3).1 := by
  exact strict p102p210p102q1r7 p102p012p012q1r3 p102p210p210q0r7 p102p012p102q0r3 (by decide)
theorem p102p021q1n6d2m5u0_2 : value p102 p021 1 6 2 (.live [0, 2] 5) = 56 :=
  forced_value p102 p021 1 6 2 5 [0, 2] (by decide +kernel)
theorem p102p021q1n7d1m1u2_1 : value p102 p021 1 7 1 (.live [2, 1] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [2, 1] (by decide +kernel)
theorem p102p021q1n6d2m4u1_2 : value p102 p021 1 6 2 (.live [1, 2] 4) = 8 := by
  refine node p102 p021 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join p102p021q1n7d1m1u2_1 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n7d1m1u0_3 : value p102 p021 1 7 1 (.live [0, 3] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [0, 3] (by decide +kernel)
theorem p102p021q1n7d1m1u1_3 : value p102 p021 1 7 1 (.live [1, 3] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [1, 3] (by decide +kernel)
theorem p102p021q1n6d2m4u2_1 : value p102 p021 1 6 2 (.live [2, 1] 4) = 16 := by
  refine node p102 p021 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n7d1m1u0_3 (join p102p021q1n7d1m1u1_3 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n7d1m1u0_4 : value p102 p021 1 7 1 (.live [0, 4] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [0, 4] (by decide +kernel)
theorem p102p021q1n7d1m1u1_4 : value p102 p021 1 7 1 (.live [1, 4] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [1, 4] (by decide +kernel)
theorem p102p021q1n6d2m4u3_1 : value p102 p021 1 6 2 (.live [3, 1] 4) = 16 := by
  refine node p102 p021 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n7d1m1u0_4 (join p102p021q1n7d1m1u1_4 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n7d1m1u0_5 : value p102 p021 1 7 1 (.live [0, 5] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [0, 5] (by decide +kernel)
theorem p102p021q1n7d1m1u1_5 : value p102 p021 1 7 1 (.live [1, 5] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [1, 5] (by decide +kernel)
theorem p102p021q1n6d2m4u4_1 : value p102 p021 1 6 2 (.live [4, 1] 4) = 16 := by
  refine node p102 p021 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n7d1m1u0_5 (join p102p021q1n7d1m1u1_5 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n7d1m1u0_6 : value p102 p021 1 7 1 (.live [0, 6] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [0, 6] (by decide +kernel)
theorem p102p021q1n7d1m1u1_6 : value p102 p021 1 7 1 (.live [1, 6] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [1, 6] (by decide +kernel)
theorem p102p021q1n6d2m4u5_1 : value p102 p021 1 6 2 (.live [5, 1] 4) = 16 := by
  refine node p102 p021 (states := [(.live [0, 6] 1), (.live [1, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n7d1m1u0_6 (join p102p021q1n7d1m1u1_6 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n5d3m6u1_0 : value p102 p021 1 5 3 (.live [1, 0] 6) = 128 := by
  refine node p102 p021 (states := [(.live [0, 2] 5), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m5u0_2 (join p102p021q1n6d2m4u1_2 (join p102p021q1n6d2m4u2_1 (join p102p021q1n6d2m4u3_1 (join p102p021q1n6d2m4u4_1 (join p102p021q1n6d2m4u5_1 doneSum))))))
theorem p102p021q1n4d4m3u0_1 : value p102 p021 1 4 4 (.live [0, 1] 3) = 1472 := by
  refine node p102 p021 (states := [.full, (.live [1, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p021 1 5 3) (join p102p021q1n5d3m6u1_0 (join (full p102 p021 1 5 3) (join (full p102 p021 1 5 3) (join (full p102 p021 1 5 3) doneSum)))))
theorem p102p021q1n6d2m1u1_0 : value p102 p021 1 6 2 (.live [1, 0] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [1, 0] (by decide +kernel)
theorem p102p021q1n6d2m1u2_0 : value p102 p021 1 6 2 (.live [2, 0] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [2, 0] (by decide +kernel)
theorem p102p021q1n5d3m4u0_2 : value p102 p021 1 5 3 (.live [0, 2] 4) = 112 := by
  refine node p102 p021 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 6 2) (join p102p021q1n6d2m1u1_0 (join p102p021q1n6d2m1u2_0 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u2_1 : value p102 p021 1 6 2 (.live [2, 1] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [2, 1] (by decide +kernel)
theorem p102p021q1n5d3m4u1_2 : value p102 p021 1 5 3 (.live [1, 2] 4) = 56 := by
  refine node p102 p021 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join p102p021q1n6d2m1u2_1 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u0_3 : value p102 p021 1 6 2 (.live [0, 3] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [0, 3] (by decide +kernel)
theorem p102p021q1n6d2m1u1_3 : value p102 p021 1 6 2 (.live [1, 3] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [1, 3] (by decide +kernel)
theorem p102p021q1n5d3m4u2_1 : value p102 p021 1 5 3 (.live [2, 1] 4) = 112 := by
  refine node p102 p021 (states := [(.live [0, 3] 1), (.live [1, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m1u0_3 (join p102p021q1n6d2m1u1_3 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u0_4 : value p102 p021 1 6 2 (.live [0, 4] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [0, 4] (by decide +kernel)
theorem p102p021q1n6d2m1u1_4 : value p102 p021 1 6 2 (.live [1, 4] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [1, 4] (by decide +kernel)
theorem p102p021q1n5d3m4u3_1 : value p102 p021 1 5 3 (.live [3, 1] 4) = 112 := by
  refine node p102 p021 (states := [(.live [0, 4] 1), (.live [1, 4] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m1u0_4 (join p102p021q1n6d2m1u1_4 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u0_5 : value p102 p021 1 6 2 (.live [0, 5] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [0, 5] (by decide +kernel)
theorem p102p021q1n6d2m1u1_5 : value p102 p021 1 6 2 (.live [1, 5] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [1, 5] (by decide +kernel)
theorem p102p021q1n5d3m4u4_1 : value p102 p021 1 5 3 (.live [4, 1] 4) = 112 := by
  refine node p102 p021 (states := [(.live [0, 5] 1), (.live [1, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m1u0_5 (join p102p021q1n6d2m1u1_5 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n4d4m2u1_0 : value p102 p021 1 4 4 (.live [1, 0] 2) = 504 := by
  refine node p102 p021 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4)]) (by decide +kernel) ?_
  exact (join p102p021q1n5d3m4u0_2 (join p102p021q1n5d3m4u1_2 (join p102p021q1n5d3m4u2_1 (join p102p021q1n5d3m4u3_1 (join p102p021q1n5d3m4u4_1 doneSum)))))
theorem p102p021q1n6d2m1u3_0 : value p102 p021 1 6 2 (.live [3, 0] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [3, 0] (by decide +kernel)
theorem p102p021q1n5d3m4u0_3 : value p102 p021 1 5 3 (.live [0, 3] 4) = 168 := by
  refine node p102 p021 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 6 2) (join p102p021q1n6d2m1u1_0 (join p102p021q1n6d2m1u2_0 (join p102p021q1n6d2m1u3_0 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u3_1 : value p102 p021 1 6 2 (.live [3, 1] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [3, 1] (by decide +kernel)
theorem p102p021q1n5d3m4u1_3 : value p102 p021 1 5 3 (.live [1, 3] 4) = 112 := by
  refine node p102 p021 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join p102p021q1n6d2m1u2_1 (join p102p021q1n6d2m1u3_1 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u3_2 : value p102 p021 1 6 2 (.live [3, 2] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [3, 2] (by decide +kernel)
theorem p102p021q1n5d3m4u2_3 : value p102 p021 1 5 3 (.live [2, 3] 4) = 56 := by
  refine node p102 p021 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join p102p021q1n6d2m1u3_2 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u2_4 : value p102 p021 1 6 2 (.live [2, 4] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [2, 4] (by decide +kernel)
theorem p102p021q1n5d3m4u3_2 : value p102 p021 1 5 3 (.live [3, 2] 4) = 168 := by
  refine node p102 p021 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m1u0_4 (join p102p021q1n6d2m1u1_4 (join p102p021q1n6d2m1u2_4 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n6d2m1u2_5 : value p102 p021 1 6 2 (.live [2, 5] 1) = 56 :=
  forced_value p102 p021 1 6 2 1 [2, 5] (by decide +kernel)
theorem p102p021q1n5d3m4u4_2 : value p102 p021 1 5 3 (.live [4, 2] 4) = 168 := by
  refine node p102 p021 (states := [(.live [0, 5] 1), (.live [1, 5] 1), (.live [2, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m1u0_5 (join p102p021q1n6d2m1u1_5 (join p102p021q1n6d2m1u2_5 (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) (join (dead p102 p021 1 6 2) doneSum))))))
theorem p102p021q1n4d4m2u2_0 : value p102 p021 1 4 4 (.live [2, 0] 2) = 672 := by
  refine node p102 p021 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p021q1n5d3m4u0_3 (join p102p021q1n5d3m4u1_3 (join p102p021q1n5d3m4u2_3 (join p102p021q1n5d3m4u3_2 (join p102p021q1n5d3m4u4_2 doneSum)))))
theorem p102p021q1n7d1m1u1_0 : value p102 p021 1 7 1 (.live [1, 0] 1) = 8 :=
  forced_value p102 p021 1 7 1 1 [1, 0] (by decide +kernel)
theorem p102p021q1n6d2m4u0_1 : value p102 p021 1 6 2 (.live [0, 1] 4) = 8 := by
  refine node p102 p021 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 1 7 1) (join p102p021q1n7d1m1u1_0 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n6d2m5u1_0 : value p102 p021 1 6 2 (.live [1, 0] 5) = 56 :=
  forced_value p102 p021 1 6 2 5 [1, 0] (by decide +kernel)
theorem p102p021q1n6d2m5u2_0 : value p102 p021 1 6 2 (.live [2, 0] 5) = 56 :=
  forced_value p102 p021 1 6 2 5 [2, 0] (by decide +kernel)
theorem p102p021q1n6d2m5u3_0 : value p102 p021 1 6 2 (.live [3, 0] 5) = 56 :=
  forced_value p102 p021 1 6 2 5 [3, 0] (by decide +kernel)
theorem p102p021q1n6d2m5u4_0 : value p102 p021 1 6 2 (.live [4, 0] 5) = 56 :=
  forced_value p102 p021 1 6 2 5 [4, 0] (by decide +kernel)
theorem p102p021q1n6d2m4u5_0 : value p102 p021 1 6 2 (.live [5, 0] 4) = 8 := by
  refine node p102 p021 (states := [(.live [0, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q1n7d1m1u0_6 (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) (join (dead p102 p021 1 7 1) doneSum)))))))
theorem p102p021q1n5d3m6u0_4 : value p102 p021 1 5 3 (.live [0, 4] 6) = 240 := by
  refine node p102 p021 (states := [(.live [0, 1] 4), (.live [1, 0] 5), (.live [2, 0] 5), (.live [3, 0] 5), (.live [4, 0] 5), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p102p021q1n6d2m4u0_1 (join p102p021q1n6d2m5u1_0 (join p102p021q1n6d2m5u2_0 (join p102p021q1n6d2m5u3_0 (join p102p021q1n6d2m5u4_0 (join p102p021q1n6d2m4u5_0 doneSum))))))
theorem p102p021q1n4d4m3u3_0 : value p102 p021 1 4 4 (.live [3, 0] 3) = 1584 := by
  refine node p102 p021 (states := [(.live [0, 4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p102p021q1n5d3m6u0_4 (join (full p102 p021 1 5 3) (join (full p102 p021 1 5 3) (join (full p102 p021 1 5 3) (join (full p102 p021 1 5 3) doneSum)))))
theorem p102p021q1n3d5m1u0_2 : value p102 p021 1 3 5 (.live [0, 2] 1) = 4232 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q1n4d4m3u0_1 (join p102p021q1n4d4m2u1_0 (join p102p021q1n4d4m2u2_0 (join p102p021q1n4d4m3u3_0 doneSum))))
theorem p102p021p021q1r5 : (dpRun 3 p102 p021 p021 5).2 = 4232 := by
  exact high_end p102 p021 p021 5 (u := [0, 2]) (by decide) (by decide +kernel) p102p021q1n3d5m1u0_2
theorem p102p021q0n7d1m2u0_2 : value p102 p021 0 7 1 (.live [0, 2] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [0, 2] (by decide +kernel)
theorem p102p021q0n7d1m3u1_2 : value p102 p021 0 7 1 (.live [1, 2] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u2_1 : value p102 p021 0 7 1 (.live [2, 1] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u3_1 : value p102 p021 0 7 1 (.live [3, 1] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u4_1 : value p102 p021 0 7 1 (.live [4, 1] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u5_1 : value p102 p021 0 7 1 (.live [5, 1] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u6_1 : value p102 p021 0 7 1 (.live [6, 1] 3) = 6 := by
  decide +kernel
theorem p102p021q0n6d2m1u1_0 : value p102 p021 0 6 2 (.live [1, 0] 1) = 37 := by
  refine node p102 p021 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m2u0_2 (join p102p021q0n7d1m3u1_2 (join p102p021q0n7d1m3u2_1 (join p102p021q0n7d1m3u3_1 (join p102p021q0n7d1m3u4_1 (join p102p021q0n7d1m3u5_1 (join p102p021q0n7d1m3u6_1 doneSum)))))))
theorem p102p021q0n5d3m4u0_1 : value p102 p021 0 5 3 (.live [0, 1] 4) = 37 := by
  refine node p102 p021 (states := [.dead, (.live [1, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p021 0 6 2) (join p102p021q0n6d2m1u1_0 (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) doneSum))))))
theorem p102p021q0n7d1m3u0_1 : value p102 p021 0 7 1 (.live [0, 1] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m2u1_0 : value p102 p021 0 7 1 (.live [1, 0] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [1, 0] (by decide +kernel)
theorem p102p021q0n7d1m2u2_0 : value p102 p021 0 7 1 (.live [2, 0] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [2, 0] (by decide +kernel)
theorem p102p021q0n7d1m3u3_0 : value p102 p021 0 7 1 (.live [3, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u4_0 : value p102 p021 0 7 1 (.live [4, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u5_0 : value p102 p021 0 7 1 (.live [5, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u6_0 : value p102 p021 0 7 1 (.live [6, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n6d2m1u0_2 : value p102 p021 0 6 2 (.live [0, 2] 1) = 35 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_1 (join p102p021q0n7d1m2u1_0 (join p102p021q0n7d1m2u2_0 (join p102p021q0n7d1m3u3_0 (join p102p021q0n7d1m3u4_0 (join p102p021q0n7d1m3u5_0 (join p102p021q0n7d1m3u6_0 doneSum)))))))
theorem p102p021q0n5d3m4u1_0 : value p102 p021 0 5 3 (.live [1, 0] 4) = 35 := by
  refine node p102 p021 (states := [(.live [0, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m1u0_2 (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) doneSum))))))
theorem p102p021q0n7d1m2u3_0 : value p102 p021 0 7 1 (.live [3, 0] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [3, 0] (by decide +kernel)
theorem p102p021q0n6d2m1u0_3 : value p102 p021 0 6 2 (.live [0, 3] 1) = 28 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_1 (join p102p021q0n7d1m2u1_0 (join p102p021q0n7d1m2u2_0 (join p102p021q0n7d1m2u3_0 (join p102p021q0n7d1m3u4_0 (join p102p021q0n7d1m3u5_0 (join p102p021q0n7d1m3u6_0 doneSum)))))))
theorem p102p021q0n5d3m4u2_0 : value p102 p021 0 5 3 (.live [2, 0] 4) = 28 := by
  refine node p102 p021 (states := [(.live [0, 3] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m1u0_3 (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) doneSum))))))
theorem p102p021q0n7d1m2u4_0 : value p102 p021 0 7 1 (.live [4, 0] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [4, 0] (by decide +kernel)
theorem p102p021q0n6d2m1u0_4 : value p102 p021 0 6 2 (.live [0, 4] 1) = 21 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_1 (join p102p021q0n7d1m2u1_0 (join p102p021q0n7d1m2u2_0 (join p102p021q0n7d1m2u3_0 (join p102p021q0n7d1m2u4_0 (join p102p021q0n7d1m3u5_0 (join p102p021q0n7d1m3u6_0 doneSum)))))))
theorem p102p021q0n5d3m4u3_0 : value p102 p021 0 5 3 (.live [3, 0] 4) = 21 := by
  refine node p102 p021 (states := [(.live [0, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m1u0_4 (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) doneSum))))))
theorem p102p021q0n7d1m2u5_0 : value p102 p021 0 7 1 (.live [5, 0] 2) = 0 :=
  forced_value p102 p021 0 7 1 2 [5, 0] (by decide +kernel)
theorem p102p021q0n6d2m1u0_5 : value p102 p021 0 6 2 (.live [0, 5] 1) = 14 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 2), (.live [5, 0] 2), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_1 (join p102p021q0n7d1m2u1_0 (join p102p021q0n7d1m2u2_0 (join p102p021q0n7d1m2u3_0 (join p102p021q0n7d1m2u4_0 (join p102p021q0n7d1m2u5_0 (join p102p021q0n7d1m3u6_0 doneSum)))))))
theorem p102p021q0n5d3m4u4_0 : value p102 p021 0 5 3 (.live [4, 0] 4) = 14 := by
  refine node p102 p021 (states := [(.live [0, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m1u0_5 (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) (join (dead p102 p021 0 6 2) doneSum))))))
theorem p102p021q0n4d4m2u0_2 : value p102 p021 0 4 4 (.live [0, 2] 2) = 135 := by
  refine node p102 p021 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n5d3m4u0_1 (join p102p021q0n5d3m4u1_0 (join p102p021q0n5d3m4u2_0 (join p102p021q0n5d3m4u3_0 (join p102p021q0n5d3m4u4_0 doneSum)))))
theorem p102p021q0n7d1m3u1_0 : value p102 p021 0 7 1 (.live [1, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u2_0 : value p102 p021 0 7 1 (.live [2, 0] 3) = 7 := by
  decide +kernel
theorem p102p021q0n6d2m5u0_3 : value p102 p021 0 6 2 (.live [0, 3] 5) = 49 := by
  refine node p102 p021 (states := [(.live [0, 1] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_1 (join p102p021q0n7d1m3u1_0 (join p102p021q0n7d1m3u2_0 (join p102p021q0n7d1m3u3_0 (join p102p021q0n7d1m3u4_0 (join p102p021q0n7d1m3u5_0 (join p102p021q0n7d1m3u6_0 doneSum)))))))
theorem p102p021q0n7d1m3u0_2 : value p102 p021 0 7 1 (.live [0, 2] 3) = 6 := by
  decide +kernel
theorem p102p021q0n6d2m5u1_3 : value p102 p021 0 6 2 (.live [1, 3] 5) = 43 := by
  refine node p102 p021 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_2 (join p102p021q0n7d1m3u1_2 (join p102p021q0n7d1m3u2_1 (join p102p021q0n7d1m3u3_1 (join p102p021q0n7d1m3u4_1 (join p102p021q0n7d1m3u5_1 (join p102p021q0n7d1m3u6_1 doneSum)))))))
theorem p102p021q0n6d2m4u2_3 : value p102 p021 0 6 2 (.live [2, 3] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [2, 3] (by decide +kernel)
theorem p102p021q0n6d2m4u3_2 : value p102 p021 0 6 2 (.live [3, 2] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [3, 2] (by decide +kernel)
theorem p102p021q0n6d2m4u4_2 : value p102 p021 0 6 2 (.live [4, 2] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [4, 2] (by decide +kernel)
theorem p102p021q0n6d2m4u5_2 : value p102 p021 0 6 2 (.live [5, 2] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [5, 2] (by decide +kernel)
theorem p102p021q0n5d3m6u2_1 : value p102 p021 0 5 3 (.live [2, 1] 6) = 92 := by
  refine node p102 p021 (states := [(.live [0, 3] 5), (.live [1, 3] 5), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p021q0n6d2m5u0_3 (join p102p021q0n6d2m5u1_3 (join p102p021q0n6d2m4u2_3 (join p102p021q0n6d2m4u3_2 (join p102p021q0n6d2m4u4_2 (join p102p021q0n6d2m4u5_2 doneSum))))))
theorem p102p021q0n4d4m3u1_2 : value p102 p021 0 4 4 (.live [1, 2] 3) = 1436 := by
  refine node p102 p021 (states := [.full, .full, (.live [2, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) (join p102p021q0n5d3m6u2_1 (join (full p102 p021 0 5 3) (join (full p102 p021 0 5 3) doneSum)))))
theorem p102p021q0n6d2m4u0_1 : value p102 p021 0 6 2 (.live [0, 1] 4) = 0 :=
  forced_value p102 p021 0 6 2 4 [0, 1] (by decide +kernel)
theorem p102p021q0n6d2m5u1_0 : value p102 p021 0 6 2 (.live [1, 0] 5) = 43 := by
  refine node p102 p021 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_2 (join p102p021q0n7d1m3u1_2 (join p102p021q0n7d1m3u2_1 (join p102p021q0n7d1m3u3_1 (join p102p021q0n7d1m3u4_1 (join p102p021q0n7d1m3u5_1 (join p102p021q0n7d1m3u6_1 doneSum)))))))
theorem p102p021q0n7d1m3u0_3 : value p102 p021 0 7 1 (.live [0, 3] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u1_3 : value p102 p021 0 7 1 (.live [1, 3] 3) = 6 := by
  decide +kernel
theorem p102p021q0n7d1m3u2_3 : value p102 p021 0 7 1 (.live [2, 3] 3) = 7 := by
  decide +kernel
theorem p102p021q0n7d1m3u3_2 : value p102 p021 0 7 1 (.live [3, 2] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u4_2 : value p102 p021 0 7 1 (.live [4, 2] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u5_2 : value p102 p021 0 7 1 (.live [5, 2] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u6_2 : value p102 p021 0 7 1 (.live [6, 2] 3) = 5 := by
  decide +kernel
theorem p102p021q0n6d2m5u2_0 : value p102 p021 0 6 2 (.live [2, 0] 5) = 38 := by
  refine node p102 p021 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p021q0n7d1m3u0_3 (join p102p021q0n7d1m3u1_3 (join p102p021q0n7d1m3u2_3 (join p102p021q0n7d1m3u3_2 (join p102p021q0n7d1m3u4_2 (join p102p021q0n7d1m3u5_2 (join p102p021q0n7d1m3u6_2 doneSum)))))))
theorem p102p021q0n7d1m3u0_4 : value p102 p021 0 7 1 (.live [0, 4] 3) = 4 := by
  decide +kernel
theorem p102p021q0n7d1m3u1_4 : value p102 p021 0 7 1 (.live [1, 4] 3) = 5 := by
  decide +kernel
theorem p102p021q0n7d1m3u2_4 : value p102 p021 0 7 1 (.live [2, 4] 3) = 6 := by
  decide +kernel
end Races.Cert
