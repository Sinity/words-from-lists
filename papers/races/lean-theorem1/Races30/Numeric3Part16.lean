import Races30.Numeric3Part15
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p210q1n6d4m1u5_3 : value p102 p210 1 6 4 (.live [5, 3] 1) = 3868 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_6 (join p102p210q1n7d3m3u1_6 (join p102p210q1n7d3m3u2_6 (join p102p210q1n7d3m3u3_6 (join p102p210q1n7d3m3u4_6 (join p102p210q1n7d3m3u5_6 (join p102p210q1n7d3m2u6_5 doneSum)))))))
theorem p102p210q1n5d5m4u3_2 : value p102 p210 1 5 5 (.live [3, 2] 4) = 7508 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u4_3 (join p102p210q1n6d4m1u5_3 doneSum))))))
theorem p102p210q1n6d4m1u5_4 : value p102 p210 1 6 4 (.live [5, 4] 1) = 3868 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_6 (join p102p210q1n7d3m3u1_6 (join p102p210q1n7d3m3u2_6 (join p102p210q1n7d3m3u3_6 (join p102p210q1n7d3m3u4_6 (join p102p210q1n7d3m3u5_6 (join p102p210q1n7d3m2u6_5 doneSum)))))))
theorem p102p210q1n5d5m4u4_2 : value p102 p210 1 5 5 (.live [4, 2] 4) = 3868 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u5_4 doneSum))))))
theorem p102p210q1n4d6m2u2_1 : value p102 p210 1 4 6 (.live [2, 1] 2) = 29766 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n5d5m4u0_3 (join p102p210q1n5d5m4u1_3 (join p102p210q1n5d5m4u2_3 (join p102p210q1n5d5m4u3_2 (join p102p210q1n5d5m4u4_2 doneSum)))))
theorem p102p210q1n6d4m1u4_0 : value p102 p210 1 6 4 (.live [4, 0] 1) = 3640 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m2u5_4 (join p102p210q1n7d3m2u6_4 doneSum)))))))
theorem p102p210q1n5d5m4u0_4 : value p102 p210 1 5 5 (.live [0, 4] 4) = 12435 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u1_0 (join p102p210q1n6d4m1u2_0 (join p102p210q1n6d4m1u3_0 (join p102p210q1n6d4m1u4_0 (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n6d4m1u4_1 : value p102 p210 1 6 4 (.live [4, 1] 1) = 3640 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m2u5_4 (join p102p210q1n7d3m2u6_4 doneSum)))))))
theorem p102p210q1n5d5m4u1_4 : value p102 p210 1 5 5 (.live [1, 4] 4) = 9910 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u2_1 (join p102p210q1n6d4m1u3_1 (join p102p210q1n6d4m1u4_1 (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n6d4m1u4_2 : value p102 p210 1 6 4 (.live [4, 2] 1) = 3640 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m2u5_4 (join p102p210q1n7d3m2u6_4 doneSum)))))))
theorem p102p210q1n5d5m4u2_4 : value p102 p210 1 5 5 (.live [2, 4] 4) = 6965 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u3_2 (join p102p210q1n6d4m1u4_2 (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n5d5m4u3_4 : value p102 p210 1 5 5 (.live [3, 4] 4) = 3640 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u4_3 (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n5d5m4u4_3 : value p102 p210 1 5 5 (.live [4, 3] 4) = 3868 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u5_4 doneSum))))))
theorem p102p210q1n4d6m2u3_1 : value p102 p210 1 4 6 (.live [3, 1] 2) = 36818 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n5d5m4u0_4 (join p102p210q1n5d5m4u1_4 (join p102p210q1n5d5m4u2_4 (join p102p210q1n5d5m4u3_4 (join p102p210q1n5d5m4u4_3 doneSum)))))
theorem p102p210q1n3d7m1u1_0 : value p102 p210 1 3 7 (.live [1, 0] 1) = 328652 := by
  refine node p102 p210 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n4d6m3u0_2 (join p102p210q1n4d6m3u1_2 (join p102p210q1n4d6m2u2_1 (join p102p210q1n4d6m2u3_1 doneSum))))
theorem p102p210p102q1r7 : (dpRun 3 p102 p210 p102 7).2 = 328652 := by
  exact high_end p102 p210 p102 7 (u := [1, 0]) (by decide) (by decide +kernel) p102p210q1n3d7m1u1_0
theorem p102p012q1n5d1m4u0_1 : value p102 p012 1 5 1 (.live [0, 1] 4) = 2 := by
  decide +kernel
theorem p102p012q1n5d1m4u1 : value p102 p012 1 5 1 (.live [1] 4) = 0 := by
  decide +kernel
theorem p102p012q1n5d1m4u2 : value p102 p012 1 5 1 (.live [2] 4) = 0 := by
  decide +kernel
theorem p102p012q1n5d1m4u3 : value p102 p012 1 5 1 (.live [3] 4) = 0 := by
  decide +kernel
theorem p102p012q1n5d1m4u4 : value p102 p012 1 5 1 (.live [4] 4) = 0 := by
  decide +kernel
theorem p102p012q1n4d2m2u0_1 : value p102 p012 1 4 2 (.live [0, 1] 2) = 2 := by
  refine node p102 p012 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4)]) (by decide +kernel) ?_
  exact (join p102p012q1n5d1m4u0_1 (join p102p012q1n5d1m4u1 (join p102p012q1n5d1m4u2 (join p102p012q1n5d1m4u3 (join p102p012q1n5d1m4u4 doneSum)))))
theorem p102p012q1n5d1m4u0_2 : value p102 p012 1 5 1 (.live [0, 2] 4) = 3 := by
  decide +kernel
theorem p102p012q1n5d1m4u1_2 : value p102 p012 1 5 1 (.live [1, 2] 4) = 3 := by
  decide +kernel
theorem p102p012q1n4d2m2u1 : value p102 p012 1 4 2 (.live [1] 2) = 6 := by
  refine node p102 p012 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4)]) (by decide +kernel) ?_
  exact (join p102p012q1n5d1m4u0_2 (join p102p012q1n5d1m4u1_2 (join p102p012q1n5d1m4u2 (join p102p012q1n5d1m4u3 (join p102p012q1n5d1m4u4 doneSum)))))
theorem p102p012q1n4d2m3u2 : value p102 p012 1 4 2 (.live [2] 3) = 30 :=
  forced_value p102 p012 1 4 2 3 [2] (by decide +kernel)
theorem p102p012q1n4d2m3u3 : value p102 p012 1 4 2 (.live [3] 3) = 30 :=
  forced_value p102 p012 1 4 2 3 [3] (by decide +kernel)
theorem p102p012q1n3d3m1u0_1 : value p102 p012 1 3 3 (.live [0, 1] 1) = 68 := by
  refine node p102 p012 (states := [(.live [0, 1] 2), (.live [1] 2), (.live [2] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p102p012q1n4d2m2u0_1 (join p102p012q1n4d2m2u1 (join p102p012q1n4d2m3u2 (join p102p012q1n4d2m3u3 doneSum))))
theorem p102p012p012q1r3 : (dpRun 3 p102 p012 p012 3).2 = 68 := by
  exact high_end p102 p012 p012 3 (u := [0, 1]) (by decide) (by decide +kernel) p102p012q1n3d3m1u0_1
theorem p102p210q0n9d1m6u1_0 : value p102 p210 0 9 1 (.live [1, 0] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [1, 0] (by decide +kernel)
theorem p102p210q0n9d1m6u2_0 : value p102 p210 0 9 1 (.live [2, 0] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [2, 0] (by decide +kernel)
theorem p102p210q0n8d2m3u0_2 : value p102 p210 0 8 2 (.live [0, 2] 3) = 70 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u1_0 (join p102p210q0n9d1m6u2_0 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u2_1 : value p102 p210 0 9 1 (.live [2, 1] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [2, 1] (by decide +kernel)
theorem p102p210q0n8d2m3u1_2 : value p102 p210 0 8 2 (.live [1, 2] 3) = 80 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u2_1 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n8d2m2u2_1 : value p102 p210 0 8 2 (.live [2, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [2, 1] (by decide +kernel)
theorem p102p210q0n8d2m2u3_1 : value p102 p210 0 8 2 (.live [3, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [3, 1] (by decide +kernel)
theorem p102p210q0n8d2m2u4_1 : value p102 p210 0 8 2 (.live [4, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [4, 1] (by decide +kernel)
theorem p102p210q0n8d2m2u5_1 : value p102 p210 0 8 2 (.live [5, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [5, 1] (by decide +kernel)
theorem p102p210q0n8d2m2u6_1 : value p102 p210 0 8 2 (.live [6, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [6, 1] (by decide +kernel)
theorem p102p210q0n8d2m2u7_1 : value p102 p210 0 8 2 (.live [7, 1] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [7, 1] (by decide +kernel)
theorem p102p210q0n7d3m1u1_0 : value p102 p210 0 7 3 (.live [1, 0] 1) = 150 := by
  refine node p102 p210 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2), (.live [7, 1] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_2 (join p102p210q0n8d2m3u1_2 (join p102p210q0n8d2m2u2_1 (join p102p210q0n8d2m2u3_1 (join p102p210q0n8d2m2u4_1 (join p102p210q0n8d2m2u5_1 (join p102p210q0n8d2m2u6_1 (join p102p210q0n8d2m2u7_1 doneSum))))))))
theorem p102p210q0n9d1m6u3_0 : value p102 p210 0 9 1 (.live [3, 0] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [3, 0] (by decide +kernel)
theorem p102p210q0n8d2m3u0_3 : value p102 p210 0 8 2 (.live [0, 3] 3) = 60 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u1_0 (join p102p210q0n9d1m6u2_0 (join p102p210q0n9d1m6u3_0 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u3_1 : value p102 p210 0 9 1 (.live [3, 1] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [3, 1] (by decide +kernel)
theorem p102p210q0n8d2m3u1_3 : value p102 p210 0 8 2 (.live [1, 3] 3) = 70 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u2_1 (join p102p210q0n9d1m6u3_1 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u3_2 : value p102 p210 0 9 1 (.live [3, 2] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [3, 2] (by decide +kernel)
theorem p102p210q0n8d2m3u2_3 : value p102 p210 0 8 2 (.live [2, 3] 3) = 80 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u3_2 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n8d2m2u3_2 : value p102 p210 0 8 2 (.live [3, 2] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [3, 2] (by decide +kernel)
theorem p102p210q0n8d2m2u4_2 : value p102 p210 0 8 2 (.live [4, 2] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [4, 2] (by decide +kernel)
theorem p102p210q0n8d2m2u5_2 : value p102 p210 0 8 2 (.live [5, 2] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [5, 2] (by decide +kernel)
theorem p102p210q0n8d2m2u6_2 : value p102 p210 0 8 2 (.live [6, 2] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [6, 2] (by decide +kernel)
theorem p102p210q0n8d2m2u7_2 : value p102 p210 0 8 2 (.live [7, 2] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [7, 2] (by decide +kernel)
theorem p102p210q0n7d3m1u2_0 : value p102 p210 0 7 3 (.live [2, 0] 1) = 210 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_3 (join p102p210q0n8d2m3u1_3 (join p102p210q0n8d2m3u2_3 (join p102p210q0n8d2m2u3_2 (join p102p210q0n8d2m2u4_2 (join p102p210q0n8d2m2u5_2 (join p102p210q0n8d2m2u6_2 (join p102p210q0n8d2m2u7_2 doneSum))))))))
theorem p102p210q0n6d4m4u0_2 : value p102 p210 0 6 4 (.live [0, 2] 4) = 360 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u1_0 (join p102p210q0n7d3m1u2_0 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u2_1 : value p102 p210 0 7 3 (.live [2, 1] 1) = 210 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2), (.live [7, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_3 (join p102p210q0n8d2m3u1_3 (join p102p210q0n8d2m3u2_3 (join p102p210q0n8d2m2u3_2 (join p102p210q0n8d2m2u4_2 (join p102p210q0n8d2m2u5_2 (join p102p210q0n8d2m2u6_2 (join p102p210q0n8d2m2u7_2 doneSum))))))))
theorem p102p210q0n6d4m4u1_2 : value p102 p210 0 6 4 (.live [1, 2] 4) = 210 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u2_1 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n8d2m6u1_0 : value p102 p210 0 8 2 (.live [1, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [1, 0] (by decide +kernel)
theorem p102p210q0n8d2m6u2_0 : value p102 p210 0 8 2 (.live [2, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [2, 0] (by decide +kernel)
theorem p102p210q0n8d2m6u3_0 : value p102 p210 0 8 2 (.live [3, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [3, 0] (by decide +kernel)
theorem p102p210q0n7d3m3u0_3 : value p102 p210 0 7 3 (.live [0, 3] 3) = 450 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u1_0 (join p102p210q0n8d2m6u2_0 (join p102p210q0n8d2m6u3_0 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u2_1 : value p102 p210 0 8 2 (.live [2, 1] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [2, 1] (by decide +kernel)
theorem p102p210q0n8d2m6u3_1 : value p102 p210 0 8 2 (.live [3, 1] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [3, 1] (by decide +kernel)
theorem p102p210q0n7d3m3u1_3 : value p102 p210 0 7 3 (.live [1, 3] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u2_1 (join p102p210q0n8d2m6u3_1 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u3_2 : value p102 p210 0 8 2 (.live [3, 2] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [3, 2] (by decide +kernel)
theorem p102p210q0n7d3m3u2_3 : value p102 p210 0 7 3 (.live [2, 3] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u3_2 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u4_3 : value p102 p210 0 8 2 (.live [4, 3] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [4, 3] (by decide +kernel)
theorem p102p210q0n8d2m6u5_3 : value p102 p210 0 8 2 (.live [5, 3] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [5, 3] (by decide +kernel)
theorem p102p210q0n8d2m6u6_3 : value p102 p210 0 8 2 (.live [6, 3] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 3] (by decide +kernel)
theorem p102p210q0n8d2m6u7_3 : value p102 p210 0 8 2 (.live [7, 3] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [7, 3] (by decide +kernel)
theorem p102p210q0n7d3m3u3_2 : value p102 p210 0 7 3 (.live [3, 2] 3) = 360 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), (.live [6, 3] 6), (.live [7, 3] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u4_3 (join p102p210q0n8d2m6u5_3 (join p102p210q0n8d2m6u6_3 (join p102p210q0n8d2m6u7_3 doneSum))))))))
theorem p102p210q0n8d2m6u5_4 : value p102 p210 0 8 2 (.live [5, 4] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [5, 4] (by decide +kernel)
theorem p102p210q0n8d2m6u6_4 : value p102 p210 0 8 2 (.live [6, 4] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 4] (by decide +kernel)
theorem p102p210q0n8d2m6u7_4 : value p102 p210 0 8 2 (.live [7, 4] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [7, 4] (by decide +kernel)
theorem p102p210q0n7d3m3u4_2 : value p102 p210 0 7 3 (.live [4, 2] 3) = 450 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u5_4 (join p102p210q0n8d2m6u6_4 (join p102p210q0n8d2m6u7_4 doneSum))))))))
theorem p102p210q0n8d2m6u6_5 : value p102 p210 0 8 2 (.live [6, 5] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 5] (by decide +kernel)
theorem p102p210q0n8d2m6u7_5 : value p102 p210 0 8 2 (.live [7, 5] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [7, 5] (by decide +kernel)
theorem p102p210q0n7d3m3u5_2 : value p102 p210 0 7 3 (.live [5, 2] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u6_5 (join p102p210q0n8d2m6u7_5 doneSum))))))))
theorem p102p210q0n8d2m6u7_6 : value p102 p210 0 8 2 (.live [7, 6] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [7, 6] (by decide +kernel)
theorem p102p210q0n7d3m3u6_2 : value p102 p210 0 7 3 (.live [6, 2] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u7_6 doneSum))))))))
theorem p102p210q0n6d4m5u2_1 : value p102 p210 0 6 4 (.live [2, 1] 5) = 3600 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_3 (join p102p210q0n7d3m3u1_3 (join p102p210q0n7d3m3u2_3 (join p102p210q0n7d3m3u3_2 (join p102p210q0n7d3m3u4_2 (join p102p210q0n7d3m3u5_2 (join p102p210q0n7d3m3u6_2 doneSum)))))))
theorem p102p210q0n8d2m6u4_0 : value p102 p210 0 8 2 (.live [4, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [4, 0] (by decide +kernel)
theorem p102p210q0n7d3m3u0_4 : value p102 p210 0 7 3 (.live [0, 4] 3) = 360 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u1_0 (join p102p210q0n8d2m6u2_0 (join p102p210q0n8d2m6u3_0 (join p102p210q0n8d2m6u4_0 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u4_1 : value p102 p210 0 8 2 (.live [4, 1] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [4, 1] (by decide +kernel)
theorem p102p210q0n7d3m3u1_4 : value p102 p210 0 7 3 (.live [1, 4] 3) = 450 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u2_1 (join p102p210q0n8d2m6u3_1 (join p102p210q0n8d2m6u4_1 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u4_2 : value p102 p210 0 8 2 (.live [4, 2] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [4, 2] (by decide +kernel)
theorem p102p210q0n7d3m3u2_4 : value p102 p210 0 7 3 (.live [2, 4] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u3_2 (join p102p210q0n8d2m6u4_2 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u3_4 : value p102 p210 0 7 3 (.live [3, 4] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u4_3 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u4_3 : value p102 p210 0 7 3 (.live [4, 3] 3) = 450 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u5_4 (join p102p210q0n8d2m6u6_4 (join p102p210q0n8d2m6u7_4 doneSum))))))))
theorem p102p210q0n7d3m3u5_3 : value p102 p210 0 7 3 (.live [5, 3] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u6_5 (join p102p210q0n8d2m6u7_5 doneSum))))))))
theorem p102p210q0n7d3m3u6_3 : value p102 p210 0 7 3 (.live [6, 3] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u7_6 doneSum))))))))
theorem p102p210q0n6d4m5u3_1 : value p102 p210 0 6 4 (.live [3, 1] 5) = 3600 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_4 (join p102p210q0n7d3m3u1_4 (join p102p210q0n7d3m3u2_4 (join p102p210q0n7d3m3u3_4 (join p102p210q0n7d3m3u4_3 (join p102p210q0n7d3m3u5_3 (join p102p210q0n7d3m3u6_3 doneSum)))))))
theorem p102p210q0n8d2m6u5_0 : value p102 p210 0 8 2 (.live [5, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [5, 0] (by decide +kernel)
theorem p102p210q0n7d3m3u0_5 : value p102 p210 0 7 3 (.live [0, 5] 3) = 270 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u1_0 (join p102p210q0n8d2m6u2_0 (join p102p210q0n8d2m6u3_0 (join p102p210q0n8d2m6u4_0 (join p102p210q0n8d2m6u5_0 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u5_1 : value p102 p210 0 8 2 (.live [5, 1] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [5, 1] (by decide +kernel)
theorem p102p210q0n7d3m3u1_5 : value p102 p210 0 7 3 (.live [1, 5] 3) = 360 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u2_1 (join p102p210q0n8d2m6u3_1 (join p102p210q0n8d2m6u4_1 (join p102p210q0n8d2m6u5_1 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u5_2 : value p102 p210 0 8 2 (.live [5, 2] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [5, 2] (by decide +kernel)
theorem p102p210q0n7d3m3u2_5 : value p102 p210 0 7 3 (.live [2, 5] 3) = 450 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u3_2 (join p102p210q0n8d2m6u4_2 (join p102p210q0n8d2m6u5_2 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u3_5 : value p102 p210 0 7 3 (.live [3, 5] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u4_3 (join p102p210q0n8d2m6u5_3 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u4_5 : value p102 p210 0 7 3 (.live [4, 5] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u5_4 (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u5_4 : value p102 p210 0 7 3 (.live [5, 4] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u6_5 (join p102p210q0n8d2m6u7_5 doneSum))))))))
theorem p102p210q0n7d3m3u6_4 : value p102 p210 0 7 3 (.live [6, 4] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u7_6 doneSum))))))))
theorem p102p210q0n6d4m5u4_1 : value p102 p210 0 6 4 (.live [4, 1] 5) = 3420 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m3u5_4 (join p102p210q0n7d3m3u6_4 doneSum)))))))
theorem p102p210q0n8d2m6u6_0 : value p102 p210 0 8 2 (.live [6, 0] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 0] (by decide +kernel)
theorem p102p210q0n7d3m3u0_6 : value p102 p210 0 7 3 (.live [0, 6] 3) = 180 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u1_0 (join p102p210q0n8d2m6u2_0 (join p102p210q0n8d2m6u3_0 (join p102p210q0n8d2m6u4_0 (join p102p210q0n8d2m6u5_0 (join p102p210q0n8d2m6u6_0 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u6_1 : value p102 p210 0 8 2 (.live [6, 1] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 1] (by decide +kernel)
theorem p102p210q0n7d3m3u1_6 : value p102 p210 0 7 3 (.live [1, 6] 3) = 270 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), (.live [6, 1] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u2_1 (join p102p210q0n8d2m6u3_1 (join p102p210q0n8d2m6u4_1 (join p102p210q0n8d2m6u5_1 (join p102p210q0n8d2m6u6_1 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n8d2m6u6_2 : value p102 p210 0 8 2 (.live [6, 2] 6) = 0 :=
  forced_value p102 p210 0 8 2 6 [6, 2] (by decide +kernel)
theorem p102p210q0n7d3m3u2_6 : value p102 p210 0 7 3 (.live [2, 6] 3) = 360 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), (.live [6, 2] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u3_2 (join p102p210q0n8d2m6u4_2 (join p102p210q0n8d2m6u5_2 (join p102p210q0n8d2m6u6_2 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u3_6 : value p102 p210 0 7 3 (.live [3, 6] 3) = 450 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), (.live [6, 3] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u4_3 (join p102p210q0n8d2m6u5_3 (join p102p210q0n8d2m6u6_3 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u4_6 : value p102 p210 0 7 3 (.live [4, 6] 3) = 540 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u5_4 (join p102p210q0n8d2m6u6_4 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u5_6 : value p102 p210 0 7 3 (.live [5, 6] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u6_5 (join (full p102 p210 0 8 2) doneSum))))))))
theorem p102p210q0n7d3m3u6_5 : value p102 p210 0 7 3 (.live [6, 5] 3) = 630 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join (full p102 p210 0 8 2) (join p102p210q0n8d2m6u7_6 doneSum))))))))
theorem p102p210q0n6d4m5u5_1 : value p102 p210 0 6 4 (.live [5, 1] 5) = 3060 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_6 (join p102p210q0n7d3m3u1_6 (join p102p210q0n7d3m3u2_6 (join p102p210q0n7d3m3u3_6 (join p102p210q0n7d3m3u4_6 (join p102p210q0n7d3m3u5_6 (join p102p210q0n7d3m3u6_5 doneSum)))))))
theorem p102p210q0n5d5m6u1_0 : value p102 p210 0 5 5 (.live [1, 0] 6) = 14250 := by
  refine node p102 p210 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_2 (join p102p210q0n6d4m4u1_2 (join p102p210q0n6d4m5u2_1 (join p102p210q0n6d4m5u3_1 (join p102p210q0n6d4m5u4_1 (join p102p210q0n6d4m5u5_1 doneSum))))))
theorem p102p210q0n9d1m6u4_0 : value p102 p210 0 9 1 (.live [4, 0] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [4, 0] (by decide +kernel)
theorem p102p210q0n8d2m3u0_4 : value p102 p210 0 8 2 (.live [0, 4] 3) = 50 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u1_0 (join p102p210q0n9d1m6u2_0 (join p102p210q0n9d1m6u3_0 (join p102p210q0n9d1m6u4_0 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u4_1 : value p102 p210 0 9 1 (.live [4, 1] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [4, 1] (by decide +kernel)
theorem p102p210q0n8d2m3u1_4 : value p102 p210 0 8 2 (.live [1, 4] 3) = 60 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u2_1 (join p102p210q0n9d1m6u3_1 (join p102p210q0n9d1m6u4_1 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u4_2 : value p102 p210 0 9 1 (.live [4, 2] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [4, 2] (by decide +kernel)
theorem p102p210q0n8d2m3u2_4 : value p102 p210 0 8 2 (.live [2, 4] 3) = 70 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u3_2 (join p102p210q0n9d1m6u4_2 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u4_3 : value p102 p210 0 9 1 (.live [4, 3] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [4, 3] (by decide +kernel)
theorem p102p210q0n8d2m3u3_4 : value p102 p210 0 8 2 (.live [3, 4] 3) = 80 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u4_3 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n8d2m2u4_3 : value p102 p210 0 8 2 (.live [4, 3] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [4, 3] (by decide +kernel)
theorem p102p210q0n8d2m2u5_3 : value p102 p210 0 8 2 (.live [5, 3] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [5, 3] (by decide +kernel)
theorem p102p210q0n8d2m2u6_3 : value p102 p210 0 8 2 (.live [6, 3] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [6, 3] (by decide +kernel)
theorem p102p210q0n8d2m2u7_3 : value p102 p210 0 8 2 (.live [7, 3] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [7, 3] (by decide +kernel)
theorem p102p210q0n7d3m1u3_0 : value p102 p210 0 7 3 (.live [3, 0] 1) = 260 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_4 (join p102p210q0n8d2m3u1_4 (join p102p210q0n8d2m3u2_4 (join p102p210q0n8d2m3u3_4 (join p102p210q0n8d2m2u4_3 (join p102p210q0n8d2m2u5_3 (join p102p210q0n8d2m2u6_3 (join p102p210q0n8d2m2u7_3 doneSum))))))))
theorem p102p210q0n6d4m4u0_3 : value p102 p210 0 6 4 (.live [0, 3] 4) = 620 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u1_0 (join p102p210q0n7d3m1u2_0 (join p102p210q0n7d3m1u3_0 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u3_1 : value p102 p210 0 7 3 (.live [3, 1] 1) = 260 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_4 (join p102p210q0n8d2m3u1_4 (join p102p210q0n8d2m3u2_4 (join p102p210q0n8d2m3u3_4 (join p102p210q0n8d2m2u4_3 (join p102p210q0n8d2m2u5_3 (join p102p210q0n8d2m2u6_3 (join p102p210q0n8d2m2u7_3 doneSum))))))))
theorem p102p210q0n6d4m4u1_3 : value p102 p210 0 6 4 (.live [1, 3] 4) = 470 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u2_1 (join p102p210q0n7d3m1u3_1 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u3_2 : value p102 p210 0 7 3 (.live [3, 2] 1) = 260 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_4 (join p102p210q0n8d2m3u1_4 (join p102p210q0n8d2m3u2_4 (join p102p210q0n8d2m3u3_4 (join p102p210q0n8d2m2u4_3 (join p102p210q0n8d2m2u5_3 (join p102p210q0n8d2m2u6_3 (join p102p210q0n8d2m2u7_3 doneSum))))))))
theorem p102p210q0n6d4m4u2_3 : value p102 p210 0 6 4 (.live [2, 3] 4) = 260 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u3_2 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n6d4m5u3_2 : value p102 p210 0 6 4 (.live [3, 2] 5) = 3600 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_4 (join p102p210q0n7d3m3u1_4 (join p102p210q0n7d3m3u2_4 (join p102p210q0n7d3m3u3_4 (join p102p210q0n7d3m3u4_3 (join p102p210q0n7d3m3u5_3 (join p102p210q0n7d3m3u6_3 doneSum)))))))
theorem p102p210q0n6d4m5u4_2 : value p102 p210 0 6 4 (.live [4, 2] 5) = 3420 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m3u5_4 (join p102p210q0n7d3m3u6_4 doneSum)))))))
theorem p102p210q0n6d4m5u5_2 : value p102 p210 0 6 4 (.live [5, 2] 5) = 3060 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_6 (join p102p210q0n7d3m3u1_6 (join p102p210q0n7d3m3u2_6 (join p102p210q0n7d3m3u3_6 (join p102p210q0n7d3m3u4_6 (join p102p210q0n7d3m3u5_6 (join p102p210q0n7d3m3u6_5 doneSum)))))))
theorem p102p210q0n5d5m6u2_0 : value p102 p210 0 5 5 (.live [2, 0] 6) = 11430 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_3 (join p102p210q0n6d4m4u1_3 (join p102p210q0n6d4m4u2_3 (join p102p210q0n6d4m5u3_2 (join p102p210q0n6d4m5u4_2 (join p102p210q0n6d4m5u5_2 doneSum))))))
theorem p102p210q0n9d1m6u5_0 : value p102 p210 0 9 1 (.live [5, 0] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [5, 0] (by decide +kernel)
theorem p102p210q0n8d2m3u0_5 : value p102 p210 0 8 2 (.live [0, 5] 3) = 40 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u1_0 (join p102p210q0n9d1m6u2_0 (join p102p210q0n9d1m6u3_0 (join p102p210q0n9d1m6u4_0 (join p102p210q0n9d1m6u5_0 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u5_1 : value p102 p210 0 9 1 (.live [5, 1] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [5, 1] (by decide +kernel)
theorem p102p210q0n8d2m3u1_5 : value p102 p210 0 8 2 (.live [1, 5] 3) = 50 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u2_1 (join p102p210q0n9d1m6u3_1 (join p102p210q0n9d1m6u4_1 (join p102p210q0n9d1m6u5_1 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u5_2 : value p102 p210 0 9 1 (.live [5, 2] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [5, 2] (by decide +kernel)
theorem p102p210q0n8d2m3u2_5 : value p102 p210 0 8 2 (.live [2, 5] 3) = 60 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u3_2 (join p102p210q0n9d1m6u4_2 (join p102p210q0n9d1m6u5_2 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u5_3 : value p102 p210 0 9 1 (.live [5, 3] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [5, 3] (by decide +kernel)
theorem p102p210q0n8d2m3u3_5 : value p102 p210 0 8 2 (.live [3, 5] 3) = 70 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u4_3 (join p102p210q0n9d1m6u5_3 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n9d1m6u5_4 : value p102 p210 0 9 1 (.live [5, 4] 6) = 0 :=
  forced_value p102 p210 0 9 1 6 [5, 4] (by decide +kernel)
theorem p102p210q0n8d2m3u4_5 : value p102 p210 0 8 2 (.live [4, 5] 3) = 80 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join p102p210q0n9d1m6u5_4 (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) (join (full p102 p210 0 9 1) doneSum)))))))))
theorem p102p210q0n8d2m2u5_4 : value p102 p210 0 8 2 (.live [5, 4] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [5, 4] (by decide +kernel)
theorem p102p210q0n8d2m2u6_4 : value p102 p210 0 8 2 (.live [6, 4] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [6, 4] (by decide +kernel)
theorem p102p210q0n8d2m2u7_4 : value p102 p210 0 8 2 (.live [7, 4] 2) = 0 :=
  forced_value p102 p210 0 8 2 2 [7, 4] (by decide +kernel)
theorem p102p210q0n7d3m1u4_0 : value p102 p210 0 7 3 (.live [4, 0] 1) = 300 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_5 (join p102p210q0n8d2m3u1_5 (join p102p210q0n8d2m3u2_5 (join p102p210q0n8d2m3u3_5 (join p102p210q0n8d2m3u4_5 (join p102p210q0n8d2m2u5_4 (join p102p210q0n8d2m2u6_4 (join p102p210q0n8d2m2u7_4 doneSum))))))))
theorem p102p210q0n6d4m4u0_4 : value p102 p210 0 6 4 (.live [0, 4] 4) = 920 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u1_0 (join p102p210q0n7d3m1u2_0 (join p102p210q0n7d3m1u3_0 (join p102p210q0n7d3m1u4_0 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u4_1 : value p102 p210 0 7 3 (.live [4, 1] 1) = 300 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_5 (join p102p210q0n8d2m3u1_5 (join p102p210q0n8d2m3u2_5 (join p102p210q0n8d2m3u3_5 (join p102p210q0n8d2m3u4_5 (join p102p210q0n8d2m2u5_4 (join p102p210q0n8d2m2u6_4 (join p102p210q0n8d2m2u7_4 doneSum))))))))
theorem p102p210q0n6d4m4u1_4 : value p102 p210 0 6 4 (.live [1, 4] 4) = 770 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u2_1 (join p102p210q0n7d3m1u3_1 (join p102p210q0n7d3m1u4_1 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u4_2 : value p102 p210 0 7 3 (.live [4, 2] 1) = 300 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_5 (join p102p210q0n8d2m3u1_5 (join p102p210q0n8d2m3u2_5 (join p102p210q0n8d2m3u3_5 (join p102p210q0n8d2m3u4_5 (join p102p210q0n8d2m2u5_4 (join p102p210q0n8d2m2u6_4 (join p102p210q0n8d2m2u7_4 doneSum))))))))
theorem p102p210q0n6d4m4u2_4 : value p102 p210 0 6 4 (.live [2, 4] 4) = 560 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u3_2 (join p102p210q0n7d3m1u4_2 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n7d3m1u4_3 : value p102 p210 0 7 3 (.live [4, 3] 1) = 300 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2), (.live [7, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q0n8d2m3u0_5 (join p102p210q0n8d2m3u1_5 (join p102p210q0n8d2m3u2_5 (join p102p210q0n8d2m3u3_5 (join p102p210q0n8d2m3u4_5 (join p102p210q0n8d2m2u5_4 (join p102p210q0n8d2m2u6_4 (join p102p210q0n8d2m2u7_4 doneSum))))))))
theorem p102p210q0n6d4m4u3_4 : value p102 p210 0 6 4 (.live [3, 4] 4) = 300 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) (join p102p210q0n7d3m1u4_3 (join (dead p102 p210 0 7 3) (join (dead p102 p210 0 7 3) doneSum)))))))
theorem p102p210q0n6d4m5u4_3 : value p102 p210 0 6 4 (.live [4, 3] 5) = 3420 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_5 (join p102p210q0n7d3m3u1_5 (join p102p210q0n7d3m3u2_5 (join p102p210q0n7d3m3u3_5 (join p102p210q0n7d3m3u4_5 (join p102p210q0n7d3m3u5_4 (join p102p210q0n7d3m3u6_4 doneSum)))))))
theorem p102p210q0n6d4m5u5_3 : value p102 p210 0 6 4 (.live [5, 3] 5) = 3060 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p102p210q0n7d3m3u0_6 (join p102p210q0n7d3m3u1_6 (join p102p210q0n7d3m3u2_6 (join p102p210q0n7d3m3u3_6 (join p102p210q0n7d3m3u4_6 (join p102p210q0n7d3m3u5_6 (join p102p210q0n7d3m3u6_5 doneSum)))))))
theorem p102p210q0n5d5m6u3_0 : value p102 p210 0 5 5 (.live [3, 0] 6) = 9030 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 5), (.live [5, 3] 5)]) (by decide +kernel) ?_
  exact (join p102p210q0n6d4m4u0_4 (join p102p210q0n6d4m4u1_4 (join p102p210q0n6d4m4u2_4 (join p102p210q0n6d4m4u3_4 (join p102p210q0n6d4m5u4_3 (join p102p210q0n6d4m5u5_3 doneSum))))))
end Races.Cert
