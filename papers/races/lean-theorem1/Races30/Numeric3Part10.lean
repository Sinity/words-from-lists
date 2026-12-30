import Races30.Numeric3Part9
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p120q1n8d5m3u7_4 : value p021 p120 1 8 5 (.live [7, 4] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u4 : value p021 p120 1 7 6 (.live [4] 1) = 1014780 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1 (join p021p120q1n8d5m3u2 (join p021p120q1n8d5m3u3 (join p021p120q1n8d5m3u4 (join p021p120q1n8d5m3u5_4 (join p021p120q1n8d5m3u6_4 (join p021p120q1n8d5m3u7_4 doneSum))))))))
theorem p021p120q1n6d7m4u4_0 : value p021 p120 1 6 7 (.live [4, 0] 4) = 4695756 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n8d5m3u5 : value p021 p120 1 8 5 (.live [5] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u6_5 : value p021 p120 1 8 5 (.live [6, 5] 3) = 81276 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join (full p021 p120 1 9 4) (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n8d5m3u7_5 : value p021 p120 1 8 5 (.live [7, 5] 3) = 67080 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n9d4m6u0 (join p021p120q1n9d4m6u1 (join p021p120q1n9d4m6u2 (join p021p120q1n9d4m6u3 (join p021p120q1n9d4m6u4 (join p021p120q1n9d4m6u5 (join p021p120q1n9d4m6u6 (join p021p120q1n9d4m6u7 (join (full p021 p120 1 9 4) doneSum)))))))))
theorem p021p120q1n7d6m1u5 : value p021 p120 1 7 6 (.live [5] 1) = 1074996 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n8d5m3u0 (join p021p120q1n8d5m3u1 (join p021p120q1n8d5m3u2 (join p021p120q1n8d5m3u3 (join p021p120q1n8d5m3u4 (join p021p120q1n8d5m3u5 (join p021p120q1n8d5m3u6_5 (join p021p120q1n8d5m3u7_5 doneSum))))))))
theorem p021p120q1n6d7m4u5_0 : value p021 p120 1 6 7 (.live [5, 0] 4) = 5770752 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join p021p120q1n7d6m1u5 (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n5d8m6u0 : value p021 p120 1 5 8 (.live [0] 6) = 18647616 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n6d7m4u0 (join p021p120q1n6d7m4u1_0 (join p021p120q1n6d7m4u2_0 (join p021p120q1n6d7m4u3_0 (join p021p120q1n6d7m4u4_0 (join p021p120q1n6d7m4u5_0 doneSum))))))
theorem p021p120q1n6d7m4u1 : value p021 p120 1 6 7 (.live [1] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u2_1 : value p021 p120 1 6 7 (.live [2, 1] 4) = 2714556 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u3_1 : value p021 p120 1 6 7 (.live [3, 1] 4) = 3680976 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u4_1 : value p021 p120 1 6 7 (.live [4, 1] 4) = 4695756 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u5_1 : value p021 p120 1 6 7 (.live [5, 1] 4) = 5770752 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join p021p120q1n7d6m1u5 (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n5d8m6u1 : value p021 p120 1 5 8 (.live [1] 6) = 16862040 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n6d7m4u0 (join p021p120q1n6d7m4u1 (join p021p120q1n6d7m4u2_1 (join p021p120q1n6d7m4u3_1 (join p021p120q1n6d7m4u4_1 (join p021p120q1n6d7m4u5_1 doneSum))))))
theorem p021p120q1n6d7m4u2 : value p021 p120 1 6 7 (.live [2] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u3_2 : value p021 p120 1 6 7 (.live [3, 2] 4) = 3680976 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u4_2 : value p021 p120 1 6 7 (.live [4, 2] 4) = 4695756 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u5_2 : value p021 p120 1 6 7 (.live [5, 2] 4) = 5770752 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join p021p120q1n7d6m1u5 (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n5d8m6u2 : value p021 p120 1 5 8 (.live [2] 6) = 14147484 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n6d7m4u0 (join p021p120q1n6d7m4u1 (join p021p120q1n6d7m4u2 (join p021p120q1n6d7m4u3_2 (join p021p120q1n6d7m4u4_2 (join p021p120q1n6d7m4u5_2 doneSum))))))
theorem p021p120q1n4d9m3u2_1 : value p021 p120 1 4 9 (.live [2, 1] 3) = 153440820 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q1n5d8m6u0 (join p021p120q1n5d8m6u1 (join p021p120q1n5d8m6u2 (join (full p021 p120 1 5 8) (join (full p021 p120 1 5 8) doneSum)))))
theorem p021p120q1n6d7m4u3 : value p021 p120 1 6 7 (.live [3] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u4_3 : value p021 p120 1 6 7 (.live [4, 3] 4) = 4695756 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join (dead p021 p120 1 7 6) (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n6d7m4u5_3 : value p021 p120 1 6 7 (.live [5, 3] 4) = 5770752 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q1n7d6m1u0 (join p021p120q1n7d6m1u1 (join p021p120q1n7d6m1u2 (join p021p120q1n7d6m1u3 (join p021p120q1n7d6m1u4 (join p021p120q1n7d6m1u5 (join (dead p021 p120 1 7 6) doneSum)))))))
theorem p021p120q1n5d8m6u3 : value p021 p120 1 5 8 (.live [3] 6) = 10466508 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p120q1n6d7m4u0 (join p021p120q1n6d7m4u1 (join p021p120q1n6d7m4u2 (join p021p120q1n6d7m4u3 (join p021p120q1n6d7m4u4_3 (join p021p120q1n6d7m4u5_3 doneSum))))))
theorem p021p120q1n4d9m3u3_1 : value p021 p120 1 4 9 (.live [3, 1] 3) = 112015488 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q1n5d8m6u0 (join p021p120q1n5d8m6u1 (join p021p120q1n5d8m6u2 (join p021p120q1n5d8m6u3 (join (full p021 p120 1 5 8) doneSum)))))
theorem p021p120q1n3d10m1u1 : value p021 p120 1 3 10 (.live [1] 1) = 784374708 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p120q1n4d9m3u0 (join p021p120q1n4d9m3u1 (join p021p120q1n4d9m3u2_1 (join p021p120q1n4d9m3u3_1 doneSum))))
theorem p021p120p120q1r10 : (dpRun 3 p021 p120 p120 10).2 = 784374708 := by
  exact high_end p021 p120 p120 10 (u := [1]) (by decide) (by decide +kernel) p021p120q1n3d10m1u1
theorem p021p120q0n4d9m3u0 : value p021 p120 0 4 9 (.live [0] 3) = 259459200 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) doneSum)))))
theorem p021p120q0n6d7m4u0 : value p021 p120 0 6 7 (.live [0] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n8d5m3u0 : value p021 p120 0 8 5 (.live [0] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u0 : value p021 p120 0 10 3 (.live [0] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u0 : value p021 p120 0 12 1 (.live [0] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u1_0 : value p021 p120 0 12 1 (.live [1, 0] 3) = 11 := by
  decide +kernel
theorem p021p120q0n12d1m3u2_0 : value p021 p120 0 12 1 (.live [2, 0] 3) = 10 := by
  decide +kernel
theorem p021p120q0n12d1m3u3_0 : value p021 p120 0 12 1 (.live [3, 0] 3) = 9 := by
  decide +kernel
theorem p021p120q0n12d1m3u4_0 : value p021 p120 0 12 1 (.live [4, 0] 3) = 8 := by
  decide +kernel
theorem p021p120q0n12d1m3u5_0 : value p021 p120 0 12 1 (.live [5, 0] 3) = 7 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_0 : value p021 p120 0 12 1 (.live [6, 0] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_0 : value p021 p120 0 12 1 (.live [7, 0] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_0 : value p021 p120 0 12 1 (.live [8, 0] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_0 : value p021 p120 0 12 1 (.live [9, 0] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_0 : value p021 p120 0 12 1 (.live [10, 0] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_0 : value p021 p120 0 12 1 (.live [11, 0] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u0 : value p021 p120 0 11 2 (.live [0] 1) = 79 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3), (.live [9, 0] 3), (.live [10, 0] 3), (.live [11, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1_0 (join p021p120q0n12d1m3u2_0 (join p021p120q0n12d1m3u3_0 (join p021p120q0n12d1m3u4_0 (join p021p120q0n12d1m3u5_0 (join p021p120q0n12d1m3u6_0 (join p021p120q0n12d1m3u7_0 (join p021p120q0n12d1m3u8_0 (join p021p120q0n12d1m3u9_0 (join p021p120q0n12d1m3u10_0 (join p021p120q0n12d1m3u11_0 doneSum))))))))))))
theorem p021p120q0n12d1m3u1 : value p021 p120 0 12 1 (.live [1] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u2_1 : value p021 p120 0 12 1 (.live [2, 1] 3) = 10 := by
  decide +kernel
theorem p021p120q0n12d1m3u3_1 : value p021 p120 0 12 1 (.live [3, 1] 3) = 9 := by
  decide +kernel
theorem p021p120q0n12d1m3u4_1 : value p021 p120 0 12 1 (.live [4, 1] 3) = 8 := by
  decide +kernel
theorem p021p120q0n12d1m3u5_1 : value p021 p120 0 12 1 (.live [5, 1] 3) = 7 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_1 : value p021 p120 0 12 1 (.live [6, 1] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_1 : value p021 p120 0 12 1 (.live [7, 1] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_1 : value p021 p120 0 12 1 (.live [8, 1] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_1 : value p021 p120 0 12 1 (.live [9, 1] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_1 : value p021 p120 0 12 1 (.live [10, 1] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_1 : value p021 p120 0 12 1 (.live [11, 1] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u1 : value p021 p120 0 11 2 (.live [1] 1) = 81 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3), (.live [9, 1] 3), (.live [10, 1] 3), (.live [11, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2_1 (join p021p120q0n12d1m3u3_1 (join p021p120q0n12d1m3u4_1 (join p021p120q0n12d1m3u5_1 (join p021p120q0n12d1m3u6_1 (join p021p120q0n12d1m3u7_1 (join p021p120q0n12d1m3u8_1 (join p021p120q0n12d1m3u9_1 (join p021p120q0n12d1m3u10_1 (join p021p120q0n12d1m3u11_1 doneSum))))))))))))
theorem p021p120q0n10d3m4u1_0 : value p021 p120 0 10 3 (.live [1, 0] 4) = 160 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u2 : value p021 p120 0 12 1 (.live [2] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u3_2 : value p021 p120 0 12 1 (.live [3, 2] 3) = 9 := by
  decide +kernel
theorem p021p120q0n12d1m3u4_2 : value p021 p120 0 12 1 (.live [4, 2] 3) = 8 := by
  decide +kernel
theorem p021p120q0n12d1m3u5_2 : value p021 p120 0 12 1 (.live [5, 2] 3) = 7 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_2 : value p021 p120 0 12 1 (.live [6, 2] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_2 : value p021 p120 0 12 1 (.live [7, 2] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_2 : value p021 p120 0 12 1 (.live [8, 2] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_2 : value p021 p120 0 12 1 (.live [9, 2] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_2 : value p021 p120 0 12 1 (.live [10, 2] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_2 : value p021 p120 0 12 1 (.live [11, 2] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u2 : value p021 p120 0 11 2 (.live [2] 1) = 84 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3), (.live [9, 2] 3), (.live [10, 2] 3), (.live [11, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3_2 (join p021p120q0n12d1m3u4_2 (join p021p120q0n12d1m3u5_2 (join p021p120q0n12d1m3u6_2 (join p021p120q0n12d1m3u7_2 (join p021p120q0n12d1m3u8_2 (join p021p120q0n12d1m3u9_2 (join p021p120q0n12d1m3u10_2 (join p021p120q0n12d1m3u11_2 doneSum))))))))))))
theorem p021p120q0n10d3m4u2_0 : value p021 p120 0 10 3 (.live [2, 0] 4) = 244 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u3 : value p021 p120 0 12 1 (.live [3] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u4_3 : value p021 p120 0 12 1 (.live [4, 3] 3) = 8 := by
  decide +kernel
theorem p021p120q0n12d1m3u5_3 : value p021 p120 0 12 1 (.live [5, 3] 3) = 7 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_3 : value p021 p120 0 12 1 (.live [6, 3] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_3 : value p021 p120 0 12 1 (.live [7, 3] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_3 : value p021 p120 0 12 1 (.live [8, 3] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_3 : value p021 p120 0 12 1 (.live [9, 3] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_3 : value p021 p120 0 12 1 (.live [10, 3] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_3 : value p021 p120 0 12 1 (.live [11, 3] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u3 : value p021 p120 0 11 2 (.live [3] 1) = 88 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3), (.live [9, 3] 3), (.live [10, 3] 3), (.live [11, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4_3 (join p021p120q0n12d1m3u5_3 (join p021p120q0n12d1m3u6_3 (join p021p120q0n12d1m3u7_3 (join p021p120q0n12d1m3u8_3 (join p021p120q0n12d1m3u9_3 (join p021p120q0n12d1m3u10_3 (join p021p120q0n12d1m3u11_3 doneSum))))))))))))
theorem p021p120q0n10d3m4u3_0 : value p021 p120 0 10 3 (.live [3, 0] 4) = 332 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u4 : value p021 p120 0 12 1 (.live [4] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u5_4 : value p021 p120 0 12 1 (.live [5, 4] 3) = 7 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_4 : value p021 p120 0 12 1 (.live [6, 4] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_4 : value p021 p120 0 12 1 (.live [7, 4] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_4 : value p021 p120 0 12 1 (.live [8, 4] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_4 : value p021 p120 0 12 1 (.live [9, 4] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_4 : value p021 p120 0 12 1 (.live [10, 4] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_4 : value p021 p120 0 12 1 (.live [11, 4] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u4 : value p021 p120 0 11 2 (.live [4] 1) = 93 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3), (.live [9, 4] 3), (.live [10, 4] 3), (.live [11, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5_4 (join p021p120q0n12d1m3u6_4 (join p021p120q0n12d1m3u7_4 (join p021p120q0n12d1m3u8_4 (join p021p120q0n12d1m3u9_4 (join p021p120q0n12d1m3u10_4 (join p021p120q0n12d1m3u11_4 doneSum))))))))))))
theorem p021p120q0n10d3m4u4_0 : value p021 p120 0 10 3 (.live [4, 0] 4) = 425 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u5 : value p021 p120 0 12 1 (.live [5] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u6_5 : value p021 p120 0 12 1 (.live [6, 5] 3) = 6 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_5 : value p021 p120 0 12 1 (.live [7, 5] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_5 : value p021 p120 0 12 1 (.live [8, 5] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_5 : value p021 p120 0 12 1 (.live [9, 5] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_5 : value p021 p120 0 12 1 (.live [10, 5] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_5 : value p021 p120 0 12 1 (.live [11, 5] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u5 : value p021 p120 0 11 2 (.live [5] 1) = 99 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3), (.live [9, 5] 3), (.live [10, 5] 3), (.live [11, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5 (join p021p120q0n12d1m3u6_5 (join p021p120q0n12d1m3u7_5 (join p021p120q0n12d1m3u8_5 (join p021p120q0n12d1m3u9_5 (join p021p120q0n12d1m3u10_5 (join p021p120q0n12d1m3u11_5 doneSum))))))))))))
theorem p021p120q0n10d3m4u5_0 : value p021 p120 0 10 3 (.live [5, 0] 4) = 524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u6 : value p021 p120 0 12 1 (.live [6] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u7_6 : value p021 p120 0 12 1 (.live [7, 6] 3) = 5 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_6 : value p021 p120 0 12 1 (.live [8, 6] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_6 : value p021 p120 0 12 1 (.live [9, 6] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_6 : value p021 p120 0 12 1 (.live [10, 6] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_6 : value p021 p120 0 12 1 (.live [11, 6] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u6 : value p021 p120 0 11 2 (.live [6] 1) = 106 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7, 6] 3), (.live [8, 6] 3), (.live [9, 6] 3), (.live [10, 6] 3), (.live [11, 6] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5 (join p021p120q0n12d1m3u6 (join p021p120q0n12d1m3u7_6 (join p021p120q0n12d1m3u8_6 (join p021p120q0n12d1m3u9_6 (join p021p120q0n12d1m3u10_6 (join p021p120q0n12d1m3u11_6 doneSum))))))))))))
theorem p021p120q0n10d3m4u6_0 : value p021 p120 0 10 3 (.live [6, 0] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u7 : value p021 p120 0 12 1 (.live [7] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u8_7 : value p021 p120 0 12 1 (.live [8, 7] 3) = 4 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_7 : value p021 p120 0 12 1 (.live [9, 7] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_7 : value p021 p120 0 12 1 (.live [10, 7] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_7 : value p021 p120 0 12 1 (.live [11, 7] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u7 : value p021 p120 0 11 2 (.live [7] 1) = 114 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3), (.live [8, 7] 3), (.live [9, 7] 3), (.live [10, 7] 3), (.live [11, 7] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5 (join p021p120q0n12d1m3u6 (join p021p120q0n12d1m3u7 (join p021p120q0n12d1m3u8_7 (join p021p120q0n12d1m3u9_7 (join p021p120q0n12d1m3u10_7 (join p021p120q0n12d1m3u11_7 doneSum))))))))))))
theorem p021p120q0n10d3m4u7_0 : value p021 p120 0 10 3 (.live [7, 0] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u8 : value p021 p120 0 12 1 (.live [8] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u9_8 : value p021 p120 0 12 1 (.live [9, 8] 3) = 3 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_8 : value p021 p120 0 12 1 (.live [10, 8] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_8 : value p021 p120 0 12 1 (.live [11, 8] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u8 : value p021 p120 0 11 2 (.live [8] 1) = 123 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3), (.live [8] 3), (.live [9, 8] 3), (.live [10, 8] 3), (.live [11, 8] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5 (join p021p120q0n12d1m3u6 (join p021p120q0n12d1m3u7 (join p021p120q0n12d1m3u8 (join p021p120q0n12d1m3u9_8 (join p021p120q0n12d1m3u10_8 (join p021p120q0n12d1m3u11_8 doneSum))))))))))))
theorem p021p120q0n10d3m4u8_0 : value p021 p120 0 10 3 (.live [8, 0] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n12d1m3u9 : value p021 p120 0 12 1 (.live [9] 3) = 13 := by
  decide +kernel
theorem p021p120q0n12d1m3u10_9 : value p021 p120 0 12 1 (.live [10, 9] 3) = 2 := by
  decide +kernel
theorem p021p120q0n12d1m3u11_9 : value p021 p120 0 12 1 (.live [11, 9] 3) = 1 := by
  decide +kernel
theorem p021p120q0n11d2m1u9 : value p021 p120 0 11 2 (.live [9] 1) = 133 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3), (.live [8] 3), (.live [9] 3), (.live [10, 9] 3), (.live [11, 9] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n12d1m3u0 (join p021p120q0n12d1m3u1 (join p021p120q0n12d1m3u2 (join p021p120q0n12d1m3u3 (join p021p120q0n12d1m3u4 (join p021p120q0n12d1m3u5 (join p021p120q0n12d1m3u6 (join p021p120q0n12d1m3u7 (join p021p120q0n12d1m3u8 (join p021p120q0n12d1m3u9 (join p021p120q0n12d1m3u10_9 (join p021p120q0n12d1m3u11_9 doneSum))))))))))))
theorem p021p120q0n10d3m4u9_0 : value p021 p120 0 10 3 (.live [9, 0] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u0 : value p021 p120 0 9 4 (.live [0] 6) = 4926 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4), (.live [8, 0] 4), (.live [9, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1_0 (join p021p120q0n10d3m4u2_0 (join p021p120q0n10d3m4u3_0 (join p021p120q0n10d3m4u4_0 (join p021p120q0n10d3m4u5_0 (join p021p120q0n10d3m4u6_0 (join p021p120q0n10d3m4u7_0 (join p021p120q0n10d3m4u8_0 (join p021p120q0n10d3m4u9_0 doneSum))))))))))
theorem p021p120q0n10d3m4u1 : value p021 p120 0 10 3 (.live [1] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u2_1 : value p021 p120 0 10 3 (.live [2, 1] 4) = 244 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u3_1 : value p021 p120 0 10 3 (.live [3, 1] 4) = 332 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u4_1 : value p021 p120 0 10 3 (.live [4, 1] 4) = 425 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u5_1 : value p021 p120 0 10 3 (.live [5, 1] 4) = 524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u6_1 : value p021 p120 0 10 3 (.live [6, 1] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u7_1 : value p021 p120 0 10 3 (.live [7, 1] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_1 : value p021 p120 0 10 3 (.live [8, 1] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_1 : value p021 p120 0 10 3 (.live [9, 1] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u1 : value p021 p120 0 9 4 (.live [1] 6) = 4766 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4), (.live [6, 1] 4), (.live [7, 1] 4), (.live [8, 1] 4), (.live [9, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2_1 (join p021p120q0n10d3m4u3_1 (join p021p120q0n10d3m4u4_1 (join p021p120q0n10d3m4u5_1 (join p021p120q0n10d3m4u6_1 (join p021p120q0n10d3m4u7_1 (join p021p120q0n10d3m4u8_1 (join p021p120q0n10d3m4u9_1 doneSum))))))))))
theorem p021p120q0n8d5m3u1_0 : value p021 p120 0 8 5 (.live [1, 0] 3) = 129812 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u2 : value p021 p120 0 10 3 (.live [2] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u3_2 : value p021 p120 0 10 3 (.live [3, 2] 4) = 332 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u4_2 : value p021 p120 0 10 3 (.live [4, 2] 4) = 425 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u5_2 : value p021 p120 0 10 3 (.live [5, 2] 4) = 524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u6_2 : value p021 p120 0 10 3 (.live [6, 2] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u7_2 : value p021 p120 0 10 3 (.live [7, 2] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_2 : value p021 p120 0 10 3 (.live [8, 2] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_2 : value p021 p120 0 10 3 (.live [9, 2] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u2 : value p021 p120 0 9 4 (.live [2] 6) = 4522 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4), (.live [8, 2] 4), (.live [9, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3_2 (join p021p120q0n10d3m4u4_2 (join p021p120q0n10d3m4u5_2 (join p021p120q0n10d3m4u6_2 (join p021p120q0n10d3m4u7_2 (join p021p120q0n10d3m4u8_2 (join p021p120q0n10d3m4u9_2 doneSum))))))))))
theorem p021p120q0n8d5m3u2_0 : value p021 p120 0 8 5 (.live [2, 0] 3) = 117174 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u3 : value p021 p120 0 10 3 (.live [3] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u4_3 : value p021 p120 0 10 3 (.live [4, 3] 4) = 425 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u5_3 : value p021 p120 0 10 3 (.live [5, 3] 4) = 524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u6_3 : value p021 p120 0 10 3 (.live [6, 3] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u7_3 : value p021 p120 0 10 3 (.live [7, 3] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_3 : value p021 p120 0 10 3 (.live [8, 3] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_3 : value p021 p120 0 10 3 (.live [9, 3] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u3 : value p021 p120 0 9 4 (.live [3] 6) = 4190 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4), (.live [8, 3] 4), (.live [9, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3 (join p021p120q0n10d3m4u4_3 (join p021p120q0n10d3m4u5_3 (join p021p120q0n10d3m4u6_3 (join p021p120q0n10d3m4u7_3 (join p021p120q0n10d3m4u8_3 (join p021p120q0n10d3m4u9_3 doneSum))))))))))
theorem p021p120q0n8d5m3u3_0 : value p021 p120 0 8 5 (.live [3, 0] 3) = 104204 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u4 : value p021 p120 0 10 3 (.live [4] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u5_4 : value p021 p120 0 10 3 (.live [5, 4] 4) = 524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u6_4 : value p021 p120 0 10 3 (.live [6, 4] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
end Races.Cert
