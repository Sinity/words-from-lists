import Races30.Numeric3Part21
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p201q1n5d4m6u2 : value p102 p201 1 5 4 (.live [2] 6) = 1080 := by
  refine node p102 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q1n6d3m4u0_3 (join p102p201q1n6d3m4u1_3 (join p102p201q1n6d3m4u2_3 (join p102p201q1n6d3m4u3 (join p102p201q1n6d3m4u4 (join p102p201q1n6d3m4u5 doneSum))))))
theorem p102p201q1n6d3m4u0_4 : value p102 p201 1 6 3 (.live [0, 4] 4) = 432 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u1 (join p102p201q1n7d2m1u2 (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u1_4 : value p102 p201 1 6 3 (.live [1, 4] 4) = 360 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u2 (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u2_4 : value p102 p201 1 6 3 (.live [2, 4] 4) = 288 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u3_4 : value p102 p201 1 6 3 (.live [3, 4] 4) = 216 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n5d4m6u3 : value p102 p201 1 5 4 (.live [3] 6) = 1296 := by
  refine node p102 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q1n6d3m4u0_4 (join p102p201q1n6d3m4u1_4 (join p102p201q1n6d3m4u2_4 (join p102p201q1n6d3m4u3_4 (join p102p201q1n6d3m4u4 (join p102p201q1n6d3m4u5 doneSum))))))
theorem p102p201q1n6d3m4u0_5 : value p102 p201 1 6 3 (.live [0, 5] 4) = 432 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u1 (join p102p201q1n7d2m1u2 (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u1_5 : value p102 p201 1 6 3 (.live [1, 5] 4) = 360 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u2 (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u2_5 : value p102 p201 1 6 3 (.live [2, 5] 4) = 288 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u3 (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u3_5 : value p102 p201 1 6 3 (.live [3, 5] 4) = 216 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u4 (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n6d3m4u4_5 : value p102 p201 1 6 3 (.live [4, 5] 4) = 144 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join (dead p102 p201 1 7 2) (join p102p201q1n7d2m1u5 (join p102p201q1n7d2m1u6 doneSum)))))))
theorem p102p201q1n5d4m6u4 : value p102 p201 1 5 4 (.live [4] 6) = 1440 := by
  refine node p102 p201 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q1n6d3m4u0_5 (join p102p201q1n6d3m4u1_5 (join p102p201q1n6d3m4u2_5 (join p102p201q1n6d3m4u3_5 (join p102p201q1n6d3m4u4_5 (join p102p201q1n6d3m4u5 doneSum))))))
theorem p102p201q1n4d5m3u0_3 : value p102 p201 1 4 5 (.live [0, 3] 3) = 7632 := by
  refine node p102 p201 (states := [.full, (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p201 1 5 4) (join p102p201q1n5d4m6u1 (join p102p201q1n5d4m6u2 (join p102p201q1n5d4m6u3 (join p102p201q1n5d4m6u4 doneSum)))))
theorem p102p201q1n4d5m3u1_3 : value p102 p201 1 4 5 (.live [1, 3] 3) = 9864 := by
  refine node p102 p201 (states := [.full, .full, (.live [2] 6), (.live [3] 6), (.live [4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join p102p201q1n5d4m6u2 (join p102p201q1n5d4m6u3 (join p102p201q1n5d4m6u4 doneSum)))))
theorem p102p201q1n4d5m3u2_3 : value p102 p201 1 4 5 (.live [2, 3] 3) = 11808 := by
  refine node p102 p201 (states := [.full, .full, .full, (.live [3] 6), (.live [4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join p102p201q1n5d4m6u3 (join p102p201q1n5d4m6u4 doneSum)))))
theorem p102p201q1n4d5m3u3 : value p102 p201 1 4 5 (.live [3] 3) = 15120 := by
  refine node p102 p201 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) (join (full p102 p201 1 5 4) doneSum)))))
theorem p102p201q1n3d6m1u2 : value p102 p201 1 3 6 (.live [2] 1) = 44424 := by
  refine node p102 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p102p201q1n4d5m3u0_3 (join p102p201q1n4d5m3u1_3 (join p102p201q1n4d5m3u2_3 (join p102p201q1n4d5m3u3 doneSum))))
theorem p102p201p201q1r6 : (dpRun 3 p102 p201 p201 6).2 = 44424 := by
  exact high_end p102 p201 p201 6 (u := [2]) (by decide) (by decide +kernel) p102p201q1n3d6m1u2
theorem p102p201q0n8d1m3u0_2 : value p102 p201 0 8 1 (.live [0, 2] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_2 : value p102 p201 0 8 1 (.live [1, 2] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2 : value p102 p201 0 8 1 (.live [2] 3) = 9 := by
  decide +kernel
theorem p102p201q0n8d1m3u3 : value p102 p201 0 8 1 (.live [3] 3) = 9 := by
  decide +kernel
theorem p102p201q0n8d1m3u4 : value p102 p201 0 8 1 (.live [4] 3) = 9 := by
  decide +kernel
theorem p102p201q0n8d1m3u5 : value p102 p201 0 8 1 (.live [5] 3) = 9 := by
  decide +kernel
theorem p102p201q0n8d1m3u6 : value p102 p201 0 8 1 (.live [6] 3) = 9 := by
  decide +kernel
theorem p102p201q0n8d1m3u7 : value p102 p201 0 8 1 (.live [7] 3) = 9 := by
  decide +kernel
theorem p102p201q0n7d2m1u1 : value p102 p201 0 7 2 (.live [1] 1) = 57 := by
  refine node p102 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_2 (join p102p201q0n8d1m3u1_2 (join p102p201q0n8d1m3u2 (join p102p201q0n8d1m3u3 (join p102p201q0n8d1m3u4 (join p102p201q0n8d1m3u5 (join p102p201q0n8d1m3u6 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n8d1m3u0_3 : value p102 p201 0 8 1 (.live [0, 3] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_3 : value p102 p201 0 8 1 (.live [1, 3] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2_3 : value p102 p201 0 8 1 (.live [2, 3] 3) = 3 := by
  decide +kernel
theorem p102p201q0n7d2m1u2 : value p102 p201 0 7 2 (.live [2] 1) = 51 := by
  refine node p102 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_3 (join p102p201q0n8d1m3u1_3 (join p102p201q0n8d1m3u2_3 (join p102p201q0n8d1m3u3 (join p102p201q0n8d1m3u4 (join p102p201q0n8d1m3u5 (join p102p201q0n8d1m3u6 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n8d1m3u0_4 : value p102 p201 0 8 1 (.live [0, 4] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_4 : value p102 p201 0 8 1 (.live [1, 4] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2_4 : value p102 p201 0 8 1 (.live [2, 4] 3) = 3 := by
  decide +kernel
theorem p102p201q0n8d1m3u3_4 : value p102 p201 0 8 1 (.live [3, 4] 3) = 4 := by
  decide +kernel
theorem p102p201q0n7d2m1u3 : value p102 p201 0 7 2 (.live [3] 1) = 46 := by
  refine node p102 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_4 (join p102p201q0n8d1m3u1_4 (join p102p201q0n8d1m3u2_4 (join p102p201q0n8d1m3u3_4 (join p102p201q0n8d1m3u4 (join p102p201q0n8d1m3u5 (join p102p201q0n8d1m3u6 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n8d1m3u0_5 : value p102 p201 0 8 1 (.live [0, 5] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_5 : value p102 p201 0 8 1 (.live [1, 5] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2_5 : value p102 p201 0 8 1 (.live [2, 5] 3) = 3 := by
  decide +kernel
theorem p102p201q0n8d1m3u3_5 : value p102 p201 0 8 1 (.live [3, 5] 3) = 4 := by
  decide +kernel
theorem p102p201q0n8d1m3u4_5 : value p102 p201 0 8 1 (.live [4, 5] 3) = 5 := by
  decide +kernel
theorem p102p201q0n7d2m1u4 : value p102 p201 0 7 2 (.live [4] 1) = 42 := by
  refine node p102 p201 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5] 3), (.live [6] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_5 (join p102p201q0n8d1m3u1_5 (join p102p201q0n8d1m3u2_5 (join p102p201q0n8d1m3u3_5 (join p102p201q0n8d1m3u4_5 (join p102p201q0n8d1m3u5 (join p102p201q0n8d1m3u6 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n8d1m3u0_6 : value p102 p201 0 8 1 (.live [0, 6] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_6 : value p102 p201 0 8 1 (.live [1, 6] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2_6 : value p102 p201 0 8 1 (.live [2, 6] 3) = 3 := by
  decide +kernel
theorem p102p201q0n8d1m3u3_6 : value p102 p201 0 8 1 (.live [3, 6] 3) = 4 := by
  decide +kernel
theorem p102p201q0n8d1m3u4_6 : value p102 p201 0 8 1 (.live [4, 6] 3) = 5 := by
  decide +kernel
theorem p102p201q0n8d1m3u5_6 : value p102 p201 0 8 1 (.live [5, 6] 3) = 6 := by
  decide +kernel
theorem p102p201q0n7d2m1u5 : value p102 p201 0 7 2 (.live [5] 1) = 39 := by
  refine node p102 p201 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_6 (join p102p201q0n8d1m3u1_6 (join p102p201q0n8d1m3u2_6 (join p102p201q0n8d1m3u3_6 (join p102p201q0n8d1m3u4_6 (join p102p201q0n8d1m3u5_6 (join p102p201q0n8d1m3u6 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n8d1m3u0_7 : value p102 p201 0 8 1 (.live [0, 7] 3) = 1 := by
  decide +kernel
theorem p102p201q0n8d1m3u1_7 : value p102 p201 0 8 1 (.live [1, 7] 3) = 2 := by
  decide +kernel
theorem p102p201q0n8d1m3u2_7 : value p102 p201 0 8 1 (.live [2, 7] 3) = 3 := by
  decide +kernel
theorem p102p201q0n8d1m3u3_7 : value p102 p201 0 8 1 (.live [3, 7] 3) = 4 := by
  decide +kernel
theorem p102p201q0n8d1m3u4_7 : value p102 p201 0 8 1 (.live [4, 7] 3) = 5 := by
  decide +kernel
theorem p102p201q0n8d1m3u5_7 : value p102 p201 0 8 1 (.live [5, 7] 3) = 6 := by
  decide +kernel
theorem p102p201q0n8d1m3u6_7 : value p102 p201 0 8 1 (.live [6, 7] 3) = 7 := by
  decide +kernel
theorem p102p201q0n7d2m1u6 : value p102 p201 0 7 2 (.live [6] 1) = 37 := by
  refine node p102 p201 (states := [(.live [0, 7] 3), (.live [1, 7] 3), (.live [2, 7] 3), (.live [3, 7] 3), (.live [4, 7] 3), (.live [5, 7] 3), (.live [6, 7] 3), (.live [7] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n8d1m3u0_7 (join p102p201q0n8d1m3u1_7 (join p102p201q0n8d1m3u2_7 (join p102p201q0n8d1m3u3_7 (join p102p201q0n8d1m3u4_7 (join p102p201q0n8d1m3u5_7 (join p102p201q0n8d1m3u6_7 (join p102p201q0n8d1m3u7 doneSum))))))))
theorem p102p201q0n6d3m4u0_2 : value p102 p201 0 6 3 (.live [0, 2] 4) = 272 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u1 (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u1_2 : value p102 p201 0 6 3 (.live [1, 2] 4) = 215 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u2 : value p102 p201 0 6 3 (.live [2] 4) = 0 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) doneSum)))))))
theorem p102p201q0n6d3m4u3 : value p102 p201 0 6 3 (.live [3] 4) = 0 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) doneSum)))))))
theorem p102p201q0n6d3m4u4 : value p102 p201 0 6 3 (.live [4] 4) = 0 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) doneSum)))))))
theorem p102p201q0n6d3m4u5 : value p102 p201 0 6 3 (.live [5] 4) = 0 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) doneSum)))))))
theorem p102p201q0n5d4m6u1 : value p102 p201 0 5 4 (.live [1] 6) = 487 := by
  refine node p102 p201 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q0n6d3m4u0_2 (join p102p201q0n6d3m4u1_2 (join p102p201q0n6d3m4u2 (join p102p201q0n6d3m4u3 (join p102p201q0n6d3m4u4 (join p102p201q0n6d3m4u5 doneSum))))))
theorem p102p201q0n6d3m4u0_3 : value p102 p201 0 6 3 (.live [0, 3] 4) = 272 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u1 (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u1_3 : value p102 p201 0 6 3 (.live [1, 3] 4) = 215 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u2_3 : value p102 p201 0 6 3 (.live [2, 3] 4) = 164 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n5d4m6u2 : value p102 p201 0 5 4 (.live [2] 6) = 651 := by
  refine node p102 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q0n6d3m4u0_3 (join p102p201q0n6d3m4u1_3 (join p102p201q0n6d3m4u2_3 (join p102p201q0n6d3m4u3 (join p102p201q0n6d3m4u4 (join p102p201q0n6d3m4u5 doneSum))))))
theorem p102p201q0n6d3m4u0_4 : value p102 p201 0 6 3 (.live [0, 4] 4) = 272 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u1 (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u1_4 : value p102 p201 0 6 3 (.live [1, 4] 4) = 215 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u2_4 : value p102 p201 0 6 3 (.live [2, 4] 4) = 164 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u3_4 : value p102 p201 0 6 3 (.live [3, 4] 4) = 118 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n5d4m6u3 : value p102 p201 0 5 4 (.live [3] 6) = 769 := by
  refine node p102 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q0n6d3m4u0_4 (join p102p201q0n6d3m4u1_4 (join p102p201q0n6d3m4u2_4 (join p102p201q0n6d3m4u3_4 (join p102p201q0n6d3m4u4 (join p102p201q0n6d3m4u5 doneSum))))))
theorem p102p201q0n6d3m4u0_5 : value p102 p201 0 6 3 (.live [0, 5] 4) = 272 := by
  refine node p102 p201 (states := [.dead, (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u1 (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u1_5 : value p102 p201 0 6 3 (.live [1, 5] 4) = 215 := by
  refine node p102 p201 (states := [.dead, .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u2 (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u2_5 : value p102 p201 0 6 3 (.live [2, 5] 4) = 164 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u3 (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u3_5 : value p102 p201 0 6 3 (.live [3, 5] 4) = 118 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, (.live [4] 1), (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u4 (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n6d3m4u4_5 : value p102 p201 0 6 3 (.live [4, 5] 4) = 76 := by
  refine node p102 p201 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5] 1), (.live [6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join (dead p102 p201 0 7 2) (join p102p201q0n7d2m1u5 (join p102p201q0n7d2m1u6 doneSum)))))))
theorem p102p201q0n5d4m6u4 : value p102 p201 0 5 4 (.live [4] 6) = 845 := by
  refine node p102 p201 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join p102p201q0n6d3m4u0_5 (join p102p201q0n6d3m4u1_5 (join p102p201q0n6d3m4u2_5 (join p102p201q0n6d3m4u3_5 (join p102p201q0n6d3m4u4_5 (join p102p201q0n6d3m4u5 doneSum))))))
theorem p102p201q0n4d5m3u0_2 : value p102 p201 0 4 5 (.live [0, 2] 3) = 5776 := by
  refine node p102 p201 (states := [.full, (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p201 0 5 4) (join p102p201q0n5d4m6u1 (join p102p201q0n5d4m6u2 (join p102p201q0n5d4m6u3 (join p102p201q0n5d4m6u4 doneSum)))))
theorem p102p201q0n4d5m3u1_2 : value p102 p201 0 4 5 (.live [1, 2] 3) = 8313 := by
  refine node p102 p201 (states := [.full, .full, (.live [2] 6), (.live [3] 6), (.live [4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join p102p201q0n5d4m6u2 (join p102p201q0n5d4m6u3 (join p102p201q0n5d4m6u4 doneSum)))))
theorem p102p201q0n4d5m3u2 : value p102 p201 0 4 5 (.live [2] 3) = 15120 := by
  refine node p102 p201 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) doneSum)))))
theorem p102p201q0n4d5m3u3 : value p102 p201 0 4 5 (.live [3] 3) = 15120 := by
  refine node p102 p201 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) (join (full p102 p201 0 5 4) doneSum)))))
theorem p102p201q0n3d6m1u1 : value p102 p201 0 3 6 (.live [1] 1) = 44329 := by
  refine node p102 p201 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3)]) (by decide +kernel) ?_
  exact (join p102p201q0n4d5m3u0_2 (join p102p201q0n4d5m3u1_2 (join p102p201q0n4d5m3u2 (join p102p201q0n4d5m3u3 doneSum))))
theorem p102p201p102q0r6 : (dpRun 3 p102 p201 p102 6).1 = 44329 := by
  exact low_end p102 p201 p102 6 (u := [1]) (by decide) (by decide +kernel) p102p201q0n3d6m1u1
theorem beatp102p201 :
    (dpRun 3 p102 p210 p102 7).2 * (dpRun 3 p102 p201 p201 6).2 <
    (dpRun 3 p102 p210 p210 7).1 * (dpRun 3 p102 p201 p102 6).1 := by
  exact strict p102p210p102q1r7 p102p201p201q1r6 p102p210p210q0r7 p102p201p102q0r6 (by decide)
#print axioms beatp102p201
end Races.Cert
