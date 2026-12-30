import Races30.History0321Part4
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p1032q0n9d2m11u1_5_2 : value p0321 p1032 0 9 2 (.live [1, 5, 2] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2_1 (join4 p0321p1032q0n10d1m7u3_1 (join4 p0321p1032q0n10d1m7u4_1 (join4 p0321p1032q0n10d1m7u5_1 (join4 p0321p1032q0n10d1m7u6_1 (join4 p0321p1032q0n10d1m7u7_1 (join4 p0321p1032q0n10d1m7u8_1 (join4 p0321p1032q0n10d1m7u9_1 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u5_4_1 : value p0321 p1032 0 9 2 (.live [5, 4, 1] 11) = 75 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 7), (.live [1, 6, 5] 7), (.live [2, 6, 5] 7), (.live [3, 6, 5] 7), (.live [4, 6, 5] 7), (.live [5] 7), (.live [6, 5, 4] 7), (.live [7, 5, 4] 7), (.live [8, 5, 4] 7), (.live [9, 5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_6_5 (join4 p0321p1032q0n10d1m7u1_6_5 (join4 p0321p1032q0n10d1m7u2_6_5 (join4 p0321p1032q0n10d1m7u3_6_5 (join4 p0321p1032q0n10d1m7u4_6_5 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6_5_4 (join4 p0321p1032q0n10d1m7u7_5_4 (join4 p0321p1032q0n10d1m7u8_5_4 (join4 p0321p1032q0n10d1m7u9_5_4 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u6_4_1 : value p0321 p1032 0 9 2 (.live [6, 4, 1] 11) = 80 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 5] 7), (.live [1, 7, 5] 7), (.live [2, 7, 5] 7), (.live [3, 7, 5] 7), (.live [4, 7, 5] 7), (.live [5] 7), (.live [6] 7), (.live [7, 6, 4] 7), (.live [8, 6, 4] 7), (.live [9, 6, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_7_5 (join4 p0321p1032q0n10d1m7u1_7_5 (join4 p0321p1032q0n10d1m7u2_7_5 (join4 p0321p1032q0n10d1m7u3_7_5 (join4 p0321p1032q0n10d1m7u4_7_5 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7_6_4 (join4 p0321p1032q0n10d1m7u8_6_4 (join4 p0321p1032q0n10d1m7u9_6_4 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u7_4_1 : value p0321 p1032 0 9 2 (.live [7, 4, 1] 11) = 85 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 5] 7), (.live [1, 8, 5] 7), (.live [2, 8, 5] 7), (.live [3, 8, 5] 7), (.live [4, 8, 5] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8, 7, 4] 7), (.live [9, 7, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_8_5 (join4 p0321p1032q0n10d1m7u1_8_5 (join4 p0321p1032q0n10d1m7u2_8_5 (join4 p0321p1032q0n10d1m7u3_8_5 (join4 p0321p1032q0n10d1m7u4_8_5 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8_7_4 (join4 p0321p1032q0n10d1m7u9_7_4 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u8_4_1 : value p0321 p1032 0 9 2 (.live [8, 4, 1] 11) = 90 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 5] 7), (.live [1, 9, 5] 7), (.live [2, 9, 5] 7), (.live [3, 9, 5] 7), (.live [4, 9, 5] 7), (.live [5] 7), (.live [6] 7), (.live [7] 7), (.live [8] 7), (.live [9, 8, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_9_5 (join4 p0321p1032q0n10d1m7u1_9_5 (join4 p0321p1032q0n10d1m7u2_9_5 (join4 p0321p1032q0n10d1m7u3_9_5 (join4 p0321p1032q0n10d1m7u4_9_5 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8 (join4 p0321p1032q0n10d1m7u9_8_4 doneSum4))))))))))
theorem p0321p1032q0n8d3m13u4_1 : value p0321 p1032 0 8 3 (.live [4, 1] 13) = 880 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 11), (.live [1, 5, 2] 11), (.live [2] 11), (.live [3] 11), (.live [4] 11), (.live [5, 4, 1] 11), (.live [6, 4, 1] 11), (.live [7, 4, 1] 11), (.live [8, 4, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m11u0_5_2 (join4 p0321p1032q0n9d2m11u1_5_2 (join4 p0321p1032q0n9d2m11u2 (join4 p0321p1032q0n9d2m11u3 (join4 p0321p1032q0n9d2m11u4 (join4 p0321p1032q0n9d2m11u5_4_1 (join4 p0321p1032q0n9d2m11u6_4_1 (join4 p0321p1032q0n9d2m11u7_4_1 (join4 p0321p1032q0n9d2m11u8_4_1 doneSum4)))))))))
theorem p0321p1032q0n7d4m14u1_5_4 : value p0321 p1032 0 7 4 (.live [1, 5, 4] 14) = 2651 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1] 12), (.live [2, 1] 13), (.live [3, 1] 13), (.live [4, 1] 13), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0 (join4 p0321p1032q0n8d3m12u1 (join4 p0321p1032q0n8d3m13u2_1 (join4 p0321p1032q0n8d3m13u3_1 (join4 p0321p1032q0n8d3m13u4_1 (join4 p0321p1032q0n8d3m12u5_1 (join4 p0321p1032q0n8d3m12u6_1 (join4 p0321p1032q0n8d3m12u7_1 doneSum4))))))))
theorem p0321p1032q0n6d5m7u4_3_1 : value p0321 p1032 0 6 5 (.live [4, 3, 1] 7) = 45815 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 4] 14), (.live [1, 5, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m14u0_5_4 (join4 p0321p1032q0n7d4m14u1_5_4 (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n7d4m14u0_6_4 : value p0321 p1032 0 7 4 (.live [0, 6, 4] 14) = 3564 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 13), (.live [2, 0] 13), (.live [3, 0] 13), (.live [4, 0] 13), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0 (join4 p0321p1032q0n8d3m13u1_0 (join4 p0321p1032q0n8d3m13u2_0 (join4 p0321p1032q0n8d3m13u3_0 (join4 p0321p1032q0n8d3m13u4_0 (join4 p0321p1032q0n8d3m12u5_0 (join4 p0321p1032q0n8d3m12u6_0 (join4 p0321p1032q0n8d3m12u7_0 doneSum4))))))))
theorem p0321p1032q0n7d4m14u1_6_4 : value p0321 p1032 0 7 4 (.live [1, 6, 4] 14) = 2651 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1] 12), (.live [2, 1] 13), (.live [3, 1] 13), (.live [4, 1] 13), (.live [5, 1] 12), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0 (join4 p0321p1032q0n8d3m12u1 (join4 p0321p1032q0n8d3m13u2_1 (join4 p0321p1032q0n8d3m13u3_1 (join4 p0321p1032q0n8d3m13u4_1 (join4 p0321p1032q0n8d3m12u5_1 (join4 p0321p1032q0n8d3m12u6_1 (join4 p0321p1032q0n8d3m12u7_1 doneSum4))))))))
theorem p0321p1032q0n6d5m7u5_3_1 : value p0321 p1032 0 6 5 (.live [5, 3, 1] 7) = 45815 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 4] 14), (.live [1, 6, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m14u0_6_4 (join4 p0321p1032q0n7d4m14u1_6_4 (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n5d6m3u3_1_0 : value p0321 p1032 0 5 6 (.live [3, 1, 0] 3) = 250030 := by
  refine node p0321 p1032 (states := [(.live [0, 4, 2] 6), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n6d5m6u0_4_2 (join4 p0321p1032q0n6d5m7u1_4_2 (join4 p0321p1032q0n6d5m7u2 (join4 p0321p1032q0n6d5m7u3 (join4 p0321p1032q0n6d5m7u4_3_1 (join4 p0321p1032q0n6d5m7u5_3_1 doneSum4))))))
theorem p0321p1032q0n6d5m6u0_5_2 : value p0321 p1032 0 6 5 (.live [0, 5, 2] 6) = 0 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m12u0 (join4 p0321p1032q0n7d4m12u1_0 (join4 p0321p1032q0n7d4m12u2_0 (join4 p0321p1032q0n7d4m12u3_0 (join4 p0321p1032q0n7d4m12u4_0 (join4 p0321p1032q0n7d4m12u5_0 (join4 p0321p1032q0n7d4m12u6_0 doneSum4)))))))
theorem p0321p1032q0n6d5m7u1_5_2 : value p0321 p1032 0 6 5 (.live [1, 5, 2] 7) = 47520 := by
  refine node p0321 p1032 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 p0321p1032q0n7d4m14u2_1 (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n6d5m7u4 : value p0321 p1032 0 6 5 (.live [4] 7) = 55440 := by
  refine node p0321 p1032 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n9d2m11u0_6_1 : value p0321 p1032 0 9 2 (.live [0, 6, 1] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1_0 (join4 p0321p1032q0n10d1m7u2_0 (join4 p0321p1032q0n10d1m7u3_0 (join4 p0321p1032q0n10d1m7u4_0 (join4 p0321p1032q0n10d1m7u5_0 (join4 p0321p1032q0n10d1m7u6_0 (join4 p0321p1032q0n10d1m7u7_0 (join4 p0321p1032q0n10d1m7u8_0 (join4 p0321p1032q0n10d1m7u9_0 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u6_5 : value p0321 p1032 0 10 1 (.live [6, 5] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_5 : value p0321 p1032 0 10 1 (.live [7, 5] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_5 : value p0321 p1032 0 10 1 (.live [8, 5] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_5 : value p0321 p1032 0 10 1 (.live [9, 5] 7) = 11 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u5 : value p0321 p1032 0 9 2 (.live [5] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2 (join4 p0321p1032q0n10d1m7u3 (join4 p0321p1032q0n10d1m7u4 (join4 p0321p1032q0n10d1m7u5 (join4 p0321p1032q0n10d1m7u6_5 (join4 p0321p1032q0n10d1m7u7_5 (join4 p0321p1032q0n10d1m7u8_5 (join4 p0321p1032q0n10d1m7u9_5 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_7_6 : value p0321 p1032 0 10 1 (.live [0, 7, 6] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u1_7_6 : value p0321 p1032 0 10 1 (.live [1, 7, 6] 7) = 6 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u2_7_6 : value p0321 p1032 0 10 1 (.live [2, 7, 6] 7) = 7 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u3_7_6 : value p0321 p1032 0 10 1 (.live [3, 7, 6] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u4_7_6 : value p0321 p1032 0 10 1 (.live [4, 7, 6] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_7_6 : value p0321 p1032 0 10 1 (.live [5, 7, 6] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u7_6_5 : value p0321 p1032 0 10 1 (.live [7, 6, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_6_5 : value p0321 p1032 0 10 1 (.live [8, 6, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_6_5 : value p0321 p1032 0 10 1 (.live [9, 6, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u6_5_0 : value p0321 p1032 0 9 2 (.live [6, 5, 0] 11) = 71 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 7), (.live [1, 7, 6] 7), (.live [2, 7, 6] 7), (.live [3, 7, 6] 7), (.live [4, 7, 6] 7), (.live [5, 7, 6] 7), (.live [6] 7), (.live [7, 6, 5] 7), (.live [8, 6, 5] 7), (.live [9, 6, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_7_6 (join4 p0321p1032q0n10d1m7u1_7_6 (join4 p0321p1032q0n10d1m7u2_7_6 (join4 p0321p1032q0n10d1m7u3_7_6 (join4 p0321p1032q0n10d1m7u4_7_6 (join4 p0321p1032q0n10d1m7u5_7_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7_6_5 (join4 p0321p1032q0n10d1m7u8_6_5 (join4 p0321p1032q0n10d1m7u9_6_5 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_8_6 : value p0321 p1032 0 10 1 (.live [0, 8, 6] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u1_8_6 : value p0321 p1032 0 10 1 (.live [1, 8, 6] 7) = 6 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u2_8_6 : value p0321 p1032 0 10 1 (.live [2, 8, 6] 7) = 7 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u3_8_6 : value p0321 p1032 0 10 1 (.live [3, 8, 6] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u4_8_6 : value p0321 p1032 0 10 1 (.live [4, 8, 6] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_8_6 : value p0321 p1032 0 10 1 (.live [5, 8, 6] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u8_7_5 : value p0321 p1032 0 10 1 (.live [8, 7, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_7_5 : value p0321 p1032 0 10 1 (.live [9, 7, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u7_5_0 : value p0321 p1032 0 9 2 (.live [7, 5, 0] 11) = 77 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 6] 7), (.live [1, 8, 6] 7), (.live [2, 8, 6] 7), (.live [3, 8, 6] 7), (.live [4, 8, 6] 7), (.live [5, 8, 6] 7), (.live [6] 7), (.live [7] 7), (.live [8, 7, 5] 7), (.live [9, 7, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_8_6 (join4 p0321p1032q0n10d1m7u1_8_6 (join4 p0321p1032q0n10d1m7u2_8_6 (join4 p0321p1032q0n10d1m7u3_8_6 (join4 p0321p1032q0n10d1m7u4_8_6 (join4 p0321p1032q0n10d1m7u5_8_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8_7_5 (join4 p0321p1032q0n10d1m7u9_7_5 doneSum4))))))))))
theorem p0321p1032q0n10d1m7u0_9_6 : value p0321 p1032 0 10 1 (.live [0, 9, 6] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u1_9_6 : value p0321 p1032 0 10 1 (.live [1, 9, 6] 7) = 6 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u2_9_6 : value p0321 p1032 0 10 1 (.live [2, 9, 6] 7) = 7 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u3_9_6 : value p0321 p1032 0 10 1 (.live [3, 9, 6] 7) = 8 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u4_9_6 : value p0321 p1032 0 10 1 (.live [4, 9, 6] 7) = 9 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u5_9_6 : value p0321 p1032 0 10 1 (.live [5, 9, 6] 7) = 10 := by
  decide +kernel
theorem p0321p1032q0n10d1m7u9_8_5 : value p0321 p1032 0 10 1 (.live [9, 8, 5] 7) = 5 := by
  decide +kernel
theorem p0321p1032q0n9d2m11u8_5_0 : value p0321 p1032 0 9 2 (.live [8, 5, 0] 11) = 83 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 6] 7), (.live [1, 9, 6] 7), (.live [2, 9, 6] 7), (.live [3, 9, 6] 7), (.live [4, 9, 6] 7), (.live [5, 9, 6] 7), (.live [6] 7), (.live [7] 7), (.live [8] 7), (.live [9, 8, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_9_6 (join4 p0321p1032q0n10d1m7u1_9_6 (join4 p0321p1032q0n10d1m7u2_9_6 (join4 p0321p1032q0n10d1m7u3_9_6 (join4 p0321p1032q0n10d1m7u4_9_6 (join4 p0321p1032q0n10d1m7u5_9_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8 (join4 p0321p1032q0n10d1m7u9_8_5 doneSum4))))))))))
theorem p0321p1032q0n8d3m13u5_0 : value p0321 p1032 0 8 3 (.live [5, 0] 13) = 891 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 1] 11), (.live [1] 11), (.live [2] 11), (.live [3] 11), (.live [4] 11), (.live [5] 11), (.live [6, 5, 0] 11), (.live [7, 5, 0] 11), (.live [8, 5, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m11u0_6_1 (join4 p0321p1032q0n9d2m11u1 (join4 p0321p1032q0n9d2m11u2 (join4 p0321p1032q0n9d2m11u3 (join4 p0321p1032q0n9d2m11u4 (join4 p0321p1032q0n9d2m11u5 (join4 p0321p1032q0n9d2m11u6_5_0 (join4 p0321p1032q0n9d2m11u7_5_0 (join4 p0321p1032q0n9d2m11u8_5_0 doneSum4)))))))))
theorem p0321p1032q0n7d4m14u0_6_5 : value p0321 p1032 0 7 4 (.live [0, 6, 5] 14) = 4455 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1, 0] 13), (.live [2, 0] 13), (.live [3, 0] 13), (.live [4, 0] 13), (.live [5, 0] 13), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0 (join4 p0321p1032q0n8d3m13u1_0 (join4 p0321p1032q0n8d3m13u2_0 (join4 p0321p1032q0n8d3m13u3_0 (join4 p0321p1032q0n8d3m13u4_0 (join4 p0321p1032q0n8d3m13u5_0 (join4 p0321p1032q0n8d3m12u6_0 (join4 p0321p1032q0n8d3m12u7_0 doneSum4))))))))
theorem p0321p1032q0n9d2m11u0_6_2 : value p0321 p1032 0 9 2 (.live [0, 6, 2] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1_0 (join4 p0321p1032q0n10d1m7u2_0 (join4 p0321p1032q0n10d1m7u3_0 (join4 p0321p1032q0n10d1m7u4_0 (join4 p0321p1032q0n10d1m7u5_0 (join4 p0321p1032q0n10d1m7u6_0 (join4 p0321p1032q0n10d1m7u7_0 (join4 p0321p1032q0n10d1m7u8_0 (join4 p0321p1032q0n10d1m7u9_0 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u1_6_2 : value p0321 p1032 0 9 2 (.live [1, 6, 2] 11) = 110 := by
  refine node p0321 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0 (join4 p0321p1032q0n10d1m7u1 (join4 p0321p1032q0n10d1m7u2_1 (join4 p0321p1032q0n10d1m7u3_1 (join4 p0321p1032q0n10d1m7u4_1 (join4 p0321p1032q0n10d1m7u5_1 (join4 p0321p1032q0n10d1m7u6_1 (join4 p0321p1032q0n10d1m7u7_1 (join4 p0321p1032q0n10d1m7u8_1 (join4 p0321p1032q0n10d1m7u9_1 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u6_5_1 : value p0321 p1032 0 9 2 (.live [6, 5, 1] 11) = 71 := by
  refine node p0321 p1032 (states := [(.live [0, 7, 6] 7), (.live [1, 7, 6] 7), (.live [2, 7, 6] 7), (.live [3, 7, 6] 7), (.live [4, 7, 6] 7), (.live [5, 7, 6] 7), (.live [6] 7), (.live [7, 6, 5] 7), (.live [8, 6, 5] 7), (.live [9, 6, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_7_6 (join4 p0321p1032q0n10d1m7u1_7_6 (join4 p0321p1032q0n10d1m7u2_7_6 (join4 p0321p1032q0n10d1m7u3_7_6 (join4 p0321p1032q0n10d1m7u4_7_6 (join4 p0321p1032q0n10d1m7u5_7_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7_6_5 (join4 p0321p1032q0n10d1m7u8_6_5 (join4 p0321p1032q0n10d1m7u9_6_5 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u7_5_1 : value p0321 p1032 0 9 2 (.live [7, 5, 1] 11) = 77 := by
  refine node p0321 p1032 (states := [(.live [0, 8, 6] 7), (.live [1, 8, 6] 7), (.live [2, 8, 6] 7), (.live [3, 8, 6] 7), (.live [4, 8, 6] 7), (.live [5, 8, 6] 7), (.live [6] 7), (.live [7] 7), (.live [8, 7, 5] 7), (.live [9, 7, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_8_6 (join4 p0321p1032q0n10d1m7u1_8_6 (join4 p0321p1032q0n10d1m7u2_8_6 (join4 p0321p1032q0n10d1m7u3_8_6 (join4 p0321p1032q0n10d1m7u4_8_6 (join4 p0321p1032q0n10d1m7u5_8_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8_7_5 (join4 p0321p1032q0n10d1m7u9_7_5 doneSum4))))))))))
theorem p0321p1032q0n9d2m11u8_5_1 : value p0321 p1032 0 9 2 (.live [8, 5, 1] 11) = 83 := by
  refine node p0321 p1032 (states := [(.live [0, 9, 6] 7), (.live [1, 9, 6] 7), (.live [2, 9, 6] 7), (.live [3, 9, 6] 7), (.live [4, 9, 6] 7), (.live [5, 9, 6] 7), (.live [6] 7), (.live [7] 7), (.live [8] 7), (.live [9, 8, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n10d1m7u0_9_6 (join4 p0321p1032q0n10d1m7u1_9_6 (join4 p0321p1032q0n10d1m7u2_9_6 (join4 p0321p1032q0n10d1m7u3_9_6 (join4 p0321p1032q0n10d1m7u4_9_6 (join4 p0321p1032q0n10d1m7u5_9_6 (join4 p0321p1032q0n10d1m7u6 (join4 p0321p1032q0n10d1m7u7 (join4 p0321p1032q0n10d1m7u8 (join4 p0321p1032q0n10d1m7u9_8_5 doneSum4))))))))))
theorem p0321p1032q0n8d3m13u5_1 : value p0321 p1032 0 8 3 (.live [5, 1] 13) = 891 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 2] 11), (.live [1, 6, 2] 11), (.live [2] 11), (.live [3] 11), (.live [4] 11), (.live [5] 11), (.live [6, 5, 1] 11), (.live [7, 5, 1] 11), (.live [8, 5, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n9d2m11u0_6_2 (join4 p0321p1032q0n9d2m11u1_6_2 (join4 p0321p1032q0n9d2m11u2 (join4 p0321p1032q0n9d2m11u3 (join4 p0321p1032q0n9d2m11u4 (join4 p0321p1032q0n9d2m11u5 (join4 p0321p1032q0n9d2m11u6_5_1 (join4 p0321p1032q0n9d2m11u7_5_1 (join4 p0321p1032q0n9d2m11u8_5_1 doneSum4)))))))))
theorem p0321p1032q0n7d4m14u1_6_5 : value p0321 p1032 0 7 4 (.live [1, 6, 5] 14) = 3542 := by
  refine node p0321 p1032 (states := [(.live [0] 12), (.live [1] 12), (.live [2, 1] 13), (.live [3, 1] 13), (.live [4, 1] 13), (.live [5, 1] 13), (.live [6, 1] 12), (.live [7, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n8d3m12u0 (join4 p0321p1032q0n8d3m12u1 (join4 p0321p1032q0n8d3m13u2_1 (join4 p0321p1032q0n8d3m13u3_1 (join4 p0321p1032q0n8d3m13u4_1 (join4 p0321p1032q0n8d3m13u5_1 (join4 p0321p1032q0n8d3m12u6_1 (join4 p0321p1032q0n8d3m12u7_1 doneSum4))))))))
theorem p0321p1032q0n6d5m7u5_4_1 : value p0321 p1032 0 6 5 (.live [5, 4, 1] 7) = 47597 := by
  refine node p0321 p1032 (states := [(.live [0, 6, 5] 14), (.live [1, 6, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n7d4m14u0_6_5 (join4 p0321p1032q0n7d4m14u1_6_5 (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) (join4 (full p0321 p1032 0 7 4) doneSum4)))))))
theorem p0321p1032q0n5d6m3u4_1_0 : value p0321 p1032 0 5 6 (.live [4, 1, 0] 3) = 261437 := by
  refine node p0321 p1032 (states := [(.live [0, 5, 2] 6), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n6d5m6u0_5_2 (join4 p0321p1032q0n6d5m7u1_5_2 (join4 p0321p1032q0n6d5m7u2 (join4 p0321p1032q0n6d5m7u3 (join4 p0321p1032q0n6d5m7u4 (join4 p0321p1032q0n6d5m7u5_4_1 doneSum4))))))
theorem p0321p1032q0n4d7m1u1_0 : value p0321 p1032 0 4 7 (.live [1, 0] 1) = 1362001 := by
  refine node p0321 p1032 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1, 0] 3), (.live [3, 1, 0] 3), (.live [4, 1, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p1032q0n5d6m3u0_2_1 (join4 p0321p1032q0n5d6m3u1 (join4 p0321p1032q0n5d6m3u2_1_0 (join4 p0321p1032q0n5d6m3u3_1_0 (join4 p0321p1032q0n5d6m3u4_1_0 doneSum4)))))
theorem p0321p1032p1032q0r7 : (dpRun 4 p0321 p1032 p1032 7).1 = 1362001 := by
  exact low_end p0321 p1032 p1032 7 (u := [1, 0]) (by decide) (by decide +kernel) p0321p1032q0n4d7m1u1_0
theorem p0321p0132q0n5d5m2u0 : value p0321 p0132 0 5 5 (.live [0] 2) = 0 :=
  forced_value p0321 p0132 0 5 5 2 [0] (by decide +kernel)
theorem p0321p0132q0n7d3m14u0 : value p0321 p0132 0 7 3 (.live [0] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0] (by decide +kernel)
theorem p0321p0132q0n6d4m7u0_2_1 : value p0321 p0132 0 6 4 (.live [0, 2, 1] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n6d4m7u1 : value p0321 p0132 0 6 4 (.live [1] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_3_2 : value p0321 p0132 0 7 3 (.live [0, 3, 2] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 3, 2] (by decide +kernel)
theorem p0321p0132q0n6d4m7u2_1_0 : value p0321 p0132 0 6 4 (.live [2, 1, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 3, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_3_2 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_4_2 : value p0321 p0132 0 7 3 (.live [0, 4, 2] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 4, 2] (by decide +kernel)
theorem p0321p0132q0n6d4m7u3_1_0 : value p0321 p0132 0 6 4 (.live [3, 1, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 4, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_4_2 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_5_2 : value p0321 p0132 0 7 3 (.live [0, 5, 2] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 5, 2] (by decide +kernel)
theorem p0321p0132q0n6d4m7u4_1_0 : value p0321 p0132 0 6 4 (.live [4, 1, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 5, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_5_2 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_6_2 : value p0321 p0132 0 7 3 (.live [0, 6, 2] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 6, 2] (by decide +kernel)
theorem p0321p0132q0n6d4m7u5_1_0 : value p0321 p0132 0 6 4 (.live [5, 1, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 6, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_6_2 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n5d5m3u1_0 : value p0321 p0132 0 5 5 (.live [1, 0] 3) = 26640 := by
  refine node p0321 p0132 (states := [(.live [0, 2, 1] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n6d4m7u0_2_1 (join4 p0321p0132q0n6d4m7u1 (join4 p0321p0132q0n6d4m7u2_1_0 (join4 p0321p0132q0n6d4m7u3_1_0 (join4 p0321p0132q0n6d4m7u4_1_0 (join4 p0321p0132q0n6d4m7u5_1_0 doneSum4))))))
theorem p0321p0132q0n6d4m7u0_3_1 : value p0321 p0132 0 6 4 (.live [0, 3, 1] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n6d4m7u2 : value p0321 p0132 0 6 4 (.live [2] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_4_3 : value p0321 p0132 0 7 3 (.live [0, 4, 3] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 4, 3] (by decide +kernel)
theorem p0321p0132q0n6d4m7u3_2_0 : value p0321 p0132 0 6 4 (.live [3, 2, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 4, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_4_3 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_5_3 : value p0321 p0132 0 7 3 (.live [0, 5, 3] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 5, 3] (by decide +kernel)
theorem p0321p0132q0n6d4m7u4_2_0 : value p0321 p0132 0 6 4 (.live [4, 2, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 5, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_5_3 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_6_3 : value p0321 p0132 0 7 3 (.live [0, 6, 3] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 6, 3] (by decide +kernel)
theorem p0321p0132q0n6d4m7u5_2_0 : value p0321 p0132 0 6 4 (.live [5, 2, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 6, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_6_3 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n5d5m3u2_0 : value p0321 p0132 0 5 5 (.live [2, 0] 3) = 27360 := by
  refine node p0321 p0132 (states := [(.live [0, 3, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n6d4m7u0_3_1 (join4 p0321p0132q0n6d4m7u1 (join4 p0321p0132q0n6d4m7u2 (join4 p0321p0132q0n6d4m7u3_2_0 (join4 p0321p0132q0n6d4m7u4_2_0 (join4 p0321p0132q0n6d4m7u5_2_0 doneSum4))))))
theorem p0321p0132q0n6d4m7u0_4_1 : value p0321 p0132 0 6 4 (.live [0, 4, 1] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n6d4m7u3 : value p0321 p0132 0 6 4 (.live [3] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_5_4 : value p0321 p0132 0 7 3 (.live [0, 5, 4] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 5, 4] (by decide +kernel)
theorem p0321p0132q0n6d4m7u4_3_0 : value p0321 p0132 0 6 4 (.live [4, 3, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 5, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_5_4 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_6_4 : value p0321 p0132 0 7 3 (.live [0, 6, 4] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 6, 4] (by decide +kernel)
theorem p0321p0132q0n6d4m7u5_3_0 : value p0321 p0132 0 6 4 (.live [5, 3, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 6, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_6_4 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n5d5m3u3_0 : value p0321 p0132 0 5 5 (.live [3, 0] 3) = 28080 := by
  refine node p0321 p0132 (states := [(.live [0, 4, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n6d4m7u0_4_1 (join4 p0321p0132q0n6d4m7u1 (join4 p0321p0132q0n6d4m7u2 (join4 p0321p0132q0n6d4m7u3 (join4 p0321p0132q0n6d4m7u4_3_0 (join4 p0321p0132q0n6d4m7u5_3_0 doneSum4))))))
theorem p0321p0132q0n6d4m7u0_5_1 : value p0321 p0132 0 6 4 (.live [0, 5, 1] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n6d4m7u4 : value p0321 p0132 0 6 4 (.live [4] 7) = 5040 := by
  refine node p0321 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n7d3m14u0_6_5 : value p0321 p0132 0 7 3 (.live [0, 6, 5] 14) = 0 :=
  forced_value p0321 p0132 0 7 3 14 [0, 6, 5] (by decide +kernel)
theorem p0321p0132q0n6d4m7u5_4_0 : value p0321 p0132 0 6 4 (.live [5, 4, 0] 7) = 4320 := by
  refine node p0321 p0132 (states := [(.live [0, 6, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n7d3m14u0_6_5 (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) (join4 (full p0321 p0132 0 7 3) doneSum4)))))))
theorem p0321p0132q0n5d5m3u4_0 : value p0321 p0132 0 5 5 (.live [4, 0] 3) = 28800 := by
  refine node p0321 p0132 (states := [(.live [0, 5, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n6d4m7u0_5_1 (join4 p0321p0132q0n6d4m7u1 (join4 p0321p0132q0n6d4m7u2 (join4 p0321p0132q0n6d4m7u3 (join4 p0321p0132q0n6d4m7u4 (join4 p0321p0132q0n6d4m7u5_4_0 doneSum4))))))
theorem p0321p0132q0n4d6m1u0_3_2 : value p0321 p0132 0 4 6 (.live [0, 3, 2] 1) = 110880 := by
  refine node p0321 p0132 (states := [(.live [0] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p0132q0n5d5m2u0 (join4 p0321p0132q0n5d5m3u1_0 (join4 p0321p0132q0n5d5m3u2_0 (join4 p0321p0132q0n5d5m3u3_0 (join4 p0321p0132q0n5d5m3u4_0 doneSum4)))))
theorem p0321p0132p0321q0r6 : (dpRun 4 p0321 p0132 p0321 6).1 = 110880 := by
  exact low_end p0321 p0132 p0321 6 (u := [0, 3, 2]) (by decide) (by decide +kernel) p0321p0132q0n4d6m1u0_3_2
theorem beatp0321p0132 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p0132 p0132 6).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p0132 p0321 6).1 := by
  exact strict p0321p1032p0321q1r7 p0321p0132p0132q1r6 p0321p1032p1032q0r7 p0321p0132p0321q0r6 (by decide)
theorem p0321p0213q1n4d3m1u0_2 : value p0321 p0213 1 4 3 (.live [0, 2] 1) = 210 :=
  forced_value p0321 p0213 1 4 3 1 [0, 2] (by decide +kernel)
theorem p0321p0213p0213q1r3 : (dpRun 4 p0321 p0213 p0213 3).2 = 210 := by
  exact high_end p0321 p0213 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p0321p0213q1n4d3m1u0_2
theorem p0321p0213q0n6d1m7u0_1 : value p0321 p0213 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u1_0_2 : value p0321 p0213 0 6 1 (.live [1, 0, 2] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u2_0 : value p0321 p0213 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u3_0 : value p0321 p0213 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u4_0 : value p0321 p0213 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u5_0 : value p0321 p0213 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n5d2m3u0_1 : value p0321 p0213 0 5 2 (.live [0, 1] 3) = 41 := by
  refine node p0321 p0213 (states := [(.live [0, 1] 7), (.live [1, 0, 2] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n6d1m7u0_1 (join4 p0321p0213q0n6d1m7u1_0_2 (join4 p0321p0213q0n6d1m7u2_0 (join4 p0321p0213q0n6d1m7u3_0 (join4 p0321p0213q0n6d1m7u4_0 (join4 p0321p0213q0n6d1m7u5_0 doneSum4))))))
theorem p0321p0213q0n6d1m6u0_2 : value p0321 p0213 0 6 1 (.live [0, 2] 6) = 0 :=
  forced_value p0321 p0213 0 6 1 6 [0, 2] (by decide +kernel)
theorem p0321p0213q0n6d1m7u1_2 : value p0321 p0213 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u2_1_0 : value p0321 p0213 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u3_1_0 : value p0321 p0213 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u4_1_0 : value p0321 p0213 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u5_1_0 : value p0321 p0213 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n5d2m3u1_0_4 : value p0321 p0213 0 5 2 (.live [1, 0, 4] 3) = 31 := by
  refine node p0321 p0213 (states := [(.live [0, 2] 6), (.live [1, 2] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n6d1m6u0_2 (join4 p0321p0213q0n6d1m7u1_2 (join4 p0321p0213q0n6d1m7u2_1_0 (join4 p0321p0213q0n6d1m7u3_1_0 (join4 p0321p0213q0n6d1m7u4_1_0 (join4 p0321p0213q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p0213q0n6d1m6u0_3 : value p0321 p0213 0 6 1 (.live [0, 3] 6) = 0 :=
  forced_value p0321 p0213 0 6 1 6 [0, 3] (by decide +kernel)
theorem p0321p0213q0n6d1m7u1_3 : value p0321 p0213 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u2_3 : value p0321 p0213 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u3_2_0 : value p0321 p0213 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u4_2_0 : value p0321 p0213 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u5_2_0 : value p0321 p0213 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n5d2m3u2_0_4 : value p0321 p0213 0 5 2 (.live [2, 0, 4] 3) = 32 := by
  refine node p0321 p0213 (states := [(.live [0, 3] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n6d1m6u0_3 (join4 p0321p0213q0n6d1m7u1_3 (join4 p0321p0213q0n6d1m7u2_3 (join4 p0321p0213q0n6d1m7u3_2_0 (join4 p0321p0213q0n6d1m7u4_2_0 (join4 p0321p0213q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p0213q0n6d1m6u0_4 : value p0321 p0213 0 6 1 (.live [0, 4] 6) = 0 :=
  forced_value p0321 p0213 0 6 1 6 [0, 4] (by decide +kernel)
theorem p0321p0213q0n6d1m7u1_4 : value p0321 p0213 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u2_4 : value p0321 p0213 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u3_4 : value p0321 p0213 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u4_3_0 : value p0321 p0213 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u5_3_0 : value p0321 p0213 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n5d2m3u3_0_4 : value p0321 p0213 0 5 2 (.live [3, 0, 4] 3) = 33 := by
  refine node p0321 p0213 (states := [(.live [0, 4] 6), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n6d1m6u0_4 (join4 p0321p0213q0n6d1m7u1_4 (join4 p0321p0213q0n6d1m7u2_4 (join4 p0321p0213q0n6d1m7u3_4 (join4 p0321p0213q0n6d1m7u4_3_0 (join4 p0321p0213q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p0213q0n6d1m7u0_5 : value p0321 p0213 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u1_5 : value p0321 p0213 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u2_5 : value p0321 p0213 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u3_5 : value p0321 p0213 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u4_5 : value p0321 p0213 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0321p0213q0n6d1m7u5_4_0 : value p0321 p0213 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p0213q0n5d2m3u4_0 : value p0321 p0213 0 5 2 (.live [4, 0] 3) = 41 := by
  refine node p0321 p0213 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n6d1m7u0_5 (join4 p0321p0213q0n6d1m7u1_5 (join4 p0321p0213q0n6d1m7u2_5 (join4 p0321p0213q0n6d1m7u3_5 (join4 p0321p0213q0n6d1m7u4_5 (join4 p0321p0213q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p0213q0n4d3m1u0_3 : value p0321 p0213 0 4 3 (.live [0, 3] 1) = 178 := by
  refine node p0321 p0213 (states := [(.live [0, 1] 3), (.live [1, 0, 4] 3), (.live [2, 0, 4] 3), (.live [3, 0, 4] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p0213q0n5d2m3u0_1 (join4 p0321p0213q0n5d2m3u1_0_4 (join4 p0321p0213q0n5d2m3u2_0_4 (join4 p0321p0213q0n5d2m3u3_0_4 (join4 p0321p0213q0n5d2m3u4_0 doneSum4)))))
theorem p0321p0213p0321q0r3 : (dpRun 4 p0321 p0213 p0321 3).1 = 178 := by
  exact low_end p0321 p0213 p0321 3 (u := [0, 3]) (by decide) (by decide +kernel) p0321p0213q0n4d3m1u0_3
theorem beatp0321p0213 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p0213 p0213 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p0213 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p0213p0213q1r3 p0321p1032p1032q0r7 p0321p0213p0321q0r3 (by decide)
theorem p0321p1203q1n6d3m7u0_1 : value p0321 p1203 1 6 3 (.live [0, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [0, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u1_0_3 : value p0321 p1203 1 6 3 (.live [1, 0, 3] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [1, 0, 3] (by decide +kernel)
theorem p0321p1203q1n6d3m7u2_0_3 : value p0321 p1203 1 6 3 (.live [2, 0, 3] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [2, 0, 3] (by decide +kernel)
theorem p0321p1203q1n6d3m7u3_0 : value p0321 p1203 1 6 3 (.live [3, 0] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [3, 0] (by decide +kernel)
theorem p0321p1203q1n6d3m7u4_0 : value p0321 p1203 1 6 3 (.live [4, 0] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [4, 0] (by decide +kernel)
theorem p0321p1203q1n6d3m7u5_0 : value p0321 p1203 1 6 3 (.live [5, 0] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [5, 0] (by decide +kernel)
theorem p0321p1203q1n5d4m3u0_2 : value p0321 p1203 1 5 4 (.live [0, 2] 3) = 3024 := by
  refine node p0321 p1203 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n6d3m7u0_1 (join4 p0321p1203q1n6d3m7u1_0_3 (join4 p0321p1203q1n6d3m7u2_0_3 (join4 p0321p1203q1n6d3m7u3_0 (join4 p0321p1203q1n6d3m7u4_0 (join4 p0321p1203q1n6d3m7u5_0 doneSum4))))))
theorem p0321p1203q1n6d3m7u0_2 : value p0321 p1203 1 6 3 (.live [0, 2] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [0, 2] (by decide +kernel)
theorem p0321p1203q1n6d3m7u1_2 : value p0321 p1203 1 6 3 (.live [1, 2] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [1, 2] (by decide +kernel)
theorem p0321p1203q1n6d3m7u2_1_3 : value p0321 p1203 1 6 3 (.live [2, 1, 3] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [2, 1, 3] (by decide +kernel)
theorem p0321p1203q1n6d3m7u3_1 : value p0321 p1203 1 6 3 (.live [3, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [3, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u4_1 : value p0321 p1203 1 6 3 (.live [4, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [4, 1] (by decide +kernel)
theorem p0321p1203q1n6d3m7u5_1 : value p0321 p1203 1 6 3 (.live [5, 1] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [5, 1] (by decide +kernel)
theorem p0321p1203q1n5d4m3u1_2 : value p0321 p1203 1 5 4 (.live [1, 2] 3) = 3024 := by
  refine node p0321 p1203 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p1203q1n6d3m7u0_2 (join4 p0321p1203q1n6d3m7u1_2 (join4 p0321p1203q1n6d3m7u2_1_3 (join4 p0321p1203q1n6d3m7u3_1 (join4 p0321p1203q1n6d3m7u4_1 (join4 p0321p1203q1n6d3m7u5_1 doneSum4))))))
theorem p0321p1203q1n6d3m7u0_3 : value p0321 p1203 1 6 3 (.live [0, 3] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [0, 3] (by decide +kernel)
theorem p0321p1203q1n6d3m7u1_3 : value p0321 p1203 1 6 3 (.live [1, 3] 7) = 504 :=
  forced_value p0321 p1203 1 6 3 7 [1, 3] (by decide +kernel)
theorem p0321p1203q1n8d1m8u0_1 : value p0321 p1203 1 8 1 (.live [0, 1] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u1_0_4 : value p0321 p1203 1 8 1 (.live [1, 0, 4] 8) = 1 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u2_0_4 : value p0321 p1203 1 8 1 (.live [2, 0, 4] 8) = 2 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u3_0_4 : value p0321 p1203 1 8 1 (.live [3, 0, 4] 8) = 3 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u4_0 : value p0321 p1203 1 8 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0321p1203q1n8d1m8u5_0 : value p0321 p1203 1 8 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
end Races.Cert
