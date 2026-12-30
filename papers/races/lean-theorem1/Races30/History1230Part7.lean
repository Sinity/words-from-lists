import Races30.History1230Part6
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p0123q0n10d1m7u5_8_4 : value p1230 p0123 0 10 1 (.live [5, 8, 4] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_8_4 : value p1230 p0123 0 10 1 (.live [6, 8, 4] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_8_4 : value p1230 p0123 0 10 1 (.live [7, 8, 4] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u7_4 : value p1230 p0123 0 9 2 (.live [7, 4] 3) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8, 4] 7), (.live [6, 8, 4] 7), (.live [7, 8, 4] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8 (join4 p1230p0123q0n10d1m7u3_8 (join4 p1230p0123q0n10d1m7u4_8 (join4 p1230p0123q0n10d1m7u5_8_4 (join4 p1230p0123q0n10d1m7u6_8_4 (join4 p1230p0123q0n10d1m7u7_8_4 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u4_9 : value p1230 p0123 0 10 1 (.live [4, 9] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_9_4 : value p1230 p0123 0 10 1 (.live [5, 9, 4] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_9_4 : value p1230 p0123 0 10 1 (.live [6, 9, 4] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_9_4 : value p1230 p0123 0 10 1 (.live [7, 9, 4] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_9_4 : value p1230 p0123 0 10 1 (.live [8, 9, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u8_4 : value p1230 p0123 0 9 2 (.live [8, 4] 3) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9, 4] 7), (.live [6, 9, 4] 7), (.live [7, 9, 4] 7), (.live [8, 9, 4] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9 (join4 p1230p0123q0n10d1m7u3_9 (join4 p1230p0123q0n10d1m7u4_9 (join4 p1230p0123q0n10d1m7u5_9_4 (join4 p1230p0123q0n10d1m7u6_9_4 (join4 p1230p0123q0n10d1m7u7_9_4 (join4 p1230p0123q0n10d1m7u8_9_4 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m1u4_5_6 : value p1230 p0123 0 8 3 (.live [4, 5, 6] 1) = 420 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 2), (.live [1, 5, 6] 2), (.live [2, 5, 6] 2), (.live [3, 5, 6] 2), (.live [4, 5, 6] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_5_6 (join4 p1230p0123q0n9d2m2u1_5_6 (join4 p1230p0123q0n9d2m2u2_5_6 (join4 p1230p0123q0n9d2m2u3_5_6 (join4 p1230p0123q0n9d2m2u4_5_6 (join4 p1230p0123q0n9d2m3u5_4 (join4 p1230p0123q0n9d2m3u6_4 (join4 p1230p0123q0n9d2m3u7_4 (join4 p1230p0123q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u4_5_0 : value p1230 p0123 0 7 4 (.live [4, 5, 0] 8) = 2225 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 5, 6] 1), (.live [2, 5, 6] 1), (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_5_6 (join4 p1230p0123q0n8d3m1u2_5_6 (join4 p1230p0123q0n8d3m1u3_5_6 (join4 p1230p0123q0n8d3m1u4_5_6 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u5_4 : value p1230 p0123 0 7 4 (.live [5, 4] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u6_4 : value p1230 p0123 0 7 4 (.live [6, 4] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u4_0 : value p1230 p0123 0 6 5 (.live [4, 0] 4) = 6006 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 8), (.live [1, 5, 0] 8), (.live [2, 5, 0] 8), (.live [3, 5, 0] 8), (.live [4, 5, 0] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_5 (join4 p1230p0123q0n7d4m8u1_5_0 (join4 p1230p0123q0n7d4m8u2_5_0 (join4 p1230p0123q0n7d4m8u3_5_0 (join4 p1230p0123q0n7d4m8u4_5_0 (join4 p1230p0123q0n7d4m8u5_4 (join4 p1230p0123q0n7d4m8u6_4 doneSum4)))))))
theorem p1230p0123q0n7d4m8u0_6 : value p1230 p0123 0 7 4 (.live [0, 6] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n8d3m1u1_2_7 : value p1230 p0123 0 8 3 (.live [1, 2, 7] 1) = 686 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 2), (.live [1, 2, 3] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_2_3 (join4 p1230p0123q0n9d2m2u1_2_3 (join4 p1230p0123q0n9d2m3u2_1 (join4 p1230p0123q0n9d2m3u3_1 (join4 p1230p0123q0n9d2m3u4_1 (join4 p1230p0123q0n9d2m3u5_1 (join4 p1230p0123q0n9d2m3u6_1 (join4 p1230p0123q0n9d2m3u7_1 (join4 p1230p0123q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u1_6_0 : value p1230 p0123 0 7 4 (.live [1, 6, 0] 8) = 686 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 2, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_2_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n8d3m1u1_3_7 : value p1230 p0123 0 8 3 (.live [1, 3, 7] 1) = 686 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 2), (.live [1, 2, 4] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_2_4 (join4 p1230p0123q0n9d2m2u1_2_4 (join4 p1230p0123q0n9d2m3u2_1 (join4 p1230p0123q0n9d2m3u3_1 (join4 p1230p0123q0n9d2m3u4_1 (join4 p1230p0123q0n9d2m3u5_1 (join4 p1230p0123q0n9d2m3u6_1 (join4 p1230p0123q0n9d2m3u7_1 (join4 p1230p0123q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u2_3_7 : value p1230 p0123 0 8 3 (.live [2, 3, 7] 1) = 604 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 2), (.live [1, 3, 4] 2), (.live [2, 3, 4] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_3_4 (join4 p1230p0123q0n9d2m2u1_3_4 (join4 p1230p0123q0n9d2m2u2_3_4 (join4 p1230p0123q0n9d2m3u3_2 (join4 p1230p0123q0n9d2m3u4_2 (join4 p1230p0123q0n9d2m3u5_2 (join4 p1230p0123q0n9d2m3u6_2 (join4 p1230p0123q0n9d2m3u7_2 (join4 p1230p0123q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u2_6_0 : value p1230 p0123 0 7 4 (.live [2, 6, 0] 8) = 1290 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 3, 7] 1), (.live [2, 3, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_3_7 (join4 p1230p0123q0n8d3m1u2_3_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n8d3m1u1_4_7 : value p1230 p0123 0 8 3 (.live [1, 4, 7] 1) = 686 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 2), (.live [1, 2, 5] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_2_5 (join4 p1230p0123q0n9d2m2u1_2_5 (join4 p1230p0123q0n9d2m3u2_1 (join4 p1230p0123q0n9d2m3u3_1 (join4 p1230p0123q0n9d2m3u4_1 (join4 p1230p0123q0n9d2m3u5_1 (join4 p1230p0123q0n9d2m3u6_1 (join4 p1230p0123q0n9d2m3u7_1 (join4 p1230p0123q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u2_4_7 : value p1230 p0123 0 8 3 (.live [2, 4, 7] 1) = 604 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 2), (.live [1, 3, 5] 2), (.live [2, 3, 5] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_3_5 (join4 p1230p0123q0n9d2m2u1_3_5 (join4 p1230p0123q0n9d2m2u2_3_5 (join4 p1230p0123q0n9d2m3u3_2 (join4 p1230p0123q0n9d2m3u4_2 (join4 p1230p0123q0n9d2m3u5_2 (join4 p1230p0123q0n9d2m3u6_2 (join4 p1230p0123q0n9d2m3u7_2 (join4 p1230p0123q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u3_4_7 : value p1230 p0123 0 8 3 (.live [3, 4, 7] 1) = 515 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 2), (.live [1, 4, 5] 2), (.live [2, 4, 5] 2), (.live [3, 4, 5] 2), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_4_5 (join4 p1230p0123q0n9d2m2u1_4_5 (join4 p1230p0123q0n9d2m2u2_4_5 (join4 p1230p0123q0n9d2m2u3_4_5 (join4 p1230p0123q0n9d2m3u4_3 (join4 p1230p0123q0n9d2m3u5_3 (join4 p1230p0123q0n9d2m3u6_3 (join4 p1230p0123q0n9d2m3u7_3 (join4 p1230p0123q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u3_6_0 : value p1230 p0123 0 7 4 (.live [3, 6, 0] 8) = 1805 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 4, 7] 1), (.live [2, 4, 7] 1), (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_4_7 (join4 p1230p0123q0n8d3m1u2_4_7 (join4 p1230p0123q0n8d3m1u3_4_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n8d3m1u1_5_7 : value p1230 p0123 0 8 3 (.live [1, 5, 7] 1) = 686 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 6] 2), (.live [1, 2, 6] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_2_6 (join4 p1230p0123q0n9d2m2u1_2_6 (join4 p1230p0123q0n9d2m3u2_1 (join4 p1230p0123q0n9d2m3u3_1 (join4 p1230p0123q0n9d2m3u4_1 (join4 p1230p0123q0n9d2m3u5_1 (join4 p1230p0123q0n9d2m3u6_1 (join4 p1230p0123q0n9d2m3u7_1 (join4 p1230p0123q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u2_5_7 : value p1230 p0123 0 8 3 (.live [2, 5, 7] 1) = 604 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 6] 2), (.live [1, 3, 6] 2), (.live [2, 3, 6] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_3_6 (join4 p1230p0123q0n9d2m2u1_3_6 (join4 p1230p0123q0n9d2m2u2_3_6 (join4 p1230p0123q0n9d2m3u3_2 (join4 p1230p0123q0n9d2m3u4_2 (join4 p1230p0123q0n9d2m3u5_2 (join4 p1230p0123q0n9d2m3u6_2 (join4 p1230p0123q0n9d2m3u7_2 (join4 p1230p0123q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u3_5_7 : value p1230 p0123 0 8 3 (.live [3, 5, 7] 1) = 515 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 6] 2), (.live [1, 4, 6] 2), (.live [2, 4, 6] 2), (.live [3, 4, 6] 2), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_4_6 (join4 p1230p0123q0n9d2m2u1_4_6 (join4 p1230p0123q0n9d2m2u2_4_6 (join4 p1230p0123q0n9d2m2u3_4_6 (join4 p1230p0123q0n9d2m3u4_3 (join4 p1230p0123q0n9d2m3u5_3 (join4 p1230p0123q0n9d2m3u6_3 (join4 p1230p0123q0n9d2m3u7_3 (join4 p1230p0123q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p0123q0n8d3m1u4_5_7 : value p1230 p0123 0 8 3 (.live [4, 5, 7] 1) = 420 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 2), (.live [1, 5, 6] 2), (.live [2, 5, 6] 2), (.live [3, 5, 6] 2), (.live [4, 5, 6] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_5_6 (join4 p1230p0123q0n9d2m2u1_5_6 (join4 p1230p0123q0n9d2m2u2_5_6 (join4 p1230p0123q0n9d2m2u3_5_6 (join4 p1230p0123q0n9d2m2u4_5_6 (join4 p1230p0123q0n9d2m3u5_4 (join4 p1230p0123q0n9d2m3u6_4 (join4 p1230p0123q0n9d2m3u7_4 (join4 p1230p0123q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u4_6_0 : value p1230 p0123 0 7 4 (.live [4, 6, 0] 8) = 2225 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 5, 7] 1), (.live [2, 5, 7] 1), (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_5_7 (join4 p1230p0123q0n8d3m1u2_5_7 (join4 p1230p0123q0n8d3m1u3_5_7 (join4 p1230p0123q0n8d3m1u4_5_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n9d2m2u0_2_7 : value p1230 p0123 0 9 2 (.live [0, 2, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 2, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_2_7 : value p1230 p0123 0 9 2 (.live [1, 2, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 2, 7] (by decide +kernel)
theorem p1230p0123q0n8d3m1u1_6_7 : value p1230 p0123 0 8 3 (.live [1, 6, 7] 1) = 686 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 7] 2), (.live [1, 2, 7] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_2_7 (join4 p1230p0123q0n9d2m2u1_2_7 (join4 p1230p0123q0n9d2m3u2_1 (join4 p1230p0123q0n9d2m3u3_1 (join4 p1230p0123q0n9d2m3u4_1 (join4 p1230p0123q0n9d2m3u5_1 (join4 p1230p0123q0n9d2m3u6_1 (join4 p1230p0123q0n9d2m3u7_1 (join4 p1230p0123q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p0123q0n9d2m2u0_3_7 : value p1230 p0123 0 9 2 (.live [0, 3, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 3, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_3_7 : value p1230 p0123 0 9 2 (.live [1, 3, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 3, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u2_3_7 : value p1230 p0123 0 9 2 (.live [2, 3, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [2, 3, 7] (by decide +kernel)
theorem p1230p0123q0n8d3m1u2_6_7 : value p1230 p0123 0 8 3 (.live [2, 6, 7] 1) = 604 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 7] 2), (.live [1, 3, 7] 2), (.live [2, 3, 7] 2), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3), (.live [8, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_3_7 (join4 p1230p0123q0n9d2m2u1_3_7 (join4 p1230p0123q0n9d2m2u2_3_7 (join4 p1230p0123q0n9d2m3u3_2 (join4 p1230p0123q0n9d2m3u4_2 (join4 p1230p0123q0n9d2m3u5_2 (join4 p1230p0123q0n9d2m3u6_2 (join4 p1230p0123q0n9d2m3u7_2 (join4 p1230p0123q0n9d2m3u8_2 doneSum4)))))))))
theorem p1230p0123q0n9d2m2u0_4_7 : value p1230 p0123 0 9 2 (.live [0, 4, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 4, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_4_7 : value p1230 p0123 0 9 2 (.live [1, 4, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 4, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u2_4_7 : value p1230 p0123 0 9 2 (.live [2, 4, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [2, 4, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u3_4_7 : value p1230 p0123 0 9 2 (.live [3, 4, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [3, 4, 7] (by decide +kernel)
theorem p1230p0123q0n8d3m1u3_6_7 : value p1230 p0123 0 8 3 (.live [3, 6, 7] 1) = 515 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 7] 2), (.live [1, 4, 7] 2), (.live [2, 4, 7] 2), (.live [3, 4, 7] 2), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3), (.live [8, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_4_7 (join4 p1230p0123q0n9d2m2u1_4_7 (join4 p1230p0123q0n9d2m2u2_4_7 (join4 p1230p0123q0n9d2m2u3_4_7 (join4 p1230p0123q0n9d2m3u4_3 (join4 p1230p0123q0n9d2m3u5_3 (join4 p1230p0123q0n9d2m3u6_3 (join4 p1230p0123q0n9d2m3u7_3 (join4 p1230p0123q0n9d2m3u8_3 doneSum4)))))))))
theorem p1230p0123q0n9d2m2u0_5_7 : value p1230 p0123 0 9 2 (.live [0, 5, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 5, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_5_7 : value p1230 p0123 0 9 2 (.live [1, 5, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 5, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u2_5_7 : value p1230 p0123 0 9 2 (.live [2, 5, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [2, 5, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u3_5_7 : value p1230 p0123 0 9 2 (.live [3, 5, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [3, 5, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u4_5_7 : value p1230 p0123 0 9 2 (.live [4, 5, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [4, 5, 7] (by decide +kernel)
theorem p1230p0123q0n8d3m1u4_6_7 : value p1230 p0123 0 8 3 (.live [4, 6, 7] 1) = 420 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 7] 2), (.live [1, 5, 7] 2), (.live [2, 5, 7] 2), (.live [3, 5, 7] 2), (.live [4, 5, 7] 2), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3), (.live [8, 4] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_5_7 (join4 p1230p0123q0n9d2m2u1_5_7 (join4 p1230p0123q0n9d2m2u2_5_7 (join4 p1230p0123q0n9d2m2u3_5_7 (join4 p1230p0123q0n9d2m2u4_5_7 (join4 p1230p0123q0n9d2m3u5_4 (join4 p1230p0123q0n9d2m3u6_4 (join4 p1230p0123q0n9d2m3u7_4 (join4 p1230p0123q0n9d2m3u8_4 doneSum4)))))))))
theorem p1230p0123q0n9d2m2u0_6_7 : value p1230 p0123 0 9 2 (.live [0, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 6, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_6_7 : value p1230 p0123 0 9 2 (.live [1, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 6, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u2_6_7 : value p1230 p0123 0 9 2 (.live [2, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [2, 6, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u3_6_7 : value p1230 p0123 0 9 2 (.live [3, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [3, 6, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u4_6_7 : value p1230 p0123 0 9 2 (.live [4, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [4, 6, 7] (by decide +kernel)
theorem p1230p0123q0n9d2m2u5_6_7 : value p1230 p0123 0 9 2 (.live [5, 6, 7] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [5, 6, 7] (by decide +kernel)
theorem p1230p0123q0n10d1m7u5_7 : value p1230 p0123 0 10 1 (.live [5, 7] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_7_5 : value p1230 p0123 0 10 1 (.live [6, 7, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u6_5 : value p1230 p0123 0 9 2 (.live [6, 5] 3) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7, 5] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7 (join4 p1230p0123q0n10d1m7u2_7 (join4 p1230p0123q0n10d1m7u3_7 (join4 p1230p0123q0n10d1m7u4_7 (join4 p1230p0123q0n10d1m7u5_7 (join4 p1230p0123q0n10d1m7u6_7_5 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u5_8 : value p1230 p0123 0 10 1 (.live [5, 8] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_8_5 : value p1230 p0123 0 10 1 (.live [6, 8, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_8_5 : value p1230 p0123 0 10 1 (.live [7, 8, 5] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u7_5 : value p1230 p0123 0 9 2 (.live [7, 5] 3) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8, 5] 7), (.live [7, 8, 5] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8 (join4 p1230p0123q0n10d1m7u3_8 (join4 p1230p0123q0n10d1m7u4_8 (join4 p1230p0123q0n10d1m7u5_8 (join4 p1230p0123q0n10d1m7u6_8_5 (join4 p1230p0123q0n10d1m7u7_8_5 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u5_9 : value p1230 p0123 0 10 1 (.live [5, 9] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_9_5 : value p1230 p0123 0 10 1 (.live [6, 9, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_9_5 : value p1230 p0123 0 10 1 (.live [7, 9, 5] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_9_5 : value p1230 p0123 0 10 1 (.live [8, 9, 5] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u8_5 : value p1230 p0123 0 9 2 (.live [8, 5] 3) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9, 5] 7), (.live [7, 9, 5] 7), (.live [8, 9, 5] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9 (join4 p1230p0123q0n10d1m7u3_9 (join4 p1230p0123q0n10d1m7u4_9 (join4 p1230p0123q0n10d1m7u5_9 (join4 p1230p0123q0n10d1m7u6_9_5 (join4 p1230p0123q0n10d1m7u7_9_5 (join4 p1230p0123q0n10d1m7u8_9_5 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m1u5_6_7 : value p1230 p0123 0 8 3 (.live [5, 6, 7] 1) = 320 := by
  refine node p1230 p0123 (states := [(.live [0, 6, 7] 2), (.live [1, 6, 7] 2), (.live [2, 6, 7] 2), (.live [3, 6, 7] 2), (.live [4, 6, 7] 2), (.live [5, 6, 7] 2), (.live [6, 5] 3), (.live [7, 5] 3), (.live [8, 5] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_6_7 (join4 p1230p0123q0n9d2m2u1_6_7 (join4 p1230p0123q0n9d2m2u2_6_7 (join4 p1230p0123q0n9d2m2u3_6_7 (join4 p1230p0123q0n9d2m2u4_6_7 (join4 p1230p0123q0n9d2m2u5_6_7 (join4 p1230p0123q0n9d2m3u6_5 (join4 p1230p0123q0n9d2m3u7_5 (join4 p1230p0123q0n9d2m3u8_5 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u5_6_0 : value p1230 p0123 0 7 4 (.live [5, 6, 0] 8) = 2545 := by
  refine node p1230 p0123 (states := [.dead, (.live [1, 6, 7] 1), (.live [2, 6, 7] 1), (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u1_6_7 (join4 p1230p0123q0n8d3m1u2_6_7 (join4 p1230p0123q0n8d3m1u3_6_7 (join4 p1230p0123q0n8d3m1u4_6_7 (join4 p1230p0123q0n8d3m1u5_6_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u6_5 : value p1230 p0123 0 7 4 (.live [6, 5] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u5_0 : value p1230 p0123 0 6 5 (.live [5, 0] 4) = 8551 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 8), (.live [1, 6, 0] 8), (.live [2, 6, 0] 8), (.live [3, 6, 0] 8), (.live [4, 6, 0] 8), (.live [5, 6, 0] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_6 (join4 p1230p0123q0n7d4m8u1_6_0 (join4 p1230p0123q0n7d4m8u2_6_0 (join4 p1230p0123q0n7d4m8u3_6_0 (join4 p1230p0123q0n7d4m8u4_6_0 (join4 p1230p0123q0n7d4m8u5_6_0 (join4 p1230p0123q0n7d4m8u6_5 doneSum4)))))))
theorem p1230p0123q0n5d6m2u0_2_3 : value p1230 p0123 0 5 6 (.live [0, 2, 3] 2) = 21760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n6d5m4u0_1_3 (join4 p1230p0123q0n6d5m4u1_0 (join4 p1230p0123q0n6d5m4u2_0 (join4 p1230p0123q0n6d5m4u3_0 (join4 p1230p0123q0n6d5m4u4_0 (join4 p1230p0123q0n6d5m4u5_0 doneSum4))))))
theorem p1230p0123q0n7d4m8u0_1_3 : value p1230 p0123 0 7 4 (.live [0, 1, 3] 8) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m1u0_1_2 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u0_2_3 : value p1230 p0123 0 6 5 (.live [0, 2, 3] 4) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_1_3 (join4 p1230p0123q0n7d4m8u1_0 (join4 p1230p0123q0n7d4m8u2_0 (join4 p1230p0123q0n7d4m8u3_0 (join4 p1230p0123q0n7d4m8u4_0 (join4 p1230p0123q0n7d4m8u5_0 (join4 p1230p0123q0n7d4m8u6_0 doneSum4)))))))
theorem p1230p0123q0n8d3m1u0_1_3 : value p1230 p0123 0 8 3 (.live [0, 1, 3] 1) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_1_2 (join4 p1230p0123q0n9d2m3u1_0 (join4 p1230p0123q0n9d2m3u2_0 (join4 p1230p0123q0n9d2m3u3_0 (join4 p1230p0123q0n9d2m3u4_0 (join4 p1230p0123q0n9d2m3u5_0 (join4 p1230p0123q0n9d2m3u6_0 (join4 p1230p0123q0n9d2m3u7_0 (join4 p1230p0123q0n9d2m3u8_0 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u0_2_3 : value p1230 p0123 0 7 4 (.live [0, 2, 3] 8) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m1u0_1_3 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n9d2m2u0_1_3 : value p1230 p0123 0 9 2 (.live [0, 1, 3] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 1, 3] (by decide +kernel)
theorem p1230p0123q0n8d3m1u0_2_3 : value p1230 p0123 0 8 3 (.live [0, 2, 3] 1) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_1_3 (join4 p1230p0123q0n9d2m3u1_0 (join4 p1230p0123q0n9d2m3u2_0 (join4 p1230p0123q0n9d2m3u3_0 (join4 p1230p0123q0n9d2m3u4_0 (join4 p1230p0123q0n9d2m3u5_0 (join4 p1230p0123q0n9d2m3u6_0 (join4 p1230p0123q0n9d2m3u7_0 (join4 p1230p0123q0n9d2m3u8_0 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u1_2_3 : value p1230 p0123 0 7 4 (.live [1, 2, 3] 8) = 1446 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 1), (.live [1, 2, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m1u0_2_3 (join4 p1230p0123q0n8d3m1u1_2_3 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u1_2_3 : value p1230 p0123 0 6 5 (.live [1, 2, 3] 4) = 2206 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_2_3 (join4 p1230p0123q0n7d4m8u1_2_3 (join4 p1230p0123q0n7d4m8u2_1 (join4 p1230p0123q0n7d4m8u3_1 (join4 p1230p0123q0n7d4m8u4_1 (join4 p1230p0123q0n7d4m8u5_1 (join4 p1230p0123q0n7d4m8u6_1 doneSum4)))))))
theorem p1230p0123q0n7d4m8u1_3 : value p1230 p0123 0 7 4 (.live [1, 3] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u2_3_1 : value p1230 p0123 0 7 4 (.live [2, 3, 1] 8) = 604 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 3, 4] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_3_4 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u2_1 : value p1230 p0123 0 6 5 (.live [2, 1] 4) = 604 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3, 1] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_3 (join4 p1230p0123q0n7d4m8u1_3 (join4 p1230p0123q0n7d4m8u2_3_1 (join4 p1230p0123q0n7d4m8u3_2 (join4 p1230p0123q0n7d4m8u4_2 (join4 p1230p0123q0n7d4m8u5_2 (join4 p1230p0123q0n7d4m8u6_2 doneSum4)))))))
theorem p1230p0123q0n7d4m8u1_4 : value p1230 p0123 0 7 4 (.live [1, 4] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u2_4_1 : value p1230 p0123 0 7 4 (.live [2, 4, 1] 8) = 604 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 3, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_3_5 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u3_4_1 : value p1230 p0123 0 7 4 (.live [3, 4, 1] 8) = 1119 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 4, 5] 1), (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_4_5 (join4 p1230p0123q0n8d3m1u3_4_5 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u3_1 : value p1230 p0123 0 6 5 (.live [3, 1] 4) = 1723 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4, 1] 8), (.live [3, 4, 1] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_4 (join4 p1230p0123q0n7d4m8u1_4 (join4 p1230p0123q0n7d4m8u2_4_1 (join4 p1230p0123q0n7d4m8u3_4_1 (join4 p1230p0123q0n7d4m8u4_3 (join4 p1230p0123q0n7d4m8u5_3 (join4 p1230p0123q0n7d4m8u6_3 doneSum4)))))))
theorem p1230p0123q0n7d4m8u1_5 : value p1230 p0123 0 7 4 (.live [1, 5] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u2_5_1 : value p1230 p0123 0 7 4 (.live [2, 5, 1] 8) = 604 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 3, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_3_6 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u3_5_1 : value p1230 p0123 0 7 4 (.live [3, 5, 1] 8) = 1119 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 4, 6] 1), (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_4_6 (join4 p1230p0123q0n8d3m1u3_4_6 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u4_5_1 : value p1230 p0123 0 7 4 (.live [4, 5, 1] 8) = 1539 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 5, 6] 1), (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_5_6 (join4 p1230p0123q0n8d3m1u3_5_6 (join4 p1230p0123q0n8d3m1u4_5_6 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u4_1 : value p1230 p0123 0 6 5 (.live [4, 1] 4) = 3262 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5, 1] 8), (.live [3, 5, 1] 8), (.live [4, 5, 1] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_5 (join4 p1230p0123q0n7d4m8u1_5 (join4 p1230p0123q0n7d4m8u2_5_1 (join4 p1230p0123q0n7d4m8u3_5_1 (join4 p1230p0123q0n7d4m8u4_5_1 (join4 p1230p0123q0n7d4m8u5_4 (join4 p1230p0123q0n7d4m8u6_4 doneSum4)))))))
theorem p1230p0123q0n7d4m8u1_6 : value p1230 p0123 0 7 4 (.live [1, 6] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u2_6_1 : value p1230 p0123 0 7 4 (.live [2, 6, 1] 8) = 604 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 3, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_3_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u3_6_1 : value p1230 p0123 0 7 4 (.live [3, 6, 1] 8) = 1119 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 4, 7] 1), (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_4_7 (join4 p1230p0123q0n8d3m1u3_4_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u4_6_1 : value p1230 p0123 0 7 4 (.live [4, 6, 1] 8) = 1539 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 5, 7] 1), (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_5_7 (join4 p1230p0123q0n8d3m1u3_5_7 (join4 p1230p0123q0n8d3m1u4_5_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u5_6_1 : value p1230 p0123 0 7 4 (.live [5, 6, 1] 8) = 1859 := by
  refine node p1230 p0123 (states := [.dead, .dead, (.live [2, 6, 7] 1), (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 p1230p0123q0n8d3m1u2_6_7 (join4 p1230p0123q0n8d3m1u3_6_7 (join4 p1230p0123q0n8d3m1u4_6_7 (join4 p1230p0123q0n8d3m1u5_6_7 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u5_1 : value p1230 p0123 0 6 5 (.live [5, 1] 4) = 5121 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6, 1] 8), (.live [3, 6, 1] 8), (.live [4, 6, 1] 8), (.live [5, 6, 1] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_6 (join4 p1230p0123q0n7d4m8u1_6 (join4 p1230p0123q0n7d4m8u2_6_1 (join4 p1230p0123q0n7d4m8u3_6_1 (join4 p1230p0123q0n7d4m8u4_6_1 (join4 p1230p0123q0n7d4m8u5_6_1 (join4 p1230p0123q0n7d4m8u6_5 doneSum4)))))))
theorem p1230p0123q0n5d6m2u1_2_3 : value p1230 p0123 0 5 6 (.live [1, 2, 3] 2) = 13676 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 4), (.live [1, 2, 3] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n6d5m4u0_2_3 (join4 p1230p0123q0n6d5m4u1_2_3 (join4 p1230p0123q0n6d5m4u2_1 (join4 p1230p0123q0n6d5m4u3_1 (join4 p1230p0123q0n6d5m4u4_1 (join4 p1230p0123q0n6d5m4u5_1 doneSum4))))))
theorem p1230p0123q0n6d5m7u0_3 : value p1230 p0123 0 6 5 (.live [0, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u1_3 : value p1230 p0123 0 6 5 (.live [1, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n10d1m7u0_1_2 : value p1230 p0123 0 10 1 (.live [0, 1, 2] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_0 : value p1230 p0123 0 10 1 (.live [1, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_0 : value p1230 p0123 0 10 1 (.live [2, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_0 : value p1230 p0123 0 10 1 (.live [3, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_0 : value p1230 p0123 0 10 1 (.live [4, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_0 : value p1230 p0123 0 10 1 (.live [5, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_0 : value p1230 p0123 0 10 1 (.live [6, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_0 : value p1230 p0123 0 10 1 (.live [7, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_0 : value p1230 p0123 0 10 1 (.live [8, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_0 : value p1230 p0123 0 10 1 (.live [9, 0] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u0_1_4 : value p1230 p0123 0 9 2 (.live [0, 1, 4] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_2 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_0 : value p1230 p0123 0 9 2 (.live [1, 0] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 2] 7), (.live [1, 2, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2 (join4 p1230p0123q0n10d1m7u1_2_0 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u2_0 : value p1230 p0123 0 9 2 (.live [2, 0] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3 (join4 p1230p0123q0n10d1m7u1_3_0 (join4 p1230p0123q0n10d1m7u2_3_0 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u3_0 : value p1230 p0123 0 9 2 (.live [3, 0] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4 (join4 p1230p0123q0n10d1m7u1_4_0 (join4 p1230p0123q0n10d1m7u2_4_0 (join4 p1230p0123q0n10d1m7u3_4_0 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u4_0 : value p1230 p0123 0 9 2 (.live [4, 0] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5_0 (join4 p1230p0123q0n10d1m7u2_5_0 (join4 p1230p0123q0n10d1m7u3_5_0 (join4 p1230p0123q0n10d1m7u4_5_0 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u5_0 : value p1230 p0123 0 9 2 (.live [5, 0] 11) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6, 0] 7), (.live [2, 6, 0] 7), (.live [3, 6, 0] 7), (.live [4, 6, 0] 7), (.live [5, 6, 0] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6_0 (join4 p1230p0123q0n10d1m7u2_6_0 (join4 p1230p0123q0n10d1m7u3_6_0 (join4 p1230p0123q0n10d1m7u4_6_0 (join4 p1230p0123q0n10d1m7u5_6_0 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u6_0 : value p1230 p0123 0 9 2 (.live [6, 0] 11) = 89 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7, 0] 7), (.live [2, 7, 0] 7), (.live [3, 7, 0] 7), (.live [4, 7, 0] 7), (.live [5, 7, 0] 7), (.live [6, 7, 0] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7_0 (join4 p1230p0123q0n10d1m7u2_7_0 (join4 p1230p0123q0n10d1m7u3_7_0 (join4 p1230p0123q0n10d1m7u4_7_0 (join4 p1230p0123q0n10d1m7u5_7_0 (join4 p1230p0123q0n10d1m7u6_7_0 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u7_0 : value p1230 p0123 0 9 2 (.live [7, 0] 11) = 82 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8, 0] 7), (.live [2, 8, 0] 7), (.live [3, 8, 0] 7), (.live [4, 8, 0] 7), (.live [5, 8, 0] 7), (.live [6, 8, 0] 7), (.live [7, 8, 0] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8_0 (join4 p1230p0123q0n10d1m7u2_8_0 (join4 p1230p0123q0n10d1m7u3_8_0 (join4 p1230p0123q0n10d1m7u4_8_0 (join4 p1230p0123q0n10d1m7u5_8_0 (join4 p1230p0123q0n10d1m7u6_8_0 (join4 p1230p0123q0n10d1m7u7_8_0 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u8_0 : value p1230 p0123 0 9 2 (.live [8, 0] 11) = 74 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9, 0] 7), (.live [2, 9, 0] 7), (.live [3, 9, 0] 7), (.live [4, 9, 0] 7), (.live [5, 9, 0] 7), (.live [6, 9, 0] 7), (.live [7, 9, 0] 7), (.live [8, 9, 0] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9_0 (join4 p1230p0123q0n10d1m7u2_9_0 (join4 p1230p0123q0n10d1m7u3_9_0 (join4 p1230p0123q0n10d1m7u4_9_0 (join4 p1230p0123q0n10d1m7u5_9_0 (join4 p1230p0123q0n10d1m7u6_9_0 (join4 p1230p0123q0n10d1m7u7_9_0 (join4 p1230p0123q0n10d1m7u8_9_0 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u0_3_4 : value p1230 p0123 0 8 3 (.live [0, 3, 4] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_4 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n10d1m7u0_1_3 : value p1230 p0123 0 10 1 (.live [0, 1, 3] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u0_2_4 : value p1230 p0123 0 9 2 (.live [0, 2, 4] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_3 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_2_3 : value p1230 p0123 0 10 1 (.live [0, 2, 3] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_2_3 : value p1230 p0123 0 10 1 (.live [1, 2, 3] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u1_2_4 : value p1230 p0123 0 9 2 (.live [1, 2, 4] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_3 (join4 p1230p0123q0n10d1m7u1_2_3 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u2_1 : value p1230 p0123 0 9 2 (.live [2, 1] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3 (join4 p1230p0123q0n10d1m7u1_3 (join4 p1230p0123q0n10d1m7u2_3_1 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u3_1 : value p1230 p0123 0 9 2 (.live [3, 1] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4 (join4 p1230p0123q0n10d1m7u1_4 (join4 p1230p0123q0n10d1m7u2_4_1 (join4 p1230p0123q0n10d1m7u3_4_1 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u4_1 : value p1230 p0123 0 9 2 (.live [4, 1] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5 (join4 p1230p0123q0n10d1m7u2_5_1 (join4 p1230p0123q0n10d1m7u3_5_1 (join4 p1230p0123q0n10d1m7u4_5_1 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u5_1 : value p1230 p0123 0 9 2 (.live [5, 1] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6 (join4 p1230p0123q0n10d1m7u2_6_1 (join4 p1230p0123q0n10d1m7u3_6_1 (join4 p1230p0123q0n10d1m7u4_6_1 (join4 p1230p0123q0n10d1m7u5_6_1 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u6_1 : value p1230 p0123 0 9 2 (.live [6, 1] 11) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7, 1] 7), (.live [3, 7, 1] 7), (.live [4, 7, 1] 7), (.live [5, 7, 1] 7), (.live [6, 7, 1] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7 (join4 p1230p0123q0n10d1m7u2_7_1 (join4 p1230p0123q0n10d1m7u3_7_1 (join4 p1230p0123q0n10d1m7u4_7_1 (join4 p1230p0123q0n10d1m7u5_7_1 (join4 p1230p0123q0n10d1m7u6_7_1 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u7_1 : value p1230 p0123 0 9 2 (.live [7, 1] 11) = 89 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8, 1] 7), (.live [3, 8, 1] 7), (.live [4, 8, 1] 7), (.live [5, 8, 1] 7), (.live [6, 8, 1] 7), (.live [7, 8, 1] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8_1 (join4 p1230p0123q0n10d1m7u3_8_1 (join4 p1230p0123q0n10d1m7u4_8_1 (join4 p1230p0123q0n10d1m7u5_8_1 (join4 p1230p0123q0n10d1m7u6_8_1 (join4 p1230p0123q0n10d1m7u7_8_1 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u8_1 : value p1230 p0123 0 9 2 (.live [8, 1] 11) = 82 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9, 1] 7), (.live [3, 9, 1] 7), (.live [4, 9, 1] 7), (.live [5, 9, 1] 7), (.live [6, 9, 1] 7), (.live [7, 9, 1] 7), (.live [8, 9, 1] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9_1 (join4 p1230p0123q0n10d1m7u3_9_1 (join4 p1230p0123q0n10d1m7u4_9_1 (join4 p1230p0123q0n10d1m7u5_9_1 (join4 p1230p0123q0n10d1m7u6_9_1 (join4 p1230p0123q0n10d1m7u7_9_1 (join4 p1230p0123q0n10d1m7u8_9_1 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u1_3_4 : value p1230 p0123 0 8 3 (.live [1, 3, 4] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 11), (.live [1, 2, 4] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_4 (join4 p1230p0123q0n9d2m11u1_2_4 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n10d1m7u0_1_4 : value p1230 p0123 0 10 1 (.live [0, 1, 4] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u0_3_4 : value p1230 p0123 0 9 2 (.live [0, 3, 4] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_4 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_2_4 : value p1230 p0123 0 10 1 (.live [0, 2, 4] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_2_4 : value p1230 p0123 0 10 1 (.live [1, 2, 4] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u1_3_4 : value p1230 p0123 0 9 2 (.live [1, 3, 4] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_4 (join4 p1230p0123q0n10d1m7u1_2_4 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_3_4 : value p1230 p0123 0 10 1 (.live [0, 3, 4] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_3_4 : value p1230 p0123 0 10 1 (.live [1, 3, 4] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_3_4 : value p1230 p0123 0 10 1 (.live [2, 3, 4] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u2_3_4 : value p1230 p0123 0 9 2 (.live [2, 3, 4] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 7), (.live [2, 3, 4] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_4 (join4 p1230p0123q0n10d1m7u1_3_4 (join4 p1230p0123q0n10d1m7u2_3_4 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u3_2 : value p1230 p0123 0 9 2 (.live [3, 2] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4, 2] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4 (join4 p1230p0123q0n10d1m7u1_4 (join4 p1230p0123q0n10d1m7u2_4 (join4 p1230p0123q0n10d1m7u3_4_2 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u4_2 : value p1230 p0123 0 9 2 (.live [4, 2] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5, 2] 7), (.live [4, 5, 2] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5 (join4 p1230p0123q0n10d1m7u2_5 (join4 p1230p0123q0n10d1m7u3_5_2 (join4 p1230p0123q0n10d1m7u4_5_2 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u5_2 : value p1230 p0123 0 9 2 (.live [5, 2] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6, 2] 7), (.live [4, 6, 2] 7), (.live [5, 6, 2] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6 (join4 p1230p0123q0n10d1m7u2_6 (join4 p1230p0123q0n10d1m7u3_6_2 (join4 p1230p0123q0n10d1m7u4_6_2 (join4 p1230p0123q0n10d1m7u5_6_2 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u6_2 : value p1230 p0123 0 9 2 (.live [6, 2] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7, 2] 7), (.live [4, 7, 2] 7), (.live [5, 7, 2] 7), (.live [6, 7, 2] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7 (join4 p1230p0123q0n10d1m7u2_7 (join4 p1230p0123q0n10d1m7u3_7_2 (join4 p1230p0123q0n10d1m7u4_7_2 (join4 p1230p0123q0n10d1m7u5_7_2 (join4 p1230p0123q0n10d1m7u6_7_2 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u7_2 : value p1230 p0123 0 9 2 (.live [7, 2] 11) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8, 2] 7), (.live [4, 8, 2] 7), (.live [5, 8, 2] 7), (.live [6, 8, 2] 7), (.live [7, 8, 2] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8 (join4 p1230p0123q0n10d1m7u3_8_2 (join4 p1230p0123q0n10d1m7u4_8_2 (join4 p1230p0123q0n10d1m7u5_8_2 (join4 p1230p0123q0n10d1m7u6_8_2 (join4 p1230p0123q0n10d1m7u7_8_2 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u8_2 : value p1230 p0123 0 9 2 (.live [8, 2] 11) = 89 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9, 2] 7), (.live [4, 9, 2] 7), (.live [5, 9, 2] 7), (.live [6, 9, 2] 7), (.live [7, 9, 2] 7), (.live [8, 9, 2] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9 (join4 p1230p0123q0n10d1m7u3_9_2 (join4 p1230p0123q0n10d1m7u4_9_2 (join4 p1230p0123q0n10d1m7u5_9_2 (join4 p1230p0123q0n10d1m7u6_9_2 (join4 p1230p0123q0n10d1m7u7_9_2 (join4 p1230p0123q0n10d1m7u8_9_2 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u2_3_4 : value p1230 p0123 0 8 3 (.live [2, 3, 4] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 11), (.live [1, 3, 4] 11), (.live [2, 3, 4] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_4 (join4 p1230p0123q0n9d2m11u1_3_4 (join4 p1230p0123q0n9d2m11u2_3_4 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n8d3m12u3_2 : value p1230 p0123 0 8 3 (.live [3, 2] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [3, 2] (by decide +kernel)
theorem p1230p0123q0n8d3m12u4_2 : value p1230 p0123 0 8 3 (.live [4, 2] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [4, 2] (by decide +kernel)
theorem p1230p0123q0n8d3m12u5_2 : value p1230 p0123 0 8 3 (.live [5, 2] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [5, 2] (by decide +kernel)
theorem p1230p0123q0n8d3m12u6_2 : value p1230 p0123 0 8 3 (.live [6, 2] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [6, 2] (by decide +kernel)
theorem p1230p0123q0n8d3m12u7_2 : value p1230 p0123 0 8 3 (.live [7, 2] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [7, 2] (by decide +kernel)
theorem p1230p0123q0n7d4m14u2_3_4 : value p1230 p0123 0 7 4 (.live [2, 3, 4] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_4 (join4 p1230p0123q0n8d3m13u1_3_4 (join4 p1230p0123q0n8d3m13u2_3_4 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n6d5m7u2_3_1 : value p1230 p0123 0 6 5 (.live [2, 3, 1] 7) = 50215 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 3, 4] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_3_4 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u3_2 : value p1230 p0123 0 6 5 (.live [3, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u4_2 : value p1230 p0123 0 6 5 (.live [4, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u5_2 : value p1230 p0123 0 6 5 (.live [5, 2] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n5d6m3u2_1 : value p1230 p0123 0 5 6 (.live [2, 1] 3) = 327415 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n6d5m7u0_3 (join4 p1230p0123q0n6d5m7u1_3 (join4 p1230p0123q0n6d5m7u2_3_1 (join4 p1230p0123q0n6d5m7u3_2 (join4 p1230p0123q0n6d5m7u4_2 (join4 p1230p0123q0n6d5m7u5_2 doneSum4))))))
end Races.Cert
