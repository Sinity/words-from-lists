import Races30.History1230Part15
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p3012q1n9d2m8u0_7 : value p1230 p3012 1 9 2 (.live [0, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_7 : value p1230 p3012 1 9 2 (.live [1, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u2_7 : value p1230 p3012 1 9 2 (.live [2, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u3_7 : value p1230 p3012 1 9 2 (.live [3, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u4_7 : value p1230 p3012 1 9 2 (.live [4, 7] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n10d1m1u5_6_8 : value p1230 p3012 1 10 1 (.live [5, 6, 8] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [5, 6, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m8u5_7_4 : value p1230 p3012 1 9 2 (.live [5, 7, 4] 8) = 11 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u5_6_8 (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n10d1m1u5_7_8 : value p1230 p3012 1 10 1 (.live [5, 7, 8] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [5, 7, 8] (by decide +kernel)
theorem p1230p3012q1n10d1m1u6_7_8 : value p1230 p3012 1 10 1 (.live [6, 7, 8] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [6, 7, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m8u6_7_4 : value p1230 p3012 1 9 2 (.live [6, 7, 4] 8) = 22 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u5_7_8 (join4 p1230p3012q1n10d1m1u6_7_8 (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n8d3m12u6_4 : value p1230 p3012 1 8 3 (.live [6, 4] 12) = 33 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7, 4] 8), (.live [6, 7, 4] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_7 (join4 p1230p3012q1n9d2m8u1_7 (join4 p1230p3012q1n9d2m8u2_7 (join4 p1230p3012q1n9d2m8u3_7 (join4 p1230p3012q1n9d2m8u4_7 (join4 p1230p3012q1n9d2m8u5_7_4 (join4 p1230p3012q1n9d2m8u6_7_4 (join4 p1230p3012q1n9d2m8u7_6 (join4 p1230p3012q1n9d2m8u8_6 doneSum4)))))))))
theorem p1230p3012q1n8d3m13u7_4 : value p1230 p3012 1 8 3 (.live [7, 4] 13) = 990 :=
  forced_value p1230 p3012 1 8 3 13 [7, 4] (by decide +kernel)
theorem p1230p3012q1n7d4m14u4_5_6 : value p1230 p3012 1 7 4 (.live [4, 5, 6] 14) = 2629 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 12), (.live [1, 5, 6] 12), (.live [2, 5, 6] 12), (.live [3, 5, 6] 12), (.live [4, 5, 6] 12), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 13)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n8d3m12u0_5_6 (join4 p1230p3012q1n8d3m12u1_5_6 (join4 p1230p3012q1n8d3m12u2_5_6 (join4 p1230p3012q1n8d3m12u3_5_6 (join4 p1230p3012q1n8d3m12u4_5_6 (join4 p1230p3012q1n8d3m12u5_4 (join4 p1230p3012q1n8d3m12u6_4 (join4 p1230p3012q1n8d3m13u7_4 doneSum4))))))))
theorem p1230p3012q1n6d5m7u4_5_3 : value p1230 p3012 1 6 5 (.live [4, 5, 3] 7) = 50149 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 p1230p3012q1n7d4m14u4_5_6 (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n6d5m7u5_4 : value p1230 p3012 1 6 5 (.live [5, 4] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) (join4 (full p1230 p3012 1 7 4) doneSum4)))))))
theorem p1230p3012q1n5d6m3u4_3 : value p1230 p3012 1 5 6 (.live [4, 3] 3) = 327349 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5, 3] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n6d5m7u0_5 (join4 p1230p3012q1n6d5m7u1_5 (join4 p1230p3012q1n6d5m7u2_5 (join4 p1230p3012q1n6d5m7u3_5 (join4 p1230p3012q1n6d5m7u4_5_3 (join4 p1230p3012q1n6d5m7u5_4 doneSum4))))))
theorem p1230p3012q1n4d7m1u3_0 : value p1230 p3012 1 4 7 (.live [3, 0] 1) = 1374351 := by
  refine node p1230 p3012 (states := [(.live [0, 4] 3), (.live [1, 4, 0] 3), (.live [2, 4, 0] 3), (.live [3, 4, 0] 3), (.live [4, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n5d6m3u0_4 (join4 p1230p3012q1n5d6m3u1_4_0 (join4 p1230p3012q1n5d6m3u2_4_0 (join4 p1230p3012q1n5d6m3u3_4_0 (join4 p1230p3012q1n5d6m3u4_3 doneSum4)))))
theorem p1230p3012p3012q1r7 : (dpRun 4 p1230 p3012 p3012 7).2 = 1374351 := by
  exact high_end p1230 p3012 p3012 7 (u := [3, 0]) (by decide) (by decide +kernel) p1230p3012q1n4d7m1u3_0
theorem p1230p3012q0n8d3m12u0_5 : value p1230 p3012 0 8 3 (.live [0, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_5_0 : value p1230 p3012 0 8 3 (.live [1, 5, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 5, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_5_0 : value p1230 p3012 0 8 3 (.live [2, 5, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 5, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_5_0 : value p1230 p3012 0 8 3 (.live [3, 5, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 5, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_5_0 : value p1230 p3012 0 8 3 (.live [4, 5, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 5, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_4 : value p1230 p3012 0 8 3 (.live [5, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m12u6_4 : value p1230 p3012 0 8 3 (.live [6, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [6, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m12u7_4 : value p1230 p3012 0 8 3 (.live [7, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [7, 4] (by decide +kernel)
theorem p1230p3012q0n7d4m14u4_0 : value p1230 p3012 0 7 4 (.live [4, 0] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 12), (.live [1, 5, 0] 12), (.live [2, 5, 0] 12), (.live [3, 5, 0] 12), (.live [4, 5, 0] 12), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_5 (join4 p1230p3012q0n8d3m12u1_5_0 (join4 p1230p3012q0n8d3m12u2_5_0 (join4 p1230p3012q0n8d3m12u3_5_0 (join4 p1230p3012q0n8d3m12u4_5_0 (join4 p1230p3012q0n8d3m12u5_4 (join4 p1230p3012q0n8d3m12u6_4 (join4 p1230p3012q0n8d3m12u7_4 doneSum4))))))))
theorem p1230p3012q0n8d3m12u0_6 : value p1230 p3012 0 8 3 (.live [0, 6] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_6_0 : value p1230 p3012 0 8 3 (.live [1, 6, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_6_0 : value p1230 p3012 0 8 3 (.live [2, 6, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_6_0 : value p1230 p3012 0 8 3 (.live [3, 6, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_6_0 : value p1230 p3012 0 8 3 (.live [4, 6, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_6_0 : value p1230 p3012 0 8 3 (.live [5, 6, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u6_5 : value p1230 p3012 0 8 3 (.live [6, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [6, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u7_5 : value p1230 p3012 0 8 3 (.live [7, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [7, 5] (by decide +kernel)
theorem p1230p3012q0n7d4m14u5_0 : value p1230 p3012 0 7 4 (.live [5, 0] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 12), (.live [1, 6, 0] 12), (.live [2, 6, 0] 12), (.live [3, 6, 0] 12), (.live [4, 6, 0] 12), (.live [5, 6, 0] 12), (.live [6, 5] 12), (.live [7, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_6 (join4 p1230p3012q0n8d3m12u1_6_0 (join4 p1230p3012q0n8d3m12u2_6_0 (join4 p1230p3012q0n8d3m12u3_6_0 (join4 p1230p3012q0n8d3m12u4_6_0 (join4 p1230p3012q0n8d3m12u5_6_0 (join4 p1230p3012q0n8d3m12u6_5 (join4 p1230p3012q0n8d3m12u7_5 doneSum4))))))))
theorem p1230p3012q0n8d3m12u0_7 : value p1230 p3012 0 8 3 (.live [0, 7] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 7] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_7_0 : value p1230 p3012 0 8 3 (.live [1, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_7_0 : value p1230 p3012 0 8 3 (.live [2, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_7_0 : value p1230 p3012 0 8 3 (.live [3, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_7_0 : value p1230 p3012 0 8 3 (.live [4, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_7_0 : value p1230 p3012 0 8 3 (.live [5, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u6_7_0 : value p1230 p3012 0 8 3 (.live [6, 7, 0] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [6, 7, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m12u7_6 : value p1230 p3012 0 8 3 (.live [7, 6] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [7, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m14u6_0 : value p1230 p3012 0 7 4 (.live [6, 0] 14) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 12), (.live [1, 7, 0] 12), (.live [2, 7, 0] 12), (.live [3, 7, 0] 12), (.live [4, 7, 0] 12), (.live [5, 7, 0] 12), (.live [6, 7, 0] 12), (.live [7, 6] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_7 (join4 p1230p3012q0n8d3m12u1_7_0 (join4 p1230p3012q0n8d3m12u2_7_0 (join4 p1230p3012q0n8d3m12u3_7_0 (join4 p1230p3012q0n8d3m12u4_7_0 (join4 p1230p3012q0n8d3m12u5_7_0 (join4 p1230p3012q0n8d3m12u6_7_0 (join4 p1230p3012q0n8d3m12u7_6 doneSum4))))))))
theorem p1230p3012q0n6d5m7u0_1_3 : value p1230 p3012 0 6 5 (.live [0, 1, 3] 7) = 31680 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u4_0 (join4 p1230p3012q0n7d4m14u5_0 (join4 p1230p3012q0n7d4m14u6_0 doneSum4)))))))
theorem p1230p3012q0n6d5m7u1_0 : value p1230 p3012 0 6 5 (.live [1, 0] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u2_0 : value p1230 p3012 0 6 5 (.live [2, 0] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u3_0 : value p1230 p3012 0 6 5 (.live [3, 0] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n8d3m8u0_1_6 : value p1230 p3012 0 8 3 (.live [0, 1, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 1, 6] (by decide +kernel)
theorem p1230p3012q0n8d3m8u1_0 : value p1230 p3012 0 8 3 (.live [1, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u2_0 : value p1230 p3012 0 8 3 (.live [2, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [2, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u3_0 : value p1230 p3012 0 8 3 (.live [3, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [3, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u4_0 : value p1230 p3012 0 8 3 (.live [4, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [4, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u5_0 : value p1230 p3012 0 8 3 (.live [5, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [5, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u6_0 : value p1230 p3012 0 8 3 (.live [6, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [6, 0] (by decide +kernel)
theorem p1230p3012q0n8d3m8u7_0 : value p1230 p3012 0 8 3 (.live [7, 0] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [7, 0] (by decide +kernel)
theorem p1230p3012q0n7d4m12u0_5 : value p1230 p3012 0 7 4 (.live [0, 5] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 6] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_1_6 (join4 p1230p3012q0n8d3m8u1_0 (join4 p1230p3012q0n8d3m8u2_0 (join4 p1230p3012q0n8d3m8u3_0 (join4 p1230p3012q0n8d3m8u4_0 (join4 p1230p3012q0n8d3m8u5_0 (join4 p1230p3012q0n8d3m8u6_0 (join4 p1230p3012q0n8d3m8u7_0 doneSum4))))))))
theorem p1230p3012q0n8d3m8u0_2_6 : value p1230 p3012 0 8 3 (.live [0, 2, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [0, 2, 6] (by decide +kernel)
theorem p1230p3012q0n10d1m7u0_1_3 : value p1230 p3012 0 10 1 (.live [0, 1, 3] 7) = 4 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_0 : value p1230 p3012 0 10 1 (.live [1, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_0 : value p1230 p3012 0 10 1 (.live [2, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_0 : value p1230 p3012 0 10 1 (.live [3, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m6u4_0 : value p1230 p3012 0 10 1 (.live [4, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 0] (by decide +kernel)
theorem p1230p3012q0n10d1m6u5_0 : value p1230 p3012 0 10 1 (.live [5, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [5, 0] (by decide +kernel)
theorem p1230p3012q0n10d1m6u6_0 : value p1230 p3012 0 10 1 (.live [6, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [6, 0] (by decide +kernel)
theorem p1230p3012q0n10d1m6u7_0 : value p1230 p3012 0 10 1 (.live [7, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [7, 0] (by decide +kernel)
theorem p1230p3012q0n10d1m6u8_0 : value p1230 p3012 0 10 1 (.live [8, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [8, 0] (by decide +kernel)
theorem p1230p3012q0n10d1m6u9_0 : value p1230 p3012 0 10 1 (.live [9, 0] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [9, 0] (by decide +kernel)
theorem p1230p3012q0n9d2m3u0_2_3 : value p1230 p3012 0 9 2 (.live [0, 2, 3] 3) = 37 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6), (.live [8, 0] 6), (.live [9, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_3 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m6u4_0 (join4 p1230p3012q0n10d1m6u5_0 (join4 p1230p3012q0n10d1m6u6_0 (join4 p1230p3012q0n10d1m6u7_0 (join4 p1230p3012q0n10d1m6u8_0 (join4 p1230p3012q0n10d1m6u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_2_3 : value p1230 p3012 0 10 1 (.live [0, 2, 3] 7) = 4 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_2_3 : value p1230 p3012 0 10 1 (.live [1, 2, 3] 7) = 4 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_1 : value p1230 p3012 0 10 1 (.live [2, 1] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_1 : value p1230 p3012 0 10 1 (.live [3, 1] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m6u4_1 : value p1230 p3012 0 10 1 (.live [4, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [4, 1] (by decide +kernel)
theorem p1230p3012q0n10d1m6u5_1 : value p1230 p3012 0 10 1 (.live [5, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [5, 1] (by decide +kernel)
theorem p1230p3012q0n10d1m6u6_1 : value p1230 p3012 0 10 1 (.live [6, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [6, 1] (by decide +kernel)
theorem p1230p3012q0n10d1m6u7_1 : value p1230 p3012 0 10 1 (.live [7, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [7, 1] (by decide +kernel)
theorem p1230p3012q0n10d1m6u8_1 : value p1230 p3012 0 10 1 (.live [8, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [8, 1] (by decide +kernel)
theorem p1230p3012q0n10d1m6u9_1 : value p1230 p3012 0 10 1 (.live [9, 1] 6) = 0 :=
  forced_value p1230 p3012 0 10 1 6 [9, 1] (by decide +kernel)
theorem p1230p3012q0n9d2m3u1_2_3 : value p1230 p3012 0 9 2 (.live [1, 2, 3] 3) = 30 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 6), (.live [5, 1] 6), (.live [6, 1] 6), (.live [7, 1] 6), (.live [8, 1] 6), (.live [9, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_3 (join4 p1230p3012q0n10d1m7u1_2_3 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m6u4_1 (join4 p1230p3012q0n10d1m6u5_1 (join4 p1230p3012q0n10d1m6u6_1 (join4 p1230p3012q0n10d1m6u7_1 (join4 p1230p3012q0n10d1m6u8_1 (join4 p1230p3012q0n10d1m6u9_1 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_3 : value p1230 p3012 0 10 1 (.live [0, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_3 : value p1230 p3012 0 10 1 (.live [1, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_3_1 : value p1230 p3012 0 10 1 (.live [2, 3, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_2 : value p1230 p3012 0 10 1 (.live [3, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_2 : value p1230 p3012 0 10 1 (.live [4, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_2 : value p1230 p3012 0 10 1 (.live [5, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_2 : value p1230 p3012 0 10 1 (.live [6, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_2 : value p1230 p3012 0 10 1 (.live [7, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_2 : value p1230 p3012 0 10 1 (.live [8, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_2 : value p1230 p3012 0 10 1 (.live [9, 2] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u2_1 : value p1230 p3012 0 9 2 (.live [2, 1] 3) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3 (join4 p1230p3012q0n10d1m7u1_3 (join4 p1230p3012q0n10d1m7u2_3_1 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_4 : value p1230 p3012 0 10 1 (.live [0, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_4 : value p1230 p3012 0 10 1 (.live [1, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_4_1 : value p1230 p3012 0 10 1 (.live [2, 4, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_4_1 : value p1230 p3012 0 10 1 (.live [3, 4, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_3 : value p1230 p3012 0 10 1 (.live [4, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_3 : value p1230 p3012 0 10 1 (.live [5, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_3 : value p1230 p3012 0 10 1 (.live [6, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_3 : value p1230 p3012 0 10 1 (.live [7, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_3 : value p1230 p3012 0 10 1 (.live [8, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_3 : value p1230 p3012 0 10 1 (.live [9, 3] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u3_1 : value p1230 p3012 0 9 2 (.live [3, 1] 3) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4 (join4 p1230p3012q0n10d1m7u1_4 (join4 p1230p3012q0n10d1m7u2_4_1 (join4 p1230p3012q0n10d1m7u3_4_1 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_5 : value p1230 p3012 0 10 1 (.live [0, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_5 : value p1230 p3012 0 10 1 (.live [1, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_5_1 : value p1230 p3012 0 10 1 (.live [2, 5, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_5_1 : value p1230 p3012 0 10 1 (.live [3, 5, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_5_1 : value p1230 p3012 0 10 1 (.live [4, 5, 1] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_4 : value p1230 p3012 0 10 1 (.live [5, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_4 : value p1230 p3012 0 10 1 (.live [6, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_4 : value p1230 p3012 0 10 1 (.live [7, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_4 : value p1230 p3012 0 10 1 (.live [8, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_4 : value p1230 p3012 0 10 1 (.live [9, 4] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u4_1 : value p1230 p3012 0 9 2 (.live [4, 1] 3) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5 (join4 p1230p3012q0n10d1m7u1_5 (join4 p1230p3012q0n10d1m7u2_5_1 (join4 p1230p3012q0n10d1m7u3_5_1 (join4 p1230p3012q0n10d1m7u4_5_1 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_6 : value p1230 p3012 0 10 1 (.live [0, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_6 : value p1230 p3012 0 10 1 (.live [1, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_6_1 : value p1230 p3012 0 10 1 (.live [2, 6, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_6_1 : value p1230 p3012 0 10 1 (.live [3, 6, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_6_1 : value p1230 p3012 0 10 1 (.live [4, 6, 1] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_6_1 : value p1230 p3012 0 10 1 (.live [5, 6, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_5 : value p1230 p3012 0 10 1 (.live [6, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_5 : value p1230 p3012 0 10 1 (.live [7, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_5 : value p1230 p3012 0 10 1 (.live [8, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_5 : value p1230 p3012 0 10 1 (.live [9, 5] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u5_1 : value p1230 p3012 0 9 2 (.live [5, 1] 3) = 100 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6 (join4 p1230p3012q0n10d1m7u1_6 (join4 p1230p3012q0n10d1m7u2_6_1 (join4 p1230p3012q0n10d1m7u3_6_1 (join4 p1230p3012q0n10d1m7u4_6_1 (join4 p1230p3012q0n10d1m7u5_6_1 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_7 : value p1230 p3012 0 10 1 (.live [0, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_7 : value p1230 p3012 0 10 1 (.live [1, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_7_1 : value p1230 p3012 0 10 1 (.live [2, 7, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_7_1 : value p1230 p3012 0 10 1 (.live [3, 7, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_7_1 : value p1230 p3012 0 10 1 (.live [4, 7, 1] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_7_1 : value p1230 p3012 0 10 1 (.live [5, 7, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_7_1 : value p1230 p3012 0 10 1 (.live [6, 7, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_6 : value p1230 p3012 0 10 1 (.live [7, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_6 : value p1230 p3012 0 10 1 (.live [8, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_6 : value p1230 p3012 0 10 1 (.live [9, 6] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u6_1 : value p1230 p3012 0 9 2 (.live [6, 1] 3) = 95 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7, 1] 7), (.live [3, 7, 1] 7), (.live [4, 7, 1] 7), (.live [5, 7, 1] 7), (.live [6, 7, 1] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7 (join4 p1230p3012q0n10d1m7u1_7 (join4 p1230p3012q0n10d1m7u2_7_1 (join4 p1230p3012q0n10d1m7u3_7_1 (join4 p1230p3012q0n10d1m7u4_7_1 (join4 p1230p3012q0n10d1m7u5_7_1 (join4 p1230p3012q0n10d1m7u6_7_1 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_8 : value p1230 p3012 0 10 1 (.live [0, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_8 : value p1230 p3012 0 10 1 (.live [1, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_8_1 : value p1230 p3012 0 10 1 (.live [2, 8, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_8_1 : value p1230 p3012 0 10 1 (.live [3, 8, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_8_1 : value p1230 p3012 0 10 1 (.live [4, 8, 1] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_8_1 : value p1230 p3012 0 10 1 (.live [5, 8, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_8_1 : value p1230 p3012 0 10 1 (.live [6, 8, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_8_1 : value p1230 p3012 0 10 1 (.live [7, 8, 1] 7) = 5 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_7 : value p1230 p3012 0 10 1 (.live [8, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_7 : value p1230 p3012 0 10 1 (.live [9, 7] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u7_1 : value p1230 p3012 0 9 2 (.live [7, 1] 3) = 89 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8, 1] 7), (.live [3, 8, 1] 7), (.live [4, 8, 1] 7), (.live [5, 8, 1] 7), (.live [6, 8, 1] 7), (.live [7, 8, 1] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8 (join4 p1230p3012q0n10d1m7u1_8 (join4 p1230p3012q0n10d1m7u2_8_1 (join4 p1230p3012q0n10d1m7u3_8_1 (join4 p1230p3012q0n10d1m7u4_8_1 (join4 p1230p3012q0n10d1m7u5_8_1 (join4 p1230p3012q0n10d1m7u6_8_1 (join4 p1230p3012q0n10d1m7u7_8_1 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_9 : value p1230 p3012 0 10 1 (.live [0, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_9 : value p1230 p3012 0 10 1 (.live [1, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_9_1 : value p1230 p3012 0 10 1 (.live [2, 9, 1] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_9_1 : value p1230 p3012 0 10 1 (.live [3, 9, 1] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_9_1 : value p1230 p3012 0 10 1 (.live [4, 9, 1] 7) = 8 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_9_1 : value p1230 p3012 0 10 1 (.live [5, 9, 1] 7) = 7 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_9_1 : value p1230 p3012 0 10 1 (.live [6, 9, 1] 7) = 6 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_9_1 : value p1230 p3012 0 10 1 (.live [7, 9, 1] 7) = 5 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_9_1 : value p1230 p3012 0 10 1 (.live [8, 9, 1] 7) = 4 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_8 : value p1230 p3012 0 10 1 (.live [9, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m3u8_1 : value p1230 p3012 0 9 2 (.live [8, 1] 3) = 82 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9, 1] 7), (.live [3, 9, 1] 7), (.live [4, 9, 1] 7), (.live [5, 9, 1] 7), (.live [6, 9, 1] 7), (.live [7, 9, 1] 7), (.live [8, 9, 1] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9_1 (join4 p1230p3012q0n10d1m7u3_9_1 (join4 p1230p3012q0n10d1m7u4_9_1 (join4 p1230p3012q0n10d1m7u5_9_1 (join4 p1230p3012q0n10d1m7u6_9_1 (join4 p1230p3012q0n10d1m7u7_9_1 (join4 p1230p3012q0n10d1m7u8_9_1 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m9u1_2_6 : value p1230 p3012 0 8 3 (.live [1, 2, 6] 9) = 753 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3), (.live [8, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m3u0_2_3 (join4 p1230p3012q0n9d2m3u1_2_3 (join4 p1230p3012q0n9d2m3u2_1 (join4 p1230p3012q0n9d2m3u3_1 (join4 p1230p3012q0n9d2m3u4_1 (join4 p1230p3012q0n9d2m3u5_1 (join4 p1230p3012q0n9d2m3u6_1 (join4 p1230p3012q0n9d2m3u7_1 (join4 p1230p3012q0n9d2m3u8_1 doneSum4)))))))))
theorem p1230p3012q0n8d3m8u2_1 : value p1230 p3012 0 8 3 (.live [2, 1] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [2, 1] (by decide +kernel)
end Races.Cert
