import Races30.History1023Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1023p3102q1n7d3m8u2_4_6 : value p1023 p3102 1 7 3 (.live [2, 4, 6] 8) = 180 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, (.live [3, 2, 5] 1), (.live [4, 2, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u3_2_5 (join4 p1023p3102q1n8d2m1u4_2_5 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n7d3m8u3_4_6 : value p1023 p3102 1 7 3 (.live [3, 4, 6] 8) = 90 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 5] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u4_3_5 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n7d3m8u4_3_6 : value p1023 p3102 1 7 3 (.live [4, 3, 6] 8) = 90 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u7 doneSum4))))))))
theorem p1023p3102q1n7d3m8u5_3_6 : value p1023 p3102 1 7 3 (.live [5, 3, 6] 8) = 90 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u7 doneSum4))))))))
theorem p1023p3102q1n6d4m4u3_5 : value p1023 p3102 1 6 4 (.live [3, 5] 4) = 1080 := by
  refine node p1023 p3102 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3, 6] 8), (.live [5, 3, 6] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n7d3m8u0_4_6 (join4 p1023p3102q1n7d3m8u1_4_6 (join4 p1023p3102q1n7d3m8u2_4_6 (join4 p1023p3102q1n7d3m8u3_4_6 (join4 p1023p3102q1n7d3m8u4_3_6 (join4 p1023p3102q1n7d3m8u5_3_6 (join4 p1023p3102q1n7d3m8u6 doneSum4)))))))
theorem p1023p3102q1n8d2m1u1_0_6 : value p1023 p3102 1 8 2 (.live [1, 0, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [1, 0, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u2_0_6 : value p1023 p3102 1 8 2 (.live [2, 0, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [2, 0, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u3_0_6 : value p1023 p3102 1 8 2 (.live [3, 0, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [3, 0, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u4_0_6 : value p1023 p3102 1 8 2 (.live [4, 0, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [4, 0, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u5_0_6 : value p1023 p3102 1 8 2 (.live [5, 0, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [5, 0, 6] (by decide +kernel)
theorem p1023p3102q1n7d3m8u0_5_6 : value p1023 p3102 1 7 3 (.live [0, 5, 6] 8) = 450 := by
  refine node p1023 p3102 (states := [.dead, (.live [1, 0, 6] 1), (.live [2, 0, 6] 1), (.live [3, 0, 6] 1), (.live [4, 0, 6] 1), (.live [5, 0, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u1_0_6 (join4 p1023p3102q1n8d2m1u2_0_6 (join4 p1023p3102q1n8d2m1u3_0_6 (join4 p1023p3102q1n8d2m1u4_0_6 (join4 p1023p3102q1n8d2m1u5_0_6 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n8d2m1u2_1_6 : value p1023 p3102 1 8 2 (.live [2, 1, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [2, 1, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u3_1_6 : value p1023 p3102 1 8 2 (.live [3, 1, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [3, 1, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u4_1_6 : value p1023 p3102 1 8 2 (.live [4, 1, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [4, 1, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u5_1_6 : value p1023 p3102 1 8 2 (.live [5, 1, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [5, 1, 6] (by decide +kernel)
theorem p1023p3102q1n7d3m8u1_5_6 : value p1023 p3102 1 7 3 (.live [1, 5, 6] 8) = 360 := by
  refine node p1023 p3102 (states := [.dead, .dead, (.live [2, 1, 6] 1), (.live [3, 1, 6] 1), (.live [4, 1, 6] 1), (.live [5, 1, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u2_1_6 (join4 p1023p3102q1n8d2m1u3_1_6 (join4 p1023p3102q1n8d2m1u4_1_6 (join4 p1023p3102q1n8d2m1u5_1_6 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n8d2m1u3_2_6 : value p1023 p3102 1 8 2 (.live [3, 2, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [3, 2, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u4_2_6 : value p1023 p3102 1 8 2 (.live [4, 2, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [4, 2, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u5_2_6 : value p1023 p3102 1 8 2 (.live [5, 2, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [5, 2, 6] (by decide +kernel)
theorem p1023p3102q1n7d3m8u2_5_6 : value p1023 p3102 1 7 3 (.live [2, 5, 6] 8) = 270 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, (.live [3, 2, 6] 1), (.live [4, 2, 6] 1), (.live [5, 2, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u3_2_6 (join4 p1023p3102q1n8d2m1u4_2_6 (join4 p1023p3102q1n8d2m1u5_2_6 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n8d2m1u4_3_6 : value p1023 p3102 1 8 2 (.live [4, 3, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [4, 3, 6] (by decide +kernel)
theorem p1023p3102q1n8d2m1u5_3_6 : value p1023 p3102 1 8 2 (.live [5, 3, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [5, 3, 6] (by decide +kernel)
theorem p1023p3102q1n7d3m8u3_5_6 : value p1023 p3102 1 7 3 (.live [3, 5, 6] 8) = 180 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, (.live [4, 3, 6] 1), (.live [5, 3, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u4_3_6 (join4 p1023p3102q1n8d2m1u5_3_6 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n8d2m1u5_4_6 : value p1023 p3102 1 8 2 (.live [5, 4, 6] 1) = 90 :=
  forced_value p1023 p3102 1 8 2 1 [5, 4, 6] (by decide +kernel)
theorem p1023p3102q1n7d3m8u4_5_6 : value p1023 p3102 1 7 3 (.live [4, 5, 6] 8) = 90 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4, 6] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u5_4_6 (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) doneSum4))))))))
theorem p1023p3102q1n7d3m8u5_4_6 : value p1023 p3102 1 7 3 (.live [5, 4, 6] 8) = 90 := by
  refine node p1023 p3102 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 (dead p1023 p3102 1 8 2) (join4 p1023p3102q1n8d2m1u7 doneSum4))))))))
theorem p1023p3102q1n6d4m4u4_5 : value p1023 p3102 1 6 4 (.live [4, 5] 4) = 1440 := by
  refine node p1023 p3102 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4, 6] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n7d3m8u0_5_6 (join4 p1023p3102q1n7d3m8u1_5_6 (join4 p1023p3102q1n7d3m8u2_5_6 (join4 p1023p3102q1n7d3m8u3_5_6 (join4 p1023p3102q1n7d3m8u4_5_6 (join4 p1023p3102q1n7d3m8u5_4_6 (join4 p1023p3102q1n7d3m8u6 doneSum4)))))))
theorem p1023p3102q1n5d5m2u4 : value p1023 p3102 1 5 5 (.live [4] 2) = 4500 := by
  refine node p1023 p3102 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n6d4m4u0_5 (join4 p1023p3102q1n6d4m4u1_5 (join4 p1023p3102q1n6d4m4u2_5 (join4 p1023p3102q1n6d4m4u3_5 (join4 p1023p3102q1n6d4m4u4_5 (join4 p1023p3102q1n6d4m4u5 doneSum4))))))
theorem p1023p3102q1n4d6m1u1_0_2 : value p1023 p3102 1 4 6 (.live [1, 0, 2] 1) = 91984 := by
  refine node p1023 p3102 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2] 3), (.live [3] 2), (.live [4] 2)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n5d5m3u0_2 (join4 p1023p3102q1n5d5m3u1_2 (join4 p1023p3102q1n5d5m3u2 (join4 p1023p3102q1n5d5m2u3 (join4 p1023p3102q1n5d5m2u4 doneSum4)))))
theorem p1023p3102p1023q1r6 : (dpRun 4 p1023 p3102 p1023 6).2 = 91984 := by
  exact high_end p1023 p3102 p1023 6 (u := [1, 0, 2]) (by decide) (by decide +kernel) p1023p3102q1n4d6m1u1_0_2
theorem p1023p0213q1n4d3m1u0_2 : value p1023 p0213 1 4 3 (.live [0, 2] 1) = 210 :=
  forced_value p1023 p0213 1 4 3 1 [0, 2] (by decide +kernel)
theorem p1023p0213p0213q1r3 : (dpRun 4 p1023 p0213 p0213 3).2 = 210 := by
  exact high_end p1023 p0213 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p1023p0213q1n4d3m1u0_2
theorem p1023p3102q0n7d3m14u1_0_2 : value p1023 p3102 0 7 3 (.live [1, 0, 2] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [1, 0, 2] (by decide +kernel)
theorem p1023p3102q0n6d4m7u0_1_5 : value p1023 p3102 0 6 4 (.live [0, 1, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, (.live [1, 0, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u1_0_2 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u6 : value p1023 p3102 0 7 3 (.live [6] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [6] (by decide +kernel)
theorem p1023p3102q0n6d4m7u1_0_5 : value p1023 p3102 0 6 4 (.live [1, 0, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u2_0_5 : value p1023 p3102 0 6 4 (.live [2, 0, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u3_0_5 : value p1023 p3102 0 6 4 (.live [3, 0, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u4_0_5 : value p1023 p3102 0 6 4 (.live [4, 0, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u5 : value p1023 p3102 0 6 4 (.live [5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n5d5m3u0_4 : value p1023 p3102 0 5 5 (.live [0, 4] 3) = 26640 := by
  refine node p1023 p3102 (states := [(.live [0, 1, 5] 7), (.live [1, 0, 5] 7), (.live [2, 0, 5] 7), (.live [3, 0, 5] 7), (.live [4, 0, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n6d4m7u0_1_5 (join4 p1023p3102q0n6d4m7u1_0_5 (join4 p1023p3102q0n6d4m7u2_0_5 (join4 p1023p3102q0n6d4m7u3_0_5 (join4 p1023p3102q0n6d4m7u4_0_5 (join4 p1023p3102q0n6d4m7u5 doneSum4))))))
theorem p1023p3102q0n7d3m14u1_0_3 : value p1023 p3102 0 7 3 (.live [1, 0, 3] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [1, 0, 3] (by decide +kernel)
theorem p1023p3102q0n7d3m14u2_0_3 : value p1023 p3102 0 7 3 (.live [2, 0, 3] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 0, 3] (by decide +kernel)
theorem p1023p3102q0n6d4m7u0_2_5 : value p1023 p3102 0 6 4 (.live [0, 2, 5] 7) = 3600 := by
  refine node p1023 p3102 (states := [.full, (.live [1, 0, 3] 14), (.live [2, 0, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u1_0_3 (join4 p1023p3102q0n7d3m14u2_0_3 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u2_1_3 : value p1023 p3102 0 7 3 (.live [2, 1, 3] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 1, 3] (by decide +kernel)
theorem p1023p3102q0n6d4m7u1_2_5 : value p1023 p3102 0 6 4 (.live [1, 2, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, (.live [2, 1, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u2_1_3 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u2_1_5 : value p1023 p3102 0 6 4 (.live [2, 1, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u3_1_5 : value p1023 p3102 0 6 4 (.live [3, 1, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u4_1_5 : value p1023 p3102 0 6 4 (.live [4, 1, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n5d5m3u1_4 : value p1023 p3102 0 5 5 (.live [1, 4] 3) = 25920 := by
  refine node p1023 p3102 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2, 1, 5] 7), (.live [3, 1, 5] 7), (.live [4, 1, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n6d4m7u0_2_5 (join4 p1023p3102q0n6d4m7u1_2_5 (join4 p1023p3102q0n6d4m7u2_1_5 (join4 p1023p3102q0n6d4m7u3_1_5 (join4 p1023p3102q0n6d4m7u4_1_5 (join4 p1023p3102q0n6d4m7u5 doneSum4))))))
theorem p1023p3102q0n7d3m14u1_0_4 : value p1023 p3102 0 7 3 (.live [1, 0, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [1, 0, 4] (by decide +kernel)
theorem p1023p3102q0n7d3m14u2_0_4 : value p1023 p3102 0 7 3 (.live [2, 0, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 0, 4] (by decide +kernel)
theorem p1023p3102q0n7d3m14u3_0_4 : value p1023 p3102 0 7 3 (.live [3, 0, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 0, 4] (by decide +kernel)
theorem p1023p3102q0n6d4m7u0_3_5 : value p1023 p3102 0 6 4 (.live [0, 3, 5] 7) = 2880 := by
  refine node p1023 p3102 (states := [.full, (.live [1, 0, 4] 14), (.live [2, 0, 4] 14), (.live [3, 0, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u1_0_4 (join4 p1023p3102q0n7d3m14u2_0_4 (join4 p1023p3102q0n7d3m14u3_0_4 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u2_1_4 : value p1023 p3102 0 7 3 (.live [2, 1, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 1, 4] (by decide +kernel)
theorem p1023p3102q0n7d3m14u3_1_4 : value p1023 p3102 0 7 3 (.live [3, 1, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 1, 4] (by decide +kernel)
theorem p1023p3102q0n6d4m7u1_3_5 : value p1023 p3102 0 6 4 (.live [1, 3, 5] 7) = 3600 := by
  refine node p1023 p3102 (states := [.full, .full, (.live [2, 1, 4] 14), (.live [3, 1, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u2_1_4 (join4 p1023p3102q0n7d3m14u3_1_4 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u3_2_4 : value p1023 p3102 0 7 3 (.live [3, 2, 4] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 2, 4] (by decide +kernel)
theorem p1023p3102q0n6d4m7u2_3_5 : value p1023 p3102 0 6 4 (.live [2, 3, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, (.live [3, 2, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u3_2_4 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u3_2_5 : value p1023 p3102 0 6 4 (.live [3, 2, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n6d4m7u4_2_5 : value p1023 p3102 0 6 4 (.live [4, 2, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n5d5m3u2_4 : value p1023 p3102 0 5 5 (.live [2, 4] 3) = 24480 := by
  refine node p1023 p3102 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3, 2, 5] 7), (.live [4, 2, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n6d4m7u0_3_5 (join4 p1023p3102q0n6d4m7u1_3_5 (join4 p1023p3102q0n6d4m7u2_3_5 (join4 p1023p3102q0n6d4m7u3_2_5 (join4 p1023p3102q0n6d4m7u4_2_5 (join4 p1023p3102q0n6d4m7u5 doneSum4))))))
theorem p1023p3102q0n7d3m14u1_0_5 : value p1023 p3102 0 7 3 (.live [1, 0, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [1, 0, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u2_0_5 : value p1023 p3102 0 7 3 (.live [2, 0, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 0, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u3_0_5 : value p1023 p3102 0 7 3 (.live [3, 0, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 0, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u4_0_5 : value p1023 p3102 0 7 3 (.live [4, 0, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [4, 0, 5] (by decide +kernel)
theorem p1023p3102q0n6d4m7u0_4_5 : value p1023 p3102 0 6 4 (.live [0, 4, 5] 7) = 2160 := by
  refine node p1023 p3102 (states := [.full, (.live [1, 0, 5] 14), (.live [2, 0, 5] 14), (.live [3, 0, 5] 14), (.live [4, 0, 5] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u1_0_5 (join4 p1023p3102q0n7d3m14u2_0_5 (join4 p1023p3102q0n7d3m14u3_0_5 (join4 p1023p3102q0n7d3m14u4_0_5 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u2_1_5 : value p1023 p3102 0 7 3 (.live [2, 1, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [2, 1, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u3_1_5 : value p1023 p3102 0 7 3 (.live [3, 1, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 1, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u4_1_5 : value p1023 p3102 0 7 3 (.live [4, 1, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [4, 1, 5] (by decide +kernel)
theorem p1023p3102q0n6d4m7u1_4_5 : value p1023 p3102 0 6 4 (.live [1, 4, 5] 7) = 2880 := by
  refine node p1023 p3102 (states := [.full, .full, (.live [2, 1, 5] 14), (.live [3, 1, 5] 14), (.live [4, 1, 5] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u2_1_5 (join4 p1023p3102q0n7d3m14u3_1_5 (join4 p1023p3102q0n7d3m14u4_1_5 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u3_2_5 : value p1023 p3102 0 7 3 (.live [3, 2, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [3, 2, 5] (by decide +kernel)
theorem p1023p3102q0n7d3m14u4_2_5 : value p1023 p3102 0 7 3 (.live [4, 2, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [4, 2, 5] (by decide +kernel)
theorem p1023p3102q0n6d4m7u2_4_5 : value p1023 p3102 0 6 4 (.live [2, 4, 5] 7) = 3600 := by
  refine node p1023 p3102 (states := [.full, .full, .full, (.live [3, 2, 5] 14), (.live [4, 2, 5] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u3_2_5 (join4 p1023p3102q0n7d3m14u4_2_5 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n7d3m14u4_3_5 : value p1023 p3102 0 7 3 (.live [4, 3, 5] 14) = 0 :=
  forced_value p1023 p3102 0 7 3 14 [4, 3, 5] (by decide +kernel)
theorem p1023p3102q0n6d4m7u3_4_5 : value p1023 p3102 0 6 4 (.live [3, 4, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, (.live [4, 3, 5] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u4_3_5 (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u4_3_5 : value p1023 p3102 0 6 4 (.live [4, 3, 5] 7) = 4320 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 p1023p3102q0n7d3m14u6 doneSum4)))))))
theorem p1023p3102q0n5d5m3u3_4 : value p1023 p3102 0 5 5 (.live [3, 4] 3) = 22320 := by
  refine node p1023 p3102 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4, 3, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n6d4m7u0_4_5 (join4 p1023p3102q0n6d4m7u1_4_5 (join4 p1023p3102q0n6d4m7u2_4_5 (join4 p1023p3102q0n6d4m7u3_4_5 (join4 p1023p3102q0n6d4m7u4_3_5 (join4 p1023p3102q0n6d4m7u5 doneSum4))))))
theorem p1023p3102q0n6d4m7u0_5 : value p1023 p3102 0 6 4 (.live [0, 5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u1_5 : value p1023 p3102 0 6 4 (.live [1, 5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u2_5 : value p1023 p3102 0 6 4 (.live [2, 5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u3_5 : value p1023 p3102 0 6 4 (.live [3, 5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n6d4m7u4_5 : value p1023 p3102 0 6 4 (.live [4, 5] 7) = 5040 := by
  refine node p1023 p3102 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) (join4 (full p1023 p3102 0 7 3) doneSum4)))))))
theorem p1023p3102q0n5d5m3u4 : value p1023 p3102 0 5 5 (.live [4] 3) = 30240 := by
  refine node p1023 p3102 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n6d4m7u0_5 (join4 p1023p3102q0n6d4m7u1_5 (join4 p1023p3102q0n6d4m7u2_5 (join4 p1023p3102q0n6d4m7u3_5 (join4 p1023p3102q0n6d4m7u4_5 (join4 p1023p3102q0n6d4m7u5 doneSum4))))))
theorem p1023p3102q0n4d6m1u3 : value p1023 p3102 0 4 6 (.live [3] 1) = 129600 := by
  refine node p1023 p3102 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q0n5d5m3u0_4 (join4 p1023p3102q0n5d5m3u1_4 (join4 p1023p3102q0n5d5m3u2_4 (join4 p1023p3102q0n5d5m3u3_4 (join4 p1023p3102q0n5d5m3u4 doneSum4)))))
theorem p1023p3102p3102q0r6 : (dpRun 4 p1023 p3102 p3102 6).1 = 129600 := by
  exact low_end p1023 p3102 p3102 6 (u := [3]) (by decide) (by decide +kernel) p1023p3102q0n4d6m1u3
theorem p1023p0213q0n5d2m2u0_2 : value p1023 p0213 0 5 2 (.live [0, 2] 2) = 0 :=
  forced_value p1023 p0213 0 5 2 2 [0, 2] (by decide +kernel)
theorem p1023p0213q0n6d1m7u0_2_3 : value p1023 p0213 0 6 1 (.live [0, 2, 3] 7) = 5 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u1_2_3 : value p1023 p0213 0 6 1 (.live [1, 2, 3] 7) = 6 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u2_1_3 : value p1023 p0213 0 6 1 (.live [2, 1, 3] 7) = 5 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u3 : value p1023 p0213 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u4 : value p1023 p0213 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u5 : value p1023 p0213 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n5d2m3u1_2 : value p1023 p0213 0 5 2 (.live [1, 2] 3) = 37 := by
  refine node p1023 p0213 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p0213q0n6d1m7u0_2_3 (join4 p1023p0213q0n6d1m7u1_2_3 (join4 p1023p0213q0n6d1m7u2_1_3 (join4 p1023p0213q0n6d1m7u3 (join4 p1023p0213q0n6d1m7u4 (join4 p1023p0213q0n6d1m7u5 doneSum4))))))
theorem p1023p0213q0n6d1m7u0_3 : value p1023 p0213 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u1_3 : value p1023 p0213 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u2_3 : value p1023 p0213 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n5d2m3u2 : value p1023 p0213 0 5 2 (.live [2] 3) = 42 := by
  refine node p1023 p0213 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p0213q0n6d1m7u0_3 (join4 p1023p0213q0n6d1m7u1_3 (join4 p1023p0213q0n6d1m7u2_3 (join4 p1023p0213q0n6d1m7u3 (join4 p1023p0213q0n6d1m7u4 (join4 p1023p0213q0n6d1m7u5 doneSum4))))))
theorem p1023p0213q0n6d1m7u0_4 : value p1023 p0213 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u1_4 : value p1023 p0213 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u2_4 : value p1023 p0213 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u3_4 : value p1023 p0213 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n5d2m3u3 : value p1023 p0213 0 5 2 (.live [3] 3) = 42 := by
  refine node p1023 p0213 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p0213q0n6d1m7u0_4 (join4 p1023p0213q0n6d1m7u1_4 (join4 p1023p0213q0n6d1m7u2_4 (join4 p1023p0213q0n6d1m7u3_4 (join4 p1023p0213q0n6d1m7u4 (join4 p1023p0213q0n6d1m7u5 doneSum4))))))
theorem p1023p0213q0n6d1m7u0_5 : value p1023 p0213 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u1_5 : value p1023 p0213 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u2_5 : value p1023 p0213 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u3_5 : value p1023 p0213 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n6d1m7u4_5 : value p1023 p0213 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1023p0213q0n5d2m3u4 : value p1023 p0213 0 5 2 (.live [4] 3) = 42 := by
  refine node p1023 p0213 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p0213q0n6d1m7u0_5 (join4 p1023p0213q0n6d1m7u1_5 (join4 p1023p0213q0n6d1m7u2_5 (join4 p1023p0213q0n6d1m7u3_5 (join4 p1023p0213q0n6d1m7u4_5 (join4 p1023p0213q0n6d1m7u5 doneSum4))))))
theorem p1023p0213q0n4d3m1u1_0_2 : value p1023 p0213 0 4 3 (.live [1, 0, 2] 1) = 163 := by
  refine node p1023 p0213 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p1023p0213q0n5d2m2u0_2 (join4 p1023p0213q0n5d2m3u1_2 (join4 p1023p0213q0n5d2m3u2 (join4 p1023p0213q0n5d2m3u3 (join4 p1023p0213q0n5d2m3u4 doneSum4)))))
theorem p1023p0213p1023q0r3 : (dpRun 4 p1023 p0213 p1023 3).1 = 163 := by
  exact low_end p1023 p0213 p1023 3 (u := [1, 0, 2]) (by decide) (by decide +kernel) p1023p0213q0n4d3m1u1_0_2
theorem beatp1023p0213 :
    (dpRun 4 p1023 p3102 p1023 6).2 * (dpRun 4 p1023 p0213 p0213 3).2 <
    (dpRun 4 p1023 p3102 p3102 6).1 * (dpRun 4 p1023 p0213 p1023 3).1 := by
  exact strict p1023p3102p1023q1r6 p1023p0213p0213q1r3 p1023p3102p3102q0r6 p1023p0213p1023q0r3 (by decide)
theorem p1023p1203q1n4d3m1u1_2 : value p1023 p1203 1 4 3 (.live [1, 2] 1) = 210 :=
  forced_value p1023 p1203 1 4 3 1 [1, 2] (by decide +kernel)
theorem p1023p1203p1203q1r3 : (dpRun 4 p1023 p1203 p1203 3).2 = 210 := by
  exact high_end p1023 p1203 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1023p1203q1n4d3m1u1_2
theorem p1023p1203q0n6d1m7u0_1_3 : value p1023 p1203 0 6 1 (.live [0, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u1_0_3 : value p1023 p1203 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u2_0_3 : value p1023 p1203 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u3 : value p1023 p1203 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u4 : value p1023 p1203 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u5 : value p1023 p1203 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n5d2m3u0_2 : value p1023 p1203 0 5 2 (.live [0, 2] 3) = 38 := by
  refine node p1023 p1203 (states := [(.live [0, 1, 3] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p1203q0n6d1m7u0_1_3 (join4 p1023p1203q0n6d1m7u1_0_3 (join4 p1023p1203q0n6d1m7u2_0_3 (join4 p1023p1203q0n6d1m7u3 (join4 p1023p1203q0n6d1m7u4 (join4 p1023p1203q0n6d1m7u5 doneSum4))))))
theorem p1023p1203q0n5d2m2u1_2 : value p1023 p1203 0 5 2 (.live [1, 2] 2) = 0 :=
  forced_value p1023 p1203 0 5 2 2 [1, 2] (by decide +kernel)
theorem p1023p1203q0n6d1m7u0_3 : value p1023 p1203 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u1_3 : value p1023 p1203 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u2_3 : value p1023 p1203 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n5d2m3u2 : value p1023 p1203 0 5 2 (.live [2] 3) = 42 := by
  refine node p1023 p1203 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p1203q0n6d1m7u0_3 (join4 p1023p1203q0n6d1m7u1_3 (join4 p1023p1203q0n6d1m7u2_3 (join4 p1023p1203q0n6d1m7u3 (join4 p1023p1203q0n6d1m7u4 (join4 p1023p1203q0n6d1m7u5 doneSum4))))))
theorem p1023p1203q0n6d1m7u0_4 : value p1023 p1203 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u1_4 : value p1023 p1203 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u2_4 : value p1023 p1203 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u3_4 : value p1023 p1203 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n5d2m3u3 : value p1023 p1203 0 5 2 (.live [3] 3) = 42 := by
  refine node p1023 p1203 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p1203q0n6d1m7u0_4 (join4 p1023p1203q0n6d1m7u1_4 (join4 p1023p1203q0n6d1m7u2_4 (join4 p1023p1203q0n6d1m7u3_4 (join4 p1023p1203q0n6d1m7u4 (join4 p1023p1203q0n6d1m7u5 doneSum4))))))
theorem p1023p1203q0n6d1m7u0_5 : value p1023 p1203 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u1_5 : value p1023 p1203 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u2_5 : value p1023 p1203 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u3_5 : value p1023 p1203 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n6d1m7u4_5 : value p1023 p1203 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1023p1203q0n5d2m3u4 : value p1023 p1203 0 5 2 (.live [4] 3) = 42 := by
  refine node p1023 p1203 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p1203q0n6d1m7u0_5 (join4 p1023p1203q0n6d1m7u1_5 (join4 p1023p1203q0n6d1m7u2_5 (join4 p1023p1203q0n6d1m7u3_5 (join4 p1023p1203q0n6d1m7u4_5 (join4 p1023p1203q0n6d1m7u5 doneSum4))))))
theorem p1023p1203q0n4d3m1u1_0_2 : value p1023 p1203 0 4 3 (.live [1, 0, 2] 1) = 164 := by
  refine node p1023 p1203 (states := [(.live [0, 2] 3), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p1023p1203q0n5d2m3u0_2 (join4 p1023p1203q0n5d2m2u1_2 (join4 p1023p1203q0n5d2m3u2 (join4 p1023p1203q0n5d2m3u3 (join4 p1023p1203q0n5d2m3u4 doneSum4)))))
theorem p1023p1203p1023q0r3 : (dpRun 4 p1023 p1203 p1023 3).1 = 164 := by
  exact low_end p1023 p1203 p1023 3 (u := [1, 0, 2]) (by decide) (by decide +kernel) p1023p1203q0n4d3m1u1_0_2
theorem beatp1023p1203 :
    (dpRun 4 p1023 p3102 p1023 6).2 * (dpRun 4 p1023 p1203 p1203 3).2 <
    (dpRun 4 p1023 p3102 p3102 6).1 * (dpRun 4 p1023 p1203 p1023 3).1 := by
  exact strict p1023p3102p1023q1r6 p1023p1203p1203q1r3 p1023p3102p3102q0r6 p1023p1203p1023q0r3 (by decide)
theorem p1023p2103q1n4d3m1u2 : value p1023 p2103 1 4 3 (.live [2] 1) = 210 :=
  forced_value p1023 p2103 1 4 3 1 [2] (by decide +kernel)
theorem p1023p2103p2103q1r3 : (dpRun 4 p1023 p2103 p2103 3).2 = 210 := by
  exact high_end p1023 p2103 p2103 3 (u := [2]) (by decide) (by decide +kernel) p1023p2103q1n4d3m1u2
theorem p1023p2103q0n6d1m7u0_1_3 : value p1023 p2103 0 6 1 (.live [0, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u1_0_3 : value p1023 p2103 0 6 1 (.live [1, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u2_0_3 : value p1023 p2103 0 6 1 (.live [2, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u3 : value p1023 p2103 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u4 : value p1023 p2103 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u5 : value p1023 p2103 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n5d2m3u0_2 : value p1023 p2103 0 5 2 (.live [0, 2] 3) = 38 := by
  refine node p1023 p2103 (states := [(.live [0, 1, 3] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2103q0n6d1m7u0_1_3 (join4 p1023p2103q0n6d1m7u1_0_3 (join4 p1023p2103q0n6d1m7u2_0_3 (join4 p1023p2103q0n6d1m7u3 (join4 p1023p2103q0n6d1m7u4 (join4 p1023p2103q0n6d1m7u5 doneSum4))))))
theorem p1023p2103q0n6d1m7u0_2_3 : value p1023 p2103 0 6 1 (.live [0, 2, 3] 7) = 5 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u1_2_3 : value p1023 p2103 0 6 1 (.live [1, 2, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u2_1_3 : value p1023 p2103 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1023p2103q0n5d2m3u1_2 : value p1023 p2103 0 5 2 (.live [1, 2] 3) = 38 := by
  refine node p1023 p2103 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2103q0n6d1m7u0_2_3 (join4 p1023p2103q0n6d1m7u1_2_3 (join4 p1023p2103q0n6d1m7u2_1_3 (join4 p1023p2103q0n6d1m7u3 (join4 p1023p2103q0n6d1m7u4 (join4 p1023p2103q0n6d1m7u5 doneSum4))))))
theorem p1023p2103q0n5d2m2u2 : value p1023 p2103 0 5 2 (.live [2] 2) = 0 :=
  forced_value p1023 p2103 0 5 2 2 [2] (by decide +kernel)
theorem p1023p2103q0n6d1m7u0_4 : value p1023 p2103 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u1_4 : value p1023 p2103 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u2_4 : value p1023 p2103 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n6d1m7u3_4 : value p1023 p2103 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1023p2103q0n5d2m3u3 : value p1023 p2103 0 5 2 (.live [3] 3) = 42 := by
  refine node p1023 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1023p2103q0n6d1m7u0_4 (join4 p1023p2103q0n6d1m7u1_4 (join4 p1023p2103q0n6d1m7u2_4 (join4 p1023p2103q0n6d1m7u3_4 (join4 p1023p2103q0n6d1m7u4 (join4 p1023p2103q0n6d1m7u5 doneSum4))))))
theorem p1023p2103q0n6d1m7u0_5 : value p1023 p2103 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
end Races.Cert
