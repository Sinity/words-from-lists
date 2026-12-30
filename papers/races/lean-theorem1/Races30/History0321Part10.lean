import Races30.History0321Part9
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p3021q1n8d2m8u4 : value p0321 p3021 1 8 2 (.live [4] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u5_4 : value p0321 p3021 1 8 2 (.live [5, 4] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_4 : value p0321 p3021 1 8 2 (.live [6, 4] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_4 : value p0321 p3021 1 8 2 (.live [7, 4] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u4 : value p0321 p3021 1 7 3 (.live [4] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4 (join4 p0321p3021q1n8d2m8u5_4 (join4 p0321p3021q1n8d2m8u6_4 (join4 p0321p3021q1n8d2m8u7_4 doneSum4))))))))
theorem p0321p3021q1n8d2m8u5 : value p0321 p3021 1 8 2 (.live [5] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6_5 : value p0321 p3021 1 8 2 (.live [6, 5] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_5 : value p0321 p3021 1 8 2 (.live [7, 5] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u5 : value p0321 p3021 1 7 3 (.live [5] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4 (join4 p0321p3021q1n8d2m8u5 (join4 p0321p3021q1n8d2m8u6_5 (join4 p0321p3021q1n8d2m8u7_5 doneSum4))))))))
theorem p0321p3021q1n8d2m9u0_7_6 : value p0321 p3021 1 8 2 (.live [0, 7, 6] 9) = 90 :=
  forced_value p0321 p3021 1 8 2 9 [0, 7, 6] (by decide +kernel)
theorem p0321p3021q1n9d1m1u8_1 : value p0321 p3021 1 9 1 (.live [8, 1] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 1] (by decide +kernel)
theorem p0321p3021q1n8d2m8u1_7_6 : value p0321 p3021 1 8 2 (.live [1, 7, 6] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 1] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u8_2 : value p0321 p3021 1 9 1 (.live [8, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u2_7_6 : value p0321 p3021 1 8 2 (.live [2, 7, 6] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 2] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u8_3 : value p0321 p3021 1 9 1 (.live [8, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u3_7_6 : value p0321 p3021 1 8 2 (.live [3, 7, 6] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 3] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_3 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u8_4 : value p0321 p3021 1 9 1 (.live [8, 4] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 4] (by decide +kernel)
theorem p0321p3021q1n8d2m8u4_7_6 : value p0321 p3021 1 8 2 (.live [4, 7, 6] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 4] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_4 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u8_5 : value p0321 p3021 1 9 1 (.live [8, 5] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 5] (by decide +kernel)
theorem p0321p3021q1n8d2m8u5_7_6 : value p0321 p3021 1 8 2 (.live [5, 7, 6] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 5] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_5 doneSum4)))))))))
theorem p0321p3021q1n8d2m8u6 : value p0321 p3021 1 8 2 (.live [6] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_7 : value p0321 p3021 1 9 1 (.live [0, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m1u1_8_7 : value p0321 p3021 1 9 1 (.live [1, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [1, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m1u2_8_7 : value p0321 p3021 1 9 1 (.live [2, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [2, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m1u3_8_7 : value p0321 p3021 1 9 1 (.live [3, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [3, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m1u4_8_7 : value p0321 p3021 1 9 1 (.live [4, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [4, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m1u5_8_7 : value p0321 p3021 1 9 1 (.live [5, 8, 7] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [5, 8, 7] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_6_5 : value p0321 p3021 1 8 2 (.live [7, 6, 5] 8) = 60 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 7] 1), (.live [1, 8, 7] 1), (.live [2, 8, 7] 1), (.live [3, 8, 7] 1), (.live [4, 8, 7] 1), (.live [5, 8, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_7 (join4 p0321p3021q1n9d1m1u1_8_7 (join4 p0321p3021q1n9d1m1u2_8_7 (join4 p0321p3021q1n9d1m1u3_8_7 (join4 p0321p3021q1n9d1m1u4_8_7 (join4 p0321p3021q1n9d1m1u5_8_7 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u6_5_0 : value p0321 p3021 1 7 3 (.live [6, 5, 0] 12) = 200 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 6] 9), (.live [1, 7, 6] 8), (.live [2, 7, 6] 8), (.live [3, 7, 6] 8), (.live [4, 7, 6] 8), (.live [5, 7, 6] 8), (.live [6] 8), (.live [7, 6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m9u0_7_6 (join4 p0321p3021q1n8d2m8u1_7_6 (join4 p0321p3021q1n8d2m8u2_7_6 (join4 p0321p3021q1n8d2m8u3_7_6 (join4 p0321p3021q1n8d2m8u4_7_6 (join4 p0321p3021q1n8d2m8u5_7_6 (join4 p0321p3021q1n8d2m8u6 (join4 p0321p3021q1n8d2m8u7_6_5 doneSum4))))))))
theorem p0321p3021q1n6d4m6u5_0 : value p0321 p3021 1 6 4 (.live [5, 0] 6) = 290 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 1] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4] 12), (.live [5] 12), (.live [6, 5, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n7d3m12u0_6_1 (join4 p0321p3021q1n7d3m12u1 (join4 p0321p3021q1n7d3m12u2 (join4 p0321p3021q1n7d3m12u3 (join4 p0321p3021q1n7d3m12u4 (join4 p0321p3021q1n7d3m12u5 (join4 p0321p3021q1n7d3m12u6_5_0 doneSum4)))))))
theorem p0321p3021q1n5d5m3u0_4_1 : value p0321 p3021 1 5 5 (.live [0, 4, 1] 3) = 25490 := by
  refine node p0321 p3021 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n6d4m7u0 (join4 p0321p3021q1n6d4m7u1_0 (join4 p0321p3021q1n6d4m7u2_0 (join4 p0321p3021q1n6d4m7u3_0 (join4 p0321p3021q1n6d4m7u4_0 (join4 p0321p3021q1n6d4m6u5_0 doneSum4))))))
theorem p0321p3021q1n6d4m7u1 : value p0321 p3021 1 6 4 (.live [1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u2_1 : value p0321 p3021 1 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u3_1 : value p0321 p3021 1 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u4_1 : value p0321 p3021 1 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u5_1 : value p0321 p3021 1 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n5d5m3u1 : value p0321 p3021 1 5 5 (.live [1] 3) = 30240 := by
  refine node p0321 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n6d4m7u0 (join4 p0321p3021q1n6d4m7u1 (join4 p0321p3021q1n6d4m7u2_1 (join4 p0321p3021q1n6d4m7u3_1 (join4 p0321p3021q1n6d4m7u4_1 (join4 p0321p3021q1n6d4m7u5_1 doneSum4))))))
theorem p0321p3021q1n6d4m7u2 : value p0321 p3021 1 6 4 (.live [2] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u3_2 : value p0321 p3021 1 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u4_2 : value p0321 p3021 1 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u5_2 : value p0321 p3021 1 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n5d5m3u2 : value p0321 p3021 1 5 5 (.live [2] 3) = 30240 := by
  refine node p0321 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n6d4m7u0 (join4 p0321p3021q1n6d4m7u1 (join4 p0321p3021q1n6d4m7u2 (join4 p0321p3021q1n6d4m7u3_2 (join4 p0321p3021q1n6d4m7u4_2 (join4 p0321p3021q1n6d4m7u5_2 doneSum4))))))
theorem p0321p3021q1n6d4m7u3 : value p0321 p3021 1 6 4 (.live [3] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u4_3 : value p0321 p3021 1 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n6d4m7u5_3 : value p0321 p3021 1 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n5d5m3u3 : value p0321 p3021 1 5 5 (.live [3] 3) = 30240 := by
  refine node p0321 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n6d4m7u0 (join4 p0321p3021q1n6d4m7u1 (join4 p0321p3021q1n6d4m7u2 (join4 p0321p3021q1n6d4m7u3 (join4 p0321p3021q1n6d4m7u4_3 (join4 p0321p3021q1n6d4m7u5_3 doneSum4))))))
theorem p0321p3021q1n8d2m8u7_0 : value p0321 p3021 1 8 2 (.live [7, 0] 8) = 0 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u0 : value p0321 p3021 1 7 3 (.live [0] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0 (join4 p0321p3021q1n8d2m8u1_0 (join4 p0321p3021q1n8d2m8u2_0 (join4 p0321p3021q1n8d2m8u3_0 (join4 p0321p3021q1n8d2m8u4_0 (join4 p0321p3021q1n8d2m8u5_0 (join4 p0321p3021q1n8d2m8u6_0 (join4 p0321p3021q1n8d2m8u7_0 doneSum4))))))))
theorem p0321p3021q1n9d1m1u3_0 : value p0321 p3021 1 9 1 (.live [3, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [3, 0] (by decide +kernel)
theorem p0321p3021q1n9d1m1u4_0 : value p0321 p3021 1 9 1 (.live [4, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [4, 0] (by decide +kernel)
theorem p0321p3021q1n9d1m1u5_0 : value p0321 p3021 1 9 1 (.live [5, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [5, 0] (by decide +kernel)
theorem p0321p3021q1n9d1m1u6_0 : value p0321 p3021 1 9 1 (.live [6, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [6, 0] (by decide +kernel)
theorem p0321p3021q1n9d1m1u7_0 : value p0321 p3021 1 9 1 (.live [7, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [7, 0] (by decide +kernel)
theorem p0321p3021q1n9d1m1u8_0 : value p0321 p3021 1 9 1 (.live [8, 0] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [8, 0] (by decide +kernel)
theorem p0321p3021q1n8d2m8u0_2_1 : value p0321 p3021 1 8 2 (.live [0, 2, 1] 8) = 60 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u3_0 (join4 p0321p3021q1n9d1m1u4_0 (join4 p0321p3021q1n9d1m1u5_0 (join4 p0321p3021q1n9d1m1u6_0 (join4 p0321p3021q1n9d1m1u7_0 (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_3_2 : value p0321 p3021 1 9 1 (.live [0, 3, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 3, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u2_1_0 : value p0321 p3021 1 8 2 (.live [2, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_3_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_4_2 : value p0321 p3021 1 9 1 (.live [0, 4, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 4, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u3_1_0 : value p0321 p3021 1 8 2 (.live [3, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_4_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_5_2 : value p0321 p3021 1 9 1 (.live [0, 5, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 5, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u4_1_0 : value p0321 p3021 1 8 2 (.live [4, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_5_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_6_2 : value p0321 p3021 1 9 1 (.live [0, 6, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 6, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u5_1_0 : value p0321 p3021 1 8 2 (.live [5, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_6_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_7_2 : value p0321 p3021 1 9 1 (.live [0, 7, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 7, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u6_1_0 : value p0321 p3021 1 8 2 (.live [6, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_7_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_2 : value p0321 p3021 1 9 1 (.live [0, 8, 2] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 2] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_1_0 : value p0321 p3021 1 8 2 (.live [7, 1, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_2 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u1_0 : value p0321 p3021 1 7 3 (.live [1, 0] 12) = 120 := by
  refine node p0321 p3021 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8), (.live [7, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_2_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2_1_0 (join4 p0321p3021q1n8d2m8u3_1_0 (join4 p0321p3021q1n8d2m8u4_1_0 (join4 p0321p3021q1n8d2m8u5_1_0 (join4 p0321p3021q1n8d2m8u6_1_0 (join4 p0321p3021q1n8d2m8u7_1_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u0_3_1 : value p0321 p3021 1 8 2 (.live [0, 3, 1] 8) = 50 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u4_0 (join4 p0321p3021q1n9d1m1u5_0 (join4 p0321p3021q1n9d1m1u6_0 (join4 p0321p3021q1n9d1m1u7_0 (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_4_3 : value p0321 p3021 1 9 1 (.live [0, 4, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 4, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u3_2_0 : value p0321 p3021 1 8 2 (.live [3, 2, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_4_3 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_5_3 : value p0321 p3021 1 9 1 (.live [0, 5, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 5, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u4_2_0 : value p0321 p3021 1 8 2 (.live [4, 2, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_5_3 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_6_3 : value p0321 p3021 1 9 1 (.live [0, 6, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 6, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u5_2_0 : value p0321 p3021 1 8 2 (.live [5, 2, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_6_3 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_7_3 : value p0321 p3021 1 9 1 (.live [0, 7, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 7, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u6_2_0 : value p0321 p3021 1 8 2 (.live [6, 2, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_7_3 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_3 : value p0321 p3021 1 9 1 (.live [0, 8, 3] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 3] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_2_0 : value p0321 p3021 1 8 2 (.live [7, 2, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 3] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_3 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u2_0 : value p0321 p3021 1 7 3 (.live [2, 0] 12) = 100 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8), (.live [7, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_3_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3_2_0 (join4 p0321p3021q1n8d2m8u4_2_0 (join4 p0321p3021q1n8d2m8u5_2_0 (join4 p0321p3021q1n8d2m8u6_2_0 (join4 p0321p3021q1n8d2m8u7_2_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u0_4_1 : value p0321 p3021 1 8 2 (.live [0, 4, 1] 8) = 40 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u5_0 (join4 p0321p3021q1n9d1m1u6_0 (join4 p0321p3021q1n9d1m1u7_0 (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_5_4 : value p0321 p3021 1 9 1 (.live [0, 5, 4] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 5, 4] (by decide +kernel)
theorem p0321p3021q1n8d2m8u4_3_0 : value p0321 p3021 1 8 2 (.live [4, 3, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_5_4 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_6_4 : value p0321 p3021 1 9 1 (.live [0, 6, 4] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 6, 4] (by decide +kernel)
theorem p0321p3021q1n8d2m8u5_3_0 : value p0321 p3021 1 8 2 (.live [5, 3, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_6_4 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_7_4 : value p0321 p3021 1 9 1 (.live [0, 7, 4] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 7, 4] (by decide +kernel)
theorem p0321p3021q1n8d2m8u6_3_0 : value p0321 p3021 1 8 2 (.live [6, 3, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_7_4 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_4 : value p0321 p3021 1 9 1 (.live [0, 8, 4] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 4] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_3_0 : value p0321 p3021 1 8 2 (.live [7, 3, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 4] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_4 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u3_0 : value p0321 p3021 1 7 3 (.live [3, 0] 12) = 80 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8), (.live [7, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_4_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4_3_0 (join4 p0321p3021q1n8d2m8u5_3_0 (join4 p0321p3021q1n8d2m8u6_3_0 (join4 p0321p3021q1n8d2m8u7_3_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u0_5_1 : value p0321 p3021 1 8 2 (.live [0, 5, 1] 8) = 30 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 0] 1), (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u6_0 (join4 p0321p3021q1n9d1m1u7_0 (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_6_5 : value p0321 p3021 1 9 1 (.live [0, 6, 5] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 6, 5] (by decide +kernel)
theorem p0321p3021q1n8d2m8u5_4_0 : value p0321 p3021 1 8 2 (.live [5, 4, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_6_5 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_7_5 : value p0321 p3021 1 9 1 (.live [0, 7, 5] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 7, 5] (by decide +kernel)
theorem p0321p3021q1n8d2m8u6_4_0 : value p0321 p3021 1 8 2 (.live [6, 4, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_7_5 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_5 : value p0321 p3021 1 9 1 (.live [0, 8, 5] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 5] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_4_0 : value p0321 p3021 1 8 2 (.live [7, 4, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 5] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_5 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u4_0 : value p0321 p3021 1 7 3 (.live [4, 0] 12) = 60 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8), (.live [7, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_5_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4 (join4 p0321p3021q1n8d2m8u5_4_0 (join4 p0321p3021q1n8d2m8u6_4_0 (join4 p0321p3021q1n8d2m8u7_4_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u0_6_1 : value p0321 p3021 1 8 2 (.live [0, 6, 1] 8) = 20 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 0] 1), (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u7_0 (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_7_6 : value p0321 p3021 1 9 1 (.live [0, 7, 6] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 7, 6] (by decide +kernel)
theorem p0321p3021q1n8d2m8u6_5_0 : value p0321 p3021 1 8 2 (.live [6, 5, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_7_6 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n9d1m1u0_8_6 : value p0321 p3021 1 9 1 (.live [0, 8, 6] 1) = 10 :=
  forced_value p0321 p3021 1 9 1 1 [0, 8, 6] (by decide +kernel)
theorem p0321p3021q1n8d2m8u7_5_0 : value p0321 p3021 1 8 2 (.live [7, 5, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 6] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_6 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u5_0 : value p0321 p3021 1 7 3 (.live [5, 0] 12) = 40 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8), (.live [7, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_6_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4 (join4 p0321p3021q1n8d2m8u5 (join4 p0321p3021q1n8d2m8u6_5_0 (join4 p0321p3021q1n8d2m8u7_5_0 doneSum4))))))))
theorem p0321p3021q1n8d2m8u0_7_1 : value p0321 p3021 1 8 2 (.live [0, 7, 1] 8) = 10 := by
  refine node p0321 p3021 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 p0321p3021q1n9d1m1u8_0 doneSum4)))))))))
theorem p0321p3021q1n8d2m8u7_6_0 : value p0321 p3021 1 8 2 (.live [7, 6, 0] 8) = 10 := by
  refine node p0321 p3021 (states := [(.live [0, 8, 7] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m1u0_8_7 (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) (join4 (dead p0321 p3021 1 9 1) doneSum4)))))))))
theorem p0321p3021q1n7d3m12u6_0 : value p0321 p3021 1 7 3 (.live [6, 0] 12) = 20 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m8u0_7_1 (join4 p0321p3021q1n8d2m8u1 (join4 p0321p3021q1n8d2m8u2 (join4 p0321p3021q1n8d2m8u3 (join4 p0321p3021q1n8d2m8u4 (join4 p0321p3021q1n8d2m8u5 (join4 p0321p3021q1n8d2m8u6 (join4 p0321p3021q1n8d2m8u7_6_0 doneSum4))))))))
theorem p0321p3021q1n6d4m6u0_5_4 : value p0321 p3021 1 6 4 (.live [0, 5, 4] 6) = 420 := by
  refine node p0321 p3021 (states := [(.live [0] 12), (.live [1, 0] 12), (.live [2, 0] 12), (.live [3, 0] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n7d3m12u0 (join4 p0321p3021q1n7d3m12u1_0 (join4 p0321p3021q1n7d3m12u2_0 (join4 p0321p3021q1n7d3m12u3_0 (join4 p0321p3021q1n7d3m12u4_0 (join4 p0321p3021q1n7d3m12u5_0 (join4 p0321p3021q1n7d3m12u6_0 doneSum4)))))))
theorem p0321p3021q1n9d1m8u0 : value p0321 p3021 1 9 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u1_0 : value p0321 p3021 1 9 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_0 : value p0321 p3021 1 9 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_0 : value p0321 p3021 1 9 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_0 : value p0321 p3021 1 9 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_0 : value p0321 p3021 1 9 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_0 : value p0321 p3021 1 9 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_0 : value p0321 p3021 1 9 1 (.live [7, 0] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m9u8_0 : value p0321 p3021 1 9 1 (.live [8, 0] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [8, 0] (by decide +kernel)
theorem p0321p3021q1n8d2m12u0_7_2 : value p0321 p3021 1 8 2 (.live [0, 7, 2] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1_0 (join4 p0321p3021q1n9d1m8u2_0 (join4 p0321p3021q1n9d1m8u3_0 (join4 p0321p3021q1n9d1m8u4_0 (join4 p0321p3021q1n9d1m8u5_0 (join4 p0321p3021q1n9d1m8u6_0 (join4 p0321p3021q1n9d1m8u7_0 (join4 p0321p3021q1n9d1m9u8_0 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u1 : value p0321 p3021 1 9 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u2_1 : value p0321 p3021 1 9 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_1 : value p0321 p3021 1 9 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_1 : value p0321 p3021 1 9 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_1 : value p0321 p3021 1 9 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_1 : value p0321 p3021 1 9 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_1 : value p0321 p3021 1 9 1 (.live [7, 1] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m9u8_1 : value p0321 p3021 1 9 1 (.live [8, 1] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [8, 1] (by decide +kernel)
theorem p0321p3021q1n8d2m12u1_7_2 : value p0321 p3021 1 8 2 (.live [1, 7, 2] 12) = 10 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 9)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2_1 (join4 p0321p3021q1n9d1m8u3_1 (join4 p0321p3021q1n9d1m8u4_1 (join4 p0321p3021q1n9d1m8u5_1 (join4 p0321p3021q1n9d1m8u6_1 (join4 p0321p3021q1n9d1m8u7_1 (join4 p0321p3021q1n9d1m9u8_1 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u2 : value p0321 p3021 1 9 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_2 : value p0321 p3021 1 9 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_2 : value p0321 p3021 1 9 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_2 : value p0321 p3021 1 9 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_2 : value p0321 p3021 1 9 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_2 : value p0321 p3021 1 9 1 (.live [7, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_2 : value p0321 p3021 1 9 1 (.live [8, 2] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u2 : value p0321 p3021 1 8 2 (.live [2] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3_2 (join4 p0321p3021q1n9d1m8u4_2 (join4 p0321p3021q1n9d1m8u5_2 (join4 p0321p3021q1n9d1m8u6_2 (join4 p0321p3021q1n9d1m8u7_2 (join4 p0321p3021q1n9d1m8u8_2 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u3 : value p0321 p3021 1 9 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u4_3 : value p0321 p3021 1 9 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_3 : value p0321 p3021 1 9 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_3 : value p0321 p3021 1 9 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_3 : value p0321 p3021 1 9 1 (.live [7, 3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_3 : value p0321 p3021 1 9 1 (.live [8, 3] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u3 : value p0321 p3021 1 8 2 (.live [3] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4_3 (join4 p0321p3021q1n9d1m8u5_3 (join4 p0321p3021q1n9d1m8u6_3 (join4 p0321p3021q1n9d1m8u7_3 (join4 p0321p3021q1n9d1m8u8_3 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u4 : value p0321 p3021 1 9 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u5_4 : value p0321 p3021 1 9 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_4 : value p0321 p3021 1 9 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_4 : value p0321 p3021 1 9 1 (.live [7, 4] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_4 : value p0321 p3021 1 9 1 (.live [8, 4] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u4 : value p0321 p3021 1 8 2 (.live [4] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5_4 (join4 p0321p3021q1n9d1m8u6_4 (join4 p0321p3021q1n9d1m8u7_4 (join4 p0321p3021q1n9d1m8u8_4 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u5 : value p0321 p3021 1 9 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u6_5 : value p0321 p3021 1 9 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_5 : value p0321 p3021 1 9 1 (.live [7, 5] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_5 : value p0321 p3021 1 9 1 (.live [8, 5] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u5 : value p0321 p3021 1 8 2 (.live [5] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5] 8), (.live [7, 5] 8), (.live [8, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6_5 (join4 p0321p3021q1n9d1m8u7_5 (join4 p0321p3021q1n9d1m8u8_5 doneSum4)))))))))
theorem p0321p3021q1n9d1m8u6 : value p0321 p3021 1 9 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_6 : value p0321 p3021 1 9 1 (.live [7, 6] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_6 : value p0321 p3021 1 9 1 (.live [8, 6] 8) = 0 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u6 : value p0321 p3021 1 8 2 (.live [6] 12) = 0 := by
  refine node p0321 p3021 (states := [(.live [0] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6] 8), (.live [8, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0 (join4 p0321p3021q1n9d1m8u1 (join4 p0321p3021q1n9d1m8u2 (join4 p0321p3021q1n9d1m8u3 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6 (join4 p0321p3021q1n9d1m8u7_6 (join4 p0321p3021q1n9d1m8u8_6 doneSum4)))))))))
theorem p0321p3021q1n9d1m9u0_8_7 : value p0321 p3021 1 9 1 (.live [0, 8, 7] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [0, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m9u1_8_7 : value p0321 p3021 1 9 1 (.live [1, 8, 7] 9) = 10 :=
  forced_value p0321 p3021 1 9 1 9 [1, 8, 7] (by decide +kernel)
theorem p0321p3021q1n9d1m8u2_8_7 : value p0321 p3021 1 9 1 (.live [2, 8, 7] 8) = 1 := by
  decide +kernel
end Races.Cert
