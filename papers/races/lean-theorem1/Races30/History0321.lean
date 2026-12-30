import Races30.History0321Part11
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0321p3021q1n9d1m8u2_7_4 : value p0321 p3021 1 9 1 (.live [2, 7, 4] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u3_7_4 : value p0321 p3021 1 9 1 (.live [3, 7, 4] 8) = 2 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u7_6_3 : value p0321 p3021 1 9 1 (.live [7, 6, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n9d1m8u8_6_3 : value p0321 p3021 1 9 1 (.live [8, 6, 3] 8) = 4 := by
  decide +kernel
theorem p0321p3021q1n8d2m12u6_3 : value p0321 p3021 1 8 2 (.live [6, 3] 12) = 16 := by
  refine node p0321 p3021 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 3] 8), (.live [8, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n9d1m8u0_7_4 (join4 p0321p3021q1n9d1m8u1_7_4 (join4 p0321p3021q1n9d1m8u2_7_4 (join4 p0321p3021q1n9d1m8u3_7_4 (join4 p0321p3021q1n9d1m8u4 (join4 p0321p3021q1n9d1m8u5 (join4 p0321p3021q1n9d1m8u6 (join4 p0321p3021q1n9d1m8u7_6_3 (join4 p0321p3021q1n9d1m8u8_6_3 doneSum4)))))))))
theorem p0321p3021q1n8d2m13u7_3 : value p0321 p3021 1 8 2 (.live [7, 3] 13) = 90 :=
  forced_value p0321 p3021 1 8 2 13 [7, 3] (by decide +kernel)
theorem p0321p3021q1n7d3m14u3_6_5 : value p0321 p3021 1 7 3 (.live [3, 6, 5] 14) = 162 := by
  refine node p0321 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 13)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n8d2m12u0 (join4 p0321p3021q1n8d2m12u1 (join4 p0321p3021q1n8d2m12u2 (join4 p0321p3021q1n8d2m12u3 (join4 p0321p3021q1n8d2m12u4_3 (join4 p0321p3021q1n8d2m12u5_3 (join4 p0321p3021q1n8d2m12u6_3 (join4 p0321p3021q1n8d2m13u7_3 doneSum4))))))))
theorem p0321p3021q1n6d4m7u5_4_3 : value p0321 p3021 1 6 4 (.live [5, 4, 3] 7) = 2810 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 5] 14), (.live [1, 6, 5] 14), (.live [2, 6, 5] 14), (.live [3, 6, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n7d3m14u0_6_5 (join4 p0321p3021q1n7d3m14u1_6_5 (join4 p0321p3021q1n7d3m14u2_6_5 (join4 p0321p3021q1n7d3m14u3_6_5 (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) (join4 (full p0321 p3021 1 7 3) doneSum4)))))))
theorem p0321p3021q1n5d5m3u4_3_0 : value p0321 p3021 1 5 5 (.live [4, 3, 0] 3) = 21443 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 4] 6), (.live [1, 5, 4] 7), (.live [2, 5, 4] 7), (.live [3, 5, 4] 7), (.live [4] 7), (.live [5, 4, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n6d4m6u0_5_4 (join4 p0321p3021q1n6d4m7u1_5_4 (join4 p0321p3021q1n6d4m7u2_5_4 (join4 p0321p3021q1n6d4m7u3_5_4 (join4 p0321p3021q1n6d4m7u4 (join4 p0321p3021q1n6d4m7u5_4_3 doneSum4))))))
theorem p0321p3021q1n4d6m1u3_0 : value p0321 p3021 1 4 6 (.live [3, 0] 1) = 137653 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4, 3, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q1n5d5m3u0_4_1 (join4 p0321p3021q1n5d5m3u1 (join4 p0321p3021q1n5d5m3u2 (join4 p0321p3021q1n5d5m3u3 (join4 p0321p3021q1n5d5m3u4_3_0 doneSum4)))))
theorem p0321p3021p3021q1r6 : (dpRun 4 p0321 p3021 p3021 6).2 = 137653 := by
  exact high_end p0321 p3021 p3021 6 (u := [3, 0]) (by decide) (by decide +kernel) p0321p3021q1n4d6m1u3_0
theorem p0321p3021q0n6d4m7u0 : value p0321 p3021 0 6 4 (.live [0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n6d4m7u1_0 : value p0321 p3021 0 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n6d4m7u2_0 : value p0321 p3021 0 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n6d4m7u3_0 : value p0321 p3021 0 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n6d4m7u4_0 : value p0321 p3021 0 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n6d4m7u5_0 : value p0321 p3021 0 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n5d5m3u0 : value p0321 p3021 0 5 5 (.live [0] 3) = 30240 := by
  refine node p0321 p3021 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n6d4m7u0 (join4 p0321p3021q0n6d4m7u1_0 (join4 p0321p3021q0n6d4m7u2_0 (join4 p0321p3021q0n6d4m7u3_0 (join4 p0321p3021q0n6d4m7u4_0 (join4 p0321p3021q0n6d4m7u5_0 doneSum4))))))
theorem p0321p3021q0n7d3m14u3_0 : value p0321 p3021 0 7 3 (.live [3, 0] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [3, 0] (by decide +kernel)
theorem p0321p3021q0n7d3m14u4_0 : value p0321 p3021 0 7 3 (.live [4, 0] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [4, 0] (by decide +kernel)
theorem p0321p3021q0n7d3m14u5_0 : value p0321 p3021 0 7 3 (.live [5, 0] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [5, 0] (by decide +kernel)
theorem p0321p3021q0n7d3m14u6_0 : value p0321 p3021 0 7 3 (.live [6, 0] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [6, 0] (by decide +kernel)
theorem p0321p3021q0n6d4m7u0_2_1 : value p0321 p3021 0 6 4 (.live [0, 2, 1] 7) = 2160 := by
  refine node p0321 p3021 (states := [.full, .full, .full, (.live [3, 0] 14), (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 p0321p3021q0n7d3m14u3_0 (join4 p0321p3021q0n7d3m14u4_0 (join4 p0321p3021q0n7d3m14u5_0 (join4 p0321p3021q0n7d3m14u6_0 doneSum4)))))))
theorem p0321p3021q0n6d4m7u1 : value p0321 p3021 0 6 4 (.live [1] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_3_2 : value p0321 p3021 0 7 3 (.live [0, 3, 2] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 3, 2] (by decide +kernel)
theorem p0321p3021q0n6d4m7u2_1_0 : value p0321 p3021 0 6 4 (.live [2, 1, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_3_2 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_4_2 : value p0321 p3021 0 7 3 (.live [0, 4, 2] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 4, 2] (by decide +kernel)
theorem p0321p3021q0n6d4m7u3_1_0 : value p0321 p3021 0 6 4 (.live [3, 1, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_4_2 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_5_2 : value p0321 p3021 0 7 3 (.live [0, 5, 2] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 5, 2] (by decide +kernel)
theorem p0321p3021q0n6d4m7u4_1_0 : value p0321 p3021 0 6 4 (.live [4, 1, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_5_2 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_6_2 : value p0321 p3021 0 7 3 (.live [0, 6, 2] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 6, 2] (by decide +kernel)
theorem p0321p3021q0n6d4m7u5_1_0 : value p0321 p3021 0 6 4 (.live [5, 1, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 2] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_6_2 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n5d5m3u1_0 : value p0321 p3021 0 5 5 (.live [1, 0] 3) = 24480 := by
  refine node p0321 p3021 (states := [(.live [0, 2, 1] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n6d4m7u0_2_1 (join4 p0321p3021q0n6d4m7u1 (join4 p0321p3021q0n6d4m7u2_1_0 (join4 p0321p3021q0n6d4m7u3_1_0 (join4 p0321p3021q0n6d4m7u4_1_0 (join4 p0321p3021q0n6d4m7u5_1_0 doneSum4))))))
theorem p0321p3021q0n6d4m7u0_3_1 : value p0321 p3021 0 6 4 (.live [0, 3, 1] 7) = 2880 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 p0321p3021q0n7d3m14u4_0 (join4 p0321p3021q0n7d3m14u5_0 (join4 p0321p3021q0n7d3m14u6_0 doneSum4)))))))
theorem p0321p3021q0n6d4m7u2 : value p0321 p3021 0 6 4 (.live [2] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_4_3 : value p0321 p3021 0 7 3 (.live [0, 4, 3] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 4, 3] (by decide +kernel)
theorem p0321p3021q0n6d4m7u3_2_0 : value p0321 p3021 0 6 4 (.live [3, 2, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_4_3 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_5_3 : value p0321 p3021 0 7 3 (.live [0, 5, 3] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 5, 3] (by decide +kernel)
theorem p0321p3021q0n6d4m7u4_2_0 : value p0321 p3021 0 6 4 (.live [4, 2, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_5_3 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_6_3 : value p0321 p3021 0 7 3 (.live [0, 6, 3] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 6, 3] (by decide +kernel)
theorem p0321p3021q0n6d4m7u5_2_0 : value p0321 p3021 0 6 4 (.live [5, 2, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 3] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_6_3 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n5d5m3u2_0 : value p0321 p3021 0 5 5 (.live [2, 0] 3) = 25920 := by
  refine node p0321 p3021 (states := [(.live [0, 3, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n6d4m7u0_3_1 (join4 p0321p3021q0n6d4m7u1 (join4 p0321p3021q0n6d4m7u2 (join4 p0321p3021q0n6d4m7u3_2_0 (join4 p0321p3021q0n6d4m7u4_2_0 (join4 p0321p3021q0n6d4m7u5_2_0 doneSum4))))))
theorem p0321p3021q0n6d4m7u0_4_1 : value p0321 p3021 0 6 4 (.live [0, 4, 1] 7) = 3600 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 p0321p3021q0n7d3m14u5_0 (join4 p0321p3021q0n7d3m14u6_0 doneSum4)))))))
theorem p0321p3021q0n6d4m7u3 : value p0321 p3021 0 6 4 (.live [3] 7) = 5040 := by
  refine node p0321 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_5_4 : value p0321 p3021 0 7 3 (.live [0, 5, 4] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 5, 4] (by decide +kernel)
theorem p0321p3021q0n6d4m7u4_3_0 : value p0321 p3021 0 6 4 (.live [4, 3, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 5, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_5_4 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n7d3m14u0_6_4 : value p0321 p3021 0 7 3 (.live [0, 6, 4] 14) = 0 :=
  forced_value p0321 p3021 0 7 3 14 [0, 6, 4] (by decide +kernel)
theorem p0321p3021q0n6d4m7u5_3_0 : value p0321 p3021 0 6 4 (.live [5, 3, 0] 7) = 4320 := by
  refine node p0321 p3021 (states := [(.live [0, 6, 4] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n7d3m14u0_6_4 (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) (join4 (full p0321 p3021 0 7 3) doneSum4)))))))
theorem p0321p3021q0n5d5m3u3_0 : value p0321 p3021 0 5 5 (.live [3, 0] 3) = 27360 := by
  refine node p0321 p3021 (states := [(.live [0, 4, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n6d4m7u0_4_1 (join4 p0321p3021q0n6d4m7u1 (join4 p0321p3021q0n6d4m7u2 (join4 p0321p3021q0n6d4m7u3 (join4 p0321p3021q0n6d4m7u4_3_0 (join4 p0321p3021q0n6d4m7u5_3_0 doneSum4))))))
theorem p0321p3021q0n5d5m2u4_0 : value p0321 p3021 0 5 5 (.live [4, 0] 2) = 0 :=
  forced_value p0321 p3021 0 5 5 2 [4, 0] (by decide +kernel)
theorem p0321p3021q0n4d6m1u0_3_2 : value p0321 p3021 0 4 6 (.live [0, 3, 2] 1) = 108000 := by
  refine node p0321 p3021 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 2)]) (by decide +kernel) ?_
  exact (join4 p0321p3021q0n5d5m3u0 (join4 p0321p3021q0n5d5m3u1_0 (join4 p0321p3021q0n5d5m3u2_0 (join4 p0321p3021q0n5d5m3u3_0 (join4 p0321p3021q0n5d5m2u4_0 doneSum4)))))
theorem p0321p3021p0321q0r6 : (dpRun 4 p0321 p3021 p0321 6).1 = 108000 := by
  exact low_end p0321 p3021 p0321 6 (u := [0, 3, 2]) (by decide) (by decide +kernel) p0321p3021q0n4d6m1u0_3_2
theorem beatp0321p3021 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p3021 p3021 6).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p3021 p0321 6).1 := by
  exact strict p0321p1032p0321q1r7 p0321p3021p3021q1r6 p0321p1032p1032q0r7 p0321p3021p0321q0r6 (by decide)
theorem p0321p3120q1n4d3m1u3_1 : value p0321 p3120 1 4 3 (.live [3, 1] 1) = 210 :=
  forced_value p0321 p3120 1 4 3 1 [3, 1] (by decide +kernel)
theorem p0321p3120p3120q1r3 : (dpRun 4 p0321 p3120 p3120 3).2 = 210 := by
  exact high_end p0321 p3120 p3120 3 (u := [3, 1]) (by decide) (by decide +kernel) p0321p3120q1n4d3m1u3_1
theorem p0321p3120q0n6d1m7u0 : value p0321 p3120 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u1_0 : value p0321 p3120 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u2_0 : value p0321 p3120 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u3_0 : value p0321 p3120 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u4_0 : value p0321 p3120 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u5_0 : value p0321 p3120 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0321p3120q0n5d2m3u0 : value p0321 p3120 0 5 2 (.live [0] 3) = 42 := by
  refine node p0321 p3120 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n6d1m7u0 (join4 p0321p3120q0n6d1m7u1_0 (join4 p0321p3120q0n6d1m7u2_0 (join4 p0321p3120q0n6d1m7u3_0 (join4 p0321p3120q0n6d1m7u4_0 (join4 p0321p3120q0n6d1m7u5_0 doneSum4))))))
theorem p0321p3120q0n6d1m7u1_2_0 : value p0321 p3120 0 6 1 (.live [1, 2, 0] 7) = 3 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u2_1_0 : value p0321 p3120 0 6 1 (.live [2, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u3_1_0 : value p0321 p3120 0 6 1 (.live [3, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u4_1_0 : value p0321 p3120 0 6 1 (.live [4, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u5_1_0 : value p0321 p3120 0 6 1 (.live [5, 1, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n5d2m3u1_0 : value p0321 p3120 0 5 2 (.live [1, 0] 3) = 34 := by
  refine node p0321 p3120 (states := [(.live [0] 7), (.live [1, 2, 0] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n6d1m7u0 (join4 p0321p3120q0n6d1m7u1_2_0 (join4 p0321p3120q0n6d1m7u2_1_0 (join4 p0321p3120q0n6d1m7u3_1_0 (join4 p0321p3120q0n6d1m7u4_1_0 (join4 p0321p3120q0n6d1m7u5_1_0 doneSum4))))))
theorem p0321p3120q0n6d1m7u1_3_0 : value p0321 p3120 0 6 1 (.live [1, 3, 0] 7) = 4 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u2_3_0 : value p0321 p3120 0 6 1 (.live [2, 3, 0] 7) = 4 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u3_2_0 : value p0321 p3120 0 6 1 (.live [3, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u4_2_0 : value p0321 p3120 0 6 1 (.live [4, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u5_2_0 : value p0321 p3120 0 6 1 (.live [5, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n5d2m3u2_0 : value p0321 p3120 0 5 2 (.live [2, 0] 3) = 33 := by
  refine node p0321 p3120 (states := [(.live [0] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n6d1m7u0 (join4 p0321p3120q0n6d1m7u1_3_0 (join4 p0321p3120q0n6d1m7u2_3_0 (join4 p0321p3120q0n6d1m7u3_2_0 (join4 p0321p3120q0n6d1m7u4_2_0 (join4 p0321p3120q0n6d1m7u5_2_0 doneSum4))))))
theorem p0321p3120q0n6d1m7u1_4_0 : value p0321 p3120 0 6 1 (.live [1, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u2_4_0 : value p0321 p3120 0 6 1 (.live [2, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u3_4_0 : value p0321 p3120 0 6 1 (.live [3, 4, 0] 7) = 5 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u4_3_0 : value p0321 p3120 0 6 1 (.live [4, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u5_3_0 : value p0321 p3120 0 6 1 (.live [5, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n5d2m3u3_0 : value p0321 p3120 0 5 2 (.live [3, 0] 3) = 34 := by
  refine node p0321 p3120 (states := [(.live [0] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n6d1m7u0 (join4 p0321p3120q0n6d1m7u1_4_0 (join4 p0321p3120q0n6d1m7u2_4_0 (join4 p0321p3120q0n6d1m7u3_4_0 (join4 p0321p3120q0n6d1m7u4_3_0 (join4 p0321p3120q0n6d1m7u5_3_0 doneSum4))))))
theorem p0321p3120q0n6d1m7u1_5_0 : value p0321 p3120 0 6 1 (.live [1, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u2_5_0 : value p0321 p3120 0 6 1 (.live [2, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u3_5_0 : value p0321 p3120 0 6 1 (.live [3, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u4_5_0 : value p0321 p3120 0 6 1 (.live [4, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n6d1m7u5_4_0 : value p0321 p3120 0 6 1 (.live [5, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0321p3120q0n5d2m3u4_0 : value p0321 p3120 0 5 2 (.live [4, 0] 3) = 37 := by
  refine node p0321 p3120 (states := [(.live [0] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n6d1m7u0 (join4 p0321p3120q0n6d1m7u1_5_0 (join4 p0321p3120q0n6d1m7u2_5_0 (join4 p0321p3120q0n6d1m7u3_5_0 (join4 p0321p3120q0n6d1m7u4_5_0 (join4 p0321p3120q0n6d1m7u5_4_0 doneSum4))))))
theorem p0321p3120q0n4d3m1u0 : value p0321 p3120 0 4 3 (.live [0] 1) = 180 := by
  refine node p0321 p3120 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0321p3120q0n5d2m3u0 (join4 p0321p3120q0n5d2m3u1_0 (join4 p0321p3120q0n5d2m3u2_0 (join4 p0321p3120q0n5d2m3u3_0 (join4 p0321p3120q0n5d2m3u4_0 doneSum4)))))
theorem p0321p3120p0321q0r3 : (dpRun 4 p0321 p3120 p0321 3).1 = 180 := by
  exact low_end p0321 p3120 p0321 3 (u := [0]) (by decide) (by decide +kernel) p0321p3120q0n4d3m1u0
theorem beatp0321p3120 :
    (dpRun 4 p0321 p1032 p0321 7).2 * (dpRun 4 p0321 p3120 p3120 3).2 <
    (dpRun 4 p0321 p1032 p1032 7).1 * (dpRun 4 p0321 p3120 p0321 3).1 := by
  exact strict p0321p1032p0321q1r7 p0321p3120p3120q1r3 p0321p1032p1032q0r7 p0321p3120p0321q0r3 (by decide)
#print axioms beatp0321p3120
end Races.Cert
