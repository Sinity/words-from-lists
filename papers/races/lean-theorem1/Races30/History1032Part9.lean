import Races30.History1032Part8
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1032p2310q1n9d1m8u0_8_6 : value p1032 p2310 1 9 1 (.live [0, 8, 6] 8) = 6 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u1_8_6 : value p1032 p2310 1 9 1 (.live [1, 8, 6] 8) = 5 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u2_8_6 : value p1032 p2310 1 9 1 (.live [2, 8, 6] 8) = 4 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u3_8_6 : value p1032 p2310 1 9 1 (.live [3, 8, 6] 8) = 3 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u4_8_6 : value p1032 p2310 1 9 1 (.live [4, 8, 6] 8) = 2 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u5_8_6 : value p1032 p2310 1 9 1 (.live [5, 8, 6] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n9d1m8u8_7_5 : value p1032 p2310 1 9 1 (.live [8, 7, 5] 8) = 1 := by
  decide +kernel
theorem p1032p2310q1n8d2m12u7_5 : value p1032 p2310 1 8 2 (.live [7, 5] 12) = 22 := by
  refine node p1032 p2310 (states := [(.live [0, 8, 6] 8), (.live [1, 8, 6] 8), (.live [2, 8, 6] 8), (.live [3, 8, 6] 8), (.live [4, 8, 6] 8), (.live [5, 8, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8, 7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n9d1m8u0_8_6 (join4 p1032p2310q1n9d1m8u1_8_6 (join4 p1032p2310q1n9d1m8u2_8_6 (join4 p1032p2310q1n9d1m8u3_8_6 (join4 p1032p2310q1n9d1m8u4_8_6 (join4 p1032p2310q1n9d1m8u5_8_6 (join4 p1032p2310q1n9d1m8u6 (join4 p1032p2310q1n9d1m8u7 (join4 p1032p2310q1n9d1m8u8_7_5 doneSum4)))))))))
theorem p1032p2310q1n7d3m14u5 : value p1032 p2310 1 7 3 (.live [5] 14) = 46 := by
  refine node p1032 p2310 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4] 12), (.live [5] 12), (.live [6, 5] 12), (.live [7, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n8d2m12u0 (join4 p1032p2310q1n8d2m12u1 (join4 p1032p2310q1n8d2m12u2 (join4 p1032p2310q1n8d2m12u3 (join4 p1032p2310q1n8d2m12u4 (join4 p1032p2310q1n8d2m12u5 (join4 p1032p2310q1n8d2m12u6_5 (join4 p1032p2310q1n8d2m12u7_5 doneSum4))))))))
theorem p1032p2310q1n6d4m7u5_3_2 : value p1032 p2310 1 6 4 (.live [5, 3, 2] 7) = 3701 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, (.live [4] 14), (.live [5] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u4 (join4 p1032p2310q1n7d3m14u5 (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n5d5m3u3_2 : value p1032 p2310 1 5 5 (.live [3, 2] 3) = 25260 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 3] 7), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3] 7), (.live [4, 3, 2] 7), (.live [5, 3, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n6d4m7u0_4_3 (join4 p1032p2310q1n6d4m7u1_4_3 (join4 p1032p2310q1n6d4m7u2_4_3 (join4 p1032p2310q1n6d4m7u3 (join4 p1032p2310q1n6d4m7u4_3_2 (join4 p1032p2310q1n6d4m7u5_3_2 doneSum4))))))
theorem p1032p2310q1n6d4m7u0_5_3 : value p1032 p2310 1 6 4 (.live [0, 5, 3] 7) = 3569 := by
  refine node p1032 p2310 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), (.live [3, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u1_0 (join4 p1032p2310q1n7d3m14u2_0 (join4 p1032p2310q1n7d3m14u3_0 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u1_5_3 : value p1032 p2310 1 6 4 (.live [1, 5, 3] 7) = 4035 := by
  refine node p1032 p2310 (states := [.full, .full, (.live [2, 1] 14), (.live [3, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u2_1 (join4 p1032p2310q1n7d3m14u3_1 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u2_5_3 : value p1032 p2310 1 6 4 (.live [2, 5, 3] 7) = 4540 := by
  refine node p1032 p2310 (states := [.full, .full, .full, (.live [3, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u3_2 (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u4 : value p1032 p2310 1 6 4 (.live [4] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n6d4m7u5_4_2 : value p1032 p2310 1 6 4 (.live [5, 4, 2] 7) = 4366 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, (.live [5] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 (full p1032 p2310 1 7 3) (join4 p1032p2310q1n7d3m14u5 (join4 (full p1032 p2310 1 7 3) doneSum4)))))))
theorem p1032p2310q1n5d5m3u4_2 : value p1032 p2310 1 5 5 (.live [4, 2] 3) = 26590 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 3] 7), (.live [1, 5, 3] 7), (.live [2, 5, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n6d4m7u0_5_3 (join4 p1032p2310q1n6d4m7u1_5_3 (join4 p1032p2310q1n6d4m7u2_5_3 (join4 p1032p2310q1n6d4m7u3 (join4 p1032p2310q1n6d4m7u4 (join4 p1032p2310q1n6d4m7u5_4_2 doneSum4))))))
theorem p1032p2310q1n4d6m1u2 : value p1032 p2310 1 4 6 (.live [2] 1) = 142570 := by
  refine node p1032 p2310 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3, 2] 3), (.live [4, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q1n5d5m3u0 (join4 p1032p2310q1n5d5m3u1 (join4 p1032p2310q1n5d5m3u2 (join4 p1032p2310q1n5d5m3u3_2 (join4 p1032p2310q1n5d5m3u4_2 doneSum4)))))
theorem p1032p2310p2310q1r6 : (dpRun 4 p1032 p2310 p2310 6).2 = 142570 := by
  exact high_end p1032 p2310 p2310 6 (u := [2]) (by decide) (by decide +kernel) p1032p2310q1n4d6m1u2
theorem p1032p2310q0n6d4m7u0 : value p1032 p2310 0 6 4 (.live [0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m6u1_0 : value p1032 p2310 0 6 4 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p2310 0 6 4 6 [1, 0] (by decide +kernel)
theorem p1032p2310q0n6d4m7u2_0 : value p1032 p2310 0 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u3_0 : value p1032 p2310 0 6 4 (.live [3, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u4_0 : value p1032 p2310 0 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u5_0 : value p1032 p2310 0 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n5d5m3u0_2_1 : value p1032 p2310 0 5 5 (.live [0, 2, 1] 3) = 25200 := by
  refine node p1032 p2310 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n6d4m7u0 (join4 p1032p2310q0n6d4m6u1_0 (join4 p1032p2310q0n6d4m7u2_0 (join4 p1032p2310q0n6d4m7u3_0 (join4 p1032p2310q0n6d4m7u4_0 (join4 p1032p2310q0n6d4m7u5_0 doneSum4))))))
theorem p1032p2310q0n6d4m7u1 : value p1032 p2310 0 6 4 (.live [1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u2_1 : value p1032 p2310 0 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u3_1 : value p1032 p2310 0 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u4_1 : value p1032 p2310 0 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u5_1 : value p1032 p2310 0 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n5d5m3u1 : value p1032 p2310 0 5 5 (.live [1] 3) = 30240 := by
  refine node p1032 p2310 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n6d4m7u0 (join4 p1032p2310q0n6d4m7u1 (join4 p1032p2310q0n6d4m7u2_1 (join4 p1032p2310q0n6d4m7u3_1 (join4 p1032p2310q0n6d4m7u4_1 (join4 p1032p2310q0n6d4m7u5_1 doneSum4))))))
theorem p1032p2310q0n7d3m14u1_0 : value p1032 p2310 0 7 3 (.live [1, 0] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [1, 0] (by decide +kernel)
theorem p1032p2310q0n7d3m14u2_0 : value p1032 p2310 0 7 3 (.live [2, 0] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [2, 0] (by decide +kernel)
theorem p1032p2310q0n6d4m7u0_3_2 : value p1032 p2310 0 6 4 (.live [0, 3, 2] 7) = 3600 := by
  refine node p1032 p2310 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u1_0 (join4 p1032p2310q0n7d3m14u2_0 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n7d3m14u2_1 : value p1032 p2310 0 7 3 (.live [2, 1] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [2, 1] (by decide +kernel)
theorem p1032p2310q0n6d4m7u1_3_2 : value p1032 p2310 0 6 4 (.live [1, 3, 2] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u2_1 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m6u2 : value p1032 p2310 0 6 4 (.live [2] 6) = 0 :=
  forced_value p1032 p2310 0 6 4 6 [2] (by decide +kernel)
theorem p1032p2310q0n7d3m14u3 : value p1032 p2310 0 7 3 (.live [3] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [3] (by decide +kernel)
theorem p1032p2310q0n6d4m7u3_2_1 : value p1032 p2310 0 6 4 (.live [3, 2, 1] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, .full, (.live [3] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u3 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n7d3m14u4 : value p1032 p2310 0 7 3 (.live [4] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [4] (by decide +kernel)
theorem p1032p2310q0n6d4m7u4_2_1 : value p1032 p2310 0 6 4 (.live [4, 2, 1] 7) = 3600 := by
  refine node p1032 p2310 (states := [.full, .full, .full, (.live [3] 14), (.live [4] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u3 (join4 p1032p2310q0n7d3m14u4 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n7d3m14u5 : value p1032 p2310 0 7 3 (.live [5] 14) = 0 :=
  forced_value p1032 p2310 0 7 3 14 [5] (by decide +kernel)
theorem p1032p2310q0n6d4m7u5_2_1 : value p1032 p2310 0 6 4 (.live [5, 2, 1] 7) = 2880 := by
  refine node p1032 p2310 (states := [.full, .full, .full, (.live [3] 14), (.live [4] 14), (.live [5] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u3 (join4 p1032p2310q0n7d3m14u4 (join4 p1032p2310q0n7d3m14u5 (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n5d5m3u2_1_0 : value p1032 p2310 0 5 5 (.live [2, 1, 0] 3) = 18720 := by
  refine node p1032 p2310 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 6), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n6d4m7u0_3_2 (join4 p1032p2310q0n6d4m7u1_3_2 (join4 p1032p2310q0n6d4m6u2 (join4 p1032p2310q0n6d4m7u3_2_1 (join4 p1032p2310q0n6d4m7u4_2_1 (join4 p1032p2310q0n6d4m7u5_2_1 doneSum4))))))
theorem p1032p2310q0n6d4m7u0_4_2 : value p1032 p2310 0 6 4 (.live [0, 4, 2] 7) = 3600 := by
  refine node p1032 p2310 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u1_0 (join4 p1032p2310q0n7d3m14u2_0 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u1_4_2 : value p1032 p2310 0 6 4 (.live [1, 4, 2] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u2_1 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m6u3 : value p1032 p2310 0 6 4 (.live [3] 6) = 0 :=
  forced_value p1032 p2310 0 6 4 6 [3] (by decide +kernel)
theorem p1032p2310q0n6d4m7u4_3_1 : value p1032 p2310 0 6 4 (.live [4, 3, 1] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, (.live [4] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u4 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u5_3_1 : value p1032 p2310 0 6 4 (.live [5, 3, 1] 7) = 3600 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, (.live [4] 14), (.live [5] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u4 (join4 p1032p2310q0n7d3m14u5 (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n5d5m3u3_1_0 : value p1032 p2310 0 5 5 (.live [3, 1, 0] 3) = 15840 := by
  refine node p1032 p2310 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 6), (.live [3] 6), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n6d4m7u0_4_2 (join4 p1032p2310q0n6d4m7u1_4_2 (join4 p1032p2310q0n6d4m6u2 (join4 p1032p2310q0n6d4m6u3 (join4 p1032p2310q0n6d4m7u4_3_1 (join4 p1032p2310q0n6d4m7u5_3_1 doneSum4))))))
theorem p1032p2310q0n6d4m7u0_5_2 : value p1032 p2310 0 6 4 (.live [0, 5, 2] 7) = 3600 := by
  refine node p1032 p2310 (states := [.full, (.live [1, 0] 14), (.live [2, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u1_0 (join4 p1032p2310q0n7d3m14u2_0 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m7u1_5_2 : value p1032 p2310 0 6 4 (.live [1, 5, 2] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u2_1 (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n6d4m6u4 : value p1032 p2310 0 6 4 (.live [4] 6) = 0 :=
  forced_value p1032 p2310 0 6 4 6 [4] (by decide +kernel)
theorem p1032p2310q0n6d4m7u5_4_1 : value p1032 p2310 0 6 4 (.live [5, 4, 1] 7) = 4320 := by
  refine node p1032 p2310 (states := [.full, .full, .full, .full, .full, (.live [5] 14), .full]) (by decide +kernel) ?_
  exact (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 (full p1032 p2310 0 7 3) (join4 p1032p2310q0n7d3m14u5 (join4 (full p1032 p2310 0 7 3) doneSum4)))))))
theorem p1032p2310q0n5d5m3u4_1_0 : value p1032 p2310 0 5 5 (.live [4, 1, 0] 3) = 12240 := by
  refine node p1032 p2310 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n6d4m7u0_5_2 (join4 p1032p2310q0n6d4m7u1_5_2 (join4 p1032p2310q0n6d4m6u2 (join4 p1032p2310q0n6d4m6u3 (join4 p1032p2310q0n6d4m6u4 (join4 p1032p2310q0n6d4m7u5_4_1 doneSum4))))))
theorem p1032p2310q0n4d6m1u1_0 : value p1032 p2310 0 4 6 (.live [1, 0] 1) = 102240 := by
  refine node p1032 p2310 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1, 0] 3), (.live [3, 1, 0] 3), (.live [4, 1, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p2310q0n5d5m3u0_2_1 (join4 p1032p2310q0n5d5m3u1 (join4 p1032p2310q0n5d5m3u2_1_0 (join4 p1032p2310q0n5d5m3u3_1_0 (join4 p1032p2310q0n5d5m3u4_1_0 doneSum4)))))
theorem p1032p2310p1032q0r6 : (dpRun 4 p1032 p2310 p1032 6).1 = 102240 := by
  exact low_end p1032 p2310 p1032 6 (u := [1, 0]) (by decide) (by decide +kernel) p1032p2310q0n4d6m1u1_0
theorem beatp1032p2310 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p2310 p2310 6).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p2310 p1032 6).1 := by
  exact strict p1032p2103p1032q1r7 p1032p2310p2310q1r6 p1032p2103p2103q0r7 p1032p2310p1032q0r6 (by decide)
theorem p1032p3021q1n4d3m1u3_0 : value p1032 p3021 1 4 3 (.live [3, 0] 1) = 210 :=
  forced_value p1032 p3021 1 4 3 1 [3, 0] (by decide +kernel)
theorem p1032p3021p3021q1r3 : (dpRun 4 p1032 p3021 p3021 3).2 = 210 := by
  exact high_end p1032 p3021 p3021 3 (u := [3, 0]) (by decide) (by decide +kernel) p1032p3021q1n4d3m1u3_0
theorem p1032p3021q0n6d1m7u0 : value p1032 p3021 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m6u1_0 : value p1032 p3021 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p3021 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p3021q0n6d1m7u2_0 : value p1032 p3021 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m6u3_0 : value p1032 p3021 0 6 1 (.live [3, 0] 6) = 0 :=
  forced_value p1032 p3021 0 6 1 6 [3, 0] (by decide +kernel)
theorem p1032p3021q0n6d1m6u4_0 : value p1032 p3021 0 6 1 (.live [4, 0] 6) = 0 :=
  forced_value p1032 p3021 0 6 1 6 [4, 0] (by decide +kernel)
theorem p1032p3021q0n6d1m6u5_0 : value p1032 p3021 0 6 1 (.live [5, 0] 6) = 0 :=
  forced_value p1032 p3021 0 6 1 6 [5, 0] (by decide +kernel)
theorem p1032p3021q0n5d2m3u0_2_1 : value p1032 p3021 0 5 2 (.live [0, 2, 1] 3) = 14 := by
  refine node p1032 p3021 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n6d1m7u0 (join4 p1032p3021q0n6d1m6u1_0 (join4 p1032p3021q0n6d1m7u2_0 (join4 p1032p3021q0n6d1m6u3_0 (join4 p1032p3021q0n6d1m6u4_0 (join4 p1032p3021q0n6d1m6u5_0 doneSum4))))))
theorem p1032p3021q0n6d1m7u1 : value p1032 p3021 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u2_1 : value p1032 p3021 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u3_1 : value p1032 p3021 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u4_1 : value p1032 p3021 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u5_1 : value p1032 p3021 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n5d2m3u1 : value p1032 p3021 0 5 2 (.live [1] 3) = 42 := by
  refine node p1032 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n6d1m7u0 (join4 p1032p3021q0n6d1m7u1 (join4 p1032p3021q0n6d1m7u2_1 (join4 p1032p3021q0n6d1m7u3_1 (join4 p1032p3021q0n6d1m7u4_1 (join4 p1032p3021q0n6d1m7u5_1 doneSum4))))))
theorem p1032p3021q0n6d1m7u0_3_2 : value p1032 p3021 0 6 1 (.live [0, 3, 2] 7) = 2 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u1_3_2 : value p1032 p3021 0 6 1 (.live [1, 3, 2] 7) = 3 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u2 : value p1032 p3021 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u3_2 : value p1032 p3021 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u4_2 : value p1032 p3021 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u5_2 : value p1032 p3021 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n5d2m3u2_1 : value p1032 p3021 0 5 2 (.live [2, 1] 3) = 33 := by
  refine node p1032 p3021 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n6d1m7u0_3_2 (join4 p1032p3021q0n6d1m7u1_3_2 (join4 p1032p3021q0n6d1m7u2 (join4 p1032p3021q0n6d1m7u3_2 (join4 p1032p3021q0n6d1m7u4_2 (join4 p1032p3021q0n6d1m7u5_2 doneSum4))))))
theorem p1032p3021q0n6d1m7u0_4_2 : value p1032 p3021 0 6 1 (.live [0, 4, 2] 7) = 3 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u1_4_2 : value p1032 p3021 0 6 1 (.live [1, 4, 2] 7) = 4 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u3 : value p1032 p3021 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u4_3 : value p1032 p3021 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u5_3 : value p1032 p3021 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n5d2m3u3_1 : value p1032 p3021 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1032 p3021 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n6d1m7u0_4_2 (join4 p1032p3021q0n6d1m7u1_4_2 (join4 p1032p3021q0n6d1m7u2 (join4 p1032p3021q0n6d1m7u3 (join4 p1032p3021q0n6d1m7u4_3 (join4 p1032p3021q0n6d1m7u5_3 doneSum4))))))
theorem p1032p3021q0n6d1m7u0_5_2 : value p1032 p3021 0 6 1 (.live [0, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u1_5_2 : value p1032 p3021 0 6 1 (.live [1, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u4 : value p1032 p3021 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n6d1m7u5_4 : value p1032 p3021 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1032p3021q0n5d2m3u4_1 : value p1032 p3021 0 5 2 (.live [4, 1] 3) = 37 := by
  refine node p1032 p3021 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n6d1m7u0_5_2 (join4 p1032p3021q0n6d1m7u1_5_2 (join4 p1032p3021q0n6d1m7u2 (join4 p1032p3021q0n6d1m7u3 (join4 p1032p3021q0n6d1m7u4 (join4 p1032p3021q0n6d1m7u5_4 doneSum4))))))
theorem p1032p3021q0n4d3m1u1_0 : value p1032 p3021 0 4 3 (.live [1, 0] 1) = 161 := by
  refine node p1032 p3021 (states := [(.live [0, 2, 1] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1032p3021q0n5d2m3u0_2_1 (join4 p1032p3021q0n5d2m3u1 (join4 p1032p3021q0n5d2m3u2_1 (join4 p1032p3021q0n5d2m3u3_1 (join4 p1032p3021q0n5d2m3u4_1 doneSum4)))))
theorem p1032p3021p1032q0r3 : (dpRun 4 p1032 p3021 p1032 3).1 = 161 := by
  exact low_end p1032 p3021 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1032p3021q0n4d3m1u1_0
theorem beatp1032p3021 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p3021 p3021 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p3021 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p3021p3021q1r3 p1032p2103p2103q0r7 p1032p3021p1032q0r3 (by decide)
theorem p1032p3102q1n4d3m1u3_1 : value p1032 p3102 1 4 3 (.live [3, 1] 1) = 210 :=
  forced_value p1032 p3102 1 4 3 1 [3, 1] (by decide +kernel)
theorem p1032p3102p3102q1r3 : (dpRun 4 p1032 p3102 p3102 3).2 = 210 := by
  exact high_end p1032 p3102 p3102 3 (u := [3, 1]) (by decide) (by decide +kernel) p1032p3102q1n4d3m1u3_1
theorem p1032p3102q0n6d1m7u0_1 : value p1032 p3102 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m6u1_0_3 : value p1032 p3102 0 6 1 (.live [1, 0, 3] 6) = 0 :=
  forced_value p1032 p3102 0 6 1 6 [1, 0, 3] (by decide +kernel)
theorem p1032p3102q0n6d1m7u2_0_3 : value p1032 p3102 0 6 1 (.live [2, 0, 3] 7) = 4 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u3_0 : value p1032 p3102 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u4_0 : value p1032 p3102 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u5_0 : value p1032 p3102 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n5d2m3u0_2_1 : value p1032 p3102 0 5 2 (.live [0, 2, 1] 3) = 32 := by
  refine node p1032 p3102 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 6), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3102q0n6d1m7u0_1 (join4 p1032p3102q0n6d1m6u1_0_3 (join4 p1032p3102q0n6d1m7u2_0_3 (join4 p1032p3102q0n6d1m7u3_0 (join4 p1032p3102q0n6d1m7u4_0 (join4 p1032p3102q0n6d1m7u5_0 doneSum4))))))
theorem p1032p3102q0n6d1m7u0_2 : value p1032 p3102 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u1_2 : value p1032 p3102 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u2_1_3 : value p1032 p3102 0 6 1 (.live [2, 1, 3] 7) = 4 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u3_1 : value p1032 p3102 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u4_1 : value p1032 p3102 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u5_1 : value p1032 p3102 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n5d2m3u1_2 : value p1032 p3102 0 5 2 (.live [1, 2] 3) = 39 := by
  refine node p1032 p3102 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3102q0n6d1m7u0_2 (join4 p1032p3102q0n6d1m7u1_2 (join4 p1032p3102q0n6d1m7u2_1_3 (join4 p1032p3102q0n6d1m7u3_1 (join4 p1032p3102q0n6d1m7u4_1 (join4 p1032p3102q0n6d1m7u5_1 doneSum4))))))
theorem p1032p3102q0n6d1m7u0_3_2 : value p1032 p3102 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u1_3_2 : value p1032 p3102 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u2_3 : value p1032 p3102 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u3_2 : value p1032 p3102 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u4_2 : value p1032 p3102 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u5_2 : value p1032 p3102 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n5d2m3u2_1 : value p1032 p3102 0 5 2 (.live [2, 1] 3) = 39 := by
  refine node p1032 p3102 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3102q0n6d1m7u0_3_2 (join4 p1032p3102q0n6d1m7u1_3_2 (join4 p1032p3102q0n6d1m7u2_3 (join4 p1032p3102q0n6d1m7u3_2 (join4 p1032p3102q0n6d1m7u4_2 (join4 p1032p3102q0n6d1m7u5_2 doneSum4))))))
theorem p1032p3102q0n6d1m7u0_4_2 : value p1032 p3102 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u1_4_2 : value p1032 p3102 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u2_4 : value p1032 p3102 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u3_4 : value p1032 p3102 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u4_3 : value p1032 p3102 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n6d1m7u5_3 : value p1032 p3102 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3102q0n5d2m3u3_1 : value p1032 p3102 0 5 2 (.live [3, 1] 3) = 39 := by
  refine node p1032 p3102 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3102q0n6d1m7u0_4_2 (join4 p1032p3102q0n6d1m7u1_4_2 (join4 p1032p3102q0n6d1m7u2_4 (join4 p1032p3102q0n6d1m7u3_4 (join4 p1032p3102q0n6d1m7u4_3 (join4 p1032p3102q0n6d1m7u5_3 doneSum4))))))
theorem p1032p3102q0n5d2m2u4_1 : value p1032 p3102 0 5 2 (.live [4, 1] 2) = 0 :=
  forced_value p1032 p3102 0 5 2 2 [4, 1] (by decide +kernel)
theorem p1032p3102q0n4d3m1u1_0_3 : value p1032 p3102 0 4 3 (.live [1, 0, 3] 1) = 149 := by
  refine node p1032 p3102 (states := [(.live [0, 2, 1] 3), (.live [1, 2] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 2)]) (by decide +kernel) ?_
  exact (join4 p1032p3102q0n5d2m3u0_2_1 (join4 p1032p3102q0n5d2m3u1_2 (join4 p1032p3102q0n5d2m3u2_1 (join4 p1032p3102q0n5d2m3u3_1 (join4 p1032p3102q0n5d2m2u4_1 doneSum4)))))
theorem p1032p3102p1032q0r3 : (dpRun 4 p1032 p3102 p1032 3).1 = 149 := by
  exact low_end p1032 p3102 p1032 3 (u := [1, 0, 3]) (by decide) (by decide +kernel) p1032p3102q0n4d3m1u1_0_3
theorem beatp1032p3102 :
    (dpRun 4 p1032 p2103 p1032 7).2 * (dpRun 4 p1032 p3102 p3102 3).2 <
    (dpRun 4 p1032 p2103 p2103 7).1 * (dpRun 4 p1032 p3102 p1032 3).1 := by
  exact strict p1032p2103p1032q1r7 p1032p3102p3102q1r3 p1032p2103p2103q0r7 p1032p3102p1032q0r3 (by decide)
theorem p1032p3120q1n4d3m1u3_1 : value p1032 p3120 1 4 3 (.live [3, 1] 1) = 210 :=
  forced_value p1032 p3120 1 4 3 1 [3, 1] (by decide +kernel)
theorem p1032p3120p3120q1r3 : (dpRun 4 p1032 p3120 p3120 3).2 = 210 := by
  exact high_end p1032 p3120 p3120 3 (u := [3, 1]) (by decide) (by decide +kernel) p1032p3120q1n4d3m1u3_1
theorem p1032p3120q0n6d1m7u0 : value p1032 p3120 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m6u1_0 : value p1032 p3120 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p1032 p3120 0 6 1 6 [1, 0] (by decide +kernel)
theorem p1032p3120q0n6d1m7u2_0 : value p1032 p3120 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u3_0 : value p1032 p3120 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u4_0 : value p1032 p3120 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u5_0 : value p1032 p3120 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n5d2m3u0_2_1 : value p1032 p3120 0 5 2 (.live [0, 2, 1] 3) = 35 := by
  refine node p1032 p3120 (states := [(.live [0] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n6d1m7u0 (join4 p1032p3120q0n6d1m6u1_0 (join4 p1032p3120q0n6d1m7u2_0 (join4 p1032p3120q0n6d1m7u3_0 (join4 p1032p3120q0n6d1m7u4_0 (join4 p1032p3120q0n6d1m7u5_0 doneSum4))))))
theorem p1032p3120q0n6d1m7u1 : value p1032 p3120 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u2_1 : value p1032 p3120 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m6u3_1 : value p1032 p3120 0 6 1 (.live [3, 1] 6) = 0 :=
  forced_value p1032 p3120 0 6 1 6 [3, 1] (by decide +kernel)
theorem p1032p3120q0n6d1m6u4_1 : value p1032 p3120 0 6 1 (.live [4, 1] 6) = 0 :=
  forced_value p1032 p3120 0 6 1 6 [4, 1] (by decide +kernel)
theorem p1032p3120q0n6d1m6u5_1 : value p1032 p3120 0 6 1 (.live [5, 1] 6) = 0 :=
  forced_value p1032 p3120 0 6 1 6 [5, 1] (by decide +kernel)
theorem p1032p3120q0n5d2m3u1_2_0 : value p1032 p3120 0 5 2 (.live [1, 2, 0] 3) = 21 := by
  refine node p1032 p3120 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n6d1m7u0 (join4 p1032p3120q0n6d1m7u1 (join4 p1032p3120q0n6d1m7u2_1 (join4 p1032p3120q0n6d1m6u3_1 (join4 p1032p3120q0n6d1m6u4_1 (join4 p1032p3120q0n6d1m6u5_1 doneSum4))))))
theorem p1032p3120q0n6d1m7u0_3_2 : value p1032 p3120 0 6 1 (.live [0, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u1_3_2 : value p1032 p3120 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u2_3_1 : value p1032 p3120 0 6 1 (.live [2, 3, 1] 7) = 4 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u3_2 : value p1032 p3120 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u4_2 : value p1032 p3120 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u5_2 : value p1032 p3120 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n5d2m3u2_1 : value p1032 p3120 0 5 2 (.live [2, 1] 3) = 36 := by
  refine node p1032 p3120 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n6d1m7u0_3_2 (join4 p1032p3120q0n6d1m7u1_3_2 (join4 p1032p3120q0n6d1m7u2_3_1 (join4 p1032p3120q0n6d1m7u3_2 (join4 p1032p3120q0n6d1m7u4_2 (join4 p1032p3120q0n6d1m7u5_2 doneSum4))))))
theorem p1032p3120q0n6d1m7u0_4_2 : value p1032 p3120 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u1_4_2 : value p1032 p3120 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u2_4_1 : value p1032 p3120 0 6 1 (.live [2, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u3_4_1 : value p1032 p3120 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u4_3 : value p1032 p3120 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u5_3 : value p1032 p3120 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1032p3120q0n5d2m3u3_1 : value p1032 p3120 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1032 p3120 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1032p3120q0n6d1m7u0_4_2 (join4 p1032p3120q0n6d1m7u1_4_2 (join4 p1032p3120q0n6d1m7u2_4_1 (join4 p1032p3120q0n6d1m7u3_4_1 (join4 p1032p3120q0n6d1m7u4_3 (join4 p1032p3120q0n6d1m7u5_3 doneSum4))))))
theorem p1032p3120q0n6d1m7u0_5_2 : value p1032 p3120 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1032p3120q0n6d1m7u1_5_2 : value p1032 p3120 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
end Races.Cert
