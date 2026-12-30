import Races30.History1320Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1320p3021q1n8d1m8u1_5_4 : value p1320 p3021 1 8 1 (.live [1, 5, 4] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_5_4 : value p1320 p3021 1 8 1 (.live [2, 5, 4] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_5_4 : value p1320 p3021 1 8 1 (.live [3, 5, 4] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u5_4_3 : value p1320 p3021 1 8 1 (.live [5, 4, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_4_3 : value p1320 p3021 1 8 1 (.live [6, 4, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_4_3 : value p1320 p3021 1 8 1 (.live [7, 4, 3] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u4_3 : value p1320 p3021 1 7 2 (.live [4, 3] 12) = 15 := by
  refine node p1320 p3021 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4] 8), (.live [5, 4, 3] 8), (.live [6, 4, 3] 8), (.live [7, 4, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_5_4 (join4 p1320p3021q1n8d1m8u1_5_4 (join4 p1320p3021q1n8d1m8u2_5_4 (join4 p1320p3021q1n8d1m8u3_5_4 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5_4_3 (join4 p1320p3021q1n8d1m8u6_4_3 (join4 p1320p3021q1n8d1m8u7_4_3 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_6_4 : value p1320 p3021 1 8 1 (.live [0, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_6_4 : value p1320 p3021 1 8 1 (.live [1, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_6_4 : value p1320 p3021 1 8 1 (.live [2, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_6_4 : value p1320 p3021 1 8 1 (.live [3, 6, 4] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u6_5_3 : value p1320 p3021 1 8 1 (.live [6, 5, 3] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_5_3 : value p1320 p3021 1 8 1 (.live [7, 5, 3] 8) = 2 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u5_3 : value p1320 p3021 1 7 2 (.live [5, 3] 12) = 12 := by
  refine node p1320 p3021 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 3] 8), (.live [7, 5, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_6_4 (join4 p1320p3021q1n8d1m8u1_6_4 (join4 p1320p3021q1n8d1m8u2_6_4 (join4 p1320p3021q1n8d1m8u3_6_4 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6_5_3 (join4 p1320p3021q1n8d1m8u7_5_3 doneSum4))))))))
theorem p1320p3021q1n8d1m8u0_7_4 : value p1320 p3021 1 8 1 (.live [0, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u1_7_4 : value p1320 p3021 1 8 1 (.live [1, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u2_7_4 : value p1320 p3021 1 8 1 (.live [2, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u3_7_4 : value p1320 p3021 1 8 1 (.live [3, 7, 4] 8) = 1 := by
  decide +kernel
theorem p1320p3021q1n8d1m8u7_6_3 : value p1320 p3021 1 8 1 (.live [7, 6, 3] 8) = 3 := by
  decide +kernel
theorem p1320p3021q1n7d2m12u6_3 : value p1320 p3021 1 7 2 (.live [6, 3] 12) = 7 := by
  refine node p1320 p3021 (states := [(.live [0, 7, 4] 8), (.live [1, 7, 4] 8), (.live [2, 7, 4] 8), (.live [3, 7, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7, 6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n8d1m8u0_7_4 (join4 p1320p3021q1n8d1m8u1_7_4 (join4 p1320p3021q1n8d1m8u2_7_4 (join4 p1320p3021q1n8d1m8u3_7_4 (join4 p1320p3021q1n8d1m8u4 (join4 p1320p3021q1n8d1m8u5 (join4 p1320p3021q1n8d1m8u6 (join4 p1320p3021q1n8d1m8u7_6_3 doneSum4))))))))
theorem p1320p3021q1n6d3m6u3_5_4 : value p1320 p3021 1 6 3 (.live [3, 5, 4] 6) = 34 := by
  refine node p1320 p3021 (states := [(.live [0] 12), (.live [1] 12), (.live [2] 12), (.live [3] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n7d2m12u0 (join4 p1320p3021q1n7d2m12u1 (join4 p1320p3021q1n7d2m12u2 (join4 p1320p3021q1n7d2m12u3 (join4 p1320p3021q1n7d2m12u4_3 (join4 p1320p3021q1n7d2m12u5_3 (join4 p1320p3021q1n7d2m12u6_3 doneSum4)))))))
theorem p1320p3021q1n6d3m7u4 : value p1320 p3021 1 6 3 (.live [4] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [4] (by decide +kernel)
theorem p1320p3021q1n6d3m7u5_4_3 : value p1320 p3021 1 6 3 (.live [5, 4, 3] 7) = 504 :=
  forced_value p1320 p3021 1 6 3 7 [5, 4, 3] (by decide +kernel)
theorem p1320p3021q1n5d4m3u4_3_0 : value p1320 p3021 1 5 4 (.live [4, 3, 0] 3) = 1661 := by
  refine node p1320 p3021 (states := [(.live [0, 5, 4] 7), (.live [1, 5, 4] 6), (.live [2, 5, 4] 6), (.live [3, 5, 4] 6), (.live [4] 7), (.live [5, 4, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n6d3m7u0_5_4 (join4 p1320p3021q1n6d3m6u1_5_4 (join4 p1320p3021q1n6d3m6u2_5_4 (join4 p1320p3021q1n6d3m6u3_5_4 (join4 p1320p3021q1n6d3m7u4 (join4 p1320p3021q1n6d3m7u5_4_3 doneSum4))))))
theorem p1320p3021q1n4d5m1u3_0 : value p1320 p3021 1 4 5 (.live [3, 0] 1) = 13309 := by
  refine node p1320 p3021 (states := [(.live [0, 4, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4, 3, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q1n5d4m3u0_4_1 (join4 p1320p3021q1n5d4m3u1 (join4 p1320p3021q1n5d4m3u2 (join4 p1320p3021q1n5d4m3u3 (join4 p1320p3021q1n5d4m3u4_3_0 doneSum4)))))
theorem p1320p3021p3021q1r5 : (dpRun 4 p1320 p3021 p3021 5).2 = 13309 := by
  exact high_end p1320 p3021 p3021 5 (u := [3, 0]) (by decide) (by decide +kernel) p1320p3021q1n4d5m1u3_0
theorem p1320p3021q0n6d3m7u0 : value p1320 p3021 0 6 3 (.live [0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u1_0 : value p1320 p3021 0 6 3 (.live [1, 0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u2_0 : value p1320 p3021 0 6 3 (.live [2, 0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u3_0 : value p1320 p3021 0 6 3 (.live [3, 0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u4_0 : value p1320 p3021 0 6 3 (.live [4, 0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u5_0 : value p1320 p3021 0 6 3 (.live [5, 0] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n5d4m3u0 : value p1320 p3021 0 5 4 (.live [0] 3) = 3024 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q0n6d3m7u0 (join4 p1320p3021q0n6d3m7u1_0 (join4 p1320p3021q0n6d3m7u2_0 (join4 p1320p3021q0n6d3m7u3_0 (join4 p1320p3021q0n6d3m7u4_0 (join4 p1320p3021q0n6d3m7u5_0 doneSum4))))))
theorem p1320p3021q0n6d3m7u1 : value p1320 p3021 0 6 3 (.live [1] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u2_1 : value p1320 p3021 0 6 3 (.live [2, 1] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u3_1 : value p1320 p3021 0 6 3 (.live [3, 1] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u4_1 : value p1320 p3021 0 6 3 (.live [4, 1] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n6d3m7u5_1 : value p1320 p3021 0 6 3 (.live [5, 1] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n5d4m3u1 : value p1320 p3021 0 5 4 (.live [1] 3) = 3024 := by
  refine node p1320 p3021 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q0n6d3m7u0 (join4 p1320p3021q0n6d3m7u1 (join4 p1320p3021q0n6d3m7u2_1 (join4 p1320p3021q0n6d3m7u3_1 (join4 p1320p3021q0n6d3m7u4_1 (join4 p1320p3021q0n6d3m7u5_1 doneSum4))))))
theorem p1320p3021q0n7d2m14u4_0 : value p1320 p3021 0 7 2 (.live [4, 0] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [4, 0] (by decide +kernel)
theorem p1320p3021q0n7d2m14u5_0 : value p1320 p3021 0 7 2 (.live [5, 0] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [5, 0] (by decide +kernel)
theorem p1320p3021q0n7d2m14u6_0 : value p1320 p3021 0 7 2 (.live [6, 0] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [6, 0] (by decide +kernel)
theorem p1320p3021q0n6d3m7u0_3_2 : value p1320 p3021 0 6 3 (.live [0, 3, 2] 7) = 288 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, (.live [4, 0] 14), (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u4_0 (join4 p1320p3021q0n7d2m14u5_0 (join4 p1320p3021q0n7d2m14u6_0 doneSum4)))))))
theorem p1320p3021q0n7d2m14u4_1 : value p1320 p3021 0 7 2 (.live [4, 1] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [4, 1] (by decide +kernel)
theorem p1320p3021q0n7d2m14u5_1 : value p1320 p3021 0 7 2 (.live [5, 1] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [5, 1] (by decide +kernel)
theorem p1320p3021q0n7d2m14u6_1 : value p1320 p3021 0 7 2 (.live [6, 1] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [6, 1] (by decide +kernel)
theorem p1320p3021q0n6d3m7u1_3_2 : value p1320 p3021 0 6 3 (.live [1, 3, 2] 7) = 288 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, (.live [4, 1] 14), (.live [5, 1] 14), (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u4_1 (join4 p1320p3021q0n7d2m14u5_1 (join4 p1320p3021q0n7d2m14u6_1 doneSum4)))))))
theorem p1320p3021q0n6d3m7u2 : value p1320 p3021 0 6 3 (.live [2] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n7d2m14u2_4_3 : value p1320 p3021 0 7 2 (.live [2, 4, 3] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [2, 4, 3] (by decide +kernel)
theorem p1320p3021q0n6d3m7u3_2_1 : value p1320 p3021 0 6 3 (.live [3, 2, 1] 7) = 432 := by
  refine node p1320 p3021 (states := [.full, .full, (.live [2, 4, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u2_4_3 (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n7d2m14u2_5_3 : value p1320 p3021 0 7 2 (.live [2, 5, 3] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [2, 5, 3] (by decide +kernel)
theorem p1320p3021q0n6d3m7u4_2_1 : value p1320 p3021 0 6 3 (.live [4, 2, 1] 7) = 432 := by
  refine node p1320 p3021 (states := [.full, .full, (.live [2, 5, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u2_5_3 (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n7d2m14u2_6_3 : value p1320 p3021 0 7 2 (.live [2, 6, 3] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [2, 6, 3] (by decide +kernel)
theorem p1320p3021q0n6d3m7u5_2_1 : value p1320 p3021 0 6 3 (.live [5, 2, 1] 7) = 432 := by
  refine node p1320 p3021 (states := [.full, .full, (.live [2, 6, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u2_6_3 (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n5d4m3u2_1 : value p1320 p3021 0 5 4 (.live [2, 1] 3) = 2376 := by
  refine node p1320 p3021 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2] 7), (.live [3, 2, 1] 7), (.live [4, 2, 1] 7), (.live [5, 2, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q0n6d3m7u0_3_2 (join4 p1320p3021q0n6d3m7u1_3_2 (join4 p1320p3021q0n6d3m7u2 (join4 p1320p3021q0n6d3m7u3_2_1 (join4 p1320p3021q0n6d3m7u4_2_1 (join4 p1320p3021q0n6d3m7u5_2_1 doneSum4))))))
theorem p1320p3021q0n6d3m7u0_4_2 : value p1320 p3021 0 6 3 (.live [0, 4, 2] 7) = 360 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, (.live [5, 0] 14), (.live [6, 0] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u5_0 (join4 p1320p3021q0n7d2m14u6_0 doneSum4)))))))
theorem p1320p3021q0n6d3m7u1_4_2 : value p1320 p3021 0 6 3 (.live [1, 4, 2] 7) = 360 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, (.live [5, 1] 14), (.live [6, 1] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u5_1 (join4 p1320p3021q0n7d2m14u6_1 doneSum4)))))))
theorem p1320p3021q0n6d3m7u3 : value p1320 p3021 0 6 3 (.live [3] 7) = 504 := by
  refine node p1320 p3021 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n7d2m14u2_5_4 : value p1320 p3021 0 7 2 (.live [2, 5, 4] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [2, 5, 4] (by decide +kernel)
theorem p1320p3021q0n7d2m14u3_5_4 : value p1320 p3021 0 7 2 (.live [3, 5, 4] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [3, 5, 4] (by decide +kernel)
theorem p1320p3021q0n6d3m7u4_3_1 : value p1320 p3021 0 6 3 (.live [4, 3, 1] 7) = 360 := by
  refine node p1320 p3021 (states := [.full, .full, (.live [2, 5, 4] 14), (.live [3, 5, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u2_5_4 (join4 p1320p3021q0n7d2m14u3_5_4 (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n7d2m14u2_6_4 : value p1320 p3021 0 7 2 (.live [2, 6, 4] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [2, 6, 4] (by decide +kernel)
theorem p1320p3021q0n7d2m14u3_6_4 : value p1320 p3021 0 7 2 (.live [3, 6, 4] 14) = 0 :=
  forced_value p1320 p3021 0 7 2 14 [3, 6, 4] (by decide +kernel)
theorem p1320p3021q0n6d3m7u5_3_1 : value p1320 p3021 0 6 3 (.live [5, 3, 1] 7) = 360 := by
  refine node p1320 p3021 (states := [.full, .full, (.live [2, 6, 4] 14), (.live [3, 6, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 p1320p3021q0n7d2m14u2_6_4 (join4 p1320p3021q0n7d2m14u3_6_4 (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) (join4 (full p1320 p3021 0 7 2) doneSum4)))))))
theorem p1320p3021q0n5d4m3u3_1 : value p1320 p3021 0 5 4 (.live [3, 1] 3) = 2448 := by
  refine node p1320 p3021 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q0n6d3m7u0_4_2 (join4 p1320p3021q0n6d3m7u1_4_2 (join4 p1320p3021q0n6d3m7u2 (join4 p1320p3021q0n6d3m7u3 (join4 p1320p3021q0n6d3m7u4_3_1 (join4 p1320p3021q0n6d3m7u5_3_1 doneSum4))))))
theorem p1320p3021q0n5d4m2u4_1 : value p1320 p3021 0 5 4 (.live [4, 1] 2) = 0 :=
  forced_value p1320 p3021 0 5 4 2 [4, 1] (by decide +kernel)
theorem p1320p3021q0n4d5m1u1_3_2 : value p1320 p3021 0 4 5 (.live [1, 3, 2] 1) = 10872 := by
  refine node p1320 p3021 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 2)]) (by decide +kernel) ?_
  exact (join4 p1320p3021q0n5d4m3u0 (join4 p1320p3021q0n5d4m3u1 (join4 p1320p3021q0n5d4m3u2_1 (join4 p1320p3021q0n5d4m3u3_1 (join4 p1320p3021q0n5d4m2u4_1 doneSum4)))))
theorem p1320p3021p1320q0r5 : (dpRun 4 p1320 p3021 p1320 5).1 = 10872 := by
  exact low_end p1320 p3021 p1320 5 (u := [1, 3, 2]) (by decide) (by decide +kernel) p1320p3021q0n4d5m1u1_3_2
theorem beatp1320p3021 :
    (dpRun 4 p1320 p0132 p1320 4).2 * (dpRun 4 p1320 p3021 p3021 5).2 <
    (dpRun 4 p1320 p0132 p0132 4).1 * (dpRun 4 p1320 p3021 p1320 5).1 := by
  exact strict p1320p0132p1320q1r4 p1320p3021p3021q1r5 p1320p0132p0132q0r4 p1320p3021p1320q0r5 (by decide)
#print axioms beatp1320p3021
end Races.Cert
