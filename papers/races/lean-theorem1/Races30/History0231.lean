import Races30.History0231Part0
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0231p1023q1n7d2m8u3_5_2 : value p0231 p1023 1 7 2 (.live [3, 5, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 6] 1), (.live [1, 4, 6] 1), (.live [2, 4, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_6 (join4 p0231p1023q1n8d1m1u1_4_6 (join4 p0231p1023q1n8d1m1u2_4_6 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_5_6 : value p0231 p1023 1 8 1 (.live [2, 5, 6] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 5, 6] (by decide +kernel)
theorem p0231p1023q1n7d2m8u4_5_2 : value p0231 p1023 1 7 2 (.live [4, 5, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 5, 6] 1), (.live [1, 5, 6] 1), (.live [2, 5, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_5_6 (join4 p0231p1023q1n8d1m1u1_5_6 (join4 p0231p1023q1n8d1m1u2_5_6 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u4_2 : value p0231 p1023 1 6 3 (.live [4, 2] 4) = 54 := by
  refine node p0231 p1023 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_5 (join4 p0231p1023q1n7d2m8u1_5 (join4 p0231p1023q1n7d2m8u2_5 (join4 p0231p1023q1n7d2m8u3_5_2 (join4 p0231p1023q1n7d2m8u4_5_2 (join4 p0231p1023q1n7d2m8u5_4 (join4 p0231p1023q1n7d2m8u6_4 doneSum4)))))))
theorem p0231p1023q1n7d2m8u2_6 : value p0231 p1023 1 7 2 (.live [2, 6] 8) = 0 := by
  refine node p0231 p1023 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_4_7 : value p0231 p1023 1 8 1 (.live [2, 4, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 4, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u3_6_2 : value p0231 p1023 1 7 2 (.live [3, 6, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 7] 1), (.live [1, 4, 7] 1), (.live [2, 4, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_4_7 (join4 p0231p1023q1n8d1m1u1_4_7 (join4 p0231p1023q1n8d1m1u2_4_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_5_7 : value p0231 p1023 1 8 1 (.live [2, 5, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 5, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u4_6_2 : value p0231 p1023 1 7 2 (.live [4, 6, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 5, 7] 1), (.live [1, 5, 7] 1), (.live [2, 5, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_5_7 (join4 p0231p1023q1n8d1m1u1_5_7 (join4 p0231p1023q1n8d1m1u2_5_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n8d1m1u2_6_7 : value p0231 p1023 1 8 1 (.live [2, 6, 7] 1) = 9 :=
  forced_value p0231 p1023 1 8 1 1 [2, 6, 7] (by decide +kernel)
theorem p0231p1023q1n7d2m8u5_6_2 : value p0231 p1023 1 7 2 (.live [5, 6, 2] 8) = 27 := by
  refine node p0231 p1023 (states := [(.live [0, 6, 7] 1), (.live [1, 6, 7] 1), (.live [2, 6, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n8d1m1u0_6_7 (join4 p0231p1023q1n8d1m1u1_6_7 (join4 p0231p1023q1n8d1m1u2_6_7 (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) (join4 (dead p0231 p1023 1 8 1) doneSum4))))))))
theorem p0231p1023q1n6d3m4u5_2 : value p0231 p1023 1 6 3 (.live [5, 2] 4) = 81 := by
  refine node p0231 p1023 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n7d2m8u0_6 (join4 p0231p1023q1n7d2m8u1_6 (join4 p0231p1023q1n7d2m8u2_6 (join4 p0231p1023q1n7d2m8u3_6_2 (join4 p0231p1023q1n7d2m8u4_6_2 (join4 p0231p1023q1n7d2m8u5_6_2 (join4 p0231p1023q1n7d2m8u6_5 doneSum4)))))))
theorem p0231p1023q1n5d4m2u2_0 : value p0231 p1023 1 5 4 (.live [2, 0] 2) = 252 := by
  refine node p0231 p1023 (states := [(.live [0, 3] 4), (.live [1, 3, 0] 4), (.live [2, 3, 0] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n6d3m4u0_3 (join4 p0231p1023q1n6d3m4u1_3_0 (join4 p0231p1023q1n6d3m4u2_3_0 (join4 p0231p1023q1n6d3m4u3_2 (join4 p0231p1023q1n6d3m4u4_2 (join4 p0231p1023q1n6d3m4u5_2 doneSum4))))))
theorem p0231p1023q1n6d3m7u0_4 : value p0231 p1023 1 6 3 (.live [0, 4] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [0, 4] (by decide +kernel)
theorem p0231p1023q1n6d3m7u1_4_0 : value p0231 p1023 1 6 3 (.live [1, 4, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [1, 4, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u2_4_0 : value p0231 p1023 1 6 3 (.live [2, 4, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [2, 4, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u3_4_0 : value p0231 p1023 1 6 3 (.live [3, 4, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [3, 4, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u4_3 : value p0231 p1023 1 6 3 (.live [4, 3] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [4, 3] (by decide +kernel)
theorem p0231p1023q1n6d3m7u5_3 : value p0231 p1023 1 6 3 (.live [5, 3] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [5, 3] (by decide +kernel)
theorem p0231p1023q1n5d4m3u3_0 : value p0231 p1023 1 5 4 (.live [3, 0] 3) = 3024 := by
  refine node p0231 p1023 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n6d3m7u0_4 (join4 p0231p1023q1n6d3m7u1_4_0 (join4 p0231p1023q1n6d3m7u2_4_0 (join4 p0231p1023q1n6d3m7u3_4_0 (join4 p0231p1023q1n6d3m7u4_3 (join4 p0231p1023q1n6d3m7u5_3 doneSum4))))))
theorem p0231p1023q1n6d3m7u0_5 : value p0231 p1023 1 6 3 (.live [0, 5] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [0, 5] (by decide +kernel)
theorem p0231p1023q1n6d3m7u1_5_0 : value p0231 p1023 1 6 3 (.live [1, 5, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [1, 5, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u2_5_0 : value p0231 p1023 1 6 3 (.live [2, 5, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [2, 5, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u3_5_0 : value p0231 p1023 1 6 3 (.live [3, 5, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [3, 5, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u4_5_0 : value p0231 p1023 1 6 3 (.live [4, 5, 0] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [4, 5, 0] (by decide +kernel)
theorem p0231p1023q1n6d3m7u5_4 : value p0231 p1023 1 6 3 (.live [5, 4] 7) = 504 :=
  forced_value p0231 p1023 1 6 3 7 [5, 4] (by decide +kernel)
theorem p0231p1023q1n5d4m3u4_0 : value p0231 p1023 1 5 4 (.live [4, 0] 3) = 3024 := by
  refine node p0231 p1023 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n6d3m7u0_5 (join4 p0231p1023q1n6d3m7u1_5_0 (join4 p0231p1023q1n6d3m7u2_5_0 (join4 p0231p1023q1n6d3m7u3_5_0 (join4 p0231p1023q1n6d3m7u4_5_0 (join4 p0231p1023q1n6d3m7u5_4 doneSum4))))))
theorem p0231p1023q1n4d5m1u0_2_3 : value p0231 p1023 1 4 5 (.live [0, 2, 3] 1) = 9077 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 3] 3), (.live [1, 0] 2), (.live [2, 0] 2), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q1n5d4m3u0_1_3 (join4 p0231p1023q1n5d4m2u1_0 (join4 p0231p1023q1n5d4m2u2_0 (join4 p0231p1023q1n5d4m3u3_0 (join4 p0231p1023q1n5d4m3u4_0 doneSum4)))))
theorem p0231p1023p0231q1r5 : (dpRun 4 p0231 p1023 p0231 5).2 = 9077 := by
  exact high_end p0231 p1023 p0231 5 (u := [0, 2, 3]) (by decide) (by decide +kernel) p0231p1023q1n4d5m1u0_2_3
theorem p0231p2013q1n4d3m1u2_0 : value p0231 p2013 1 4 3 (.live [2, 0] 1) = 210 :=
  forced_value p0231 p2013 1 4 3 1 [2, 0] (by decide +kernel)
theorem p0231p2013p2013q1r3 : (dpRun 4 p0231 p2013 p2013 3).2 = 210 := by
  exact high_end p0231 p2013 p2013 3 (u := [2, 0]) (by decide) (by decide +kernel) p0231p2013q1n4d3m1u2_0
theorem p0231p1023q0n7d2m14u1_0 : value p0231 p1023 0 7 2 (.live [1, 0] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 0] (by decide +kernel)
theorem p0231p1023q0n6d3m7u0_1_3 : value p0231 p1023 0 6 3 (.live [0, 1, 3] 7) = 432 := by
  refine node p0231 p1023 (states := [.full, (.live [1, 0] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 p0231p1023q0n7d2m14u1_0 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u1_0 : value p0231 p1023 0 6 3 (.live [1, 0] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u2_0 : value p0231 p1023 0 6 3 (.live [2, 0] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u3_0 : value p0231 p1023 0 6 3 (.live [3, 0] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u4_0 : value p0231 p1023 0 6 3 (.live [4, 0] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u5_0 : value p0231 p1023 0 6 3 (.live [5, 0] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n5d4m3u0_2 : value p0231 p1023 0 5 4 (.live [0, 2] 3) = 2952 := by
  refine node p0231 p1023 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n6d3m7u0_1_3 (join4 p0231p1023q0n6d3m7u1_0 (join4 p0231p1023q0n6d3m7u2_0 (join4 p0231p1023q0n6d3m7u3_0 (join4 p0231p1023q0n6d3m7u4_0 (join4 p0231p1023q0n6d3m7u5_0 doneSum4))))))
theorem p0231p1023q0n6d3m6u0_2_3 : value p0231 p1023 0 6 3 (.live [0, 2, 3] 6) = 0 :=
  forced_value p0231 p1023 0 6 3 6 [0, 2, 3] (by decide +kernel)
theorem p0231p1023q0n7d2m14u2_1 : value p0231 p1023 0 7 2 (.live [2, 1] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [2, 1] (by decide +kernel)
theorem p0231p1023q0n6d3m7u1_2_3 : value p0231 p1023 0 6 3 (.live [1, 2, 3] 7) = 432 := by
  refine node p0231 p1023 (states := [.full, .full, (.live [2, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 p0231p1023q0n7d2m14u2_1 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u2_1 : value p0231 p1023 0 6 3 (.live [2, 1] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u3_1 : value p0231 p1023 0 6 3 (.live [3, 1] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u4_1 : value p0231 p1023 0 6 3 (.live [4, 1] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u5_1 : value p0231 p1023 0 6 3 (.live [5, 1] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n5d4m3u1_2_0 : value p0231 p1023 0 5 4 (.live [1, 2, 0] 3) = 2448 := by
  refine node p0231 p1023 (states := [(.live [0, 2, 3] 6), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n6d3m6u0_2_3 (join4 p0231p1023q0n6d3m7u1_2_3 (join4 p0231p1023q0n6d3m7u2_1 (join4 p0231p1023q0n6d3m7u3_1 (join4 p0231p1023q0n6d3m7u4_1 (join4 p0231p1023q0n6d3m7u5_1 doneSum4))))))
theorem p0231p1023q0n6d3m7u0_3 : value p0231 p1023 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u1_3 : value p0231 p1023 0 6 3 (.live [1, 3] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_3_4 : value p0231 p1023 0 7 2 (.live [0, 3, 4] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 3, 4] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_3_4 : value p0231 p1023 0 7 2 (.live [1, 3, 4] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 3, 4] (by decide +kernel)
theorem p0231p1023q0n6d3m7u2_3_1 : value p0231 p1023 0 6 3 (.live [2, 3, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 4] 14), (.live [1, 3, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_3_4 (join4 p0231p1023q0n7d2m14u1_3_4 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u3_2 : value p0231 p1023 0 6 3 (.live [3, 2] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u4_2 : value p0231 p1023 0 6 3 (.live [4, 2] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u5_2 : value p0231 p1023 0 6 3 (.live [5, 2] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n5d4m3u2_1 : value p0231 p1023 0 5 4 (.live [2, 1] 3) = 2880 := by
  refine node p0231 p1023 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n6d3m7u0_3 (join4 p0231p1023q0n6d3m7u1_3 (join4 p0231p1023q0n6d3m7u2_3_1 (join4 p0231p1023q0n6d3m7u3_2 (join4 p0231p1023q0n6d3m7u4_2 (join4 p0231p1023q0n6d3m7u5_2 doneSum4))))))
theorem p0231p1023q0n6d3m7u0_4 : value p0231 p1023 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u1_4 : value p0231 p1023 0 6 3 (.live [1, 4] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_3_5 : value p0231 p1023 0 7 2 (.live [0, 3, 5] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 3, 5] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_3_5 : value p0231 p1023 0 7 2 (.live [1, 3, 5] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 3, 5] (by decide +kernel)
theorem p0231p1023q0n6d3m7u2_4_1 : value p0231 p1023 0 6 3 (.live [2, 4, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 5] 14), (.live [1, 3, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_3_5 (join4 p0231p1023q0n7d2m14u1_3_5 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_4_5 : value p0231 p1023 0 7 2 (.live [0, 4, 5] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 4, 5] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_4_5 : value p0231 p1023 0 7 2 (.live [1, 4, 5] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 4, 5] (by decide +kernel)
theorem p0231p1023q0n6d3m7u3_4_1 : value p0231 p1023 0 6 3 (.live [3, 4, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 5] 14), (.live [1, 4, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_4_5 (join4 p0231p1023q0n7d2m14u1_4_5 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u4_3 : value p0231 p1023 0 6 3 (.live [4, 3] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u5_3 : value p0231 p1023 0 6 3 (.live [5, 3] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n5d4m3u3_1 : value p0231 p1023 0 5 4 (.live [3, 1] 3) = 2736 := by
  refine node p0231 p1023 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n6d3m7u0_4 (join4 p0231p1023q0n6d3m7u1_4 (join4 p0231p1023q0n6d3m7u2_4_1 (join4 p0231p1023q0n6d3m7u3_4_1 (join4 p0231p1023q0n6d3m7u4_3 (join4 p0231p1023q0n6d3m7u5_3 doneSum4))))))
theorem p0231p1023q0n6d3m7u0_5 : value p0231 p1023 0 6 3 (.live [0, 5] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u1_5 : value p0231 p1023 0 6 3 (.live [1, 5] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_3_6 : value p0231 p1023 0 7 2 (.live [0, 3, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 3, 6] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_3_6 : value p0231 p1023 0 7 2 (.live [1, 3, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 3, 6] (by decide +kernel)
theorem p0231p1023q0n6d3m7u2_5_1 : value p0231 p1023 0 6 3 (.live [2, 5, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 3, 6] 14), (.live [1, 3, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_3_6 (join4 p0231p1023q0n7d2m14u1_3_6 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_4_6 : value p0231 p1023 0 7 2 (.live [0, 4, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 4, 6] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_4_6 : value p0231 p1023 0 7 2 (.live [1, 4, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 4, 6] (by decide +kernel)
theorem p0231p1023q0n6d3m7u3_5_1 : value p0231 p1023 0 6 3 (.live [3, 5, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 4, 6] 14), (.live [1, 4, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_4_6 (join4 p0231p1023q0n7d2m14u1_4_6 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n7d2m14u0_5_6 : value p0231 p1023 0 7 2 (.live [0, 5, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [0, 5, 6] (by decide +kernel)
theorem p0231p1023q0n7d2m14u1_5_6 : value p0231 p1023 0 7 2 (.live [1, 5, 6] 14) = 0 :=
  forced_value p0231 p1023 0 7 2 14 [1, 5, 6] (by decide +kernel)
theorem p0231p1023q0n6d3m7u4_5_1 : value p0231 p1023 0 6 3 (.live [4, 5, 1] 7) = 360 := by
  refine node p0231 p1023 (states := [(.live [0, 5, 6] 14), (.live [1, 5, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n7d2m14u0_5_6 (join4 p0231p1023q0n7d2m14u1_5_6 (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n6d3m7u5_4 : value p0231 p1023 0 6 3 (.live [5, 4] 7) = 504 := by
  refine node p0231 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) (join4 (full p0231 p1023 0 7 2) doneSum4)))))))
theorem p0231p1023q0n5d4m3u4_1 : value p0231 p1023 0 5 4 (.live [4, 1] 3) = 2592 := by
  refine node p0231 p1023 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n6d3m7u0_5 (join4 p0231p1023q0n6d3m7u1_5 (join4 p0231p1023q0n6d3m7u2_5_1 (join4 p0231p1023q0n6d3m7u3_5_1 (join4 p0231p1023q0n6d3m7u4_5_1 (join4 p0231p1023q0n6d3m7u5_4 doneSum4))))))
theorem p0231p1023q0n4d5m1u1_0 : value p0231 p1023 0 4 5 (.live [1, 0] 1) = 13608 := by
  refine node p0231 p1023 (states := [(.live [0, 2] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p0231p1023q0n5d4m3u0_2 (join4 p0231p1023q0n5d4m3u1_2_0 (join4 p0231p1023q0n5d4m3u2_1 (join4 p0231p1023q0n5d4m3u3_1 (join4 p0231p1023q0n5d4m3u4_1 doneSum4)))))
theorem p0231p1023p1023q0r5 : (dpRun 4 p0231 p1023 p1023 5).1 = 13608 := by
  exact low_end p0231 p1023 p1023 5 (u := [1, 0]) (by decide) (by decide +kernel) p0231p1023q0n4d5m1u1_0
theorem p0231p2013q0n6d1m7u0_1_2 : value p0231 p2013 0 6 1 (.live [0, 1, 2] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u1_0 : value p0231 p2013 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m6u2_0 : value p0231 p2013 0 6 1 (.live [2, 0] 6) = 0 :=
  forced_value p0231 p2013 0 6 1 6 [2, 0] (by decide +kernel)
theorem p0231p2013q0n6d1m6u3_0 : value p0231 p2013 0 6 1 (.live [3, 0] 6) = 0 :=
  forced_value p0231 p2013 0 6 1 6 [3, 0] (by decide +kernel)
theorem p0231p2013q0n6d1m7u4_0 : value p0231 p2013 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u5_0 : value p0231 p2013 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n5d2m3u0_1_3 : value p0231 p2013 0 5 2 (.live [0, 1, 3] 3) = 27 := by
  refine node p0231 p2013 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p2013q0n6d1m7u0_1_2 (join4 p0231p2013q0n6d1m7u1_0 (join4 p0231p2013q0n6d1m6u2_0 (join4 p0231p2013q0n6d1m6u3_0 (join4 p0231p2013q0n6d1m7u4_0 (join4 p0231p2013q0n6d1m7u5_0 doneSum4))))))
theorem p0231p2013q0n6d1m7u0_2 : value p0231 p2013 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u1_2_0 : value p0231 p2013 0 6 1 (.live [1, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u2_1 : value p0231 p2013 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u3_1 : value p0231 p2013 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u4_1 : value p0231 p2013 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u5_1 : value p0231 p2013 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n5d2m3u1_0 : value p0231 p2013 0 5 2 (.live [1, 0] 3) = 41 := by
  refine node p0231 p2013 (states := [(.live [0, 2] 7), (.live [1, 2, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p2013q0n6d1m7u0_2 (join4 p0231p2013q0n6d1m7u1_2_0 (join4 p0231p2013q0n6d1m7u2_1 (join4 p0231p2013q0n6d1m7u3_1 (join4 p0231p2013q0n6d1m7u4_1 (join4 p0231p2013q0n6d1m7u5_1 doneSum4))))))
theorem p0231p2013q0n6d1m7u0_3 : value p0231 p2013 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u1_3_0 : value p0231 p2013 0 6 1 (.live [1, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u2_3_0 : value p0231 p2013 0 6 1 (.live [2, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u3_2 : value p0231 p2013 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u4_2 : value p0231 p2013 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u5_2 : value p0231 p2013 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n5d2m3u2_0 : value p0231 p2013 0 5 2 (.live [2, 0] 3) = 40 := by
  refine node p0231 p2013 (states := [(.live [0, 3] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p2013q0n6d1m7u0_3 (join4 p0231p2013q0n6d1m7u1_3_0 (join4 p0231p2013q0n6d1m7u2_3_0 (join4 p0231p2013q0n6d1m7u3_2 (join4 p0231p2013q0n6d1m7u4_2 (join4 p0231p2013q0n6d1m7u5_2 doneSum4))))))
theorem p0231p2013q0n5d2m2u3_0 : value p0231 p2013 0 5 2 (.live [3, 0] 2) = 0 :=
  forced_value p0231 p2013 0 5 2 2 [3, 0] (by decide +kernel)
theorem p0231p2013q0n6d1m7u0_5 : value p0231 p2013 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u1_5_0 : value p0231 p2013 0 6 1 (.live [1, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u2_5_0 : value p0231 p2013 0 6 1 (.live [2, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u3_5_0 : value p0231 p2013 0 6 1 (.live [3, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u4_5_0 : value p0231 p2013 0 6 1 (.live [4, 5, 0] 7) = 6 := by
  decide +kernel
theorem p0231p2013q0n6d1m7u5_4 : value p0231 p2013 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p0231p2013q0n5d2m3u4_0 : value p0231 p2013 0 5 2 (.live [4, 0] 3) = 38 := by
  refine node p0231 p2013 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p2013q0n6d1m7u0_5 (join4 p0231p2013q0n6d1m7u1_5_0 (join4 p0231p2013q0n6d1m7u2_5_0 (join4 p0231p2013q0n6d1m7u3_5_0 (join4 p0231p2013q0n6d1m7u4_5_0 (join4 p0231p2013q0n6d1m7u5_4 doneSum4))))))
theorem p0231p2013q0n4d3m1u0_2_3 : value p0231 p2013 0 4 3 (.live [0, 2, 3] 1) = 146 := by
  refine node p0231 p2013 (states := [(.live [0, 1, 3] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 2), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0231p2013q0n5d2m3u0_1_3 (join4 p0231p2013q0n5d2m3u1_0 (join4 p0231p2013q0n5d2m3u2_0 (join4 p0231p2013q0n5d2m2u3_0 (join4 p0231p2013q0n5d2m3u4_0 doneSum4)))))
theorem p0231p2013p0231q0r3 : (dpRun 4 p0231 p2013 p0231 3).1 = 146 := by
  exact low_end p0231 p2013 p0231 3 (u := [0, 2, 3]) (by decide) (by decide +kernel) p0231p2013q0n4d3m1u0_2_3
theorem beatp0231p2013 :
    (dpRun 4 p0231 p1023 p0231 5).2 * (dpRun 4 p0231 p2013 p2013 3).2 <
    (dpRun 4 p0231 p1023 p1023 5).1 * (dpRun 4 p0231 p2013 p0231 3).1 := by
  exact strict p0231p1023p0231q1r5 p0231p2013p2013q1r3 p0231p1023p1023q0r5 p0231p2013p0231q0r3 (by decide)
theorem p0231p3012q1n4d3m1u3_0 : value p0231 p3012 1 4 3 (.live [3, 0] 1) = 210 :=
  forced_value p0231 p3012 1 4 3 1 [3, 0] (by decide +kernel)
theorem p0231p3012p3012q1r3 : (dpRun 4 p0231 p3012 p3012 3).2 = 210 := by
  exact high_end p0231 p3012 p3012 3 (u := [3, 0]) (by decide) (by decide +kernel) p0231p3012q1n4d3m1u3_0
theorem p0231p3012q0n6d1m7u0_1_2 : value p0231 p3012 0 6 1 (.live [0, 1, 2] 7) = 3 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u1_0 : value p0231 p3012 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u2_0 : value p0231 p3012 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u3_0 : value p0231 p3012 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m6u4_0 : value p0231 p3012 0 6 1 (.live [4, 0] 6) = 0 :=
  forced_value p0231 p3012 0 6 1 6 [4, 0] (by decide +kernel)
theorem p0231p3012q0n6d1m6u5_0 : value p0231 p3012 0 6 1 (.live [5, 0] 6) = 0 :=
  forced_value p0231 p3012 0 6 1 6 [5, 0] (by decide +kernel)
theorem p0231p3012q0n5d2m3u0_1_3 : value p0231 p3012 0 5 2 (.live [0, 1, 3] 3) = 24 := by
  refine node p0231 p3012 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 6), (.live [5, 0] 6)]) (by decide +kernel) ?_
  exact (join4 p0231p3012q0n6d1m7u0_1_2 (join4 p0231p3012q0n6d1m7u1_0 (join4 p0231p3012q0n6d1m7u2_0 (join4 p0231p3012q0n6d1m7u3_0 (join4 p0231p3012q0n6d1m6u4_0 (join4 p0231p3012q0n6d1m6u5_0 doneSum4))))))
theorem p0231p3012q0n6d1m7u0_2 : value p0231 p3012 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u1_2_0 : value p0231 p3012 0 6 1 (.live [1, 2, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u2_1 : value p0231 p3012 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u3_1 : value p0231 p3012 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u4_1 : value p0231 p3012 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u5_1 : value p0231 p3012 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n5d2m3u1_0 : value p0231 p3012 0 5 2 (.live [1, 0] 3) = 41 := by
  refine node p0231 p3012 (states := [(.live [0, 2] 7), (.live [1, 2, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p3012q0n6d1m7u0_2 (join4 p0231p3012q0n6d1m7u1_2_0 (join4 p0231p3012q0n6d1m7u2_1 (join4 p0231p3012q0n6d1m7u3_1 (join4 p0231p3012q0n6d1m7u4_1 (join4 p0231p3012q0n6d1m7u5_1 doneSum4))))))
theorem p0231p3012q0n6d1m7u0_3 : value p0231 p3012 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u1_3_0 : value p0231 p3012 0 6 1 (.live [1, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u2_3_0 : value p0231 p3012 0 6 1 (.live [2, 3, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u3_2 : value p0231 p3012 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u4_2 : value p0231 p3012 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u5_2 : value p0231 p3012 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n5d2m3u2_0 : value p0231 p3012 0 5 2 (.live [2, 0] 3) = 40 := by
  refine node p0231 p3012 (states := [(.live [0, 3] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p3012q0n6d1m7u0_3 (join4 p0231p3012q0n6d1m7u1_3_0 (join4 p0231p3012q0n6d1m7u2_3_0 (join4 p0231p3012q0n6d1m7u3_2 (join4 p0231p3012q0n6d1m7u4_2 (join4 p0231p3012q0n6d1m7u5_2 doneSum4))))))
theorem p0231p3012q0n6d1m7u0_4 : value p0231 p3012 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u1_4_0 : value p0231 p3012 0 6 1 (.live [1, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u2_4_0 : value p0231 p3012 0 6 1 (.live [2, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u3_4_0 : value p0231 p3012 0 6 1 (.live [3, 4, 0] 7) = 6 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u4_3 : value p0231 p3012 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n6d1m7u5_3 : value p0231 p3012 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0231p3012q0n5d2m3u3_0 : value p0231 p3012 0 5 2 (.live [3, 0] 3) = 39 := by
  refine node p0231 p3012 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0231p3012q0n6d1m7u0_4 (join4 p0231p3012q0n6d1m7u1_4_0 (join4 p0231p3012q0n6d1m7u2_4_0 (join4 p0231p3012q0n6d1m7u3_4_0 (join4 p0231p3012q0n6d1m7u4_3 (join4 p0231p3012q0n6d1m7u5_3 doneSum4))))))
theorem p0231p3012q0n5d2m2u4_0 : value p0231 p3012 0 5 2 (.live [4, 0] 2) = 0 :=
  forced_value p0231 p3012 0 5 2 2 [4, 0] (by decide +kernel)
theorem p0231p3012q0n4d3m1u0_2_3 : value p0231 p3012 0 4 3 (.live [0, 2, 3] 1) = 144 := by
  refine node p0231 p3012 (states := [(.live [0, 1, 3] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 2)]) (by decide +kernel) ?_
  exact (join4 p0231p3012q0n5d2m3u0_1_3 (join4 p0231p3012q0n5d2m3u1_0 (join4 p0231p3012q0n5d2m3u2_0 (join4 p0231p3012q0n5d2m3u3_0 (join4 p0231p3012q0n5d2m2u4_0 doneSum4)))))
theorem p0231p3012p0231q0r3 : (dpRun 4 p0231 p3012 p0231 3).1 = 144 := by
  exact low_end p0231 p3012 p0231 3 (u := [0, 2, 3]) (by decide) (by decide +kernel) p0231p3012q0n4d3m1u0_2_3
theorem beatp0231p3012 :
    (dpRun 4 p0231 p1023 p0231 5).2 * (dpRun 4 p0231 p3012 p3012 3).2 <
    (dpRun 4 p0231 p1023 p1023 5).1 * (dpRun 4 p0231 p3012 p0231 3).1 := by
  exact strict p0231p1023p0231q1r5 p0231p3012p3012q1r3 p0231p1023p1023q0r5 p0231p3012p0231q0r3 (by decide)
#print axioms beatp0231p3012
end Races.Cert
