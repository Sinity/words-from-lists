import Races30.History1230Part11
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p2013q1n8d2m8u0_7 : value p1230 p2013 1 8 2 (.live [0, 7] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u1_7 : value p1230 p2013 1 8 2 (.live [1, 7] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u2_3_8 : value p1230 p2013 1 9 1 (.live [2, 3, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [2, 3, 8] (by decide +kernel)
theorem p1230p2013q1n8d2m8u2_7_1 : value p1230 p2013 1 8 2 (.live [2, 7, 1] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 3, 8] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_3_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u2_4_8 : value p1230 p2013 1 9 1 (.live [2, 4, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [2, 4, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u3_4_8 : value p1230 p2013 1 9 1 (.live [3, 4, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [3, 4, 8] (by decide +kernel)
theorem p1230p2013q1n8d2m8u3_7_1 : value p1230 p2013 1 8 2 (.live [3, 7, 1] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 4, 8] 1), (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_4_8 (join4 p1230p2013q1n9d1m1u3_4_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u2_5_8 : value p1230 p2013 1 9 1 (.live [2, 5, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [2, 5, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u3_5_8 : value p1230 p2013 1 9 1 (.live [3, 5, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [3, 5, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u4_5_8 : value p1230 p2013 1 9 1 (.live [4, 5, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 5, 8] (by decide +kernel)
theorem p1230p2013q1n8d2m8u4_7_1 : value p1230 p2013 1 8 2 (.live [4, 7, 1] 8) = 30 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 5, 8] 1), (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_5_8 (join4 p1230p2013q1n9d1m1u3_5_8 (join4 p1230p2013q1n9d1m1u4_5_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u2_6_8 : value p1230 p2013 1 9 1 (.live [2, 6, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [2, 6, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u3_6_8 : value p1230 p2013 1 9 1 (.live [3, 6, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [3, 6, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u4_6_8 : value p1230 p2013 1 9 1 (.live [4, 6, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 6, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u5_6_8 : value p1230 p2013 1 9 1 (.live [5, 6, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [5, 6, 8] (by decide +kernel)
theorem p1230p2013q1n8d2m8u5_7_1 : value p1230 p2013 1 8 2 (.live [5, 7, 1] 8) = 40 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 6, 8] 1), (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_6_8 (join4 p1230p2013q1n9d1m1u3_6_8 (join4 p1230p2013q1n9d1m1u4_6_8 (join4 p1230p2013q1n9d1m1u5_6_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u2_7_8 : value p1230 p2013 1 9 1 (.live [2, 7, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [2, 7, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u3_7_8 : value p1230 p2013 1 9 1 (.live [3, 7, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [3, 7, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u4_7_8 : value p1230 p2013 1 9 1 (.live [4, 7, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 7, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u5_7_8 : value p1230 p2013 1 9 1 (.live [5, 7, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [5, 7, 8] (by decide +kernel)
theorem p1230p2013q1n9d1m1u6_7_8 : value p1230 p2013 1 9 1 (.live [6, 7, 8] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [6, 7, 8] (by decide +kernel)
theorem p1230p2013q1n8d2m8u6_7_1 : value p1230 p2013 1 8 2 (.live [6, 7, 1] 8) = 50 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 7, 8] 1), (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_7_8 (join4 p1230p2013q1n9d1m1u3_7_8 (join4 p1230p2013q1n9d1m1u4_7_8 (join4 p1230p2013q1n9d1m1u5_7_8 (join4 p1230p2013q1n9d1m1u6_7_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u7_6 : value p1230 p2013 1 8 2 (.live [7, 6] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u6_1 : value p1230 p2013 1 7 3 (.live [6, 1] 12) = 150 := by
  refine node p1230 p2013 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7, 1] 8), (.live [3, 7, 1] 8), (.live [4, 7, 1] 8), (.live [5, 7, 1] 8), (.live [6, 7, 1] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_7 (join4 p1230p2013q1n8d2m8u1_7 (join4 p1230p2013q1n8d2m8u2_7_1 (join4 p1230p2013q1n8d2m8u3_7_1 (join4 p1230p2013q1n8d2m8u4_7_1 (join4 p1230p2013q1n8d2m8u5_7_1 (join4 p1230p2013q1n8d2m8u6_7_1 (join4 p1230p2013q1n8d2m8u7_6 doneSum4))))))))
theorem p1230p2013q1n6d4m6u1_2_4 : value p1230 p2013 1 6 4 (.live [1, 2, 4] 6) = 570 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 3] 12), (.live [1, 2, 3] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n7d3m12u0_2_3 (join4 p1230p2013q1n7d3m12u1_2_3 (join4 p1230p2013q1n7d3m12u2_1 (join4 p1230p2013q1n7d3m12u3_1 (join4 p1230p2013q1n7d3m12u4_1 (join4 p1230p2013q1n7d3m12u5_1 (join4 p1230p2013q1n7d3m12u6_1 doneSum4)))))))
theorem p1230p2013q1n6d4m7u2_1 : value p1230 p2013 1 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u3_1 : value p1230 p2013 1 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u4_1 : value p1230 p2013 1 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u5_1 : value p1230 p2013 1 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n5d5m3u1_3_0 : value p1230 p2013 1 5 5 (.live [1, 3, 0] 3) = 24545 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 6), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n6d4m7u0_2_4 (join4 p1230p2013q1n6d4m6u1_2_4 (join4 p1230p2013q1n6d4m7u2_1 (join4 p1230p2013q1n6d4m7u3_1 (join4 p1230p2013q1n6d4m7u4_1 (join4 p1230p2013q1n6d4m7u5_1 doneSum4))))))
theorem p1230p2013q1n6d4m7u0_3_4 : value p1230 p2013 1 6 4 (.live [0, 3, 4] 7) = 4445 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, (.live [4, 0] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 p1230p2013q1n7d3m14u4_0 (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n8d2m9u4_0 : value p1230 p2013 1 8 2 (.live [4, 0] 9) = 90 :=
  forced_value p1230 p2013 1 8 2 9 [4, 0] (by decide +kernel)
theorem p1230p2013q1n7d3m12u0_2_4 : value p1230 p2013 1 7 3 (.live [0, 2, 4] 12) = 200 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 3] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 9), (.live [4, 0] 9), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_1_3 (join4 p1230p2013q1n8d2m8u1_0 (join4 p1230p2013q1n8d2m8u2_0 (join4 p1230p2013q1n8d2m9u3_0 (join4 p1230p2013q1n8d2m9u4_0 (join4 p1230p2013q1n8d2m8u5_0 (join4 p1230p2013q1n8d2m8u6_0 (join4 p1230p2013q1n8d2m8u7_0 doneSum4))))))))
theorem p1230p2013q1n8d2m9u4_1 : value p1230 p2013 1 8 2 (.live [4, 1] 9) = 90 :=
  forced_value p1230 p2013 1 8 2 9 [4, 1] (by decide +kernel)
theorem p1230p2013q1n7d3m12u1_2_4 : value p1230 p2013 1 7 3 (.live [1, 2, 4] 12) = 200 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1] 8), (.live [3, 1] 9), (.live [4, 1] 9), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_2_3 (join4 p1230p2013q1n8d2m8u1_2_3 (join4 p1230p2013q1n8d2m8u2_1 (join4 p1230p2013q1n8d2m9u3_1 (join4 p1230p2013q1n8d2m9u4_1 (join4 p1230p2013q1n8d2m8u5_1 (join4 p1230p2013q1n8d2m8u6_1 (join4 p1230p2013q1n8d2m8u7_1 doneSum4))))))))
theorem p1230p2013q1n6d4m6u1_3_4 : value p1230 p2013 1 6 4 (.live [1, 3, 4] 6) = 750 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 4] 12), (.live [1, 2, 4] 12), (.live [2, 1] 12), (.live [3, 1] 12), (.live [4, 1] 12), (.live [5, 1] 12), (.live [6, 1] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n7d3m12u0_2_4 (join4 p1230p2013q1n7d3m12u1_2_4 (join4 p1230p2013q1n7d3m12u2_1 (join4 p1230p2013q1n7d3m12u3_1 (join4 p1230p2013q1n7d3m12u4_1 (join4 p1230p2013q1n7d3m12u5_1 (join4 p1230p2013q1n7d3m12u6_1 doneSum4)))))))
theorem p1230p2013q1n9d1m1u4_0 : value p1230 p2013 1 9 1 (.live [4, 0] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 0] (by decide +kernel)
theorem p1230p2013q1n8d2m8u0_1_4 : value p1230 p2013 1 8 2 (.live [0, 1, 4] 8) = 30 := by
  refine node p1230 p2013 (states := [.dead, .dead, (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u2_0 (join4 p1230p2013q1n9d1m1u3_0 (join4 p1230p2013q1n9d1m1u4_0 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_0 : value p1230 p2013 1 8 2 (.live [3, 0] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u0_3_4 : value p1230 p2013 1 7 3 (.live [0, 3, 4] 12) = 120 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 9), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_1_4 (join4 p1230p2013q1n8d2m8u1_0 (join4 p1230p2013q1n8d2m8u2_0 (join4 p1230p2013q1n8d2m8u3_0 (join4 p1230p2013q1n8d2m9u4_0 (join4 p1230p2013q1n8d2m8u5_0 (join4 p1230p2013q1n8d2m8u6_0 (join4 p1230p2013q1n8d2m8u7_0 doneSum4))))))))
theorem p1230p2013q1n8d2m8u0_2_4 : value p1230 p2013 1 8 2 (.live [0, 2, 4] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_0 (join4 p1230p2013q1n9d1m1u4_0 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u4_1 : value p1230 p2013 1 9 1 (.live [4, 1] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 1] (by decide +kernel)
theorem p1230p2013q1n8d2m8u1_2_4 : value p1230 p2013 1 8 2 (.live [1, 2, 4] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_1 (join4 p1230p2013q1n9d1m1u4_1 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_1 : value p1230 p2013 1 8 2 (.live [3, 1] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u1_3_4 : value p1230 p2013 1 7 3 (.live [1, 3, 4] 12) = 130 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 9), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_2_4 (join4 p1230p2013q1n8d2m8u1_2_4 (join4 p1230p2013q1n8d2m8u2_1 (join4 p1230p2013q1n8d2m8u3_1 (join4 p1230p2013q1n8d2m9u4_1 (join4 p1230p2013q1n8d2m8u5_1 (join4 p1230p2013q1n8d2m8u6_1 (join4 p1230p2013q1n8d2m8u7_1 doneSum4))))))))
theorem p1230p2013q1n8d2m8u0_3_4 : value p1230 p2013 1 8 2 (.live [0, 3, 4] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u4_0 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u1_3_4 : value p1230 p2013 1 8 2 (.live [1, 3, 4] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, (.live [4, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u4_1 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n9d1m1u4_2 : value p1230 p2013 1 9 1 (.live [4, 2] 1) = 10 :=
  forced_value p1230 p2013 1 9 1 1 [4, 2] (by decide +kernel)
theorem p1230p2013q1n8d2m8u2_3_4 : value p1230 p2013 1 8 2 (.live [2, 3, 4] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, (.live [4, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u4_2 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m9u4_2 : value p1230 p2013 1 8 2 (.live [4, 2] 9) = 90 :=
  forced_value p1230 p2013 1 8 2 9 [4, 2] (by decide +kernel)
theorem p1230p2013q1n7d3m12u2_3_4 : value p1230 p2013 1 7 3 (.live [2, 3, 4] 12) = 120 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 9), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_3_4 (join4 p1230p2013q1n8d2m8u1_3_4 (join4 p1230p2013q1n8d2m8u2_3_4 (join4 p1230p2013q1n8d2m8u3_2 (join4 p1230p2013q1n8d2m9u4_2 (join4 p1230p2013q1n8d2m8u5_2 (join4 p1230p2013q1n8d2m8u6_2 (join4 p1230p2013q1n8d2m8u7_2 doneSum4))))))))
theorem p1230p2013q1n8d2m8u2_4 : value p1230 p2013 1 8 2 (.live [2, 4] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_4_2 : value p1230 p2013 1 8 2 (.live [3, 4, 2] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 4, 5] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_4_5 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u3_2 : value p1230 p2013 1 7 3 (.live [3, 2] 12) = 10 := by
  refine node p1230 p2013 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4, 2] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_4 (join4 p1230p2013q1n8d2m8u1_4 (join4 p1230p2013q1n8d2m8u2_4 (join4 p1230p2013q1n8d2m8u3_4_2 (join4 p1230p2013q1n8d2m8u4_3 (join4 p1230p2013q1n8d2m8u5_3 (join4 p1230p2013q1n8d2m8u6_3 (join4 p1230p2013q1n8d2m8u7_3 doneSum4))))))))
theorem p1230p2013q1n8d2m8u2_5 : value p1230 p2013 1 8 2 (.live [2, 5] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_5_2 : value p1230 p2013 1 8 2 (.live [3, 5, 2] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 4, 6] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_4_6 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u4_5_2 : value p1230 p2013 1 8 2 (.live [4, 5, 2] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 5, 6] 1), (.live [4, 5, 6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_5_6 (join4 p1230p2013q1n9d1m1u4_5_6 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u4_2 : value p1230 p2013 1 7 3 (.live [4, 2] 12) = 30 := by
  refine node p1230 p2013 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5, 2] 8), (.live [4, 5, 2] 8), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_5 (join4 p1230p2013q1n8d2m8u1_5 (join4 p1230p2013q1n8d2m8u2_5 (join4 p1230p2013q1n8d2m8u3_5_2 (join4 p1230p2013q1n8d2m8u4_5_2 (join4 p1230p2013q1n8d2m8u5_4 (join4 p1230p2013q1n8d2m8u6_4 (join4 p1230p2013q1n8d2m8u7_4 doneSum4))))))))
theorem p1230p2013q1n8d2m8u2_6 : value p1230 p2013 1 8 2 (.live [2, 6] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_6_2 : value p1230 p2013 1 8 2 (.live [3, 6, 2] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 4, 7] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_4_7 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u4_6_2 : value p1230 p2013 1 8 2 (.live [4, 6, 2] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 5, 7] 1), (.live [4, 5, 7] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_5_7 (join4 p1230p2013q1n9d1m1u4_5_7 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u5_6_2 : value p1230 p2013 1 8 2 (.live [5, 6, 2] 8) = 30 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 6, 7] 1), (.live [4, 6, 7] 1), (.live [5, 6, 7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_6_7 (join4 p1230p2013q1n9d1m1u4_6_7 (join4 p1230p2013q1n9d1m1u5_6_7 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u5_2 : value p1230 p2013 1 7 3 (.live [5, 2] 12) = 60 := by
  refine node p1230 p2013 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6, 2] 8), (.live [4, 6, 2] 8), (.live [5, 6, 2] 8), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_6 (join4 p1230p2013q1n8d2m8u1_6 (join4 p1230p2013q1n8d2m8u2_6 (join4 p1230p2013q1n8d2m8u3_6_2 (join4 p1230p2013q1n8d2m8u4_6_2 (join4 p1230p2013q1n8d2m8u5_6_2 (join4 p1230p2013q1n8d2m8u6_5 (join4 p1230p2013q1n8d2m8u7_5 doneSum4))))))))
theorem p1230p2013q1n8d2m8u2_7 : value p1230 p2013 1 8 2 (.live [2, 7] 8) = 0 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u3_7_2 : value p1230 p2013 1 8 2 (.live [3, 7, 2] 8) = 10 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 4, 8] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_4_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u4_7_2 : value p1230 p2013 1 8 2 (.live [4, 7, 2] 8) = 20 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 5, 8] 1), (.live [4, 5, 8] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_5_8 (join4 p1230p2013q1n9d1m1u4_5_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u5_7_2 : value p1230 p2013 1 8 2 (.live [5, 7, 2] 8) = 30 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 6, 8] 1), (.live [4, 6, 8] 1), (.live [5, 6, 8] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_6_8 (join4 p1230p2013q1n9d1m1u4_6_8 (join4 p1230p2013q1n9d1m1u5_6_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n8d2m8u6_7_2 : value p1230 p2013 1 8 2 (.live [6, 7, 2] 8) = 40 := by
  refine node p1230 p2013 (states := [.dead, .dead, .dead, (.live [3, 7, 8] 1), (.live [4, 7, 8] 1), (.live [5, 7, 8] 1), (.live [6, 7, 8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) (join4 p1230p2013q1n9d1m1u3_7_8 (join4 p1230p2013q1n9d1m1u4_7_8 (join4 p1230p2013q1n9d1m1u5_7_8 (join4 p1230p2013q1n9d1m1u6_7_8 (join4 (dead p1230 p2013 1 9 1) (join4 (dead p1230 p2013 1 9 1) doneSum4)))))))))
theorem p1230p2013q1n7d3m12u6_2 : value p1230 p2013 1 7 3 (.live [6, 2] 12) = 100 := by
  refine node p1230 p2013 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7, 2] 8), (.live [4, 7, 2] 8), (.live [5, 7, 2] 8), (.live [6, 7, 2] 8), (.live [7, 6] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m8u0_7 (join4 p1230p2013q1n8d2m8u1_7 (join4 p1230p2013q1n8d2m8u2_7 (join4 p1230p2013q1n8d2m8u3_7_2 (join4 p1230p2013q1n8d2m8u4_7_2 (join4 p1230p2013q1n8d2m8u5_7_2 (join4 p1230p2013q1n8d2m8u6_7_2 (join4 p1230p2013q1n8d2m8u7_6 doneSum4))))))))
theorem p1230p2013q1n6d4m6u2_3_4 : value p1230 p2013 1 6 4 (.live [2, 3, 4] 6) = 570 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n7d3m12u0_3_4 (join4 p1230p2013q1n7d3m12u1_3_4 (join4 p1230p2013q1n7d3m12u2_3_4 (join4 p1230p2013q1n7d3m12u3_2 (join4 p1230p2013q1n7d3m12u4_2 (join4 p1230p2013q1n7d3m12u5_2 (join4 p1230p2013q1n7d3m12u6_2 doneSum4)))))))
theorem p1230p2013q1n6d4m7u3_2 : value p1230 p2013 1 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u4_2 : value p1230 p2013 1 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u5_2 : value p1230 p2013 1 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n5d5m3u2_3_0 : value p1230 p2013 1 5 5 (.live [2, 3, 0] 3) = 20885 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 6), (.live [2, 3, 4] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n6d4m7u0_3_4 (join4 p1230p2013q1n6d4m6u1_3_4 (join4 p1230p2013q1n6d4m6u2_3_4 (join4 p1230p2013q1n6d4m7u3_2 (join4 p1230p2013q1n6d4m7u4_2 (join4 p1230p2013q1n6d4m7u5_2 doneSum4))))))
theorem p1230p2013q1n6d4m7u0_4 : value p1230 p2013 1 6 4 (.live [0, 4] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u1_4 : value p1230 p2013 1 6 4 (.live [1, 4] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u2_4 : value p1230 p2013 1 6 4 (.live [2, 4] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n9d1m9u5_0 : value p1230 p2013 1 9 1 (.live [5, 0] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [5, 0] (by decide +kernel)
theorem p1230p2013q1n8d2m12u0_4_5 : value p1230 p2013 1 8 2 (.live [0, 4, 5] 12) = 14 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_1_5 (join4 p1230p2013q1n9d1m8u1_0 (join4 p1230p2013q1n9d1m8u2_0 (join4 p1230p2013q1n9d1m8u3_0 (join4 p1230p2013q1n9d1m8u4_0 (join4 p1230p2013q1n9d1m9u5_0 (join4 p1230p2013q1n9d1m8u6_0 (join4 p1230p2013q1n9d1m8u7_0 (join4 p1230p2013q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_2_5 : value p1230 p2013 1 9 1 (.live [1, 2, 5] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u5_1 : value p1230 p2013 1 9 1 (.live [5, 1] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [5, 1] (by decide +kernel)
theorem p1230p2013q1n8d2m12u1_4_5 : value p1230 p2013 1 8 2 (.live [1, 4, 5] 12) = 16 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_2_5 (join4 p1230p2013q1n9d1m8u1_2_5 (join4 p1230p2013q1n9d1m8u2_1 (join4 p1230p2013q1n9d1m8u3_1 (join4 p1230p2013q1n9d1m8u4_1 (join4 p1230p2013q1n9d1m9u5_1 (join4 p1230p2013q1n9d1m8u6_1 (join4 p1230p2013q1n9d1m8u7_1 (join4 p1230p2013q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_3_5 : value p1230 p2013 1 9 1 (.live [1, 3, 5] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_3_5 : value p1230 p2013 1 9 1 (.live [2, 3, 5] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u5_2 : value p1230 p2013 1 9 1 (.live [5, 2] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [5, 2] (by decide +kernel)
theorem p1230p2013q1n8d2m12u2_4_5 : value p1230 p2013 1 8 2 (.live [2, 4, 5] 12) = 16 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 9), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_3_5 (join4 p1230p2013q1n9d1m8u1_3_5 (join4 p1230p2013q1n9d1m8u2_3_5 (join4 p1230p2013q1n9d1m8u3_2 (join4 p1230p2013q1n9d1m8u4_2 (join4 p1230p2013q1n9d1m9u5_2 (join4 p1230p2013q1n9d1m8u6_2 (join4 p1230p2013q1n9d1m8u7_2 (join4 p1230p2013q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_4_5 : value p1230 p2013 1 9 1 (.live [1, 4, 5] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_4_5 : value p1230 p2013 1 9 1 (.live [2, 4, 5] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_4_5 : value p1230 p2013 1 9 1 (.live [3, 4, 5] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u5_3 : value p1230 p2013 1 9 1 (.live [5, 3] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [5, 3] (by decide +kernel)
theorem p1230p2013q1n8d2m12u3_4_5 : value p1230 p2013 1 8 2 (.live [3, 4, 5] 12) = 14 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 8), (.live [5, 3] 9), (.live [6, 3] 8), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_4_5 (join4 p1230p2013q1n9d1m8u1_4_5 (join4 p1230p2013q1n9d1m8u2_4_5 (join4 p1230p2013q1n9d1m8u3_4_5 (join4 p1230p2013q1n9d1m8u4_3 (join4 p1230p2013q1n9d1m9u5_3 (join4 p1230p2013q1n9d1m8u6_3 (join4 p1230p2013q1n9d1m8u7_3 (join4 p1230p2013q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p2013q1n8d2m13u5_3 : value p1230 p2013 1 8 2 (.live [5, 3] 13) = 90 :=
  forced_value p1230 p2013 1 8 2 13 [5, 3] (by decide +kernel)
theorem p1230p2013q1n7d3m14u3_4_5 : value p1230 p2013 1 7 3 (.live [3, 4, 5] 14) = 167 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 12), (.live [5, 3] 13), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m12u0_4_5 (join4 p1230p2013q1n8d2m12u1_4_5 (join4 p1230p2013q1n8d2m12u2_4_5 (join4 p1230p2013q1n8d2m12u3_4_5 (join4 p1230p2013q1n8d2m12u4_3 (join4 p1230p2013q1n8d2m13u5_3 (join4 p1230p2013q1n8d2m12u6_3 (join4 p1230p2013q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p2013q1n6d4m7u3_4_2 : value p1230 p2013 1 6 4 (.live [3, 4, 2] 7) = 4487 := by
  refine node p1230 p2013 (states := [.full, .full, .full, (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 p1230p2013q1n7d3m14u3_4_5 (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u4_3 : value p1230 p2013 1 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u5_3 : value p1230 p2013 1 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n5d5m3u3_2 : value p1230 p2013 1 5 5 (.live [3, 2] 3) = 29687 := by
  refine node p1230 p2013 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4, 2] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n6d4m7u0_4 (join4 p1230p2013q1n6d4m7u1_4 (join4 p1230p2013q1n6d4m7u2_4 (join4 p1230p2013q1n6d4m7u3_4_2 (join4 p1230p2013q1n6d4m7u4_3 (join4 p1230p2013q1n6d4m7u5_3 doneSum4))))))
theorem p1230p2013q1n6d4m7u0_5 : value p1230 p2013 1 6 4 (.live [0, 5] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u1_5 : value p1230 p2013 1 6 4 (.live [1, 5] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u2_5 : value p1230 p2013 1 6 4 (.live [2, 5] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n8d2m13u6_3 : value p1230 p2013 1 8 2 (.live [6, 3] 13) = 90 :=
  forced_value p1230 p2013 1 8 2 13 [6, 3] (by decide +kernel)
theorem p1230p2013q1n7d3m14u3_4_6 : value p1230 p2013 1 7 3 (.live [3, 4, 6] 14) = 251 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 5] 12), (.live [1, 4, 5] 12), (.live [2, 4, 5] 12), (.live [3, 4, 5] 12), (.live [4, 3] 12), (.live [5, 3] 13), (.live [6, 3] 13), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m12u0_4_5 (join4 p1230p2013q1n8d2m12u1_4_5 (join4 p1230p2013q1n8d2m12u2_4_5 (join4 p1230p2013q1n8d2m12u3_4_5 (join4 p1230p2013q1n8d2m12u4_3 (join4 p1230p2013q1n8d2m13u5_3 (join4 p1230p2013q1n8d2m13u6_3 (join4 p1230p2013q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p2013q1n6d4m7u3_5_2 : value p1230 p2013 1 6 4 (.live [3, 5, 2] 7) = 4571 := by
  refine node p1230 p2013 (states := [.full, .full, .full, (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 p1230p2013q1n7d3m14u3_4_6 (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n9d1m9u6_0 : value p1230 p2013 1 9 1 (.live [6, 0] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [6, 0] (by decide +kernel)
theorem p1230p2013q1n8d2m12u0_4_6 : value p1230 p2013 1 8 2 (.live [0, 4, 6] 12) = 24 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 9), (.live [6, 0] 9), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_1_5 (join4 p1230p2013q1n9d1m8u1_0 (join4 p1230p2013q1n9d1m8u2_0 (join4 p1230p2013q1n9d1m8u3_0 (join4 p1230p2013q1n9d1m8u4_0 (join4 p1230p2013q1n9d1m9u5_0 (join4 p1230p2013q1n9d1m9u6_0 (join4 p1230p2013q1n9d1m8u7_0 (join4 p1230p2013q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p2013q1n9d1m9u6_1 : value p1230 p2013 1 9 1 (.live [6, 1] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [6, 1] (by decide +kernel)
theorem p1230p2013q1n8d2m12u1_4_6 : value p1230 p2013 1 8 2 (.live [1, 4, 6] 12) = 26 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 9), (.live [6, 1] 9), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_2_5 (join4 p1230p2013q1n9d1m8u1_2_5 (join4 p1230p2013q1n9d1m8u2_1 (join4 p1230p2013q1n9d1m8u3_1 (join4 p1230p2013q1n9d1m8u4_1 (join4 p1230p2013q1n9d1m9u5_1 (join4 p1230p2013q1n9d1m9u6_1 (join4 p1230p2013q1n9d1m8u7_1 (join4 p1230p2013q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p2013q1n9d1m9u6_2 : value p1230 p2013 1 9 1 (.live [6, 2] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [6, 2] (by decide +kernel)
theorem p1230p2013q1n8d2m12u2_4_6 : value p1230 p2013 1 8 2 (.live [2, 4, 6] 12) = 26 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 9), (.live [6, 2] 9), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_3_5 (join4 p1230p2013q1n9d1m8u1_3_5 (join4 p1230p2013q1n9d1m8u2_3_5 (join4 p1230p2013q1n9d1m8u3_2 (join4 p1230p2013q1n9d1m8u4_2 (join4 p1230p2013q1n9d1m9u5_2 (join4 p1230p2013q1n9d1m9u6_2 (join4 p1230p2013q1n9d1m8u7_2 (join4 p1230p2013q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p2013q1n9d1m9u6_3 : value p1230 p2013 1 9 1 (.live [6, 3] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [6, 3] (by decide +kernel)
theorem p1230p2013q1n8d2m12u3_4_6 : value p1230 p2013 1 8 2 (.live [3, 4, 6] 12) = 24 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 8), (.live [5, 3] 9), (.live [6, 3] 9), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_4_5 (join4 p1230p2013q1n9d1m8u1_4_5 (join4 p1230p2013q1n9d1m8u2_4_5 (join4 p1230p2013q1n9d1m8u3_4_5 (join4 p1230p2013q1n9d1m8u4_3 (join4 p1230p2013q1n9d1m9u5_3 (join4 p1230p2013q1n9d1m9u6_3 (join4 p1230p2013q1n9d1m8u7_3 (join4 p1230p2013q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p2013q1n7d3m14u3_5_6 : value p1230 p2013 1 7 3 (.live [3, 5, 6] 14) = 204 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 6] 12), (.live [1, 4, 6] 12), (.live [2, 4, 6] 12), (.live [3, 4, 6] 12), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 13), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m12u0_4_6 (join4 p1230p2013q1n8d2m12u1_4_6 (join4 p1230p2013q1n8d2m12u2_4_6 (join4 p1230p2013q1n8d2m12u3_4_6 (join4 p1230p2013q1n8d2m12u4_3 (join4 p1230p2013q1n8d2m12u5_3 (join4 p1230p2013q1n8d2m13u6_3 (join4 p1230p2013q1n8d2m12u7_3 doneSum4))))))))
theorem p1230p2013q1n8d2m12u0_5_6 : value p1230 p2013 1 8 2 (.live [0, 5, 6] 12) = 15 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 6] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 9), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_1_6 (join4 p1230p2013q1n9d1m8u1_0 (join4 p1230p2013q1n9d1m8u2_0 (join4 p1230p2013q1n9d1m8u3_0 (join4 p1230p2013q1n9d1m8u4_0 (join4 p1230p2013q1n9d1m8u5_0 (join4 p1230p2013q1n9d1m9u6_0 (join4 p1230p2013q1n9d1m8u7_0 (join4 p1230p2013q1n9d1m8u8_0 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_2_6 : value p1230 p2013 1 9 1 (.live [1, 2, 6] 8) = 4 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u1_5_6 : value p1230 p2013 1 8 2 (.live [1, 5, 6] 12) = 18 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 9), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_2_6 (join4 p1230p2013q1n9d1m8u1_2_6 (join4 p1230p2013q1n9d1m8u2_1 (join4 p1230p2013q1n9d1m8u3_1 (join4 p1230p2013q1n9d1m8u4_1 (join4 p1230p2013q1n9d1m8u5_1 (join4 p1230p2013q1n9d1m9u6_1 (join4 p1230p2013q1n9d1m8u7_1 (join4 p1230p2013q1n9d1m8u8_1 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_3_6 : value p1230 p2013 1 9 1 (.live [1, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_3_6 : value p1230 p2013 1 9 1 (.live [2, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u2_5_6 : value p1230 p2013 1 8 2 (.live [2, 5, 6] 12) = 19 := by
  refine node p1230 p2013 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 9), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_3_6 (join4 p1230p2013q1n9d1m8u1_3_6 (join4 p1230p2013q1n9d1m8u2_3_6 (join4 p1230p2013q1n9d1m8u3_2 (join4 p1230p2013q1n9d1m8u4_2 (join4 p1230p2013q1n9d1m8u5_2 (join4 p1230p2013q1n9d1m9u6_2 (join4 p1230p2013q1n9d1m8u7_2 (join4 p1230p2013q1n9d1m8u8_2 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_4_6 : value p1230 p2013 1 9 1 (.live [1, 4, 6] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_4_6 : value p1230 p2013 1 9 1 (.live [2, 4, 6] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_4_6 : value p1230 p2013 1 9 1 (.live [3, 4, 6] 8) = 2 := by
  decide +kernel
theorem p1230p2013q1n8d2m12u3_5_6 : value p1230 p2013 1 8 2 (.live [3, 5, 6] 12) = 18 := by
  refine node p1230 p2013 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 9), (.live [7, 3] 8), (.live [8, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_4_6 (join4 p1230p2013q1n9d1m8u1_4_6 (join4 p1230p2013q1n9d1m8u2_4_6 (join4 p1230p2013q1n9d1m8u3_4_6 (join4 p1230p2013q1n9d1m8u4_3 (join4 p1230p2013q1n9d1m8u5_3 (join4 p1230p2013q1n9d1m9u6_3 (join4 p1230p2013q1n9d1m8u7_3 (join4 p1230p2013q1n9d1m8u8_3 doneSum4)))))))))
theorem p1230p2013q1n9d1m8u1_5_6 : value p1230 p2013 1 9 1 (.live [1, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u2_5_6 : value p1230 p2013 1 9 1 (.live [2, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u3_5_6 : value p1230 p2013 1 9 1 (.live [3, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m8u4_5_6 : value p1230 p2013 1 9 1 (.live [4, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1230p2013q1n9d1m9u6_4 : value p1230 p2013 1 9 1 (.live [6, 4] 9) = 10 :=
  forced_value p1230 p2013 1 9 1 9 [6, 4] (by decide +kernel)
theorem p1230p2013q1n8d2m12u4_5_6 : value p1230 p2013 1 8 2 (.live [4, 5, 6] 12) = 15 := by
  refine node p1230 p2013 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4] 8), (.live [6, 4] 9), (.live [7, 4] 8), (.live [8, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n9d1m8u0_5_6 (join4 p1230p2013q1n9d1m8u1_5_6 (join4 p1230p2013q1n9d1m8u2_5_6 (join4 p1230p2013q1n9d1m8u3_5_6 (join4 p1230p2013q1n9d1m8u4_5_6 (join4 p1230p2013q1n9d1m8u5_4 (join4 p1230p2013q1n9d1m9u6_4 (join4 p1230p2013q1n9d1m8u7_4 (join4 p1230p2013q1n9d1m8u8_4 doneSum4)))))))))
theorem p1230p2013q1n8d2m13u6_4 : value p1230 p2013 1 8 2 (.live [6, 4] 13) = 90 :=
  forced_value p1230 p2013 1 8 2 13 [6, 4] (by decide +kernel)
theorem p1230p2013q1n7d3m14u4_5_6 : value p1230 p2013 1 7 3 (.live [4, 5, 6] 14) = 182 := by
  refine node p1230 p2013 (states := [(.live [0, 5, 6] 12), (.live [1, 5, 6] 12), (.live [2, 5, 6] 12), (.live [3, 5, 6] 12), (.live [4, 5, 6] 12), (.live [5, 4] 12), (.live [6, 4] 13), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n8d2m12u0_5_6 (join4 p1230p2013q1n8d2m12u1_5_6 (join4 p1230p2013q1n8d2m12u2_5_6 (join4 p1230p2013q1n8d2m12u3_5_6 (join4 p1230p2013q1n8d2m12u4_5_6 (join4 p1230p2013q1n8d2m12u5_4 (join4 p1230p2013q1n8d2m13u6_4 (join4 p1230p2013q1n8d2m12u7_4 doneSum4))))))))
theorem p1230p2013q1n6d4m7u4_5_2 : value p1230 p2013 1 6 4 (.live [4, 5, 2] 7) = 3986 := by
  refine node p1230 p2013 (states := [.full, .full, .full, (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 p1230p2013q1n7d3m14u3_5_6 (join4 p1230p2013q1n7d3m14u4_5_6 (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n6d4m7u5_4 : value p1230 p2013 1 6 4 (.live [5, 4] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) (join4 (full p1230 p2013 1 7 3) doneSum4)))))))
theorem p1230p2013q1n5d5m3u4_2 : value p1230 p2013 1 5 5 (.live [4, 2] 3) = 28717 := by
  refine node p1230 p2013 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5, 2] 7), (.live [4, 5, 2] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n6d4m7u0_5 (join4 p1230p2013q1n6d4m7u1_5 (join4 p1230p2013q1n6d4m7u2_5 (join4 p1230p2013q1n6d4m7u3_5_2 (join4 p1230p2013q1n6d4m7u4_5_2 (join4 p1230p2013q1n6d4m7u5_4 doneSum4))))))
theorem p1230p2013q1n4d6m1u2_0 : value p1230 p2013 1 4 6 (.live [2, 0] 1) = 132200 := by
  refine node p1230 p2013 (states := [(.live [0, 3] 3), (.live [1, 3, 0] 3), (.live [2, 3, 0] 3), (.live [3, 2] 3), (.live [4, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q1n5d5m3u0_3 (join4 p1230p2013q1n5d5m3u1_3_0 (join4 p1230p2013q1n5d5m3u2_3_0 (join4 p1230p2013q1n5d5m3u3_2 (join4 p1230p2013q1n5d5m3u4_2 doneSum4)))))
theorem p1230p2013p2013q1r6 : (dpRun 4 p1230 p2013 p2013 6).2 = 132200 := by
  exact high_end p1230 p2013 p2013 6 (u := [2, 0]) (by decide) (by decide +kernel) p1230p2013q1n4d6m1u2_0
theorem p1230p2013q0n7d3m14u2_0 : value p1230 p2013 0 7 3 (.live [2, 0] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [2, 0] (by decide +kernel)
theorem p1230p2013q0n7d3m14u3_0 : value p1230 p2013 0 7 3 (.live [3, 0] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [3, 0] (by decide +kernel)
theorem p1230p2013q0n6d4m7u0_1_3 : value p1230 p2013 0 6 4 (.live [0, 1, 3] 7) = 3600 := by
  refine node p1230 p2013 (states := [.full, .full, (.live [2, 0] 14), (.live [3, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u2_0 (join4 p1230p2013q0n7d3m14u3_0 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u1_0 : value p1230 p2013 0 6 4 (.live [1, 0] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u2_0 : value p1230 p2013 0 6 4 (.live [2, 0] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m6u3_0 : value p1230 p2013 0 6 4 (.live [3, 0] 6) = 0 :=
  forced_value p1230 p2013 0 6 4 6 [3, 0] (by decide +kernel)
theorem p1230p2013q0n6d4m7u4_0 : value p1230 p2013 0 6 4 (.live [4, 0] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u5_0 : value p1230 p2013 0 6 4 (.live [5, 0] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n5d5m3u0_2_3 : value p1230 p2013 0 5 5 (.live [0, 2, 3] 3) = 23760 := by
  refine node p1230 p2013 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 6), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q0n6d4m7u0_1_3 (join4 p1230p2013q0n6d4m7u1_0 (join4 p1230p2013q0n6d4m7u2_0 (join4 p1230p2013q0n6d4m6u3_0 (join4 p1230p2013q0n6d4m7u4_0 (join4 p1230p2013q0n6d4m7u5_0 doneSum4))))))
theorem p1230p2013q0n6d4m7u0_2_3 : value p1230 p2013 0 6 4 (.live [0, 2, 3] 7) = 4320 := by
  refine node p1230 p2013 (states := [.full, .full, .full, (.live [3, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u3_0 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n7d3m14u3_1 : value p1230 p2013 0 7 3 (.live [3, 1] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [3, 1] (by decide +kernel)
theorem p1230p2013q0n6d4m7u1_2_3 : value p1230 p2013 0 6 4 (.live [1, 2, 3] 7) = 4320 := by
  refine node p1230 p2013 (states := [.full, .full, .full, (.live [3, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u3_1 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u2_1 : value p1230 p2013 0 6 4 (.live [2, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m6u3_1 : value p1230 p2013 0 6 4 (.live [3, 1] 6) = 0 :=
  forced_value p1230 p2013 0 6 4 6 [3, 1] (by decide +kernel)
theorem p1230p2013q0n6d4m7u4_1 : value p1230 p2013 0 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u5_1 : value p1230 p2013 0 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n5d5m3u1_2_3 : value p1230 p2013 0 5 5 (.live [1, 2, 3] 3) = 23760 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 6), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q0n6d4m7u0_2_3 (join4 p1230p2013q0n6d4m7u1_2_3 (join4 p1230p2013q0n6d4m7u2_1 (join4 p1230p2013q0n6d4m6u3_1 (join4 p1230p2013q0n6d4m7u4_1 (join4 p1230p2013q0n6d4m7u5_1 doneSum4))))))
theorem p1230p2013q0n6d4m7u0_3 : value p1230 p2013 0 6 4 (.live [0, 3] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u1_3 : value p1230 p2013 0 6 4 (.live [1, 3] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n7d3m14u2_3_4 : value p1230 p2013 0 7 3 (.live [2, 3, 4] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [2, 3, 4] (by decide +kernel)
theorem p1230p2013q0n6d4m7u2_3_1 : value p1230 p2013 0 6 4 (.live [2, 3, 1] 7) = 4320 := by
  refine node p1230 p2013 (states := [.full, .full, (.live [2, 3, 4] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u2_3_4 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u3_2 : value p1230 p2013 0 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u4_2 : value p1230 p2013 0 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u5_2 : value p1230 p2013 0 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n5d5m3u2_1 : value p1230 p2013 0 5 5 (.live [2, 1] 3) = 29520 := by
  refine node p1230 p2013 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q0n6d4m7u0_3 (join4 p1230p2013q0n6d4m7u1_3 (join4 p1230p2013q0n6d4m7u2_3_1 (join4 p1230p2013q0n6d4m7u3_2 (join4 p1230p2013q0n6d4m7u4_2 (join4 p1230p2013q0n6d4m7u5_2 doneSum4))))))
end Races.Cert
