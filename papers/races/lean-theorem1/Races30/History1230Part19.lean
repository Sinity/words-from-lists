import Races30.History1230Part18
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p3012q0n8d3m8u1_4_6 : value p1230 p3012 0 8 3 (.live [1, 4, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 4, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m12u3_5_1 : value p1230 p3012 0 7 4 (.live [3, 5, 1] 12) = 1495 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 9), (.live [3, 4, 6] 9), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_4_6 (join4 p1230p3012q0n8d3m8u1_4_6 (join4 p1230p3012q0n8d3m9u2_4_6 (join4 p1230p3012q0n8d3m9u3_4_6 (join4 p1230p3012q0n8d3m8u4_3 (join4 p1230p3012q0n8d3m8u5_3 (join4 p1230p3012q0n8d3m8u6_3 (join4 p1230p3012q0n8d3m8u7_3 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_5_6 : value p1230 p3012 0 8 3 (.live [1, 5, 6] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 5, 6] (by decide +kernel)
theorem p1230p3012q0n7d4m12u4_5_1 : value p1230 p3012 0 7 4 (.live [4, 5, 1] 12) = 2317 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 9), (.live [3, 5, 6] 9), (.live [4, 5, 6] 9), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_5_6 (join4 p1230p3012q0n8d3m8u1_5_6 (join4 p1230p3012q0n8d3m9u2_5_6 (join4 p1230p3012q0n8d3m9u3_5_6 (join4 p1230p3012q0n8d3m9u4_5_6 (join4 p1230p3012q0n8d3m8u5_4 (join4 p1230p3012q0n8d3m8u6_4 (join4 p1230p3012q0n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q0n6d5m6u4_1 : value p1230 p3012 0 6 5 (.live [4, 1] 6) = 4545 := by
  refine node p1230 p3012 (states := [(.live [0, 5] 12), (.live [1, 5] 12), (.live [2, 5, 1] 12), (.live [3, 5, 1] 12), (.live [4, 5, 1] 12), (.live [5, 4] 12), (.live [6, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m12u0_5 (join4 p1230p3012q0n7d4m12u1_5 (join4 p1230p3012q0n7d4m12u2_5_1 (join4 p1230p3012q0n7d4m12u3_5_1 (join4 p1230p3012q0n7d4m12u4_5_1 (join4 p1230p3012q0n7d4m12u5_4 (join4 p1230p3012q0n7d4m12u6_4 doneSum4)))))))
theorem p1230p3012q0n8d3m8u1_2_7 : value p1230 p3012 0 8 3 (.live [1, 2, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 2, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u1_6 : value p1230 p3012 0 7 4 (.live [1, 6] 12) = 0 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 7] 8), (.live [1, 2, 7] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_2_7 (join4 p1230p3012q0n8d3m8u1_2_7 (join4 p1230p3012q0n8d3m8u2_1 (join4 p1230p3012q0n8d3m8u3_1 (join4 p1230p3012q0n8d3m8u4_1 (join4 p1230p3012q0n8d3m8u5_1 (join4 p1230p3012q0n8d3m8u6_1 (join4 p1230p3012q0n8d3m8u7_1 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_3_7 : value p1230 p3012 0 8 3 (.live [1, 3, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 3, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u2_6_1 : value p1230 p3012 0 7 4 (.live [2, 6, 1] 12) = 733 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 7] 8), (.live [1, 3, 7] 8), (.live [2, 3, 7] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_3_7 (join4 p1230p3012q0n8d3m8u1_3_7 (join4 p1230p3012q0n8d3m9u2_3_7 (join4 p1230p3012q0n8d3m8u3_2 (join4 p1230p3012q0n8d3m8u4_2 (join4 p1230p3012q0n8d3m8u5_2 (join4 p1230p3012q0n8d3m8u6_2 (join4 p1230p3012q0n8d3m8u7_2 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_4_7 : value p1230 p3012 0 8 3 (.live [1, 4, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 4, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u3_6_1 : value p1230 p3012 0 7 4 (.live [3, 6, 1] 12) = 1495 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 7] 8), (.live [1, 4, 7] 8), (.live [2, 4, 7] 9), (.live [3, 4, 7] 9), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8), (.live [7, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_4_7 (join4 p1230p3012q0n8d3m8u1_4_7 (join4 p1230p3012q0n8d3m9u2_4_7 (join4 p1230p3012q0n8d3m9u3_4_7 (join4 p1230p3012q0n8d3m8u4_3 (join4 p1230p3012q0n8d3m8u5_3 (join4 p1230p3012q0n8d3m8u6_3 (join4 p1230p3012q0n8d3m8u7_3 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_5_7 : value p1230 p3012 0 8 3 (.live [1, 5, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 5, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u4_6_1 : value p1230 p3012 0 7 4 (.live [4, 6, 1] 12) = 2317 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 7] 8), (.live [1, 5, 7] 8), (.live [2, 5, 7] 9), (.live [3, 5, 7] 9), (.live [4, 5, 7] 9), (.live [5, 4] 8), (.live [6, 4] 8), (.live [7, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_5_7 (join4 p1230p3012q0n8d3m8u1_5_7 (join4 p1230p3012q0n8d3m9u2_5_7 (join4 p1230p3012q0n8d3m9u3_5_7 (join4 p1230p3012q0n8d3m9u4_5_7 (join4 p1230p3012q0n8d3m8u5_4 (join4 p1230p3012q0n8d3m8u6_4 (join4 p1230p3012q0n8d3m8u7_4 doneSum4))))))))
theorem p1230p3012q0n8d3m8u1_6_7 : value p1230 p3012 0 8 3 (.live [1, 6, 7] 8) = 0 :=
  forced_value p1230 p3012 0 8 3 8 [1, 6, 7] (by decide +kernel)
theorem p1230p3012q0n7d4m12u5_6_1 : value p1230 p3012 0 7 4 (.live [5, 6, 1] 12) = 3234 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 8), (.live [1, 6, 7] 8), (.live [2, 6, 7] 9), (.live [3, 6, 7] 9), (.live [4, 6, 7] 9), (.live [5, 6, 7] 9), (.live [6, 5] 8), (.live [7, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m8u0_6_7 (join4 p1230p3012q0n8d3m8u1_6_7 (join4 p1230p3012q0n8d3m9u2_6_7 (join4 p1230p3012q0n8d3m9u3_6_7 (join4 p1230p3012q0n8d3m9u4_6_7 (join4 p1230p3012q0n8d3m9u5_6_7 (join4 p1230p3012q0n8d3m8u6_5 (join4 p1230p3012q0n8d3m8u7_5 doneSum4))))))))
theorem p1230p3012q0n6d5m6u5_1 : value p1230 p3012 0 6 5 (.live [5, 1] 6) = 7779 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 12), (.live [1, 6] 12), (.live [2, 6, 1] 12), (.live [3, 6, 1] 12), (.live [4, 6, 1] 12), (.live [5, 6, 1] 12), (.live [6, 5] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n7d4m12u0_6 (join4 p1230p3012q0n7d4m12u1_6 (join4 p1230p3012q0n7d4m12u2_6_1 (join4 p1230p3012q0n7d4m12u3_6_1 (join4 p1230p3012q0n7d4m12u4_6_1 (join4 p1230p3012q0n7d4m12u5_6_1 (join4 p1230p3012q0n7d4m12u6_5 doneSum4)))))))
theorem p1230p3012q0n5d6m3u1_2_3 : value p1230 p3012 0 5 6 (.live [1, 2, 3] 3) = 186564 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 6), (.live [5, 1] 6)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n6d5m7u0_2_3 (join4 p1230p3012q0n6d5m7u1_2_3 (join4 p1230p3012q0n6d5m7u2_1 (join4 p1230p3012q0n6d5m7u3_1 (join4 p1230p3012q0n6d5m6u4_1 (join4 p1230p3012q0n6d5m6u5_1 doneSum4))))))
theorem p1230p3012q0n6d5m7u0_3 : value p1230 p3012 0 6 5 (.live [0, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u1_3 : value p1230 p3012 0 6 5 (.live [1, 3] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n8d3m12u0_3_4 : value p1230 p3012 0 8 3 (.live [0, 3, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 3, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_3_4 : value p1230 p3012 0 8 3 (.live [1, 3, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 3, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_3_4 : value p1230 p3012 0 8 3 (.live [2, 3, 4] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 3, 4] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_2 : value p1230 p3012 0 8 3 (.live [3, 2] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 2] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_2 : value p1230 p3012 0 8 3 (.live [4, 2] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 2] (by decide +kernel)
theorem p1230p3012q0n10d1m7u8_0 : value p1230 p3012 0 10 1 (.live [8, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_0 : value p1230 p3012 0 10 1 (.live [9, 0] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u0_6 : value p1230 p3012 0 9 2 (.live [0, 6] 11) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 7] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_7 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m7u8_0 (join4 p1230p3012q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u8_1 : value p1230 p3012 0 10 1 (.live [8, 1] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u9_1 : value p1230 p3012 0 10 1 (.live [9, 1] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u1_6 : value p1230 p3012 0 9 2 (.live [1, 6] 11) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 7] 7), (.live [1, 2, 7] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_7 (join4 p1230p3012q0n10d1m7u1_2_7 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m7u8_1 (join4 p1230p3012q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u2_6 : value p1230 p3012 0 9 2 (.live [2, 6] 11) = 101 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 7] 7), (.live [1, 3, 7] 7), (.live [2, 3, 7] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_7 (join4 p1230p3012q0n10d1m7u1_3_7 (join4 p1230p3012q0n10d1m7u2_3_7 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u3_6_2 : value p1230 p3012 0 9 2 (.live [3, 6, 2] 11) = 98 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 7] 7), (.live [1, 4, 7] 7), (.live [2, 4, 7] 7), (.live [3, 4, 7] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_7 (join4 p1230p3012q0n10d1m7u1_4_7 (join4 p1230p3012q0n10d1m7u2_4_7 (join4 p1230p3012q0n10d1m7u3_4_7 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u4_6_2 : value p1230 p3012 0 9 2 (.live [4, 6, 2] 11) = 95 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 7] 7), (.live [1, 5, 7] 7), (.live [2, 5, 7] 7), (.live [3, 5, 7] 7), (.live [4, 5, 7] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_7 (join4 p1230p3012q0n10d1m7u1_5_7 (join4 p1230p3012q0n10d1m7u2_5_7 (join4 p1230p3012q0n10d1m7u3_5_7 (join4 p1230p3012q0n10d1m7u4_5_7 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u5_6_2 : value p1230 p3012 0 9 2 (.live [5, 6, 2] 11) = 92 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 7] 7), (.live [1, 6, 7] 7), (.live [2, 6, 7] 7), (.live [3, 6, 7] 7), (.live [4, 6, 7] 7), (.live [5, 6, 7] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_7 (join4 p1230p3012q0n10d1m7u1_6_7 (join4 p1230p3012q0n10d1m7u2_6_7 (join4 p1230p3012q0n10d1m7u3_6_7 (join4 p1230p3012q0n10d1m7u4_6_7 (join4 p1230p3012q0n10d1m7u5_6_7 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u6_5 : value p1230 p3012 0 9 2 (.live [6, 5] 11) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7] 7), (.live [6, 7, 5] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7 (join4 p1230p3012q0n10d1m7u1_7 (join4 p1230p3012q0n10d1m7u2_7 (join4 p1230p3012q0n10d1m7u3_7 (join4 p1230p3012q0n10d1m7u4_7 (join4 p1230p3012q0n10d1m7u5_7 (join4 p1230p3012q0n10d1m7u6_7_5 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u7_5 : value p1230 p3012 0 9 2 (.live [7, 5] 11) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8, 5] 7), (.live [7, 8, 5] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8 (join4 p1230p3012q0n10d1m7u1_8 (join4 p1230p3012q0n10d1m7u2_8 (join4 p1230p3012q0n10d1m7u3_8 (join4 p1230p3012q0n10d1m7u4_8 (join4 p1230p3012q0n10d1m7u5_8 (join4 p1230p3012q0n10d1m7u6_8_5 (join4 p1230p3012q0n10d1m7u7_8_5 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u8_5 : value p1230 p3012 0 9 2 (.live [8, 5] 11) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9, 5] 7), (.live [7, 9, 5] 7), (.live [8, 9, 5] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9 (join4 p1230p3012q0n10d1m7u6_9_5 (join4 p1230p3012q0n10d1m7u7_9_5 (join4 p1230p3012q0n10d1m7u8_9_5 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m13u5_2 : value p1230 p3012 0 8 3 (.live [5, 2] 13) = 917 := by
  refine node p1230 p3012 (states := [(.live [0, 6] 11), (.live [1, 6] 11), (.live [2, 6] 11), (.live [3, 6, 2] 11), (.live [4, 6, 2] 11), (.live [5, 6, 2] 11), (.live [6, 5] 11), (.live [7, 5] 11), (.live [8, 5] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m11u0_6 (join4 p1230p3012q0n9d2m11u1_6 (join4 p1230p3012q0n9d2m11u2_6 (join4 p1230p3012q0n9d2m11u3_6_2 (join4 p1230p3012q0n9d2m11u4_6_2 (join4 p1230p3012q0n9d2m11u5_6_2 (join4 p1230p3012q0n9d2m11u6_5 (join4 p1230p3012q0n9d2m11u7_5 (join4 p1230p3012q0n9d2m11u8_5 doneSum4)))))))))
theorem p1230p3012q0n10d1m7u0_1_8 : value p1230 p3012 0 10 1 (.live [0, 1, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u0_7 : value p1230 p3012 0 9 2 (.live [0, 7] 11) = 108 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 8] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_8 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m7u8_0 (join4 p1230p3012q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_2_8 : value p1230 p3012 0 10 1 (.live [0, 2, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_2_8 : value p1230 p3012 0 10 1 (.live [1, 2, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u1_7 : value p1230 p3012 0 9 2 (.live [1, 7] 11) = 106 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 8] 7), (.live [1, 2, 8] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_8 (join4 p1230p3012q0n10d1m7u1_2_8 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m7u8_1 (join4 p1230p3012q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_3_8 : value p1230 p3012 0 10 1 (.live [0, 3, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_3_8 : value p1230 p3012 0 10 1 (.live [1, 3, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_3_8 : value p1230 p3012 0 10 1 (.live [2, 3, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u2_7 : value p1230 p3012 0 9 2 (.live [2, 7] 11) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 8] 7), (.live [1, 3, 8] 7), (.live [2, 3, 8] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_8 (join4 p1230p3012q0n10d1m7u1_3_8 (join4 p1230p3012q0n10d1m7u2_3_8 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_4_8 : value p1230 p3012 0 10 1 (.live [0, 4, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_4_8 : value p1230 p3012 0 10 1 (.live [1, 4, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_4_8 : value p1230 p3012 0 10 1 (.live [2, 4, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_4_8 : value p1230 p3012 0 10 1 (.live [3, 4, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u3_7_2 : value p1230 p3012 0 9 2 (.live [3, 7, 2] 11) = 102 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 8] 7), (.live [1, 4, 8] 7), (.live [2, 4, 8] 7), (.live [3, 4, 8] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_8 (join4 p1230p3012q0n10d1m7u1_4_8 (join4 p1230p3012q0n10d1m7u2_4_8 (join4 p1230p3012q0n10d1m7u3_4_8 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_5_8 : value p1230 p3012 0 10 1 (.live [0, 5, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_5_8 : value p1230 p3012 0 10 1 (.live [1, 5, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_5_8 : value p1230 p3012 0 10 1 (.live [2, 5, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_5_8 : value p1230 p3012 0 10 1 (.live [3, 5, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_5_8 : value p1230 p3012 0 10 1 (.live [4, 5, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u4_7_2 : value p1230 p3012 0 9 2 (.live [4, 7, 2] 11) = 100 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 8] 7), (.live [1, 5, 8] 7), (.live [2, 5, 8] 7), (.live [3, 5, 8] 7), (.live [4, 5, 8] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_8 (join4 p1230p3012q0n10d1m7u1_5_8 (join4 p1230p3012q0n10d1m7u2_5_8 (join4 p1230p3012q0n10d1m7u3_5_8 (join4 p1230p3012q0n10d1m7u4_5_8 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_6_8 : value p1230 p3012 0 10 1 (.live [0, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_6_8 : value p1230 p3012 0 10 1 (.live [1, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_6_8 : value p1230 p3012 0 10 1 (.live [2, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_6_8 : value p1230 p3012 0 10 1 (.live [3, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_6_8 : value p1230 p3012 0 10 1 (.live [4, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_6_8 : value p1230 p3012 0 10 1 (.live [5, 6, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u5_7_2 : value p1230 p3012 0 9 2 (.live [5, 7, 2] 11) = 98 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 8] 7), (.live [1, 6, 8] 7), (.live [2, 6, 8] 7), (.live [3, 6, 8] 7), (.live [4, 6, 8] 7), (.live [5, 6, 8] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_8 (join4 p1230p3012q0n10d1m7u1_6_8 (join4 p1230p3012q0n10d1m7u2_6_8 (join4 p1230p3012q0n10d1m7u3_6_8 (join4 p1230p3012q0n10d1m7u4_6_8 (join4 p1230p3012q0n10d1m7u5_6_8 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_7_8 : value p1230 p3012 0 10 1 (.live [0, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_7_8 : value p1230 p3012 0 10 1 (.live [1, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_7_8 : value p1230 p3012 0 10 1 (.live [2, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_7_8 : value p1230 p3012 0 10 1 (.live [3, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_7_8 : value p1230 p3012 0 10 1 (.live [4, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_7_8 : value p1230 p3012 0 10 1 (.live [5, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_7_8 : value p1230 p3012 0 10 1 (.live [6, 7, 8] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u6_7_2 : value p1230 p3012 0 9 2 (.live [6, 7, 2] 11) = 96 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 8] 7), (.live [1, 7, 8] 7), (.live [2, 7, 8] 7), (.live [3, 7, 8] 7), (.live [4, 7, 8] 7), (.live [5, 7, 8] 7), (.live [6, 7, 8] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_8 (join4 p1230p3012q0n10d1m7u1_7_8 (join4 p1230p3012q0n10d1m7u2_7_8 (join4 p1230p3012q0n10d1m7u3_7_8 (join4 p1230p3012q0n10d1m7u4_7_8 (join4 p1230p3012q0n10d1m7u5_7_8 (join4 p1230p3012q0n10d1m7u6_7_8 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u6_8 : value p1230 p3012 0 10 1 (.live [6, 8] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_8_6 : value p1230 p3012 0 10 1 (.live [7, 8, 6] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u7_6 : value p1230 p3012 0 9 2 (.live [7, 6] 11) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8] 7), (.live [6, 8] 7), (.live [7, 8, 6] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8 (join4 p1230p3012q0n10d1m7u1_8 (join4 p1230p3012q0n10d1m7u2_8 (join4 p1230p3012q0n10d1m7u3_8 (join4 p1230p3012q0n10d1m7u4_8 (join4 p1230p3012q0n10d1m7u5_8 (join4 p1230p3012q0n10d1m7u6_8 (join4 p1230p3012q0n10d1m7u7_8_6 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u6_9 : value p1230 p3012 0 10 1 (.live [6, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_9_6 : value p1230 p3012 0 10 1 (.live [7, 9, 6] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_9_6 : value p1230 p3012 0 10 1 (.live [8, 9, 6] 7) = 9 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u8_6 : value p1230 p3012 0 9 2 (.live [8, 6] 11) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9, 6] 7), (.live [8, 9, 6] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9 (join4 p1230p3012q0n10d1m7u6_9 (join4 p1230p3012q0n10d1m7u7_9_6 (join4 p1230p3012q0n10d1m7u8_9_6 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m13u6_2 : value p1230 p3012 0 8 3 (.live [6, 2] 13) = 930 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 11), (.live [1, 7] 11), (.live [2, 7] 11), (.live [3, 7, 2] 11), (.live [4, 7, 2] 11), (.live [5, 7, 2] 11), (.live [6, 7, 2] 11), (.live [7, 6] 11), (.live [8, 6] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m11u0_7 (join4 p1230p3012q0n9d2m11u1_7 (join4 p1230p3012q0n9d2m11u2_7 (join4 p1230p3012q0n9d2m11u3_7_2 (join4 p1230p3012q0n9d2m11u4_7_2 (join4 p1230p3012q0n9d2m11u5_7_2 (join4 p1230p3012q0n9d2m11u6_7_2 (join4 p1230p3012q0n9d2m11u7_6 (join4 p1230p3012q0n9d2m11u8_6 doneSum4)))))))))
theorem p1230p3012q0n10d1m7u0_1_9 : value p1230 p3012 0 10 1 (.live [0, 1, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u0_8 : value p1230 p3012 0 9 2 (.live [0, 8] 11) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 9] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_1_9 (join4 p1230p3012q0n10d1m7u1_0 (join4 p1230p3012q0n10d1m7u2_0 (join4 p1230p3012q0n10d1m7u3_0 (join4 p1230p3012q0n10d1m7u4_0 (join4 p1230p3012q0n10d1m7u5_0 (join4 p1230p3012q0n10d1m7u6_0 (join4 p1230p3012q0n10d1m7u7_0 (join4 p1230p3012q0n10d1m7u8_0 (join4 p1230p3012q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_2_9 : value p1230 p3012 0 10 1 (.live [0, 2, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_2_9 : value p1230 p3012 0 10 1 (.live [1, 2, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u1_8 : value p1230 p3012 0 9 2 (.live [1, 8] 11) = 108 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 9] 7), (.live [1, 2, 9] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_2_9 (join4 p1230p3012q0n10d1m7u1_2_9 (join4 p1230p3012q0n10d1m7u2_1 (join4 p1230p3012q0n10d1m7u3_1 (join4 p1230p3012q0n10d1m7u4_1 (join4 p1230p3012q0n10d1m7u5_1 (join4 p1230p3012q0n10d1m7u6_1 (join4 p1230p3012q0n10d1m7u7_1 (join4 p1230p3012q0n10d1m7u8_1 (join4 p1230p3012q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_3_9 : value p1230 p3012 0 10 1 (.live [0, 3, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_3_9 : value p1230 p3012 0 10 1 (.live [1, 3, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_3_9 : value p1230 p3012 0 10 1 (.live [2, 3, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u2_8 : value p1230 p3012 0 9 2 (.live [2, 8] 11) = 107 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 9] 7), (.live [1, 3, 9] 7), (.live [2, 3, 9] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_3_9 (join4 p1230p3012q0n10d1m7u1_3_9 (join4 p1230p3012q0n10d1m7u2_3_9 (join4 p1230p3012q0n10d1m7u3_2 (join4 p1230p3012q0n10d1m7u4_2 (join4 p1230p3012q0n10d1m7u5_2 (join4 p1230p3012q0n10d1m7u6_2 (join4 p1230p3012q0n10d1m7u7_2 (join4 p1230p3012q0n10d1m7u8_2 (join4 p1230p3012q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_4_9 : value p1230 p3012 0 10 1 (.live [0, 4, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_4_9 : value p1230 p3012 0 10 1 (.live [1, 4, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_4_9 : value p1230 p3012 0 10 1 (.live [2, 4, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_4_9 : value p1230 p3012 0 10 1 (.live [3, 4, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u3_8_2 : value p1230 p3012 0 9 2 (.live [3, 8, 2] 11) = 106 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 7), (.live [2, 4, 9] 7), (.live [3, 4, 9] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m7u1_4_9 (join4 p1230p3012q0n10d1m7u2_4_9 (join4 p1230p3012q0n10d1m7u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_5_9 : value p1230 p3012 0 10 1 (.live [0, 5, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_5_9 : value p1230 p3012 0 10 1 (.live [1, 5, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_5_9 : value p1230 p3012 0 10 1 (.live [2, 5, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_5_9 : value p1230 p3012 0 10 1 (.live [3, 5, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_5_9 : value p1230 p3012 0 10 1 (.live [4, 5, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u4_8_2 : value p1230 p3012 0 9 2 (.live [4, 8, 2] 11) = 105 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 7), (.live [3, 5, 9] 7), (.live [4, 5, 9] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m7u2_5_9 (join4 p1230p3012q0n10d1m7u3_5_9 (join4 p1230p3012q0n10d1m7u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_6_9 : value p1230 p3012 0 10 1 (.live [0, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_6_9 : value p1230 p3012 0 10 1 (.live [1, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_6_9 : value p1230 p3012 0 10 1 (.live [2, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_6_9 : value p1230 p3012 0 10 1 (.live [3, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_6_9 : value p1230 p3012 0 10 1 (.live [4, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_6_9 : value p1230 p3012 0 10 1 (.live [5, 6, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u5_8_2 : value p1230 p3012 0 9 2 (.live [5, 8, 2] 11) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 7), (.live [3, 6, 9] 7), (.live [4, 6, 9] 7), (.live [5, 6, 9] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m7u2_6_9 (join4 p1230p3012q0n10d1m7u3_6_9 (join4 p1230p3012q0n10d1m7u4_6_9 (join4 p1230p3012q0n10d1m7u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_7_9 : value p1230 p3012 0 10 1 (.live [0, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_7_9 : value p1230 p3012 0 10 1 (.live [1, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_7_9 : value p1230 p3012 0 10 1 (.live [2, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_7_9 : value p1230 p3012 0 10 1 (.live [3, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_7_9 : value p1230 p3012 0 10 1 (.live [4, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_7_9 : value p1230 p3012 0 10 1 (.live [5, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_7_9 : value p1230 p3012 0 10 1 (.live [6, 7, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u6_8_2 : value p1230 p3012 0 9 2 (.live [6, 8, 2] 11) = 103 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 7), (.live [3, 7, 9] 7), (.live [4, 7, 9] 7), (.live [5, 7, 9] 7), (.live [6, 7, 9] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m7u2_7_9 (join4 p1230p3012q0n10d1m7u3_7_9 (join4 p1230p3012q0n10d1m7u4_7_9 (join4 p1230p3012q0n10d1m7u5_7_9 (join4 p1230p3012q0n10d1m7u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u0_8_9 : value p1230 p3012 0 10 1 (.live [0, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u1_8_9 : value p1230 p3012 0 10 1 (.live [1, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u2_8_9 : value p1230 p3012 0 10 1 (.live [2, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u3_8_9 : value p1230 p3012 0 10 1 (.live [3, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u4_8_9 : value p1230 p3012 0 10 1 (.live [4, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u5_8_9 : value p1230 p3012 0 10 1 (.live [5, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u6_8_9 : value p1230 p3012 0 10 1 (.live [6, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u7_8_9 : value p1230 p3012 0 10 1 (.live [7, 8, 9] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u7_8_2 : value p1230 p3012 0 9 2 (.live [7, 8, 2] 11) = 102 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 7), (.live [3, 8, 9] 7), (.live [4, 8, 9] 7), (.live [5, 8, 9] 7), (.live [6, 8, 9] 7), (.live [7, 8, 9] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m7u2_8_9 (join4 p1230p3012q0n10d1m7u3_8_9 (join4 p1230p3012q0n10d1m7u4_8_9 (join4 p1230p3012q0n10d1m7u5_8_9 (join4 p1230p3012q0n10d1m7u6_8_9 (join4 p1230p3012q0n10d1m7u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p3012q0n10d1m7u7_9 : value p1230 p3012 0 10 1 (.live [7, 9] 7) = 11 := by
  decide +kernel
theorem p1230p3012q0n10d1m7u8_9_7 : value p1230 p3012 0 10 1 (.live [8, 9, 7] 7) = 10 := by
  decide +kernel
theorem p1230p3012q0n9d2m11u8_7 : value p1230 p3012 0 9 2 (.live [8, 7] 11) = 109 := by
  refine node p1230 p3012 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9] 7), (.live [6, 9] 7), (.live [7, 9] 7), (.live [8, 9, 7] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_9 (join4 p1230p3012q0n10d1m7u1_9 (join4 p1230p3012q0n10d1m7u2_9 (join4 p1230p3012q0n10d1m7u3_9 (join4 p1230p3012q0n10d1m7u4_9 (join4 p1230p3012q0n10d1m7u5_9 (join4 p1230p3012q0n10d1m7u6_9 (join4 p1230p3012q0n10d1m7u7_9 (join4 p1230p3012q0n10d1m7u8_9_7 (join4 p1230p3012q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p3012q0n8d3m13u7_2 : value p1230 p3012 0 8 3 (.live [7, 2] 13) = 953 := by
  refine node p1230 p3012 (states := [(.live [0, 8] 11), (.live [1, 8] 11), (.live [2, 8] 11), (.live [3, 8, 2] 11), (.live [4, 8, 2] 11), (.live [5, 8, 2] 11), (.live [6, 8, 2] 11), (.live [7, 8, 2] 11), (.live [8, 7] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m11u0_8 (join4 p1230p3012q0n9d2m11u1_8 (join4 p1230p3012q0n9d2m11u2_8 (join4 p1230p3012q0n9d2m11u3_8_2 (join4 p1230p3012q0n9d2m11u4_8_2 (join4 p1230p3012q0n9d2m11u5_8_2 (join4 p1230p3012q0n9d2m11u6_8_2 (join4 p1230p3012q0n9d2m11u7_8_2 (join4 p1230p3012q0n9d2m11u8_7 doneSum4)))))))))
theorem p1230p3012q0n7d4m14u2_3_4 : value p1230 p3012 0 7 4 (.live [2, 3, 4] 14) = 2800 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 13), (.live [6, 2] 13), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_3_4 (join4 p1230p3012q0n8d3m12u1_3_4 (join4 p1230p3012q0n8d3m12u2_3_4 (join4 p1230p3012q0n8d3m12u3_2 (join4 p1230p3012q0n8d3m12u4_2 (join4 p1230p3012q0n8d3m13u5_2 (join4 p1230p3012q0n8d3m13u6_2 (join4 p1230p3012q0n8d3m13u7_2 doneSum4))))))))
theorem p1230p3012q0n6d5m7u2_3_1 : value p1230 p3012 0 6 5 (.live [2, 3, 1] 7) = 50320 := by
  refine node p1230 p3012 (states := [.full, .full, (.live [2, 3, 4] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u2_3_4 (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u3_2 : value p1230 p3012 0 6 5 (.live [3, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u4_2 : value p1230 p3012 0 6 5 (.live [4, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u5_2 : value p1230 p3012 0 6 5 (.live [5, 2] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n5d6m3u2_1 : value p1230 p3012 0 5 6 (.live [2, 1] 3) = 327520 := by
  refine node p1230 p3012 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n6d5m7u0_3 (join4 p1230p3012q0n6d5m7u1_3 (join4 p1230p3012q0n6d5m7u2_3_1 (join4 p1230p3012q0n6d5m7u3_2 (join4 p1230p3012q0n6d5m7u4_2 (join4 p1230p3012q0n6d5m7u5_2 doneSum4))))))
theorem p1230p3012q0n6d5m7u0_4 : value p1230 p3012 0 6 5 (.live [0, 4] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n6d5m7u1_4 : value p1230 p3012 0 6 5 (.live [1, 4] 7) = 55440 := by
  refine node p1230 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n8d3m12u5_2 : value p1230 p3012 0 8 3 (.live [5, 2] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 2] (by decide +kernel)
theorem p1230p3012q0n7d4m14u2_3_5 : value p1230 p3012 0 7 4 (.live [2, 3, 5] 14) = 1883 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 4] 12), (.live [1, 3, 4] 12), (.live [2, 3, 4] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 13), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_3_4 (join4 p1230p3012q0n8d3m12u1_3_4 (join4 p1230p3012q0n8d3m12u2_3_4 (join4 p1230p3012q0n8d3m12u3_2 (join4 p1230p3012q0n8d3m12u4_2 (join4 p1230p3012q0n8d3m12u5_2 (join4 p1230p3012q0n8d3m13u6_2 (join4 p1230p3012q0n8d3m13u7_2 doneSum4))))))))
theorem p1230p3012q0n6d5m7u2_4_1 : value p1230 p3012 0 6 5 (.live [2, 4, 1] 7) = 49403 := by
  refine node p1230 p3012 (states := [.full, .full, (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 p1230p3012q0n7d4m14u2_3_5 (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) (join4 (full p1230 p3012 0 7 4) doneSum4)))))))
theorem p1230p3012q0n8d3m12u0_3_5 : value p1230 p3012 0 8 3 (.live [0, 3, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 3, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_3_5 : value p1230 p3012 0 8 3 (.live [1, 3, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 3, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_3_5 : value p1230 p3012 0 8 3 (.live [2, 3, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 3, 5] (by decide +kernel)
theorem p1230p3012q0n7d4m14u2_4_5 : value p1230 p3012 0 7 4 (.live [2, 4, 5] 14) = 1883 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 5] 12), (.live [1, 3, 5] 12), (.live [2, 3, 5] 12), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 13), (.live [7, 2] 13)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n8d3m12u0_3_5 (join4 p1230p3012q0n8d3m12u1_3_5 (join4 p1230p3012q0n8d3m12u2_3_5 (join4 p1230p3012q0n8d3m12u3_2 (join4 p1230p3012q0n8d3m12u4_2 (join4 p1230p3012q0n8d3m12u5_2 (join4 p1230p3012q0n8d3m13u6_2 (join4 p1230p3012q0n8d3m13u7_2 doneSum4))))))))
theorem p1230p3012q0n8d3m12u0_4_5 : value p1230 p3012 0 8 3 (.live [0, 4, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [0, 4, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u1_4_5 : value p1230 p3012 0 8 3 (.live [1, 4, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [1, 4, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u2_4_5 : value p1230 p3012 0 8 3 (.live [2, 4, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [2, 4, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u3_4_5 : value p1230 p3012 0 8 3 (.live [3, 4, 5] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [3, 4, 5] (by decide +kernel)
theorem p1230p3012q0n8d3m12u4_3 : value p1230 p3012 0 8 3 (.live [4, 3] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [4, 3] (by decide +kernel)
theorem p1230p3012q0n8d3m12u5_3 : value p1230 p3012 0 8 3 (.live [5, 3] 12) = 0 :=
  forced_value p1230 p3012 0 8 3 12 [5, 3] (by decide +kernel)
theorem p1230p3012q0n9d2m11u3_7 : value p1230 p3012 0 9 2 (.live [3, 7] 11) = 102 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 8] 7), (.live [1, 4, 8] 7), (.live [2, 4, 8] 7), (.live [3, 4, 8] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_8 (join4 p1230p3012q0n10d1m7u1_4_8 (join4 p1230p3012q0n10d1m7u2_4_8 (join4 p1230p3012q0n10d1m7u3_4_8 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u4_7_3 : value p1230 p3012 0 9 2 (.live [4, 7, 3] 11) = 100 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 8] 7), (.live [1, 5, 8] 7), (.live [2, 5, 8] 7), (.live [3, 5, 8] 7), (.live [4, 5, 8] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_8 (join4 p1230p3012q0n10d1m7u1_5_8 (join4 p1230p3012q0n10d1m7u2_5_8 (join4 p1230p3012q0n10d1m7u3_5_8 (join4 p1230p3012q0n10d1m7u4_5_8 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u5_7_3 : value p1230 p3012 0 9 2 (.live [5, 7, 3] 11) = 98 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 8] 7), (.live [1, 6, 8] 7), (.live [2, 6, 8] 7), (.live [3, 6, 8] 7), (.live [4, 6, 8] 7), (.live [5, 6, 8] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_8 (join4 p1230p3012q0n10d1m7u1_6_8 (join4 p1230p3012q0n10d1m7u2_6_8 (join4 p1230p3012q0n10d1m7u3_6_8 (join4 p1230p3012q0n10d1m7u4_6_8 (join4 p1230p3012q0n10d1m7u5_6_8 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u6_7_3 : value p1230 p3012 0 9 2 (.live [6, 7, 3] 11) = 96 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 8] 7), (.live [1, 7, 8] 7), (.live [2, 7, 8] 7), (.live [3, 7, 8] 7), (.live [4, 7, 8] 7), (.live [5, 7, 8] 7), (.live [6, 7, 8] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_8 (join4 p1230p3012q0n10d1m7u1_7_8 (join4 p1230p3012q0n10d1m7u2_7_8 (join4 p1230p3012q0n10d1m7u3_7_8 (join4 p1230p3012q0n10d1m7u4_7_8 (join4 p1230p3012q0n10d1m7u5_7_8 (join4 p1230p3012q0n10d1m7u6_7_8 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n8d3m13u6_3 : value p1230 p3012 0 8 3 (.live [6, 3] 13) = 930 := by
  refine node p1230 p3012 (states := [(.live [0, 7] 11), (.live [1, 7] 11), (.live [2, 7] 11), (.live [3, 7] 11), (.live [4, 7, 3] 11), (.live [5, 7, 3] 11), (.live [6, 7, 3] 11), (.live [7, 6] 11), (.live [8, 6] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n9d2m11u0_7 (join4 p1230p3012q0n9d2m11u1_7 (join4 p1230p3012q0n9d2m11u2_7 (join4 p1230p3012q0n9d2m11u3_7 (join4 p1230p3012q0n9d2m11u4_7_3 (join4 p1230p3012q0n9d2m11u5_7_3 (join4 p1230p3012q0n9d2m11u6_7_3 (join4 p1230p3012q0n9d2m11u7_6 (join4 p1230p3012q0n9d2m11u8_6 doneSum4)))))))))
theorem p1230p3012q0n9d2m11u3_8 : value p1230 p3012 0 9 2 (.live [3, 8] 11) = 106 := by
  refine node p1230 p3012 (states := [(.live [0, 4, 9] 7), (.live [1, 4, 9] 7), (.live [2, 4, 9] 7), (.live [3, 4, 9] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_4_9 (join4 p1230p3012q0n10d1m7u1_4_9 (join4 p1230p3012q0n10d1m7u2_4_9 (join4 p1230p3012q0n10d1m7u3_4_9 (join4 p1230p3012q0n10d1m7u4_3 (join4 p1230p3012q0n10d1m7u5_3 (join4 p1230p3012q0n10d1m7u6_3 (join4 p1230p3012q0n10d1m7u7_3 (join4 p1230p3012q0n10d1m7u8_3 (join4 p1230p3012q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u4_8_3 : value p1230 p3012 0 9 2 (.live [4, 8, 3] 11) = 105 := by
  refine node p1230 p3012 (states := [(.live [0, 5, 9] 7), (.live [1, 5, 9] 7), (.live [2, 5, 9] 7), (.live [3, 5, 9] 7), (.live [4, 5, 9] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_5_9 (join4 p1230p3012q0n10d1m7u1_5_9 (join4 p1230p3012q0n10d1m7u2_5_9 (join4 p1230p3012q0n10d1m7u3_5_9 (join4 p1230p3012q0n10d1m7u4_5_9 (join4 p1230p3012q0n10d1m7u5_4 (join4 p1230p3012q0n10d1m7u6_4 (join4 p1230p3012q0n10d1m7u7_4 (join4 p1230p3012q0n10d1m7u8_4 (join4 p1230p3012q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u5_8_3 : value p1230 p3012 0 9 2 (.live [5, 8, 3] 11) = 104 := by
  refine node p1230 p3012 (states := [(.live [0, 6, 9] 7), (.live [1, 6, 9] 7), (.live [2, 6, 9] 7), (.live [3, 6, 9] 7), (.live [4, 6, 9] 7), (.live [5, 6, 9] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_6_9 (join4 p1230p3012q0n10d1m7u1_6_9 (join4 p1230p3012q0n10d1m7u2_6_9 (join4 p1230p3012q0n10d1m7u3_6_9 (join4 p1230p3012q0n10d1m7u4_6_9 (join4 p1230p3012q0n10d1m7u5_6_9 (join4 p1230p3012q0n10d1m7u6_5 (join4 p1230p3012q0n10d1m7u7_5 (join4 p1230p3012q0n10d1m7u8_5 (join4 p1230p3012q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u6_8_3 : value p1230 p3012 0 9 2 (.live [6, 8, 3] 11) = 103 := by
  refine node p1230 p3012 (states := [(.live [0, 7, 9] 7), (.live [1, 7, 9] 7), (.live [2, 7, 9] 7), (.live [3, 7, 9] 7), (.live [4, 7, 9] 7), (.live [5, 7, 9] 7), (.live [6, 7, 9] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_7_9 (join4 p1230p3012q0n10d1m7u1_7_9 (join4 p1230p3012q0n10d1m7u2_7_9 (join4 p1230p3012q0n10d1m7u3_7_9 (join4 p1230p3012q0n10d1m7u4_7_9 (join4 p1230p3012q0n10d1m7u5_7_9 (join4 p1230p3012q0n10d1m7u6_7_9 (join4 p1230p3012q0n10d1m7u7_6 (join4 p1230p3012q0n10d1m7u8_6 (join4 p1230p3012q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p3012q0n9d2m11u7_8_3 : value p1230 p3012 0 9 2 (.live [7, 8, 3] 11) = 102 := by
  refine node p1230 p3012 (states := [(.live [0, 8, 9] 7), (.live [1, 8, 9] 7), (.live [2, 8, 9] 7), (.live [3, 8, 9] 7), (.live [4, 8, 9] 7), (.live [5, 8, 9] 7), (.live [6, 8, 9] 7), (.live [7, 8, 9] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q0n10d1m7u0_8_9 (join4 p1230p3012q0n10d1m7u1_8_9 (join4 p1230p3012q0n10d1m7u2_8_9 (join4 p1230p3012q0n10d1m7u3_8_9 (join4 p1230p3012q0n10d1m7u4_8_9 (join4 p1230p3012q0n10d1m7u5_8_9 (join4 p1230p3012q0n10d1m7u6_8_9 (join4 p1230p3012q0n10d1m7u7_8_9 (join4 p1230p3012q0n10d1m7u8_7 (join4 p1230p3012q0n10d1m7u9_7 doneSum4))))))))))
end Races.Cert
