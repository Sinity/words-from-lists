import Races30.History12340Part21
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q1n8d5m15u6_7_5 : value p12340 p10234 1 8 5 (.live [6, 7, 5] 15) = 154440 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) (join5 (full p12340 p10234 1 9 4) doneSum5)))))))))
theorem p12340p10234q1n7d6m7u6_5 : value p12340 p10234 1 7 6 (.live [6, 5] 7) = 1235520 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7, 5] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n8d5m15u0_7 (join5 p12340p10234q1n8d5m15u1_7 (join5 p12340p10234q1n8d5m15u2_7 (join5 p12340p10234q1n8d5m15u3_7 (join5 p12340p10234q1n8d5m15u4_7 (join5 p12340p10234q1n8d5m15u5_7 (join5 p12340p10234q1n8d5m15u6_7_5 (join5 p12340p10234q1n8d5m15u7_6 doneSum5))))))))
theorem p12340p10234q1n6d7m3u5_1 : value p12340 p10234 1 6 7 (.live [5, 1] 3) = 8403146 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n7d6m7u0_6 (join5 p12340p10234q1n7d6m7u1_6 (join5 p12340p10234q1n7d6m7u2_6_1 (join5 p12340p10234q1n7d6m7u3_6_1 (join5 p12340p10234q1n7d6m7u4_6_1 (join5 p12340p10234q1n7d6m7u5_6_1 (join5 p12340p10234q1n7d6m7u6_5 doneSum5)))))))
theorem p12340p10234q1n5d8m1u1_2_3_4 : value p12340 p10234 1 5 8 (.live [1, 2, 3, 4] 1) = 38557854 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 4] 3), (.live [1, 2, 3, 4] 3), (.live [2, 1] 2), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q1n6d7m3u0_2_3_4 (join5 p12340p10234q1n6d7m3u1_2_3_4 (join5 p12340p10234q1n6d7m2u2_1 (join5 p12340p10234q1n6d7m3u3_1 (join5 p12340p10234q1n6d7m3u4_1 (join5 p12340p10234q1n6d7m3u5_1 doneSum5))))))
theorem p12340p10234p12340q1r8 : (dpRun 5 p12340 p10234 p12340 8).2 = 38557854 := by
  exact high_end p12340 p10234 p12340 8 (u := [1, 2, 3, 4]) (by decide) (by decide +kernel) p12340p10234q1n5d8m1u1_2_3_4
theorem p12340p10234q0n11d4m24u0_1_3 : value p12340 p10234 0 11 4 (.live [0, 1, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 1, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_0 : value p12340 p10234 0 11 4 (.live [1, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_0 : value p12340 p10234 0 11 4 (.live [2, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_0 : value p12340 p10234 0 11 4 (.live [3, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_0 : value p12340 p10234 0 11 4 (.live [4, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_0 : value p12340 p10234 0 11 4 (.live [5, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_0 : value p12340 p10234 0 11 4 (.live [6, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_0 : value p12340 p10234 0 11 4 (.live [7, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_0 : value p12340 p10234 0 11 4 (.live [8, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_0 : value p12340 p10234 0 11 4 (.live [9, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_0 : value p12340 p10234 0 11 4 (.live [10, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 0] (by decide +kernel)
theorem p12340p10234q0n10d5m28u0_2 : value p12340 p10234 0 10 5 (.live [0, 2] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_1_3 (join5 p12340p10234q0n11d4m24u1_0 (join5 p12340p10234q0n11d4m24u2_0 (join5 p12340p10234q0n11d4m24u3_0 (join5 p12340p10234q0n11d4m24u4_0 (join5 p12340p10234q0n11d4m24u5_0 (join5 p12340p10234q0n11d4m24u6_0 (join5 p12340p10234q0n11d4m24u7_0 (join5 p12340p10234q0n11d4m24u8_0 (join5 p12340p10234q0n11d4m24u9_0 (join5 p12340p10234q0n11d4m24u10_0 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_2_3 : value p12340 p10234 0 11 4 (.live [0, 2, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 2, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_2_3_0 : value p12340 p10234 0 11 4 (.live [1, 2, 3, 0] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 2, 3, 0] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_1 : value p12340 p10234 0 11 4 (.live [2, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_1 : value p12340 p10234 0 11 4 (.live [3, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_1 : value p12340 p10234 0 11 4 (.live [4, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_1 : value p12340 p10234 0 11 4 (.live [5, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_1 : value p12340 p10234 0 11 4 (.live [6, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_1 : value p12340 p10234 0 11 4 (.live [7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_1 : value p12340 p10234 0 11 4 (.live [8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_1 : value p12340 p10234 0 11 4 (.live [9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_1 : value p12340 p10234 0 11 4 (.live [10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m28u1_2_0 : value p12340 p10234 0 10 5 (.live [1, 2, 0] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3] 24), (.live [1, 2, 3, 0] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_2_3 (join5 p12340p10234q0n11d4m24u1_2_3_0 (join5 p12340p10234q0n11d4m24u2_1 (join5 p12340p10234q0n11d4m24u3_1 (join5 p12340p10234q0n11d4m24u4_1 (join5 p12340p10234q0n11d4m24u5_1 (join5 p12340p10234q0n11d4m24u6_1 (join5 p12340p10234q0n11d4m24u7_1 (join5 p12340p10234q0n11d4m24u8_1 (join5 p12340p10234q0n11d4m24u9_1 (join5 p12340p10234q0n11d4m24u10_1 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_3 : value p12340 p10234 0 11 4 (.live [0, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_3 : value p12340 p10234 0 11 4 (.live [1, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_3_1 : value p12340 p10234 0 11 4 (.live [2, 3, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 3, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_2 : value p12340 p10234 0 11 4 (.live [3, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_2 : value p12340 p10234 0 11 4 (.live [4, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_2 : value p12340 p10234 0 11 4 (.live [5, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_2 : value p12340 p10234 0 11 4 (.live [6, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_2 : value p12340 p10234 0 11 4 (.live [7, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_2 : value p12340 p10234 0 11 4 (.live [8, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_2 : value p12340 p10234 0 11 4 (.live [9, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_2 : value p12340 p10234 0 11 4 (.live [10, 2] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m28u2_1 : value p12340 p10234 0 10 5 (.live [2, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 24), (.live [1, 3] 24), (.live [2, 3, 1] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24), (.live [10, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_3 (join5 p12340p10234q0n11d4m24u1_3 (join5 p12340p10234q0n11d4m24u2_3_1 (join5 p12340p10234q0n11d4m24u3_2 (join5 p12340p10234q0n11d4m24u4_2 (join5 p12340p10234q0n11d4m24u5_2 (join5 p12340p10234q0n11d4m24u6_2 (join5 p12340p10234q0n11d4m24u7_2 (join5 p12340p10234q0n11d4m24u8_2 (join5 p12340p10234q0n11d4m24u9_2 (join5 p12340p10234q0n11d4m24u10_2 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_4 : value p12340 p10234 0 11 4 (.live [0, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_4 : value p12340 p10234 0 11 4 (.live [1, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_4_1 : value p12340 p10234 0 11 4 (.live [2, 4, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 4, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_4_1 : value p12340 p10234 0 11 4 (.live [3, 4, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 4, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_3 : value p12340 p10234 0 11 4 (.live [4, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_3 : value p12340 p10234 0 11 4 (.live [5, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_3 : value p12340 p10234 0 11 4 (.live [6, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_3 : value p12340 p10234 0 11 4 (.live [7, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_3 : value p12340 p10234 0 11 4 (.live [8, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_3 : value p12340 p10234 0 11 4 (.live [9, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_3 : value p12340 p10234 0 11 4 (.live [10, 3] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m28u3_1 : value p12340 p10234 0 10 5 (.live [3, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4, 1] 24), (.live [3, 4, 1] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24), (.live [10, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_4 (join5 p12340p10234q0n11d4m24u1_4 (join5 p12340p10234q0n11d4m24u2_4_1 (join5 p12340p10234q0n11d4m24u3_4_1 (join5 p12340p10234q0n11d4m24u4_3 (join5 p12340p10234q0n11d4m24u5_3 (join5 p12340p10234q0n11d4m24u6_3 (join5 p12340p10234q0n11d4m24u7_3 (join5 p12340p10234q0n11d4m24u8_3 (join5 p12340p10234q0n11d4m24u9_3 (join5 p12340p10234q0n11d4m24u10_3 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_5 : value p12340 p10234 0 11 4 (.live [0, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_5 : value p12340 p10234 0 11 4 (.live [1, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_5_1 : value p12340 p10234 0 11 4 (.live [2, 5, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 5, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_5_1 : value p12340 p10234 0 11 4 (.live [3, 5, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 5, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_5_1 : value p12340 p10234 0 11 4 (.live [4, 5, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 5, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_4 : value p12340 p10234 0 11 4 (.live [5, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_4 : value p12340 p10234 0 11 4 (.live [6, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_4 : value p12340 p10234 0 11 4 (.live [7, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_4 : value p12340 p10234 0 11 4 (.live [8, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_4 : value p12340 p10234 0 11 4 (.live [9, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_4 : value p12340 p10234 0 11 4 (.live [10, 4] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 4] (by decide +kernel)
theorem p12340p10234q0n10d5m28u4_1 : value p12340 p10234 0 10 5 (.live [4, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 24), (.live [1, 5] 24), (.live [2, 5, 1] 24), (.live [3, 5, 1] 24), (.live [4, 5, 1] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_5 (join5 p12340p10234q0n11d4m24u1_5 (join5 p12340p10234q0n11d4m24u2_5_1 (join5 p12340p10234q0n11d4m24u3_5_1 (join5 p12340p10234q0n11d4m24u4_5_1 (join5 p12340p10234q0n11d4m24u5_4 (join5 p12340p10234q0n11d4m24u6_4 (join5 p12340p10234q0n11d4m24u7_4 (join5 p12340p10234q0n11d4m24u8_4 (join5 p12340p10234q0n11d4m24u9_4 (join5 p12340p10234q0n11d4m24u10_4 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_6 : value p12340 p10234 0 11 4 (.live [0, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_6 : value p12340 p10234 0 11 4 (.live [1, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_6_1 : value p12340 p10234 0 11 4 (.live [2, 6, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_6_1 : value p12340 p10234 0 11 4 (.live [3, 6, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_6_1 : value p12340 p10234 0 11 4 (.live [4, 6, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_6_1 : value p12340 p10234 0 11 4 (.live [5, 6, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_5 : value p12340 p10234 0 11 4 (.live [6, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_5 : value p12340 p10234 0 11 4 (.live [7, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_5 : value p12340 p10234 0 11 4 (.live [8, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_5 : value p12340 p10234 0 11 4 (.live [9, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_5 : value p12340 p10234 0 11 4 (.live [10, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 5] (by decide +kernel)
theorem p12340p10234q0n10d5m28u5_1 : value p12340 p10234 0 10 5 (.live [5, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 24), (.live [1, 6] 24), (.live [2, 6, 1] 24), (.live [3, 6, 1] 24), (.live [4, 6, 1] 24), (.live [5, 6, 1] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_6 (join5 p12340p10234q0n11d4m24u1_6 (join5 p12340p10234q0n11d4m24u2_6_1 (join5 p12340p10234q0n11d4m24u3_6_1 (join5 p12340p10234q0n11d4m24u4_6_1 (join5 p12340p10234q0n11d4m24u5_6_1 (join5 p12340p10234q0n11d4m24u6_5 (join5 p12340p10234q0n11d4m24u7_5 (join5 p12340p10234q0n11d4m24u8_5 (join5 p12340p10234q0n11d4m24u9_5 (join5 p12340p10234q0n11d4m24u10_5 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_7 : value p12340 p10234 0 11 4 (.live [0, 7] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_7 : value p12340 p10234 0 11 4 (.live [1, 7] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_7_1 : value p12340 p10234 0 11 4 (.live [2, 7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_7_1 : value p12340 p10234 0 11 4 (.live [3, 7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_7_1 : value p12340 p10234 0 11 4 (.live [4, 7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_7_1 : value p12340 p10234 0 11 4 (.live [5, 7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_7_1 : value p12340 p10234 0 11 4 (.live [6, 7, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 7, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_6 : value p12340 p10234 0 11 4 (.live [7, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_6 : value p12340 p10234 0 11 4 (.live [8, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_6 : value p12340 p10234 0 11 4 (.live [9, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_6 : value p12340 p10234 0 11 4 (.live [10, 6] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 6] (by decide +kernel)
theorem p12340p10234q0n10d5m28u6_1 : value p12340 p10234 0 10 5 (.live [6, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 24), (.live [1, 7] 24), (.live [2, 7, 1] 24), (.live [3, 7, 1] 24), (.live [4, 7, 1] 24), (.live [5, 7, 1] 24), (.live [6, 7, 1] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_7 (join5 p12340p10234q0n11d4m24u1_7 (join5 p12340p10234q0n11d4m24u2_7_1 (join5 p12340p10234q0n11d4m24u3_7_1 (join5 p12340p10234q0n11d4m24u4_7_1 (join5 p12340p10234q0n11d4m24u5_7_1 (join5 p12340p10234q0n11d4m24u6_7_1 (join5 p12340p10234q0n11d4m24u7_6 (join5 p12340p10234q0n11d4m24u8_6 (join5 p12340p10234q0n11d4m24u9_6 (join5 p12340p10234q0n11d4m24u10_6 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_8 : value p12340 p10234 0 11 4 (.live [0, 8] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 8] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_8 : value p12340 p10234 0 11 4 (.live [1, 8] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 8] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_8_1 : value p12340 p10234 0 11 4 (.live [2, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_8_1 : value p12340 p10234 0 11 4 (.live [3, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_8_1 : value p12340 p10234 0 11 4 (.live [4, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_8_1 : value p12340 p10234 0 11 4 (.live [5, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_8_1 : value p12340 p10234 0 11 4 (.live [6, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_8_1 : value p12340 p10234 0 11 4 (.live [7, 8, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_7 : value p12340 p10234 0 11 4 (.live [8, 7] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_7 : value p12340 p10234 0 11 4 (.live [9, 7] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_7 : value p12340 p10234 0 11 4 (.live [10, 7] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 7] (by decide +kernel)
theorem p12340p10234q0n10d5m28u7_1 : value p12340 p10234 0 10 5 (.live [7, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 24), (.live [1, 8] 24), (.live [2, 8, 1] 24), (.live [3, 8, 1] 24), (.live [4, 8, 1] 24), (.live [5, 8, 1] 24), (.live [6, 8, 1] 24), (.live [7, 8, 1] 24), (.live [8, 7] 24), (.live [9, 7] 24), (.live [10, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_8 (join5 p12340p10234q0n11d4m24u1_8 (join5 p12340p10234q0n11d4m24u2_8_1 (join5 p12340p10234q0n11d4m24u3_8_1 (join5 p12340p10234q0n11d4m24u4_8_1 (join5 p12340p10234q0n11d4m24u5_8_1 (join5 p12340p10234q0n11d4m24u6_8_1 (join5 p12340p10234q0n11d4m24u7_8_1 (join5 p12340p10234q0n11d4m24u8_7 (join5 p12340p10234q0n11d4m24u9_7 (join5 p12340p10234q0n11d4m24u10_7 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_9 : value p12340 p10234 0 11 4 (.live [0, 9] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_9 : value p12340 p10234 0 11 4 (.live [1, 9] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_9_1 : value p12340 p10234 0 11 4 (.live [2, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_9_1 : value p12340 p10234 0 11 4 (.live [3, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_9_1 : value p12340 p10234 0 11 4 (.live [4, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_9_1 : value p12340 p10234 0 11 4 (.live [5, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_9_1 : value p12340 p10234 0 11 4 (.live [6, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_9_1 : value p12340 p10234 0 11 4 (.live [7, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_9_1 : value p12340 p10234 0 11 4 (.live [8, 9, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_8 : value p12340 p10234 0 11 4 (.live [9, 8] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 8] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_8 : value p12340 p10234 0 11 4 (.live [10, 8] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 8] (by decide +kernel)
theorem p12340p10234q0n10d5m28u8_1 : value p12340 p10234 0 10 5 (.live [8, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 24), (.live [1, 9] 24), (.live [2, 9, 1] 24), (.live [3, 9, 1] 24), (.live [4, 9, 1] 24), (.live [5, 9, 1] 24), (.live [6, 9, 1] 24), (.live [7, 9, 1] 24), (.live [8, 9, 1] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_9 (join5 p12340p10234q0n11d4m24u1_9 (join5 p12340p10234q0n11d4m24u2_9_1 (join5 p12340p10234q0n11d4m24u3_9_1 (join5 p12340p10234q0n11d4m24u4_9_1 (join5 p12340p10234q0n11d4m24u5_9_1 (join5 p12340p10234q0n11d4m24u6_9_1 (join5 p12340p10234q0n11d4m24u7_9_1 (join5 p12340p10234q0n11d4m24u8_9_1 (join5 p12340p10234q0n11d4m24u9_8 (join5 p12340p10234q0n11d4m24u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m24u0_10 : value p12340 p10234 0 11 4 (.live [0, 10] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m24u1_10 : value p12340 p10234 0 11 4 (.live [1, 10] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [1, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m24u2_10_1 : value p12340 p10234 0 11 4 (.live [2, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [2, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u3_10_1 : value p12340 p10234 0 11 4 (.live [3, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [3, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u4_10_1 : value p12340 p10234 0 11 4 (.live [4, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [4, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u5_10_1 : value p12340 p10234 0 11 4 (.live [5, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [5, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u6_10_1 : value p12340 p10234 0 11 4 (.live [6, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u7_10_1 : value p12340 p10234 0 11 4 (.live [7, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u8_10_1 : value p12340 p10234 0 11 4 (.live [8, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u9_10_1 : value p12340 p10234 0 11 4 (.live [9, 10, 1] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m24u10_9 : value p12340 p10234 0 11 4 (.live [10, 9] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [10, 9] (by decide +kernel)
theorem p12340p10234q0n10d5m28u9_1 : value p12340 p10234 0 10 5 (.live [9, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 24), (.live [1, 10] 24), (.live [2, 10, 1] 24), (.live [3, 10, 1] 24), (.live [4, 10, 1] 24), (.live [5, 10, 1] 24), (.live [6, 10, 1] 24), (.live [7, 10, 1] 24), (.live [8, 10, 1] 24), (.live [9, 10, 1] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m24u0_10 (join5 p12340p10234q0n11d4m24u1_10 (join5 p12340p10234q0n11d4m24u2_10_1 (join5 p12340p10234q0n11d4m24u3_10_1 (join5 p12340p10234q0n11d4m24u4_10_1 (join5 p12340p10234q0n11d4m24u5_10_1 (join5 p12340p10234q0n11d4m24u6_10_1 (join5 p12340p10234q0n11d4m24u7_10_1 (join5 p12340p10234q0n11d4m24u8_10_1 (join5 p12340p10234q0n11d4m24u9_10_1 (join5 p12340p10234q0n11d4m24u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m30u1_0 : value p12340 p10234 0 9 6 (.live [1, 0] 30) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2] 28), (.live [1, 2, 0] 28), (.live [2, 1] 28), (.live [3, 1] 28), (.live [4, 1] 28), (.live [5, 1] 28), (.live [6, 1] 28), (.live [7, 1] 28), (.live [8, 1] 28), (.live [9, 1] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m28u0_2 (join5 p12340p10234q0n10d5m28u1_2_0 (join5 p12340p10234q0n10d5m28u2_1 (join5 p12340p10234q0n10d5m28u3_1 (join5 p12340p10234q0n10d5m28u4_1 (join5 p12340p10234q0n10d5m28u5_1 (join5 p12340p10234q0n10d5m28u6_1 (join5 p12340p10234q0n10d5m28u7_1 (join5 p12340p10234q0n10d5m28u8_1 (join5 p12340p10234q0n10d5m28u9_1 doneSum5))))))))))
theorem p12340p10234q0n8d7m15u0_1_2_4 : value p12340 p10234 0 8 7 (.live [0, 1, 2, 4] 15) = 28828800 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 p12340p10234q0n9d6m30u1_0 (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_0 : value p12340 p10234 0 8 7 (.live [1, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_0 : value p12340 p10234 0 8 7 (.live [2, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_0 : value p12340 p10234 0 8 7 (.live [3, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_0 : value p12340 p10234 0 8 7 (.live [4, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_0 : value p12340 p10234 0 8 7 (.live [5, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u6_0 : value p12340 p10234 0 8 7 (.live [6, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u7_0 : value p12340 p10234 0 8 7 (.live [7, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u0_1_3 : value p12340 p10234 0 7 8 (.live [0, 1, 3] 7) = 255855600 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_1_2_4 (join5 p12340p10234q0n8d7m15u1_0 (join5 p12340p10234q0n8d7m15u2_0 (join5 p12340p10234q0n8d7m15u3_0 (join5 p12340p10234q0n8d7m15u4_0 (join5 p12340p10234q0n8d7m15u5_0 (join5 p12340p10234q0n8d7m15u6_0 (join5 p12340p10234q0n8d7m15u7_0 doneSum5))))))))
theorem p12340p10234q0n8d7m15u0_2 : value p12340 p10234 0 8 7 (.live [0, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_2_0 : value p12340 p10234 0 8 7 (.live [1, 2, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_1 : value p12340 p10234 0 8 7 (.live [2, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_1 : value p12340 p10234 0 8 7 (.live [3, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_1 : value p12340 p10234 0 8 7 (.live [4, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_1 : value p12340 p10234 0 8 7 (.live [5, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u6_1 : value p12340 p10234 0 8 7 (.live [6, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u7_1 : value p12340 p10234 0 8 7 (.live [7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u1_0 : value p12340 p10234 0 7 8 (.live [1, 0] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 2] 15), (.live [1, 2, 0] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_2 (join5 p12340p10234q0n8d7m15u1_2_0 (join5 p12340p10234q0n8d7m15u2_1 (join5 p12340p10234q0n8d7m15u3_1 (join5 p12340p10234q0n8d7m15u4_1 (join5 p12340p10234q0n8d7m15u5_1 (join5 p12340p10234q0n8d7m15u6_1 (join5 p12340p10234q0n8d7m15u7_1 doneSum5))))))))
theorem p12340p10234q0n8d7m15u0_3 : value p12340 p10234 0 8 7 (.live [0, 3] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_3_0 : value p12340 p10234 0 8 7 (.live [1, 3, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_3_0 : value p12340 p10234 0 8 7 (.live [2, 3, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_2 : value p12340 p10234 0 8 7 (.live [3, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_2 : value p12340 p10234 0 8 7 (.live [4, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_2 : value p12340 p10234 0 8 7 (.live [5, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u6_2 : value p12340 p10234 0 8 7 (.live [6, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u7_2 : value p12340 p10234 0 8 7 (.live [7, 2] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u2_0 : value p12340 p10234 0 7 8 (.live [2, 0] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 15), (.live [1, 3, 0] 15), (.live [2, 3, 0] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_3 (join5 p12340p10234q0n8d7m15u1_3_0 (join5 p12340p10234q0n8d7m15u2_3_0 (join5 p12340p10234q0n8d7m15u3_2 (join5 p12340p10234q0n8d7m15u4_2 (join5 p12340p10234q0n8d7m15u5_2 (join5 p12340p10234q0n8d7m15u6_2 (join5 p12340p10234q0n8d7m15u7_2 doneSum5))))))))
theorem p12340p10234q0n8d7m15u0_4 : value p12340 p10234 0 8 7 (.live [0, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_4_0 : value p12340 p10234 0 8 7 (.live [1, 4, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_4_0 : value p12340 p10234 0 8 7 (.live [2, 4, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_4_0 : value p12340 p10234 0 8 7 (.live [3, 4, 0] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_3 : value p12340 p10234 0 8 7 (.live [4, 3] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_3 : value p12340 p10234 0 8 7 (.live [5, 3] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u6_3 : value p12340 p10234 0 8 7 (.live [6, 3] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
end Races.Cert
