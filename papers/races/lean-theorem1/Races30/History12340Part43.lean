import Races30.History12340Part42
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q0n11d4m16u3_8_1 : value p12340 p10234 0 11 4 (.live [3, 8, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_8_1 : value p12340 p10234 0 11 4 (.live [4, 8, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_8_1 : value p12340 p10234 0 11 4 (.live [5, 8, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_8_1 : value p12340 p10234 0 11 4 (.live [6, 8, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 8, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_8_1 : value p12340 p10234 0 11 4 (.live [7, 8, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 8, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u7_1 : value p12340 p10234 0 10 5 (.live [7, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8, 1] 16), (.live [3, 8, 1] 16), (.live [4, 8, 1] 16), (.live [5, 8, 1] 16), (.live [6, 8, 1] 16), (.live [7, 8, 1] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_8 (join5 p12340p10234q0n11d4m16u1_8 (join5 p12340p10234q0n11d4m16u2_8_1 (join5 p12340p10234q0n11d4m16u3_8_1 (join5 p12340p10234q0n11d4m16u4_8_1 (join5 p12340p10234q0n11d4m16u5_8_1 (join5 p12340p10234q0n11d4m16u6_8_1 (join5 p12340p10234q0n11d4m16u7_8_1 (join5 p12340p10234q0n11d4m16u8_7 (join5 p12340p10234q0n11d4m16u9_7 (join5 p12340p10234q0n11d4m16u10_7 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u1_9 : value p12340 p10234 0 11 4 (.live [1, 9] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_9_1 : value p12340 p10234 0 11 4 (.live [2, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_9_1 : value p12340 p10234 0 11 4 (.live [3, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_9_1 : value p12340 p10234 0 11 4 (.live [4, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_9_1 : value p12340 p10234 0 11 4 (.live [5, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_9_1 : value p12340 p10234 0 11 4 (.live [6, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_9_1 : value p12340 p10234 0 11 4 (.live [7, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 9, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_9_1 : value p12340 p10234 0 11 4 (.live [8, 9, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 9, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u8_1 : value p12340 p10234 0 10 5 (.live [8, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9, 1] 16), (.live [3, 9, 1] 16), (.live [4, 9, 1] 16), (.live [5, 9, 1] 16), (.live [6, 9, 1] 16), (.live [7, 9, 1] 16), (.live [8, 9, 1] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_9 (join5 p12340p10234q0n11d4m16u1_9 (join5 p12340p10234q0n11d4m16u2_9_1 (join5 p12340p10234q0n11d4m16u3_9_1 (join5 p12340p10234q0n11d4m16u4_9_1 (join5 p12340p10234q0n11d4m16u5_9_1 (join5 p12340p10234q0n11d4m16u6_9_1 (join5 p12340p10234q0n11d4m16u7_9_1 (join5 p12340p10234q0n11d4m16u8_9_1 (join5 p12340p10234q0n11d4m16u9_8 (join5 p12340p10234q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u1_10 : value p12340 p10234 0 11 4 (.live [1, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_10_1 : value p12340 p10234 0 11 4 (.live [2, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_10_1 : value p12340 p10234 0 11 4 (.live [3, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_10_1 : value p12340 p10234 0 11 4 (.live [4, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_10_1 : value p12340 p10234 0 11 4 (.live [5, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_10_1 : value p12340 p10234 0 11 4 (.live [6, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_10_1 : value p12340 p10234 0 11 4 (.live [7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_10_1 : value p12340 p10234 0 11 4 (.live [8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_10_1 : value p12340 p10234 0 11 4 (.live [9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u9_1 : value p12340 p10234 0 10 5 (.live [9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10, 1] 16), (.live [3, 10, 1] 16), (.live [4, 10, 1] 16), (.live [5, 10, 1] 16), (.live [6, 10, 1] 16), (.live [7, 10, 1] 16), (.live [8, 10, 1] 16), (.live [9, 10, 1] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_10 (join5 p12340p10234q0n11d4m16u1_10 (join5 p12340p10234q0n11d4m16u2_10_1 (join5 p12340p10234q0n11d4m16u3_10_1 (join5 p12340p10234q0n11d4m16u4_10_1 (join5 p12340p10234q0n11d4m16u5_10_1 (join5 p12340p10234q0n11d4m16u6_10_1 (join5 p12340p10234q0n11d4m16u7_10_1 (join5 p12340p10234q0n11d4m16u8_10_1 (join5 p12340p10234q0n11d4m16u9_10_1 (join5 p12340p10234q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m28u1_2_3_4 : value p12340 p10234 0 9 6 (.live [1, 2, 3, 4] 28) = 451447 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 4] 24), (.live [1, 2, 3, 4] 24), (.live [2, 1] 25), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m24u0_2_3_4 (join5 p12340p10234q0n10d5m24u1_2_3_4 (join5 p12340p10234q0n10d5m25u2_1 (join5 p12340p10234q0n10d5m24u3_1 (join5 p12340p10234q0n10d5m24u4_1 (join5 p12340p10234q0n10d5m24u5_1 (join5 p12340p10234q0n10d5m24u6_1 (join5 p12340p10234q0n10d5m24u7_1 (join5 p12340p10234q0n10d5m24u8_1 (join5 p12340p10234q0n10d5m24u9_1 doneSum5))))))))))
theorem p12340p10234q0n11d4m16u0_1_4 : value p12340 p10234 0 11 4 (.live [0, 1, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 1, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_0 : value p12340 p10234 0 11 4 (.live [1, 0] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 0] (by decide +kernel)
theorem p12340p10234q0n10d5m24u0_3 : value p12340 p10234 0 10 5 (.live [0, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_1_4 (join5 p12340p10234q0n11d4m16u1_0 (join5 p12340p10234q0n11d4m16u2_0 (join5 p12340p10234q0n11d4m16u3_0 (join5 p12340p10234q0n11d4m16u4_0 (join5 p12340p10234q0n11d4m16u5_0 (join5 p12340p10234q0n11d4m16u6_0 (join5 p12340p10234q0n11d4m16u7_0 (join5 p12340p10234q0n11d4m16u8_0 (join5 p12340p10234q0n11d4m16u9_0 (join5 p12340p10234q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_2_4 : value p12340 p10234 0 11 4 (.live [0, 2, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 2, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_2_4 : value p12340 p10234 0 11 4 (.live [1, 2, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 2, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_1 : value p12340 p10234 0 11 4 (.live [2, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u1_3 : value p12340 p10234 0 10 5 (.live [1, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4] 16), (.live [1, 2, 4] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_2_4 (join5 p12340p10234q0n11d4m16u1_2_4 (join5 p12340p10234q0n11d4m16u2_1 (join5 p12340p10234q0n11d4m16u3_1 (join5 p12340p10234q0n11d4m16u4_1 (join5 p12340p10234q0n11d4m16u5_1 (join5 p12340p10234q0n11d4m16u6_1 (join5 p12340p10234q0n11d4m16u7_1 (join5 p12340p10234q0n11d4m16u8_1 (join5 p12340p10234q0n11d4m16u9_1 (join5 p12340p10234q0n11d4m16u10_1 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_3_4 : value p12340 p10234 0 11 4 (.live [0, 3, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 3, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_3_4 : value p12340 p10234 0 11 4 (.live [1, 3, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 3, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_3_4_1 : value p12340 p10234 0 11 4 (.live [2, 3, 4, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 3, 4, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_2 : value p12340 p10234 0 11 4 (.live [3, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_2 : value p12340 p10234 0 11 4 (.live [4, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_2 : value p12340 p10234 0 11 4 (.live [5, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_2 : value p12340 p10234 0 11 4 (.live [6, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_2 : value p12340 p10234 0 11 4 (.live [7, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_2 : value p12340 p10234 0 11 4 (.live [8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_2 : value p12340 p10234 0 11 4 (.live [9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u10_2 : value p12340 p10234 0 11 4 (.live [10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [10, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u2_3_1 : value p12340 p10234 0 10 5 (.live [2, 3, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4] 16), (.live [1, 3, 4] 16), (.live [2, 3, 4, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_3_4 (join5 p12340p10234q0n11d4m16u1_3_4 (join5 p12340p10234q0n11d4m16u2_3_4_1 (join5 p12340p10234q0n11d4m16u3_2 (join5 p12340p10234q0n11d4m16u4_2 (join5 p12340p10234q0n11d4m16u5_2 (join5 p12340p10234q0n11d4m16u6_2 (join5 p12340p10234q0n11d4m16u7_2 (join5 p12340p10234q0n11d4m16u8_2 (join5 p12340p10234q0n11d4m16u9_2 (join5 p12340p10234q0n11d4m16u10_2 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_4 : value p12340 p10234 0 11 4 (.live [2, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 4] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_4_2 : value p12340 p10234 0 11 4 (.live [3, 4, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 4, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u3_2 : value p12340 p10234 0 10 5 (.live [3, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4, 2] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_4 (join5 p12340p10234q0n11d4m16u1_4 (join5 p12340p10234q0n11d4m16u2_4 (join5 p12340p10234q0n11d4m16u3_4_2 (join5 p12340p10234q0n11d4m16u4_3 (join5 p12340p10234q0n11d4m16u5_3 (join5 p12340p10234q0n11d4m16u6_3 (join5 p12340p10234q0n11d4m16u7_3 (join5 p12340p10234q0n11d4m16u8_3 (join5 p12340p10234q0n11d4m16u9_3 (join5 p12340p10234q0n11d4m16u10_3 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_5 : value p12340 p10234 0 11 4 (.live [2, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_5_2 : value p12340 p10234 0 11 4 (.live [3, 5, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 5, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_5_2 : value p12340 p10234 0 11 4 (.live [4, 5, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 5, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u4_2 : value p12340 p10234 0 10 5 (.live [4, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5, 2] 16), (.live [4, 5, 2] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_5 (join5 p12340p10234q0n11d4m16u1_5 (join5 p12340p10234q0n11d4m16u2_5 (join5 p12340p10234q0n11d4m16u3_5_2 (join5 p12340p10234q0n11d4m16u4_5_2 (join5 p12340p10234q0n11d4m16u5_4 (join5 p12340p10234q0n11d4m16u6_4 (join5 p12340p10234q0n11d4m16u7_4 (join5 p12340p10234q0n11d4m16u8_4 (join5 p12340p10234q0n11d4m16u9_4 (join5 p12340p10234q0n11d4m16u10_4 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_6 : value p12340 p10234 0 11 4 (.live [2, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_6_2 : value p12340 p10234 0 11 4 (.live [3, 6, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 6, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_6_2 : value p12340 p10234 0 11 4 (.live [4, 6, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 6, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_6_2 : value p12340 p10234 0 11 4 (.live [5, 6, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 6, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u5_2 : value p12340 p10234 0 10 5 (.live [5, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6, 2] 16), (.live [4, 6, 2] 16), (.live [5, 6, 2] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_6 (join5 p12340p10234q0n11d4m16u1_6 (join5 p12340p10234q0n11d4m16u2_6 (join5 p12340p10234q0n11d4m16u3_6_2 (join5 p12340p10234q0n11d4m16u4_6_2 (join5 p12340p10234q0n11d4m16u5_6_2 (join5 p12340p10234q0n11d4m16u6_5 (join5 p12340p10234q0n11d4m16u7_5 (join5 p12340p10234q0n11d4m16u8_5 (join5 p12340p10234q0n11d4m16u9_5 (join5 p12340p10234q0n11d4m16u10_5 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_7 : value p12340 p10234 0 11 4 (.live [2, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_7_2 : value p12340 p10234 0 11 4 (.live [3, 7, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 7, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_7_2 : value p12340 p10234 0 11 4 (.live [4, 7, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 7, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_7_2 : value p12340 p10234 0 11 4 (.live [5, 7, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 7, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_7_2 : value p12340 p10234 0 11 4 (.live [6, 7, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 7, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u6_2 : value p12340 p10234 0 10 5 (.live [6, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7, 2] 16), (.live [4, 7, 2] 16), (.live [5, 7, 2] 16), (.live [6, 7, 2] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_7 (join5 p12340p10234q0n11d4m16u1_7 (join5 p12340p10234q0n11d4m16u2_7 (join5 p12340p10234q0n11d4m16u3_7_2 (join5 p12340p10234q0n11d4m16u4_7_2 (join5 p12340p10234q0n11d4m16u5_7_2 (join5 p12340p10234q0n11d4m16u6_7_2 (join5 p12340p10234q0n11d4m16u7_6 (join5 p12340p10234q0n11d4m16u8_6 (join5 p12340p10234q0n11d4m16u9_6 (join5 p12340p10234q0n11d4m16u10_6 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_8 : value p12340 p10234 0 11 4 (.live [2, 8] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 8] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_8_2 : value p12340 p10234 0 11 4 (.live [3, 8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_8_2 : value p12340 p10234 0 11 4 (.live [4, 8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_8_2 : value p12340 p10234 0 11 4 (.live [5, 8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_8_2 : value p12340 p10234 0 11 4 (.live [6, 8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 8, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_8_2 : value p12340 p10234 0 11 4 (.live [7, 8, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 8, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u7_2 : value p12340 p10234 0 10 5 (.live [7, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8, 2] 16), (.live [4, 8, 2] 16), (.live [5, 8, 2] 16), (.live [6, 8, 2] 16), (.live [7, 8, 2] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_8 (join5 p12340p10234q0n11d4m16u1_8 (join5 p12340p10234q0n11d4m16u2_8 (join5 p12340p10234q0n11d4m16u3_8_2 (join5 p12340p10234q0n11d4m16u4_8_2 (join5 p12340p10234q0n11d4m16u5_8_2 (join5 p12340p10234q0n11d4m16u6_8_2 (join5 p12340p10234q0n11d4m16u7_8_2 (join5 p12340p10234q0n11d4m16u8_7 (join5 p12340p10234q0n11d4m16u9_7 (join5 p12340p10234q0n11d4m16u10_7 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_9 : value p12340 p10234 0 11 4 (.live [2, 9] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_9_2 : value p12340 p10234 0 11 4 (.live [3, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_9_2 : value p12340 p10234 0 11 4 (.live [4, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_9_2 : value p12340 p10234 0 11 4 (.live [5, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_9_2 : value p12340 p10234 0 11 4 (.live [6, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_9_2 : value p12340 p10234 0 11 4 (.live [7, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 9, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_9_2 : value p12340 p10234 0 11 4 (.live [8, 9, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 9, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u8_2 : value p12340 p10234 0 10 5 (.live [8, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9, 2] 16), (.live [4, 9, 2] 16), (.live [5, 9, 2] 16), (.live [6, 9, 2] 16), (.live [7, 9, 2] 16), (.live [8, 9, 2] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_9 (join5 p12340p10234q0n11d4m16u1_9 (join5 p12340p10234q0n11d4m16u2_9 (join5 p12340p10234q0n11d4m16u3_9_2 (join5 p12340p10234q0n11d4m16u4_9_2 (join5 p12340p10234q0n11d4m16u5_9_2 (join5 p12340p10234q0n11d4m16u6_9_2 (join5 p12340p10234q0n11d4m16u7_9_2 (join5 p12340p10234q0n11d4m16u8_9_2 (join5 p12340p10234q0n11d4m16u9_8 (join5 p12340p10234q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u2_10 : value p12340 p10234 0 11 4 (.live [2, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_10_2 : value p12340 p10234 0 11 4 (.live [3, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_10_2 : value p12340 p10234 0 11 4 (.live [4, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_10_2 : value p12340 p10234 0 11 4 (.live [5, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_10_2 : value p12340 p10234 0 11 4 (.live [6, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_10_2 : value p12340 p10234 0 11 4 (.live [7, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_10_2 : value p12340 p10234 0 11 4 (.live [8, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 10, 2] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_10_2 : value p12340 p10234 0 11 4 (.live [9, 10, 2] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 10, 2] (by decide +kernel)
theorem p12340p10234q0n10d5m24u9_2 : value p12340 p10234 0 10 5 (.live [9, 2] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10, 2] 16), (.live [4, 10, 2] 16), (.live [5, 10, 2] 16), (.live [6, 10, 2] 16), (.live [7, 10, 2] 16), (.live [8, 10, 2] 16), (.live [9, 10, 2] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_10 (join5 p12340p10234q0n11d4m16u1_10 (join5 p12340p10234q0n11d4m16u2_10 (join5 p12340p10234q0n11d4m16u3_10_2 (join5 p12340p10234q0n11d4m16u4_10_2 (join5 p12340p10234q0n11d4m16u5_10_2 (join5 p12340p10234q0n11d4m16u6_10_2 (join5 p12340p10234q0n11d4m16u7_10_2 (join5 p12340p10234q0n11d4m16u8_10_2 (join5 p12340p10234q0n11d4m16u9_10_2 (join5 p12340p10234q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m28u2_1 : value p12340 p10234 0 9 6 (.live [2, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 24), (.live [1, 3] 24), (.live [2, 3, 1] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m24u0_3 (join5 p12340p10234q0n10d5m24u1_3 (join5 p12340p10234q0n10d5m24u2_3_1 (join5 p12340p10234q0n10d5m24u3_2 (join5 p12340p10234q0n10d5m24u4_2 (join5 p12340p10234q0n10d5m24u5_2 (join5 p12340p10234q0n10d5m24u6_2 (join5 p12340p10234q0n10d5m24u7_2 (join5 p12340p10234q0n10d5m24u8_2 (join5 p12340p10234q0n10d5m24u9_2 doneSum5))))))))))
theorem p12340p10234q0n11d4m16u0_1_5 : value p12340 p10234 0 11 4 (.live [0, 1, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 1, 5] (by decide +kernel)
theorem p12340p10234q0n10d5m24u0_4 : value p12340 p10234 0 10 5 (.live [0, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_1_5 (join5 p12340p10234q0n11d4m16u1_0 (join5 p12340p10234q0n11d4m16u2_0 (join5 p12340p10234q0n11d4m16u3_0 (join5 p12340p10234q0n11d4m16u4_0 (join5 p12340p10234q0n11d4m16u5_0 (join5 p12340p10234q0n11d4m16u6_0 (join5 p12340p10234q0n11d4m16u7_0 (join5 p12340p10234q0n11d4m16u8_0 (join5 p12340p10234q0n11d4m16u9_0 (join5 p12340p10234q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_2_5 : value p12340 p10234 0 11 4 (.live [0, 2, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 2, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_2_5 : value p12340 p10234 0 11 4 (.live [1, 2, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 2, 5] (by decide +kernel)
theorem p12340p10234q0n10d5m24u1_4 : value p12340 p10234 0 10 5 (.live [1, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5] 16), (.live [1, 2, 5] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_2_5 (join5 p12340p10234q0n11d4m16u1_2_5 (join5 p12340p10234q0n11d4m16u2_1 (join5 p12340p10234q0n11d4m16u3_1 (join5 p12340p10234q0n11d4m16u4_1 (join5 p12340p10234q0n11d4m16u5_1 (join5 p12340p10234q0n11d4m16u6_1 (join5 p12340p10234q0n11d4m16u7_1 (join5 p12340p10234q0n11d4m16u8_1 (join5 p12340p10234q0n11d4m16u9_1 (join5 p12340p10234q0n11d4m16u10_1 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_3_5 : value p12340 p10234 0 11 4 (.live [0, 3, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 3, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_3_5 : value p12340 p10234 0 11 4 (.live [1, 3, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 3, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_3_5_1 : value p12340 p10234 0 11 4 (.live [2, 3, 5, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 3, 5, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u2_4_1 : value p12340 p10234 0 10 5 (.live [2, 4, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5] 16), (.live [1, 3, 5] 16), (.live [2, 3, 5, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_3_5 (join5 p12340p10234q0n11d4m16u1_3_5 (join5 p12340p10234q0n11d4m16u2_3_5_1 (join5 p12340p10234q0n11d4m16u3_2 (join5 p12340p10234q0n11d4m16u4_2 (join5 p12340p10234q0n11d4m16u5_2 (join5 p12340p10234q0n11d4m16u6_2 (join5 p12340p10234q0n11d4m16u7_2 (join5 p12340p10234q0n11d4m16u8_2 (join5 p12340p10234q0n11d4m16u9_2 (join5 p12340p10234q0n11d4m16u10_2 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_4_5 : value p12340 p10234 0 11 4 (.live [0, 4, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 4, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_4_5 : value p12340 p10234 0 11 4 (.live [1, 4, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 4, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_4_5_1 : value p12340 p10234 0 11 4 (.live [2, 4, 5, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 4, 5, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_4_5_1 : value p12340 p10234 0 11 4 (.live [3, 4, 5, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 4, 5, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u3_4_1 : value p12340 p10234 0 10 5 (.live [3, 4, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5] 16), (.live [1, 4, 5] 16), (.live [2, 4, 5, 1] 16), (.live [3, 4, 5, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_4_5 (join5 p12340p10234q0n11d4m16u1_4_5 (join5 p12340p10234q0n11d4m16u2_4_5_1 (join5 p12340p10234q0n11d4m16u3_4_5_1 (join5 p12340p10234q0n11d4m16u4_3 (join5 p12340p10234q0n11d4m16u5_3 (join5 p12340p10234q0n11d4m16u6_3 (join5 p12340p10234q0n11d4m16u7_3 (join5 p12340p10234q0n11d4m16u8_3 (join5 p12340p10234q0n11d4m16u9_3 (join5 p12340p10234q0n11d4m16u10_3 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_5 : value p12340 p10234 0 11 4 (.live [3, 5] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 5] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_5_3 : value p12340 p10234 0 11 4 (.live [4, 5, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 5, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u4_3 : value p12340 p10234 0 10 5 (.live [4, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5, 3] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_5 (join5 p12340p10234q0n11d4m16u1_5 (join5 p12340p10234q0n11d4m16u2_5 (join5 p12340p10234q0n11d4m16u3_5 (join5 p12340p10234q0n11d4m16u4_5_3 (join5 p12340p10234q0n11d4m16u5_4 (join5 p12340p10234q0n11d4m16u6_4 (join5 p12340p10234q0n11d4m16u7_4 (join5 p12340p10234q0n11d4m16u8_4 (join5 p12340p10234q0n11d4m16u9_4 (join5 p12340p10234q0n11d4m16u10_4 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_6 : value p12340 p10234 0 11 4 (.live [3, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_6_3 : value p12340 p10234 0 11 4 (.live [4, 6, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 6, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_6_3 : value p12340 p10234 0 11 4 (.live [5, 6, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 6, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u5_3 : value p12340 p10234 0 10 5 (.live [5, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6, 3] 16), (.live [5, 6, 3] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_6 (join5 p12340p10234q0n11d4m16u1_6 (join5 p12340p10234q0n11d4m16u2_6 (join5 p12340p10234q0n11d4m16u3_6 (join5 p12340p10234q0n11d4m16u4_6_3 (join5 p12340p10234q0n11d4m16u5_6_3 (join5 p12340p10234q0n11d4m16u6_5 (join5 p12340p10234q0n11d4m16u7_5 (join5 p12340p10234q0n11d4m16u8_5 (join5 p12340p10234q0n11d4m16u9_5 (join5 p12340p10234q0n11d4m16u10_5 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_7 : value p12340 p10234 0 11 4 (.live [3, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_7_3 : value p12340 p10234 0 11 4 (.live [4, 7, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 7, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_7_3 : value p12340 p10234 0 11 4 (.live [5, 7, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 7, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_7_3 : value p12340 p10234 0 11 4 (.live [6, 7, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 7, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u6_3 : value p12340 p10234 0 10 5 (.live [6, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7, 3] 16), (.live [5, 7, 3] 16), (.live [6, 7, 3] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_7 (join5 p12340p10234q0n11d4m16u1_7 (join5 p12340p10234q0n11d4m16u2_7 (join5 p12340p10234q0n11d4m16u3_7 (join5 p12340p10234q0n11d4m16u4_7_3 (join5 p12340p10234q0n11d4m16u5_7_3 (join5 p12340p10234q0n11d4m16u6_7_3 (join5 p12340p10234q0n11d4m16u7_6 (join5 p12340p10234q0n11d4m16u8_6 (join5 p12340p10234q0n11d4m16u9_6 (join5 p12340p10234q0n11d4m16u10_6 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_8 : value p12340 p10234 0 11 4 (.live [3, 8] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 8] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_8_3 : value p12340 p10234 0 11 4 (.live [4, 8, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 8, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_8_3 : value p12340 p10234 0 11 4 (.live [5, 8, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 8, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_8_3 : value p12340 p10234 0 11 4 (.live [6, 8, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 8, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_8_3 : value p12340 p10234 0 11 4 (.live [7, 8, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 8, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u7_3 : value p12340 p10234 0 10 5 (.live [7, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8, 3] 16), (.live [5, 8, 3] 16), (.live [6, 8, 3] 16), (.live [7, 8, 3] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_8 (join5 p12340p10234q0n11d4m16u1_8 (join5 p12340p10234q0n11d4m16u2_8 (join5 p12340p10234q0n11d4m16u3_8 (join5 p12340p10234q0n11d4m16u4_8_3 (join5 p12340p10234q0n11d4m16u5_8_3 (join5 p12340p10234q0n11d4m16u6_8_3 (join5 p12340p10234q0n11d4m16u7_8_3 (join5 p12340p10234q0n11d4m16u8_7 (join5 p12340p10234q0n11d4m16u9_7 (join5 p12340p10234q0n11d4m16u10_7 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_9 : value p12340 p10234 0 11 4 (.live [3, 9] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_9_3 : value p12340 p10234 0 11 4 (.live [4, 9, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 9, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_9_3 : value p12340 p10234 0 11 4 (.live [5, 9, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 9, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_9_3 : value p12340 p10234 0 11 4 (.live [6, 9, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 9, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_9_3 : value p12340 p10234 0 11 4 (.live [7, 9, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 9, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_9_3 : value p12340 p10234 0 11 4 (.live [8, 9, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 9, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u8_3 : value p12340 p10234 0 10 5 (.live [8, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9, 3] 16), (.live [5, 9, 3] 16), (.live [6, 9, 3] 16), (.live [7, 9, 3] 16), (.live [8, 9, 3] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_9 (join5 p12340p10234q0n11d4m16u1_9 (join5 p12340p10234q0n11d4m16u2_9 (join5 p12340p10234q0n11d4m16u3_9 (join5 p12340p10234q0n11d4m16u4_9_3 (join5 p12340p10234q0n11d4m16u5_9_3 (join5 p12340p10234q0n11d4m16u6_9_3 (join5 p12340p10234q0n11d4m16u7_9_3 (join5 p12340p10234q0n11d4m16u8_9_3 (join5 p12340p10234q0n11d4m16u9_8 (join5 p12340p10234q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u3_10 : value p12340 p10234 0 11 4 (.live [3, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_10_3 : value p12340 p10234 0 11 4 (.live [4, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 10, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_10_3 : value p12340 p10234 0 11 4 (.live [5, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 10, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_10_3 : value p12340 p10234 0 11 4 (.live [6, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 10, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_10_3 : value p12340 p10234 0 11 4 (.live [7, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 10, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_10_3 : value p12340 p10234 0 11 4 (.live [8, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 10, 3] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_10_3 : value p12340 p10234 0 11 4 (.live [9, 10, 3] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 10, 3] (by decide +kernel)
theorem p12340p10234q0n10d5m24u9_3 : value p12340 p10234 0 10 5 (.live [9, 3] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10, 3] 16), (.live [5, 10, 3] 16), (.live [6, 10, 3] 16), (.live [7, 10, 3] 16), (.live [8, 10, 3] 16), (.live [9, 10, 3] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_10 (join5 p12340p10234q0n11d4m16u1_10 (join5 p12340p10234q0n11d4m16u2_10 (join5 p12340p10234q0n11d4m16u3_10 (join5 p12340p10234q0n11d4m16u4_10_3 (join5 p12340p10234q0n11d4m16u5_10_3 (join5 p12340p10234q0n11d4m16u6_10_3 (join5 p12340p10234q0n11d4m16u7_10_3 (join5 p12340p10234q0n11d4m16u8_10_3 (join5 p12340p10234q0n11d4m16u9_10_3 (join5 p12340p10234q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m28u3_1 : value p12340 p10234 0 9 6 (.live [3, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 24), (.live [1, 4] 24), (.live [2, 4, 1] 24), (.live [3, 4, 1] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m24u0_4 (join5 p12340p10234q0n10d5m24u1_4 (join5 p12340p10234q0n10d5m24u2_4_1 (join5 p12340p10234q0n10d5m24u3_4_1 (join5 p12340p10234q0n10d5m24u4_3 (join5 p12340p10234q0n10d5m24u5_3 (join5 p12340p10234q0n10d5m24u6_3 (join5 p12340p10234q0n10d5m24u7_3 (join5 p12340p10234q0n10d5m24u8_3 (join5 p12340p10234q0n10d5m24u9_3 doneSum5))))))))))
theorem p12340p10234q0n11d4m16u0_1_6 : value p12340 p10234 0 11 4 (.live [0, 1, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 1, 6] (by decide +kernel)
theorem p12340p10234q0n10d5m24u0_5 : value p12340 p10234 0 10 5 (.live [0, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 6] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_1_6 (join5 p12340p10234q0n11d4m16u1_0 (join5 p12340p10234q0n11d4m16u2_0 (join5 p12340p10234q0n11d4m16u3_0 (join5 p12340p10234q0n11d4m16u4_0 (join5 p12340p10234q0n11d4m16u5_0 (join5 p12340p10234q0n11d4m16u6_0 (join5 p12340p10234q0n11d4m16u7_0 (join5 p12340p10234q0n11d4m16u8_0 (join5 p12340p10234q0n11d4m16u9_0 (join5 p12340p10234q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_2_6 : value p12340 p10234 0 11 4 (.live [0, 2, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 2, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_2_6 : value p12340 p10234 0 11 4 (.live [1, 2, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 2, 6] (by decide +kernel)
theorem p12340p10234q0n10d5m24u1_5 : value p12340 p10234 0 10 5 (.live [1, 5] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 6] 16), (.live [1, 2, 6] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_2_6 (join5 p12340p10234q0n11d4m16u1_2_6 (join5 p12340p10234q0n11d4m16u2_1 (join5 p12340p10234q0n11d4m16u3_1 (join5 p12340p10234q0n11d4m16u4_1 (join5 p12340p10234q0n11d4m16u5_1 (join5 p12340p10234q0n11d4m16u6_1 (join5 p12340p10234q0n11d4m16u7_1 (join5 p12340p10234q0n11d4m16u8_1 (join5 p12340p10234q0n11d4m16u9_1 (join5 p12340p10234q0n11d4m16u10_1 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_3_6 : value p12340 p10234 0 11 4 (.live [0, 3, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 3, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_3_6 : value p12340 p10234 0 11 4 (.live [1, 3, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 3, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_3_6_1 : value p12340 p10234 0 11 4 (.live [2, 3, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 3, 6, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u2_5_1 : value p12340 p10234 0 10 5 (.live [2, 5, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 6] 16), (.live [1, 3, 6] 16), (.live [2, 3, 6, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_3_6 (join5 p12340p10234q0n11d4m16u1_3_6 (join5 p12340p10234q0n11d4m16u2_3_6_1 (join5 p12340p10234q0n11d4m16u3_2 (join5 p12340p10234q0n11d4m16u4_2 (join5 p12340p10234q0n11d4m16u5_2 (join5 p12340p10234q0n11d4m16u6_2 (join5 p12340p10234q0n11d4m16u7_2 (join5 p12340p10234q0n11d4m16u8_2 (join5 p12340p10234q0n11d4m16u9_2 (join5 p12340p10234q0n11d4m16u10_2 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_4_6 : value p12340 p10234 0 11 4 (.live [0, 4, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 4, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_4_6 : value p12340 p10234 0 11 4 (.live [1, 4, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 4, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_4_6_1 : value p12340 p10234 0 11 4 (.live [2, 4, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 4, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_4_6_1 : value p12340 p10234 0 11 4 (.live [3, 4, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 4, 6, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u3_5_1 : value p12340 p10234 0 10 5 (.live [3, 5, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6] 16), (.live [1, 4, 6] 16), (.live [2, 4, 6, 1] 16), (.live [3, 4, 6, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_4_6 (join5 p12340p10234q0n11d4m16u1_4_6 (join5 p12340p10234q0n11d4m16u2_4_6_1 (join5 p12340p10234q0n11d4m16u3_4_6_1 (join5 p12340p10234q0n11d4m16u4_3 (join5 p12340p10234q0n11d4m16u5_3 (join5 p12340p10234q0n11d4m16u6_3 (join5 p12340p10234q0n11d4m16u7_3 (join5 p12340p10234q0n11d4m16u8_3 (join5 p12340p10234q0n11d4m16u9_3 (join5 p12340p10234q0n11d4m16u10_3 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_5_6 : value p12340 p10234 0 11 4 (.live [0, 5, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 5, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_5_6 : value p12340 p10234 0 11 4 (.live [1, 5, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 5, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_5_6_1 : value p12340 p10234 0 11 4 (.live [2, 5, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 5, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_5_6_1 : value p12340 p10234 0 11 4 (.live [3, 5, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 5, 6, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_5_6_1 : value p12340 p10234 0 11 4 (.live [4, 5, 6, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 5, 6, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u4_5_1 : value p12340 p10234 0 10 5 (.live [4, 5, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6] 16), (.live [1, 5, 6] 16), (.live [2, 5, 6, 1] 16), (.live [3, 5, 6, 1] 16), (.live [4, 5, 6, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_5_6 (join5 p12340p10234q0n11d4m16u1_5_6 (join5 p12340p10234q0n11d4m16u2_5_6_1 (join5 p12340p10234q0n11d4m16u3_5_6_1 (join5 p12340p10234q0n11d4m16u4_5_6_1 (join5 p12340p10234q0n11d4m16u5_4 (join5 p12340p10234q0n11d4m16u6_4 (join5 p12340p10234q0n11d4m16u7_4 (join5 p12340p10234q0n11d4m16u8_4 (join5 p12340p10234q0n11d4m16u9_4 (join5 p12340p10234q0n11d4m16u10_4 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u4_6 : value p12340 p10234 0 11 4 (.live [4, 6] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 6] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_6_4 : value p12340 p10234 0 11 4 (.live [5, 6, 4] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 6, 4] (by decide +kernel)
theorem p12340p10234q0n10d5m24u5_4 : value p12340 p10234 0 10 5 (.live [5, 4] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6, 4] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_6 (join5 p12340p10234q0n11d4m16u1_6 (join5 p12340p10234q0n11d4m16u2_6 (join5 p12340p10234q0n11d4m16u3_6 (join5 p12340p10234q0n11d4m16u4_6 (join5 p12340p10234q0n11d4m16u5_6_4 (join5 p12340p10234q0n11d4m16u6_5 (join5 p12340p10234q0n11d4m16u7_5 (join5 p12340p10234q0n11d4m16u8_5 (join5 p12340p10234q0n11d4m16u9_5 (join5 p12340p10234q0n11d4m16u10_5 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u4_7 : value p12340 p10234 0 11 4 (.live [4, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 7] (by decide +kernel)
end Races.Cert
