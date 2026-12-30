import Races30.History12340Part44
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q0n11d4m16u7_9 : value p12340 p10234 0 11 4 (.live [7, 9] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 9] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_9_7 : value p12340 p10234 0 11 4 (.live [8, 9, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 9, 7] (by decide +kernel)
theorem p12340p10234q0n10d5m24u8_7 : value p12340 p10234 0 10 5 (.live [8, 7] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 16), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9, 7] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_9 (join5 p12340p10234q0n11d4m16u1_9 (join5 p12340p10234q0n11d4m16u2_9 (join5 p12340p10234q0n11d4m16u3_9 (join5 p12340p10234q0n11d4m16u4_9 (join5 p12340p10234q0n11d4m16u5_9 (join5 p12340p10234q0n11d4m16u6_9 (join5 p12340p10234q0n11d4m16u7_9 (join5 p12340p10234q0n11d4m16u8_9_7 (join5 p12340p10234q0n11d4m16u9_8 (join5 p12340p10234q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u7_10 : value p12340 p10234 0 11 4 (.live [7, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_10_7 : value p12340 p10234 0 11 4 (.live [8, 10, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 10, 7] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_10_7 : value p12340 p10234 0 11 4 (.live [9, 10, 7] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 10, 7] (by decide +kernel)
theorem p12340p10234q0n10d5m24u9_7 : value p12340 p10234 0 10 5 (.live [9, 7] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10, 7] 16), (.live [9, 10, 7] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_10 (join5 p12340p10234q0n11d4m16u1_10 (join5 p12340p10234q0n11d4m16u2_10 (join5 p12340p10234q0n11d4m16u3_10 (join5 p12340p10234q0n11d4m16u4_10 (join5 p12340p10234q0n11d4m16u5_10 (join5 p12340p10234q0n11d4m16u6_10 (join5 p12340p10234q0n11d4m16u7_10 (join5 p12340p10234q0n11d4m16u8_10_7 (join5 p12340p10234q0n11d4m16u9_10_7 (join5 p12340p10234q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m28u7_1 : value p12340 p10234 0 9 6 (.live [7, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 24), (.live [1, 8] 24), (.live [2, 8, 1] 24), (.live [3, 8, 1] 24), (.live [4, 8, 1] 24), (.live [5, 8, 1] 24), (.live [6, 8, 1] 24), (.live [7, 8, 1] 24), (.live [8, 7] 24), (.live [9, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m24u0_8 (join5 p12340p10234q0n10d5m24u1_8 (join5 p12340p10234q0n10d5m24u2_8_1 (join5 p12340p10234q0n10d5m24u3_8_1 (join5 p12340p10234q0n10d5m24u4_8_1 (join5 p12340p10234q0n10d5m24u5_8_1 (join5 p12340p10234q0n10d5m24u6_8_1 (join5 p12340p10234q0n10d5m24u7_8_1 (join5 p12340p10234q0n10d5m24u8_7 (join5 p12340p10234q0n10d5m24u9_7 doneSum5))))))))))
theorem p12340p10234q0n11d4m16u0_1_10 : value p12340 p10234 0 11 4 (.live [0, 1, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 1, 10] (by decide +kernel)
theorem p12340p10234q0n10d5m24u0_9 : value p12340 p10234 0 10 5 (.live [0, 9] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 10] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_1_10 (join5 p12340p10234q0n11d4m16u1_0 (join5 p12340p10234q0n11d4m16u2_0 (join5 p12340p10234q0n11d4m16u3_0 (join5 p12340p10234q0n11d4m16u4_0 (join5 p12340p10234q0n11d4m16u5_0 (join5 p12340p10234q0n11d4m16u6_0 (join5 p12340p10234q0n11d4m16u7_0 (join5 p12340p10234q0n11d4m16u8_0 (join5 p12340p10234q0n11d4m16u9_0 (join5 p12340p10234q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_2_10 : value p12340 p10234 0 11 4 (.live [0, 2, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 2, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_2_10 : value p12340 p10234 0 11 4 (.live [1, 2, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 2, 10] (by decide +kernel)
theorem p12340p10234q0n10d5m24u1_9 : value p12340 p10234 0 10 5 (.live [1, 9] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 10] 16), (.live [1, 2, 10] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_2_10 (join5 p12340p10234q0n11d4m16u1_2_10 (join5 p12340p10234q0n11d4m16u2_1 (join5 p12340p10234q0n11d4m16u3_1 (join5 p12340p10234q0n11d4m16u4_1 (join5 p12340p10234q0n11d4m16u5_1 (join5 p12340p10234q0n11d4m16u6_1 (join5 p12340p10234q0n11d4m16u7_1 (join5 p12340p10234q0n11d4m16u8_1 (join5 p12340p10234q0n11d4m16u9_1 (join5 p12340p10234q0n11d4m16u10_1 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_3_10 : value p12340 p10234 0 11 4 (.live [0, 3, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 3, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_3_10 : value p12340 p10234 0 11 4 (.live [1, 3, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 3, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_3_10_1 : value p12340 p10234 0 11 4 (.live [2, 3, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 3, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u2_9_1 : value p12340 p10234 0 10 5 (.live [2, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 10] 16), (.live [1, 3, 10] 16), (.live [2, 3, 10, 1] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_3_10 (join5 p12340p10234q0n11d4m16u1_3_10 (join5 p12340p10234q0n11d4m16u2_3_10_1 (join5 p12340p10234q0n11d4m16u3_2 (join5 p12340p10234q0n11d4m16u4_2 (join5 p12340p10234q0n11d4m16u5_2 (join5 p12340p10234q0n11d4m16u6_2 (join5 p12340p10234q0n11d4m16u7_2 (join5 p12340p10234q0n11d4m16u8_2 (join5 p12340p10234q0n11d4m16u9_2 (join5 p12340p10234q0n11d4m16u10_2 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_4_10 : value p12340 p10234 0 11 4 (.live [0, 4, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 4, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_4_10 : value p12340 p10234 0 11 4 (.live [1, 4, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 4, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_4_10_1 : value p12340 p10234 0 11 4 (.live [2, 4, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 4, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_4_10_1 : value p12340 p10234 0 11 4 (.live [3, 4, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 4, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u3_9_1 : value p12340 p10234 0 10 5 (.live [3, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 10] 16), (.live [1, 4, 10] 16), (.live [2, 4, 10, 1] 16), (.live [3, 4, 10, 1] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_4_10 (join5 p12340p10234q0n11d4m16u1_4_10 (join5 p12340p10234q0n11d4m16u2_4_10_1 (join5 p12340p10234q0n11d4m16u3_4_10_1 (join5 p12340p10234q0n11d4m16u4_3 (join5 p12340p10234q0n11d4m16u5_3 (join5 p12340p10234q0n11d4m16u6_3 (join5 p12340p10234q0n11d4m16u7_3 (join5 p12340p10234q0n11d4m16u8_3 (join5 p12340p10234q0n11d4m16u9_3 (join5 p12340p10234q0n11d4m16u10_3 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_5_10 : value p12340 p10234 0 11 4 (.live [0, 5, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 5, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_5_10 : value p12340 p10234 0 11 4 (.live [1, 5, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 5, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_5_10_1 : value p12340 p10234 0 11 4 (.live [2, 5, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 5, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_5_10_1 : value p12340 p10234 0 11 4 (.live [3, 5, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 5, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_5_10_1 : value p12340 p10234 0 11 4 (.live [4, 5, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 5, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u4_9_1 : value p12340 p10234 0 10 5 (.live [4, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 10] 16), (.live [1, 5, 10] 16), (.live [2, 5, 10, 1] 16), (.live [3, 5, 10, 1] 16), (.live [4, 5, 10, 1] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_5_10 (join5 p12340p10234q0n11d4m16u1_5_10 (join5 p12340p10234q0n11d4m16u2_5_10_1 (join5 p12340p10234q0n11d4m16u3_5_10_1 (join5 p12340p10234q0n11d4m16u4_5_10_1 (join5 p12340p10234q0n11d4m16u5_4 (join5 p12340p10234q0n11d4m16u6_4 (join5 p12340p10234q0n11d4m16u7_4 (join5 p12340p10234q0n11d4m16u8_4 (join5 p12340p10234q0n11d4m16u9_4 (join5 p12340p10234q0n11d4m16u10_4 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_6_10 : value p12340 p10234 0 11 4 (.live [0, 6, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 6, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_6_10 : value p12340 p10234 0 11 4 (.live [1, 6, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 6, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_6_10_1 : value p12340 p10234 0 11 4 (.live [2, 6, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_6_10_1 : value p12340 p10234 0 11 4 (.live [3, 6, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_6_10_1 : value p12340 p10234 0 11 4 (.live [4, 6, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_6_10_1 : value p12340 p10234 0 11 4 (.live [5, 6, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 6, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u5_9_1 : value p12340 p10234 0 10 5 (.live [5, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 10] 16), (.live [1, 6, 10] 16), (.live [2, 6, 10, 1] 16), (.live [3, 6, 10, 1] 16), (.live [4, 6, 10, 1] 16), (.live [5, 6, 10, 1] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_6_10 (join5 p12340p10234q0n11d4m16u1_6_10 (join5 p12340p10234q0n11d4m16u2_6_10_1 (join5 p12340p10234q0n11d4m16u3_6_10_1 (join5 p12340p10234q0n11d4m16u4_6_10_1 (join5 p12340p10234q0n11d4m16u5_6_10_1 (join5 p12340p10234q0n11d4m16u6_5 (join5 p12340p10234q0n11d4m16u7_5 (join5 p12340p10234q0n11d4m16u8_5 (join5 p12340p10234q0n11d4m16u9_5 (join5 p12340p10234q0n11d4m16u10_5 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_7_10 : value p12340 p10234 0 11 4 (.live [0, 7, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 7, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_7_10 : value p12340 p10234 0 11 4 (.live [1, 7, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 7, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_7_10_1 : value p12340 p10234 0 11 4 (.live [2, 7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_7_10_1 : value p12340 p10234 0 11 4 (.live [3, 7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_7_10_1 : value p12340 p10234 0 11 4 (.live [4, 7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_7_10_1 : value p12340 p10234 0 11 4 (.live [5, 7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_7_10_1 : value p12340 p10234 0 11 4 (.live [6, 7, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 7, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u6_9_1 : value p12340 p10234 0 10 5 (.live [6, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 10] 16), (.live [1, 7, 10] 16), (.live [2, 7, 10, 1] 16), (.live [3, 7, 10, 1] 16), (.live [4, 7, 10, 1] 16), (.live [5, 7, 10, 1] 16), (.live [6, 7, 10, 1] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_7_10 (join5 p12340p10234q0n11d4m16u1_7_10 (join5 p12340p10234q0n11d4m16u2_7_10_1 (join5 p12340p10234q0n11d4m16u3_7_10_1 (join5 p12340p10234q0n11d4m16u4_7_10_1 (join5 p12340p10234q0n11d4m16u5_7_10_1 (join5 p12340p10234q0n11d4m16u6_7_10_1 (join5 p12340p10234q0n11d4m16u7_6 (join5 p12340p10234q0n11d4m16u8_6 (join5 p12340p10234q0n11d4m16u9_6 (join5 p12340p10234q0n11d4m16u10_6 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_8_10 : value p12340 p10234 0 11 4 (.live [0, 8, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 8, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_8_10 : value p12340 p10234 0 11 4 (.live [1, 8, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 8, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_8_10_1 : value p12340 p10234 0 11 4 (.live [2, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_8_10_1 : value p12340 p10234 0 11 4 (.live [3, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_8_10_1 : value p12340 p10234 0 11 4 (.live [4, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_8_10_1 : value p12340 p10234 0 11 4 (.live [5, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_8_10_1 : value p12340 p10234 0 11 4 (.live [6, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_8_10_1 : value p12340 p10234 0 11 4 (.live [7, 8, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 8, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u7_9_1 : value p12340 p10234 0 10 5 (.live [7, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 10] 16), (.live [1, 8, 10] 16), (.live [2, 8, 10, 1] 16), (.live [3, 8, 10, 1] 16), (.live [4, 8, 10, 1] 16), (.live [5, 8, 10, 1] 16), (.live [6, 8, 10, 1] 16), (.live [7, 8, 10, 1] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_8_10 (join5 p12340p10234q0n11d4m16u1_8_10 (join5 p12340p10234q0n11d4m16u2_8_10_1 (join5 p12340p10234q0n11d4m16u3_8_10_1 (join5 p12340p10234q0n11d4m16u4_8_10_1 (join5 p12340p10234q0n11d4m16u5_8_10_1 (join5 p12340p10234q0n11d4m16u6_8_10_1 (join5 p12340p10234q0n11d4m16u7_8_10_1 (join5 p12340p10234q0n11d4m16u8_7 (join5 p12340p10234q0n11d4m16u9_7 (join5 p12340p10234q0n11d4m16u10_7 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u0_9_10 : value p12340 p10234 0 11 4 (.live [0, 9, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [0, 9, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u1_9_10 : value p12340 p10234 0 11 4 (.live [1, 9, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [1, 9, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u2_9_10_1 : value p12340 p10234 0 11 4 (.live [2, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [2, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u3_9_10_1 : value p12340 p10234 0 11 4 (.live [3, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [3, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u4_9_10_1 : value p12340 p10234 0 11 4 (.live [4, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [4, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u5_9_10_1 : value p12340 p10234 0 11 4 (.live [5, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [5, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u6_9_10_1 : value p12340 p10234 0 11 4 (.live [6, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [6, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u7_9_10_1 : value p12340 p10234 0 11 4 (.live [7, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [7, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n11d4m16u8_9_10_1 : value p12340 p10234 0 11 4 (.live [8, 9, 10, 1] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 9, 10, 1] (by decide +kernel)
theorem p12340p10234q0n10d5m24u8_9_1 : value p12340 p10234 0 10 5 (.live [8, 9, 1] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 10] 16), (.live [1, 9, 10] 16), (.live [2, 9, 10, 1] 16), (.live [3, 9, 10, 1] 16), (.live [4, 9, 10, 1] 16), (.live [5, 9, 10, 1] 16), (.live [6, 9, 10, 1] 16), (.live [7, 9, 10, 1] 16), (.live [8, 9, 10, 1] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_9_10 (join5 p12340p10234q0n11d4m16u1_9_10 (join5 p12340p10234q0n11d4m16u2_9_10_1 (join5 p12340p10234q0n11d4m16u3_9_10_1 (join5 p12340p10234q0n11d4m16u4_9_10_1 (join5 p12340p10234q0n11d4m16u5_9_10_1 (join5 p12340p10234q0n11d4m16u6_9_10_1 (join5 p12340p10234q0n11d4m16u7_9_10_1 (join5 p12340p10234q0n11d4m16u8_9_10_1 (join5 p12340p10234q0n11d4m16u9_8 (join5 p12340p10234q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p10234q0n11d4m16u8_10 : value p12340 p10234 0 11 4 (.live [8, 10] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [8, 10] (by decide +kernel)
theorem p12340p10234q0n11d4m16u9_10_8 : value p12340 p10234 0 11 4 (.live [9, 10, 8] 16) = 0 :=
  forced_value p12340 p10234 0 11 4 16 [9, 10, 8] (by decide +kernel)
theorem p12340p10234q0n10d5m24u9_8 : value p12340 p10234 0 10 5 (.live [9, 8] 24) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 16), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10, 8] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m16u0_10 (join5 p12340p10234q0n11d4m16u1_10 (join5 p12340p10234q0n11d4m16u2_10 (join5 p12340p10234q0n11d4m16u3_10 (join5 p12340p10234q0n11d4m16u4_10 (join5 p12340p10234q0n11d4m16u5_10 (join5 p12340p10234q0n11d4m16u6_10 (join5 p12340p10234q0n11d4m16u7_10 (join5 p12340p10234q0n11d4m16u8_10 (join5 p12340p10234q0n11d4m16u9_10_8 (join5 p12340p10234q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p10234q0n9d6m28u8_1 : value p12340 p10234 0 9 6 (.live [8, 1] 28) = 0 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 24), (.live [1, 9] 24), (.live [2, 9, 1] 24), (.live [3, 9, 1] 24), (.live [4, 9, 1] 24), (.live [5, 9, 1] 24), (.live [6, 9, 1] 24), (.live [7, 9, 1] 24), (.live [8, 9, 1] 24), (.live [9, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n10d5m24u0_9 (join5 p12340p10234q0n10d5m24u1_9 (join5 p12340p10234q0n10d5m24u2_9_1 (join5 p12340p10234q0n10d5m24u3_9_1 (join5 p12340p10234q0n10d5m24u4_9_1 (join5 p12340p10234q0n10d5m24u5_9_1 (join5 p12340p10234q0n10d5m24u6_9_1 (join5 p12340p10234q0n10d5m24u7_9_1 (join5 p12340p10234q0n10d5m24u8_9_1 (join5 p12340p10234q0n10d5m24u9_8 doneSum5))))))))))
theorem p12340p10234q0n8d7m14u1_2_3_4 : value p12340 p10234 0 8 7 (.live [1, 2, 3, 4] 14) = 1190558 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 4] 28), (.live [1, 2, 3, 4] 28), (.live [2, 1] 28), (.live [3, 1] 28), (.live [4, 1] 28), (.live [5, 1] 28), (.live [6, 1] 28), (.live [7, 1] 28), (.live [8, 1] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n9d6m28u0_2_3_4 (join5 p12340p10234q0n9d6m28u1_2_3_4 (join5 p12340p10234q0n9d6m28u2_1 (join5 p12340p10234q0n9d6m28u3_1 (join5 p12340p10234q0n9d6m28u4_1 (join5 p12340p10234q0n9d6m28u5_1 (join5 p12340p10234q0n9d6m28u6_1 (join5 p12340p10234q0n9d6m28u7_1 (join5 p12340p10234q0n9d6m28u8_1 doneSum5)))))))))
theorem p12340p10234q0n7d8m7u1_2_3_0 : value p12340 p10234 0 7 8 (.live [1, 2, 3, 0] 7) = 221010158 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 4] 15), (.live [1, 2, 3, 4] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_2_3_4 (join5 p12340p10234q0n8d7m14u1_2_3_4 (join5 p12340p10234q0n8d7m15u2_1 (join5 p12340p10234q0n8d7m15u3_1 (join5 p12340p10234q0n8d7m15u4_1 (join5 p12340p10234q0n8d7m15u5_1 (join5 p12340p10234q0n8d7m15u6_1 (join5 p12340p10234q0n8d7m15u7_1 doneSum5))))))))
theorem p12340p10234q0n8d7m15u1_3 : value p12340 p10234 0 8 7 (.live [1, 3] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_3_1 : value p12340 p10234 0 8 7 (.live [2, 3, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u2_1 : value p12340 p10234 0 7 8 (.live [2, 1] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_3 (join5 p12340p10234q0n8d7m15u1_3 (join5 p12340p10234q0n8d7m15u2_3_1 (join5 p12340p10234q0n8d7m15u3_2 (join5 p12340p10234q0n8d7m15u4_2 (join5 p12340p10234q0n8d7m15u5_2 (join5 p12340p10234q0n8d7m15u6_2 (join5 p12340p10234q0n8d7m15u7_2 doneSum5))))))))
theorem p12340p10234q0n8d7m15u1_4 : value p12340 p10234 0 8 7 (.live [1, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_4_1 : value p12340 p10234 0 8 7 (.live [2, 4, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_4_1 : value p12340 p10234 0 8 7 (.live [3, 4, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u3_1 : value p12340 p10234 0 7 8 (.live [3, 1] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4, 1] 15), (.live [3, 4, 1] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_4 (join5 p12340p10234q0n8d7m15u1_4 (join5 p12340p10234q0n8d7m15u2_4_1 (join5 p12340p10234q0n8d7m15u3_4_1 (join5 p12340p10234q0n8d7m15u4_3 (join5 p12340p10234q0n8d7m15u5_3 (join5 p12340p10234q0n8d7m15u6_3 (join5 p12340p10234q0n8d7m15u7_3 doneSum5))))))))
theorem p12340p10234q0n8d7m15u1_5 : value p12340 p10234 0 8 7 (.live [1, 5] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_5_1 : value p12340 p10234 0 8 7 (.live [2, 5, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_5_1 : value p12340 p10234 0 8 7 (.live [3, 5, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_5_1 : value p12340 p10234 0 8 7 (.live [4, 5, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u4_1 : value p12340 p10234 0 7 8 (.live [4, 1] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5, 1] 15), (.live [3, 5, 1] 15), (.live [4, 5, 1] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_5 (join5 p12340p10234q0n8d7m15u1_5 (join5 p12340p10234q0n8d7m15u2_5_1 (join5 p12340p10234q0n8d7m15u3_5_1 (join5 p12340p10234q0n8d7m15u4_5_1 (join5 p12340p10234q0n8d7m15u5_4 (join5 p12340p10234q0n8d7m15u6_4 (join5 p12340p10234q0n8d7m15u7_4 doneSum5))))))))
theorem p12340p10234q0n8d7m15u1_6 : value p12340 p10234 0 8 7 (.live [1, 6] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_6_1 : value p12340 p10234 0 8 7 (.live [2, 6, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_6_1 : value p12340 p10234 0 8 7 (.live [3, 6, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_6_1 : value p12340 p10234 0 8 7 (.live [4, 6, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_6_1 : value p12340 p10234 0 8 7 (.live [5, 6, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u5_1 : value p12340 p10234 0 7 8 (.live [5, 1] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6, 1] 15), (.live [3, 6, 1] 15), (.live [4, 6, 1] 15), (.live [5, 6, 1] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_6 (join5 p12340p10234q0n8d7m15u1_6 (join5 p12340p10234q0n8d7m15u2_6_1 (join5 p12340p10234q0n8d7m15u3_6_1 (join5 p12340p10234q0n8d7m15u4_6_1 (join5 p12340p10234q0n8d7m15u5_6_1 (join5 p12340p10234q0n8d7m15u6_5 (join5 p12340p10234q0n8d7m15u7_5 doneSum5))))))))
theorem p12340p10234q0n8d7m15u1_7 : value p12340 p10234 0 8 7 (.live [1, 7] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u2_7_1 : value p12340 p10234 0 8 7 (.live [2, 7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u3_7_1 : value p12340 p10234 0 8 7 (.live [3, 7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u4_7_1 : value p12340 p10234 0 8 7 (.live [4, 7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u5_7_1 : value p12340 p10234 0 8 7 (.live [5, 7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u6_7_1 : value p12340 p10234 0 8 7 (.live [6, 7, 1] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u6_1 : value p12340 p10234 0 7 8 (.live [6, 1] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7, 1] 15), (.live [3, 7, 1] 15), (.live [4, 7, 1] 15), (.live [5, 7, 1] 15), (.live [6, 7, 1] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_7 (join5 p12340p10234q0n8d7m15u1_7 (join5 p12340p10234q0n8d7m15u2_7_1 (join5 p12340p10234q0n8d7m15u3_7_1 (join5 p12340p10234q0n8d7m15u4_7_1 (join5 p12340p10234q0n8d7m15u5_7_1 (join5 p12340p10234q0n8d7m15u6_7_1 (join5 p12340p10234q0n8d7m15u7_6 doneSum5))))))))
theorem p12340p10234q0n6d9m3u1_2_0 : value p12340 p10234 0 6 9 (.live [1, 2, 0] 3) = 1774161758 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n7d8m7u0_2_3 (join5 p12340p10234q0n7d8m7u1_2_3_0 (join5 p12340p10234q0n7d8m7u2_1 (join5 p12340p10234q0n7d8m7u3_1 (join5 p12340p10234q0n7d8m7u4_1 (join5 p12340p10234q0n7d8m7u5_1 (join5 p12340p10234q0n7d8m7u6_1 doneSum5)))))))
theorem p12340p10234q0n8d7m15u0_1_4 : value p12340 p10234 0 8 7 (.live [0, 1, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u0_3 : value p12340 p10234 0 7 8 (.live [0, 3] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_1_4 (join5 p12340p10234q0n8d7m15u1_0 (join5 p12340p10234q0n8d7m15u2_0 (join5 p12340p10234q0n8d7m15u3_0 (join5 p12340p10234q0n8d7m15u4_0 (join5 p12340p10234q0n8d7m15u5_0 (join5 p12340p10234q0n8d7m15u6_0 (join5 p12340p10234q0n8d7m15u7_0 doneSum5))))))))
theorem p12340p10234q0n8d7m15u0_2_4 : value p12340 p10234 0 8 7 (.live [0, 2, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_2_4 : value p12340 p10234 0 8 7 (.live [1, 2, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n7d8m7u1_3 : value p12340 p10234 0 7 8 (.live [1, 3] 7) = 259459200 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4] 15), (.live [1, 2, 4] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n8d7m15u0_2_4 (join5 p12340p10234q0n8d7m15u1_2_4 (join5 p12340p10234q0n8d7m15u2_1 (join5 p12340p10234q0n8d7m15u3_1 (join5 p12340p10234q0n8d7m15u4_1 (join5 p12340p10234q0n8d7m15u5_1 (join5 p12340p10234q0n8d7m15u6_1 (join5 p12340p10234q0n8d7m15u7_1 doneSum5))))))))
theorem p12340p10234q0n8d7m15u0_3_4 : value p12340 p10234 0 8 7 (.live [0, 3, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n8d7m15u1_3_4 : value p12340 p10234 0 8 7 (.live [1, 3, 4] 15) = 32432400 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) (join5 (full p12340 p10234 0 9 6) doneSum5)))))))))
theorem p12340p10234q0n11d4m24u0_1_4_5 : value p12340 p10234 0 11 4 (.live [0, 1, 4, 5] 24) = 0 :=
  forced_value p12340 p10234 0 11 4 24 [0, 1, 4, 5] (by decide +kernel)
theorem p12340p10234q0n12d3m19u0_2 : value p12340 p10234 0 12 3 (.live [0, 2] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7), (.live [10, 0] 7), (.live [11, 0] 7), (.live [12, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_1_3 (join5 p12340p10234q0n13d2m7u1_0 (join5 p12340p10234q0n13d2m7u2_0 (join5 p12340p10234q0n13d2m7u3_0 (join5 p12340p10234q0n13d2m7u4_0 (join5 p12340p10234q0n13d2m7u5_0 (join5 p12340p10234q0n13d2m7u6_0 (join5 p12340p10234q0n13d2m7u7_0 (join5 p12340p10234q0n13d2m7u8_0 (join5 p12340p10234q0n13d2m7u9_0 (join5 p12340p10234q0n13d2m7u10_0 (join5 p12340p10234q0n13d2m7u11_0 (join5 p12340p10234q0n13d2m7u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u1_2_0 : value p12340 p10234 0 12 3 (.live [1, 2, 0] 19) = 2712 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7), (.live [10, 1] 7), (.live [11, 1] 7), (.live [12, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_2_3 (join5 p12340p10234q0n13d2m7u1_2_3_0 (join5 p12340p10234q0n13d2m7u2_1 (join5 p12340p10234q0n13d2m7u3_1 (join5 p12340p10234q0n13d2m7u4_1 (join5 p12340p10234q0n13d2m7u5_1 (join5 p12340p10234q0n13d2m7u6_1 (join5 p12340p10234q0n13d2m7u7_1 (join5 p12340p10234q0n13d2m7u8_1 (join5 p12340p10234q0n13d2m7u9_1 (join5 p12340p10234q0n13d2m7u10_1 (join5 p12340p10234q0n13d2m7u11_1 (join5 p12340p10234q0n13d2m7u12_1 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u2_1 : value p12340 p10234 0 12 3 (.live [2, 1] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7), (.live [10, 2] 7), (.live [11, 2] 7), (.live [12, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_3 (join5 p12340p10234q0n13d2m7u1_3 (join5 p12340p10234q0n13d2m7u2_3_1 (join5 p12340p10234q0n13d2m7u3_2 (join5 p12340p10234q0n13d2m7u4_2 (join5 p12340p10234q0n13d2m7u5_2 (join5 p12340p10234q0n13d2m7u6_2 (join5 p12340p10234q0n13d2m7u7_2 (join5 p12340p10234q0n13d2m7u8_2 (join5 p12340p10234q0n13d2m7u9_2 (join5 p12340p10234q0n13d2m7u10_2 (join5 p12340p10234q0n13d2m7u11_2 (join5 p12340p10234q0n13d2m7u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u3_1 : value p12340 p10234 0 12 3 (.live [3, 1] 19) = 2726 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7), (.live [10, 3] 7), (.live [11, 3] 7), (.live [12, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_4 (join5 p12340p10234q0n13d2m7u1_4 (join5 p12340p10234q0n13d2m7u2_4_1 (join5 p12340p10234q0n13d2m7u3_4_1 (join5 p12340p10234q0n13d2m7u4_3 (join5 p12340p10234q0n13d2m7u5_3 (join5 p12340p10234q0n13d2m7u6_3 (join5 p12340p10234q0n13d2m7u7_3 (join5 p12340p10234q0n13d2m7u8_3 (join5 p12340p10234q0n13d2m7u9_3 (join5 p12340p10234q0n13d2m7u10_3 (join5 p12340p10234q0n13d2m7u11_3 (join5 p12340p10234q0n13d2m7u12_3 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u4_1 : value p12340 p10234 0 12 3 (.live [4, 1] 19) = 2720 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7), (.live [10, 4] 7), (.live [11, 4] 7), (.live [12, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_5 (join5 p12340p10234q0n13d2m7u1_5 (join5 p12340p10234q0n13d2m7u2_5_1 (join5 p12340p10234q0n13d2m7u3_5_1 (join5 p12340p10234q0n13d2m7u4_5_1 (join5 p12340p10234q0n13d2m7u5_4 (join5 p12340p10234q0n13d2m7u6_4 (join5 p12340p10234q0n13d2m7u7_4 (join5 p12340p10234q0n13d2m7u8_4 (join5 p12340p10234q0n13d2m7u9_4 (join5 p12340p10234q0n13d2m7u10_4 (join5 p12340p10234q0n13d2m7u11_4 (join5 p12340p10234q0n13d2m7u12_4 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u5_1 : value p12340 p10234 0 12 3 (.live [5, 1] 19) = 2710 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7), (.live [10, 5] 7), (.live [11, 5] 7), (.live [12, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_6 (join5 p12340p10234q0n13d2m7u1_6 (join5 p12340p10234q0n13d2m7u2_6_1 (join5 p12340p10234q0n13d2m7u3_6_1 (join5 p12340p10234q0n13d2m7u4_6_1 (join5 p12340p10234q0n13d2m7u5_6_1 (join5 p12340p10234q0n13d2m7u6_5 (join5 p12340p10234q0n13d2m7u7_5 (join5 p12340p10234q0n13d2m7u8_5 (join5 p12340p10234q0n13d2m7u9_5 (join5 p12340p10234q0n13d2m7u10_5 (join5 p12340p10234q0n13d2m7u11_5 (join5 p12340p10234q0n13d2m7u12_5 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u6_1 : value p12340 p10234 0 12 3 (.live [6, 1] 19) = 2695 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7, 1] 7), (.live [3, 7, 1] 7), (.live [4, 7, 1] 7), (.live [5, 7, 1] 7), (.live [6, 7, 1] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7), (.live [10, 6] 7), (.live [11, 6] 7), (.live [12, 6] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_7 (join5 p12340p10234q0n13d2m7u1_7 (join5 p12340p10234q0n13d2m7u2_7_1 (join5 p12340p10234q0n13d2m7u3_7_1 (join5 p12340p10234q0n13d2m7u4_7_1 (join5 p12340p10234q0n13d2m7u5_7_1 (join5 p12340p10234q0n13d2m7u6_7_1 (join5 p12340p10234q0n13d2m7u7_6 (join5 p12340p10234q0n13d2m7u8_6 (join5 p12340p10234q0n13d2m7u9_6 (join5 p12340p10234q0n13d2m7u10_6 (join5 p12340p10234q0n13d2m7u11_6 (join5 p12340p10234q0n13d2m7u12_6 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u7_1 : value p12340 p10234 0 12 3 (.live [7, 1] 19) = 2674 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8, 1] 7), (.live [3, 8, 1] 7), (.live [4, 8, 1] 7), (.live [5, 8, 1] 7), (.live [6, 8, 1] 7), (.live [7, 8, 1] 7), (.live [8, 7] 7), (.live [9, 7] 7), (.live [10, 7] 7), (.live [11, 7] 7), (.live [12, 7] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_8 (join5 p12340p10234q0n13d2m7u1_8 (join5 p12340p10234q0n13d2m7u2_8_1 (join5 p12340p10234q0n13d2m7u3_8_1 (join5 p12340p10234q0n13d2m7u4_8_1 (join5 p12340p10234q0n13d2m7u5_8_1 (join5 p12340p10234q0n13d2m7u6_8_1 (join5 p12340p10234q0n13d2m7u7_8_1 (join5 p12340p10234q0n13d2m7u8_7 (join5 p12340p10234q0n13d2m7u9_7 (join5 p12340p10234q0n13d2m7u10_7 (join5 p12340p10234q0n13d2m7u11_7 (join5 p12340p10234q0n13d2m7u12_7 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u8_1 : value p12340 p10234 0 12 3 (.live [8, 1] 19) = 2646 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9, 1] 7), (.live [3, 9, 1] 7), (.live [4, 9, 1] 7), (.live [5, 9, 1] 7), (.live [6, 9, 1] 7), (.live [7, 9, 1] 7), (.live [8, 9, 1] 7), (.live [9, 8] 7), (.live [10, 8] 7), (.live [11, 8] 7), (.live [12, 8] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_9 (join5 p12340p10234q0n13d2m7u1_9 (join5 p12340p10234q0n13d2m7u2_9_1 (join5 p12340p10234q0n13d2m7u3_9_1 (join5 p12340p10234q0n13d2m7u4_9_1 (join5 p12340p10234q0n13d2m7u5_9_1 (join5 p12340p10234q0n13d2m7u6_9_1 (join5 p12340p10234q0n13d2m7u7_9_1 (join5 p12340p10234q0n13d2m7u8_9_1 (join5 p12340p10234q0n13d2m7u9_8 (join5 p12340p10234q0n13d2m7u10_8 (join5 p12340p10234q0n13d2m7u11_8 (join5 p12340p10234q0n13d2m7u12_8 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u9_1 : value p12340 p10234 0 12 3 (.live [9, 1] 19) = 2610 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 7), (.live [1, 10] 7), (.live [2, 10, 1] 7), (.live [3, 10, 1] 7), (.live [4, 10, 1] 7), (.live [5, 10, 1] 7), (.live [6, 10, 1] 7), (.live [7, 10, 1] 7), (.live [8, 10, 1] 7), (.live [9, 10, 1] 7), (.live [10, 9] 7), (.live [11, 9] 7), (.live [12, 9] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_10 (join5 p12340p10234q0n13d2m7u1_10 (join5 p12340p10234q0n13d2m7u2_10_1 (join5 p12340p10234q0n13d2m7u3_10_1 (join5 p12340p10234q0n13d2m7u4_10_1 (join5 p12340p10234q0n13d2m7u5_10_1 (join5 p12340p10234q0n13d2m7u6_10_1 (join5 p12340p10234q0n13d2m7u7_10_1 (join5 p12340p10234q0n13d2m7u8_10_1 (join5 p12340p10234q0n13d2m7u9_10_1 (join5 p12340p10234q0n13d2m7u10_9 (join5 p12340p10234q0n13d2m7u11_9 (join5 p12340p10234q0n13d2m7u12_9 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u10_1 : value p12340 p10234 0 12 3 (.live [10, 1] 19) = 2565 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 7), (.live [1, 11] 7), (.live [2, 11, 1] 7), (.live [3, 11, 1] 7), (.live [4, 11, 1] 7), (.live [5, 11, 1] 7), (.live [6, 11, 1] 7), (.live [7, 11, 1] 7), (.live [8, 11, 1] 7), (.live [9, 11, 1] 7), (.live [10, 11, 1] 7), (.live [11, 10] 7), (.live [12, 10] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_11 (join5 p12340p10234q0n13d2m7u1_11 (join5 p12340p10234q0n13d2m7u2_11_1 (join5 p12340p10234q0n13d2m7u3_11_1 (join5 p12340p10234q0n13d2m7u4_11_1 (join5 p12340p10234q0n13d2m7u5_11_1 (join5 p12340p10234q0n13d2m7u6_11_1 (join5 p12340p10234q0n13d2m7u7_11_1 (join5 p12340p10234q0n13d2m7u8_11_1 (join5 p12340p10234q0n13d2m7u9_11_1 (join5 p12340p10234q0n13d2m7u10_11_1 (join5 p12340p10234q0n13d2m7u11_10 (join5 p12340p10234q0n13d2m7u12_10 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u11_1 : value p12340 p10234 0 12 3 (.live [11, 1] 19) = 2510 := by
  refine node p12340 p10234 (states := [(.live [0, 12] 7), (.live [1, 12] 7), (.live [2, 12, 1] 7), (.live [3, 12, 1] 7), (.live [4, 12, 1] 7), (.live [5, 12, 1] 7), (.live [6, 12, 1] 7), (.live [7, 12, 1] 7), (.live [8, 12, 1] 7), (.live [9, 12, 1] 7), (.live [10, 12, 1] 7), (.live [11, 12, 1] 7), (.live [12, 11] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_12 (join5 p12340p10234q0n13d2m7u1_12 (join5 p12340p10234q0n13d2m7u2_12_1 (join5 p12340p10234q0n13d2m7u3_12_1 (join5 p12340p10234q0n13d2m7u4_12_1 (join5 p12340p10234q0n13d2m7u5_12_1 (join5 p12340p10234q0n13d2m7u6_12_1 (join5 p12340p10234q0n13d2m7u7_12_1 (join5 p12340p10234q0n13d2m7u8_12_1 (join5 p12340p10234q0n13d2m7u9_12_1 (join5 p12340p10234q0n13d2m7u10_12_1 (join5 p12340p10234q0n13d2m7u11_12_1 (join5 p12340p10234q0n13d2m7u12_11 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m25u1_0 : value p12340 p10234 0 11 4 (.live [1, 0] 25) = 32026 := by
  refine node p12340 p10234 (states := [(.live [0, 2] 19), (.live [1, 2, 0] 19), (.live [2, 1] 19), (.live [3, 1] 19), (.live [4, 1] 19), (.live [5, 1] 19), (.live [6, 1] 19), (.live [7, 1] 19), (.live [8, 1] 19), (.live [9, 1] 19), (.live [10, 1] 19), (.live [11, 1] 19)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m19u0_2 (join5 p12340p10234q0n12d3m19u1_2_0 (join5 p12340p10234q0n12d3m19u2_1 (join5 p12340p10234q0n12d3m19u3_1 (join5 p12340p10234q0n12d3m19u4_1 (join5 p12340p10234q0n12d3m19u5_1 (join5 p12340p10234q0n12d3m19u6_1 (join5 p12340p10234q0n12d3m19u7_1 (join5 p12340p10234q0n12d3m19u8_1 (join5 p12340p10234q0n12d3m19u9_1 (join5 p12340p10234q0n12d3m19u10_1 (join5 p12340p10234q0n12d3m19u11_1 doneSum5))))))))))))
theorem p12340p10234q0n12d3m19u0_3 : value p12340 p10234 0 12 3 (.live [0, 3] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7), (.live [10, 0] 7), (.live [11, 0] 7), (.live [12, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_1_4 (join5 p12340p10234q0n13d2m7u1_0 (join5 p12340p10234q0n13d2m7u2_0 (join5 p12340p10234q0n13d2m7u3_0 (join5 p12340p10234q0n13d2m7u4_0 (join5 p12340p10234q0n13d2m7u5_0 (join5 p12340p10234q0n13d2m7u6_0 (join5 p12340p10234q0n13d2m7u7_0 (join5 p12340p10234q0n13d2m7u8_0 (join5 p12340p10234q0n13d2m7u9_0 (join5 p12340p10234q0n13d2m7u10_0 (join5 p12340p10234q0n13d2m7u11_0 (join5 p12340p10234q0n13d2m7u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u1_3_0 : value p12340 p10234 0 12 3 (.live [1, 3, 0] 19) = 2712 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7), (.live [10, 1] 7), (.live [11, 1] 7), (.live [12, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_2_4 (join5 p12340p10234q0n13d2m7u1_2_4_0 (join5 p12340p10234q0n13d2m7u2_1 (join5 p12340p10234q0n13d2m7u3_1 (join5 p12340p10234q0n13d2m7u4_1 (join5 p12340p10234q0n13d2m7u5_1 (join5 p12340p10234q0n13d2m7u6_1 (join5 p12340p10234q0n13d2m7u7_1 (join5 p12340p10234q0n13d2m7u8_1 (join5 p12340p10234q0n13d2m7u9_1 (join5 p12340p10234q0n13d2m7u10_1 (join5 p12340p10234q0n13d2m7u11_1 (join5 p12340p10234q0n13d2m7u12_1 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u2_3_0 : value p12340 p10234 0 12 3 (.live [2, 3, 0] 19) = 2679 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4, 0] 7), (.live [2, 3, 4, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7), (.live [10, 2] 7), (.live [11, 2] 7), (.live [12, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_3_4 (join5 p12340p10234q0n13d2m7u1_3_4_0 (join5 p12340p10234q0n13d2m7u2_3_4_0 (join5 p12340p10234q0n13d2m7u3_2 (join5 p12340p10234q0n13d2m7u4_2 (join5 p12340p10234q0n13d2m7u5_2 (join5 p12340p10234q0n13d2m7u6_2 (join5 p12340p10234q0n13d2m7u7_2 (join5 p12340p10234q0n13d2m7u8_2 (join5 p12340p10234q0n13d2m7u9_2 (join5 p12340p10234q0n13d2m7u10_2 (join5 p12340p10234q0n13d2m7u11_2 (join5 p12340p10234q0n13d2m7u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u3_2 : value p12340 p10234 0 12 3 (.live [3, 2] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4, 2] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7), (.live [10, 3] 7), (.live [11, 3] 7), (.live [12, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_4 (join5 p12340p10234q0n13d2m7u1_4 (join5 p12340p10234q0n13d2m7u2_4 (join5 p12340p10234q0n13d2m7u3_4_2 (join5 p12340p10234q0n13d2m7u4_3 (join5 p12340p10234q0n13d2m7u5_3 (join5 p12340p10234q0n13d2m7u6_3 (join5 p12340p10234q0n13d2m7u7_3 (join5 p12340p10234q0n13d2m7u8_3 (join5 p12340p10234q0n13d2m7u9_3 (join5 p12340p10234q0n13d2m7u10_3 (join5 p12340p10234q0n13d2m7u11_3 (join5 p12340p10234q0n13d2m7u12_3 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u4_2 : value p12340 p10234 0 12 3 (.live [4, 2] 19) = 2726 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5, 2] 7), (.live [4, 5, 2] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7), (.live [10, 4] 7), (.live [11, 4] 7), (.live [12, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_5 (join5 p12340p10234q0n13d2m7u1_5 (join5 p12340p10234q0n13d2m7u2_5 (join5 p12340p10234q0n13d2m7u3_5_2 (join5 p12340p10234q0n13d2m7u4_5_2 (join5 p12340p10234q0n13d2m7u5_4 (join5 p12340p10234q0n13d2m7u6_4 (join5 p12340p10234q0n13d2m7u7_4 (join5 p12340p10234q0n13d2m7u8_4 (join5 p12340p10234q0n13d2m7u9_4 (join5 p12340p10234q0n13d2m7u10_4 (join5 p12340p10234q0n13d2m7u11_4 (join5 p12340p10234q0n13d2m7u12_4 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u5_2 : value p12340 p10234 0 12 3 (.live [5, 2] 19) = 2720 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6, 2] 7), (.live [4, 6, 2] 7), (.live [5, 6, 2] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7), (.live [10, 5] 7), (.live [11, 5] 7), (.live [12, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_6 (join5 p12340p10234q0n13d2m7u1_6 (join5 p12340p10234q0n13d2m7u2_6 (join5 p12340p10234q0n13d2m7u3_6_2 (join5 p12340p10234q0n13d2m7u4_6_2 (join5 p12340p10234q0n13d2m7u5_6_2 (join5 p12340p10234q0n13d2m7u6_5 (join5 p12340p10234q0n13d2m7u7_5 (join5 p12340p10234q0n13d2m7u8_5 (join5 p12340p10234q0n13d2m7u9_5 (join5 p12340p10234q0n13d2m7u10_5 (join5 p12340p10234q0n13d2m7u11_5 (join5 p12340p10234q0n13d2m7u12_5 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u6_2 : value p12340 p10234 0 12 3 (.live [6, 2] 19) = 2710 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7, 2] 7), (.live [4, 7, 2] 7), (.live [5, 7, 2] 7), (.live [6, 7, 2] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7), (.live [10, 6] 7), (.live [11, 6] 7), (.live [12, 6] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_7 (join5 p12340p10234q0n13d2m7u1_7 (join5 p12340p10234q0n13d2m7u2_7 (join5 p12340p10234q0n13d2m7u3_7_2 (join5 p12340p10234q0n13d2m7u4_7_2 (join5 p12340p10234q0n13d2m7u5_7_2 (join5 p12340p10234q0n13d2m7u6_7_2 (join5 p12340p10234q0n13d2m7u7_6 (join5 p12340p10234q0n13d2m7u8_6 (join5 p12340p10234q0n13d2m7u9_6 (join5 p12340p10234q0n13d2m7u10_6 (join5 p12340p10234q0n13d2m7u11_6 (join5 p12340p10234q0n13d2m7u12_6 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u7_2 : value p12340 p10234 0 12 3 (.live [7, 2] 19) = 2695 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8, 2] 7), (.live [4, 8, 2] 7), (.live [5, 8, 2] 7), (.live [6, 8, 2] 7), (.live [7, 8, 2] 7), (.live [8, 7] 7), (.live [9, 7] 7), (.live [10, 7] 7), (.live [11, 7] 7), (.live [12, 7] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_8 (join5 p12340p10234q0n13d2m7u1_8 (join5 p12340p10234q0n13d2m7u2_8 (join5 p12340p10234q0n13d2m7u3_8_2 (join5 p12340p10234q0n13d2m7u4_8_2 (join5 p12340p10234q0n13d2m7u5_8_2 (join5 p12340p10234q0n13d2m7u6_8_2 (join5 p12340p10234q0n13d2m7u7_8_2 (join5 p12340p10234q0n13d2m7u8_7 (join5 p12340p10234q0n13d2m7u9_7 (join5 p12340p10234q0n13d2m7u10_7 (join5 p12340p10234q0n13d2m7u11_7 (join5 p12340p10234q0n13d2m7u12_7 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u8_2 : value p12340 p10234 0 12 3 (.live [8, 2] 19) = 2674 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9, 2] 7), (.live [4, 9, 2] 7), (.live [5, 9, 2] 7), (.live [6, 9, 2] 7), (.live [7, 9, 2] 7), (.live [8, 9, 2] 7), (.live [9, 8] 7), (.live [10, 8] 7), (.live [11, 8] 7), (.live [12, 8] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_9 (join5 p12340p10234q0n13d2m7u1_9 (join5 p12340p10234q0n13d2m7u2_9 (join5 p12340p10234q0n13d2m7u3_9_2 (join5 p12340p10234q0n13d2m7u4_9_2 (join5 p12340p10234q0n13d2m7u5_9_2 (join5 p12340p10234q0n13d2m7u6_9_2 (join5 p12340p10234q0n13d2m7u7_9_2 (join5 p12340p10234q0n13d2m7u8_9_2 (join5 p12340p10234q0n13d2m7u9_8 (join5 p12340p10234q0n13d2m7u10_8 (join5 p12340p10234q0n13d2m7u11_8 (join5 p12340p10234q0n13d2m7u12_8 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u9_2 : value p12340 p10234 0 12 3 (.live [9, 2] 19) = 2646 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 7), (.live [1, 10] 7), (.live [2, 10] 7), (.live [3, 10, 2] 7), (.live [4, 10, 2] 7), (.live [5, 10, 2] 7), (.live [6, 10, 2] 7), (.live [7, 10, 2] 7), (.live [8, 10, 2] 7), (.live [9, 10, 2] 7), (.live [10, 9] 7), (.live [11, 9] 7), (.live [12, 9] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_10 (join5 p12340p10234q0n13d2m7u1_10 (join5 p12340p10234q0n13d2m7u2_10 (join5 p12340p10234q0n13d2m7u3_10_2 (join5 p12340p10234q0n13d2m7u4_10_2 (join5 p12340p10234q0n13d2m7u5_10_2 (join5 p12340p10234q0n13d2m7u6_10_2 (join5 p12340p10234q0n13d2m7u7_10_2 (join5 p12340p10234q0n13d2m7u8_10_2 (join5 p12340p10234q0n13d2m7u9_10_2 (join5 p12340p10234q0n13d2m7u10_9 (join5 p12340p10234q0n13d2m7u11_9 (join5 p12340p10234q0n13d2m7u12_9 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u10_2 : value p12340 p10234 0 12 3 (.live [10, 2] 19) = 2610 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 7), (.live [1, 11] 7), (.live [2, 11] 7), (.live [3, 11, 2] 7), (.live [4, 11, 2] 7), (.live [5, 11, 2] 7), (.live [6, 11, 2] 7), (.live [7, 11, 2] 7), (.live [8, 11, 2] 7), (.live [9, 11, 2] 7), (.live [10, 11, 2] 7), (.live [11, 10] 7), (.live [12, 10] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_11 (join5 p12340p10234q0n13d2m7u1_11 (join5 p12340p10234q0n13d2m7u2_11 (join5 p12340p10234q0n13d2m7u3_11_2 (join5 p12340p10234q0n13d2m7u4_11_2 (join5 p12340p10234q0n13d2m7u5_11_2 (join5 p12340p10234q0n13d2m7u6_11_2 (join5 p12340p10234q0n13d2m7u7_11_2 (join5 p12340p10234q0n13d2m7u8_11_2 (join5 p12340p10234q0n13d2m7u9_11_2 (join5 p12340p10234q0n13d2m7u10_11_2 (join5 p12340p10234q0n13d2m7u11_10 (join5 p12340p10234q0n13d2m7u12_10 doneSum5)))))))))))))
theorem p12340p10234q0n12d3m19u11_2 : value p12340 p10234 0 12 3 (.live [11, 2] 19) = 2565 := by
  refine node p12340 p10234 (states := [(.live [0, 12] 7), (.live [1, 12] 7), (.live [2, 12] 7), (.live [3, 12, 2] 7), (.live [4, 12, 2] 7), (.live [5, 12, 2] 7), (.live [6, 12, 2] 7), (.live [7, 12, 2] 7), (.live [8, 12, 2] 7), (.live [9, 12, 2] 7), (.live [10, 12, 2] 7), (.live [11, 12, 2] 7), (.live [12, 11] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_12 (join5 p12340p10234q0n13d2m7u1_12 (join5 p12340p10234q0n13d2m7u2_12 (join5 p12340p10234q0n13d2m7u3_12_2 (join5 p12340p10234q0n13d2m7u4_12_2 (join5 p12340p10234q0n13d2m7u5_12_2 (join5 p12340p10234q0n13d2m7u6_12_2 (join5 p12340p10234q0n13d2m7u7_12_2 (join5 p12340p10234q0n13d2m7u8_12_2 (join5 p12340p10234q0n13d2m7u9_12_2 (join5 p12340p10234q0n13d2m7u10_12_2 (join5 p12340p10234q0n13d2m7u11_12_2 (join5 p12340p10234q0n13d2m7u12_11 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m25u2_0 : value p12340 p10234 0 11 4 (.live [2, 0] 25) = 32195 := by
  refine node p12340 p10234 (states := [(.live [0, 3] 19), (.live [1, 3, 0] 19), (.live [2, 3, 0] 19), (.live [3, 2] 19), (.live [4, 2] 19), (.live [5, 2] 19), (.live [6, 2] 19), (.live [7, 2] 19), (.live [8, 2] 19), (.live [9, 2] 19), (.live [10, 2] 19), (.live [11, 2] 19)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m19u0_3 (join5 p12340p10234q0n12d3m19u1_3_0 (join5 p12340p10234q0n12d3m19u2_3_0 (join5 p12340p10234q0n12d3m19u3_2 (join5 p12340p10234q0n12d3m19u4_2 (join5 p12340p10234q0n12d3m19u5_2 (join5 p12340p10234q0n12d3m19u6_2 (join5 p12340p10234q0n12d3m19u7_2 (join5 p12340p10234q0n12d3m19u8_2 (join5 p12340p10234q0n12d3m19u9_2 (join5 p12340p10234q0n12d3m19u10_2 (join5 p12340p10234q0n12d3m19u11_2 doneSum5))))))))))))
theorem p12340p10234q0n14d1m15u0_1_2_6 : value p12340 p10234 0 14 1 (.live [0, 1, 2, 6] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u0_1_5 : value p12340 p10234 0 13 2 (.live [0, 1, 5] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 6] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_1_2_6 (join5 p12340p10234q0n14d1m15u1_0 (join5 p12340p10234q0n14d1m15u2_0 (join5 p12340p10234q0n14d1m15u3_0 (join5 p12340p10234q0n14d1m15u4_0 (join5 p12340p10234q0n14d1m15u5_0 (join5 p12340p10234q0n14d1m15u6_0 (join5 p12340p10234q0n14d1m15u7_0 (join5 p12340p10234q0n14d1m15u8_0 (join5 p12340p10234q0n14d1m15u9_0 (join5 p12340p10234q0n14d1m15u10_0 (join5 p12340p10234q0n14d1m15u11_0 (join5 p12340p10234q0n14d1m15u12_0 (join5 p12340p10234q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u0_4 : value p12340 p10234 0 12 3 (.live [0, 4] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7), (.live [10, 0] 7), (.live [11, 0] 7), (.live [12, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_1_5 (join5 p12340p10234q0n13d2m7u1_0 (join5 p12340p10234q0n13d2m7u2_0 (join5 p12340p10234q0n13d2m7u3_0 (join5 p12340p10234q0n13d2m7u4_0 (join5 p12340p10234q0n13d2m7u5_0 (join5 p12340p10234q0n13d2m7u6_0 (join5 p12340p10234q0n13d2m7u7_0 (join5 p12340p10234q0n13d2m7u8_0 (join5 p12340p10234q0n13d2m7u9_0 (join5 p12340p10234q0n13d2m7u10_0 (join5 p12340p10234q0n13d2m7u11_0 (join5 p12340p10234q0n13d2m7u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u0_1_3_6 : value p12340 p10234 0 14 1 (.live [0, 1, 3, 6] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u0_2_5 : value p12340 p10234 0 13 2 (.live [0, 2, 5] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 6] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_1_3_6 (join5 p12340p10234q0n14d1m15u1_0 (join5 p12340p10234q0n14d1m15u2_0 (join5 p12340p10234q0n14d1m15u3_0 (join5 p12340p10234q0n14d1m15u4_0 (join5 p12340p10234q0n14d1m15u5_0 (join5 p12340p10234q0n14d1m15u6_0 (join5 p12340p10234q0n14d1m15u7_0 (join5 p12340p10234q0n14d1m15u8_0 (join5 p12340p10234q0n14d1m15u9_0 (join5 p12340p10234q0n14d1m15u10_0 (join5 p12340p10234q0n14d1m15u11_0 (join5 p12340p10234q0n14d1m15u12_0 (join5 p12340p10234q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_2_3_6 : value p12340 p10234 0 14 1 (.live [0, 2, 3, 6] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_2_3_6 : value p12340 p10234 0 14 1 (.live [1, 2, 3, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 2, 3, 6] (by decide +kernel)
theorem p12340p10234q0n13d2m7u1_2_5_0 : value p12340 p10234 0 13 2 (.live [1, 2, 5, 0] 7) = 193 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 6] 15), (.live [1, 2, 3, 6] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_2_3_6 (join5 p12340p10234q0n14d1m14u1_2_3_6 (join5 p12340p10234q0n14d1m15u2_1 (join5 p12340p10234q0n14d1m15u3_1 (join5 p12340p10234q0n14d1m15u4_1 (join5 p12340p10234q0n14d1m15u5_1 (join5 p12340p10234q0n14d1m15u6_1 (join5 p12340p10234q0n14d1m15u7_1 (join5 p12340p10234q0n14d1m15u8_1 (join5 p12340p10234q0n14d1m15u9_1 (join5 p12340p10234q0n14d1m15u10_1 (join5 p12340p10234q0n14d1m15u11_1 (join5 p12340p10234q0n14d1m15u12_1 (join5 p12340p10234q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u1_4_0 : value p12340 p10234 0 12 3 (.live [1, 4, 0] 19) = 2712 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7), (.live [10, 1] 7), (.live [11, 1] 7), (.live [12, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_2_5 (join5 p12340p10234q0n13d2m7u1_2_5_0 (join5 p12340p10234q0n13d2m7u2_1 (join5 p12340p10234q0n13d2m7u3_1 (join5 p12340p10234q0n13d2m7u4_1 (join5 p12340p10234q0n13d2m7u5_1 (join5 p12340p10234q0n13d2m7u6_1 (join5 p12340p10234q0n13d2m7u7_1 (join5 p12340p10234q0n13d2m7u8_1 (join5 p12340p10234q0n13d2m7u9_1 (join5 p12340p10234q0n13d2m7u10_1 (join5 p12340p10234q0n13d2m7u11_1 (join5 p12340p10234q0n13d2m7u12_1 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u0_1_4_6 : value p12340 p10234 0 14 1 (.live [0, 1, 4, 6] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u0_3_5 : value p12340 p10234 0 13 2 (.live [0, 3, 5] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 6] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_1_4_6 (join5 p12340p10234q0n14d1m15u1_0 (join5 p12340p10234q0n14d1m15u2_0 (join5 p12340p10234q0n14d1m15u3_0 (join5 p12340p10234q0n14d1m15u4_0 (join5 p12340p10234q0n14d1m15u5_0 (join5 p12340p10234q0n14d1m15u6_0 (join5 p12340p10234q0n14d1m15u7_0 (join5 p12340p10234q0n14d1m15u8_0 (join5 p12340p10234q0n14d1m15u9_0 (join5 p12340p10234q0n14d1m15u10_0 (join5 p12340p10234q0n14d1m15u11_0 (join5 p12340p10234q0n14d1m15u12_0 (join5 p12340p10234q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_2_4_6 : value p12340 p10234 0 14 1 (.live [0, 2, 4, 6] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_2_4_6 : value p12340 p10234 0 14 1 (.live [1, 2, 4, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 2, 4, 6] (by decide +kernel)
theorem p12340p10234q0n13d2m7u1_3_5_0 : value p12340 p10234 0 13 2 (.live [1, 3, 5, 0] 7) = 193 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 6] 15), (.live [1, 2, 4, 6] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_2_4_6 (join5 p12340p10234q0n14d1m14u1_2_4_6 (join5 p12340p10234q0n14d1m15u2_1 (join5 p12340p10234q0n14d1m15u3_1 (join5 p12340p10234q0n14d1m15u4_1 (join5 p12340p10234q0n14d1m15u5_1 (join5 p12340p10234q0n14d1m15u6_1 (join5 p12340p10234q0n14d1m15u7_1 (join5 p12340p10234q0n14d1m15u8_1 (join5 p12340p10234q0n14d1m15u9_1 (join5 p12340p10234q0n14d1m15u10_1 (join5 p12340p10234q0n14d1m15u11_1 (join5 p12340p10234q0n14d1m15u12_1 (join5 p12340p10234q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_3_4_6 : value p12340 p10234 0 14 1 (.live [0, 3, 4, 6] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_3_4_6 : value p12340 p10234 0 14 1 (.live [1, 3, 4, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 3, 4, 6] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_3_4_6 : value p12340 p10234 0 14 1 (.live [2, 3, 4, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 3, 4, 6] (by decide +kernel)
theorem p12340p10234q0n13d2m7u2_3_5_0 : value p12340 p10234 0 13 2 (.live [2, 3, 5, 0] 7) = 177 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 6] 15), (.live [1, 3, 4, 6] 14), (.live [2, 3, 4, 6] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_3_4_6 (join5 p12340p10234q0n14d1m14u1_3_4_6 (join5 p12340p10234q0n14d1m14u2_3_4_6 (join5 p12340p10234q0n14d1m15u3_2 (join5 p12340p10234q0n14d1m15u4_2 (join5 p12340p10234q0n14d1m15u5_2 (join5 p12340p10234q0n14d1m15u6_2 (join5 p12340p10234q0n14d1m15u7_2 (join5 p12340p10234q0n14d1m15u8_2 (join5 p12340p10234q0n14d1m15u9_2 (join5 p12340p10234q0n14d1m15u10_2 (join5 p12340p10234q0n14d1m15u11_2 (join5 p12340p10234q0n14d1m15u12_2 (join5 p12340p10234q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u2_4_0 : value p12340 p10234 0 12 3 (.live [2, 4, 0] 19) = 2679 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5, 0] 7), (.live [2, 3, 5, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7), (.live [10, 2] 7), (.live [11, 2] 7), (.live [12, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_3_5 (join5 p12340p10234q0n13d2m7u1_3_5_0 (join5 p12340p10234q0n13d2m7u2_3_5_0 (join5 p12340p10234q0n13d2m7u3_2 (join5 p12340p10234q0n13d2m7u4_2 (join5 p12340p10234q0n13d2m7u5_2 (join5 p12340p10234q0n13d2m7u6_2 (join5 p12340p10234q0n13d2m7u7_2 (join5 p12340p10234q0n13d2m7u8_2 (join5 p12340p10234q0n13d2m7u9_2 (join5 p12340p10234q0n13d2m7u10_2 (join5 p12340p10234q0n13d2m7u11_2 (join5 p12340p10234q0n13d2m7u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u0_1_5_6 : value p12340 p10234 0 14 1 (.live [0, 1, 5, 6] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u0_4_5 : value p12340 p10234 0 13 2 (.live [0, 4, 5] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 5, 6] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_1_5_6 (join5 p12340p10234q0n14d1m15u1_0 (join5 p12340p10234q0n14d1m15u2_0 (join5 p12340p10234q0n14d1m15u3_0 (join5 p12340p10234q0n14d1m15u4_0 (join5 p12340p10234q0n14d1m15u5_0 (join5 p12340p10234q0n14d1m15u6_0 (join5 p12340p10234q0n14d1m15u7_0 (join5 p12340p10234q0n14d1m15u8_0 (join5 p12340p10234q0n14d1m15u9_0 (join5 p12340p10234q0n14d1m15u10_0 (join5 p12340p10234q0n14d1m15u11_0 (join5 p12340p10234q0n14d1m15u12_0 (join5 p12340p10234q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_2_5_6 : value p12340 p10234 0 14 1 (.live [0, 2, 5, 6] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_2_5_6 : value p12340 p10234 0 14 1 (.live [1, 2, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 2, 5, 6] (by decide +kernel)
theorem p12340p10234q0n13d2m7u1_4_5_0 : value p12340 p10234 0 13 2 (.live [1, 4, 5, 0] 7) = 193 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 5, 6] 15), (.live [1, 2, 5, 6] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_2_5_6 (join5 p12340p10234q0n14d1m14u1_2_5_6 (join5 p12340p10234q0n14d1m15u2_1 (join5 p12340p10234q0n14d1m15u3_1 (join5 p12340p10234q0n14d1m15u4_1 (join5 p12340p10234q0n14d1m15u5_1 (join5 p12340p10234q0n14d1m15u6_1 (join5 p12340p10234q0n14d1m15u7_1 (join5 p12340p10234q0n14d1m15u8_1 (join5 p12340p10234q0n14d1m15u9_1 (join5 p12340p10234q0n14d1m15u10_1 (join5 p12340p10234q0n14d1m15u11_1 (join5 p12340p10234q0n14d1m15u12_1 (join5 p12340p10234q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_3_5_6 : value p12340 p10234 0 14 1 (.live [0, 3, 5, 6] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_3_5_6 : value p12340 p10234 0 14 1 (.live [1, 3, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 3, 5, 6] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_3_5_6 : value p12340 p10234 0 14 1 (.live [2, 3, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 3, 5, 6] (by decide +kernel)
theorem p12340p10234q0n13d2m7u2_4_5_0 : value p12340 p10234 0 13 2 (.live [2, 4, 5, 0] 7) = 177 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5, 6] 15), (.live [1, 3, 5, 6] 14), (.live [2, 3, 5, 6] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_3_5_6 (join5 p12340p10234q0n14d1m14u1_3_5_6 (join5 p12340p10234q0n14d1m14u2_3_5_6 (join5 p12340p10234q0n14d1m15u3_2 (join5 p12340p10234q0n14d1m15u4_2 (join5 p12340p10234q0n14d1m15u5_2 (join5 p12340p10234q0n14d1m15u6_2 (join5 p12340p10234q0n14d1m15u7_2 (join5 p12340p10234q0n14d1m15u8_2 (join5 p12340p10234q0n14d1m15u9_2 (join5 p12340p10234q0n14d1m15u10_2 (join5 p12340p10234q0n14d1m15u11_2 (join5 p12340p10234q0n14d1m15u12_2 (join5 p12340p10234q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_4_5_6 : value p12340 p10234 0 14 1 (.live [0, 4, 5, 6] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_4_5_6 : value p12340 p10234 0 14 1 (.live [1, 4, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 4, 5, 6] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_4_5_6 : value p12340 p10234 0 14 1 (.live [2, 4, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 4, 5, 6] (by decide +kernel)
theorem p12340p10234q0n14d1m14u3_4_5_6 : value p12340 p10234 0 14 1 (.live [3, 4, 5, 6] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [3, 4, 5, 6] (by decide +kernel)
end Races.Cert
