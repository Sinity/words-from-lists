import Races30.History12340Part68
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q0n11d4m24u2_5_10_0 : value p12340 p40123 0 11 4 (.live [2, 5, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [2, 5, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u3_5_10_0 : value p12340 p40123 0 11 4 (.live [3, 5, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [3, 5, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u4_5_10_0 : value p12340 p40123 0 11 4 (.live [4, 5, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [4, 5, 10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m28u4_9_0 : value p12340 p40123 0 10 5 (.live [4, 9, 0] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 10] 24), (.live [1, 5, 10, 0] 24), (.live [2, 5, 10, 0] 24), (.live [3, 5, 10, 0] 24), (.live [4, 5, 10, 0] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24), (.live [10, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_5_10 (join5 p12340p40123q0n11d4m24u1_5_10_0 (join5 p12340p40123q0n11d4m24u2_5_10_0 (join5 p12340p40123q0n11d4m24u3_5_10_0 (join5 p12340p40123q0n11d4m24u4_5_10_0 (join5 p12340p40123q0n11d4m24u5_4 (join5 p12340p40123q0n11d4m24u6_4 (join5 p12340p40123q0n11d4m24u7_4 (join5 p12340p40123q0n11d4m24u8_4 (join5 p12340p40123q0n11d4m24u9_4 (join5 p12340p40123q0n11d4m24u10_4 doneSum5)))))))))))
theorem p12340p40123q0n11d4m24u0_6_10 : value p12340 p40123 0 11 4 (.live [0, 6, 10] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [0, 6, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m24u1_6_10_0 : value p12340 p40123 0 11 4 (.live [1, 6, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [1, 6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u2_6_10_0 : value p12340 p40123 0 11 4 (.live [2, 6, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [2, 6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u3_6_10_0 : value p12340 p40123 0 11 4 (.live [3, 6, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [3, 6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u4_6_10_0 : value p12340 p40123 0 11 4 (.live [4, 6, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [4, 6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u5_6_10_0 : value p12340 p40123 0 11 4 (.live [5, 6, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [5, 6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m28u5_9_0 : value p12340 p40123 0 10 5 (.live [5, 9, 0] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 10] 24), (.live [1, 6, 10, 0] 24), (.live [2, 6, 10, 0] 24), (.live [3, 6, 10, 0] 24), (.live [4, 6, 10, 0] 24), (.live [5, 6, 10, 0] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24), (.live [10, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_6_10 (join5 p12340p40123q0n11d4m24u1_6_10_0 (join5 p12340p40123q0n11d4m24u2_6_10_0 (join5 p12340p40123q0n11d4m24u3_6_10_0 (join5 p12340p40123q0n11d4m24u4_6_10_0 (join5 p12340p40123q0n11d4m24u5_6_10_0 (join5 p12340p40123q0n11d4m24u6_5 (join5 p12340p40123q0n11d4m24u7_5 (join5 p12340p40123q0n11d4m24u8_5 (join5 p12340p40123q0n11d4m24u9_5 (join5 p12340p40123q0n11d4m24u10_5 doneSum5)))))))))))
theorem p12340p40123q0n11d4m24u0_7_10 : value p12340 p40123 0 11 4 (.live [0, 7, 10] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [0, 7, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m24u1_7_10_0 : value p12340 p40123 0 11 4 (.live [1, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [1, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u2_7_10_0 : value p12340 p40123 0 11 4 (.live [2, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [2, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u3_7_10_0 : value p12340 p40123 0 11 4 (.live [3, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [3, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u4_7_10_0 : value p12340 p40123 0 11 4 (.live [4, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [4, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u5_7_10_0 : value p12340 p40123 0 11 4 (.live [5, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [5, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u6_7_10_0 : value p12340 p40123 0 11 4 (.live [6, 7, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [6, 7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m28u6_9_0 : value p12340 p40123 0 10 5 (.live [6, 9, 0] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 10] 24), (.live [1, 7, 10, 0] 24), (.live [2, 7, 10, 0] 24), (.live [3, 7, 10, 0] 24), (.live [4, 7, 10, 0] 24), (.live [5, 7, 10, 0] 24), (.live [6, 7, 10, 0] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24), (.live [10, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_7_10 (join5 p12340p40123q0n11d4m24u1_7_10_0 (join5 p12340p40123q0n11d4m24u2_7_10_0 (join5 p12340p40123q0n11d4m24u3_7_10_0 (join5 p12340p40123q0n11d4m24u4_7_10_0 (join5 p12340p40123q0n11d4m24u5_7_10_0 (join5 p12340p40123q0n11d4m24u6_7_10_0 (join5 p12340p40123q0n11d4m24u7_6 (join5 p12340p40123q0n11d4m24u8_6 (join5 p12340p40123q0n11d4m24u9_6 (join5 p12340p40123q0n11d4m24u10_6 doneSum5)))))))))))
theorem p12340p40123q0n11d4m24u0_8_10 : value p12340 p40123 0 11 4 (.live [0, 8, 10] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [0, 8, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m24u1_8_10_0 : value p12340 p40123 0 11 4 (.live [1, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [1, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u2_8_10_0 : value p12340 p40123 0 11 4 (.live [2, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [2, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u3_8_10_0 : value p12340 p40123 0 11 4 (.live [3, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [3, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u4_8_10_0 : value p12340 p40123 0 11 4 (.live [4, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [4, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u5_8_10_0 : value p12340 p40123 0 11 4 (.live [5, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [5, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u6_8_10_0 : value p12340 p40123 0 11 4 (.live [6, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [6, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u7_8_10_0 : value p12340 p40123 0 11 4 (.live [7, 8, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [7, 8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m28u7_9_0 : value p12340 p40123 0 10 5 (.live [7, 9, 0] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 10] 24), (.live [1, 8, 10, 0] 24), (.live [2, 8, 10, 0] 24), (.live [3, 8, 10, 0] 24), (.live [4, 8, 10, 0] 24), (.live [5, 8, 10, 0] 24), (.live [6, 8, 10, 0] 24), (.live [7, 8, 10, 0] 24), (.live [8, 7] 24), (.live [9, 7] 24), (.live [10, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_8_10 (join5 p12340p40123q0n11d4m24u1_8_10_0 (join5 p12340p40123q0n11d4m24u2_8_10_0 (join5 p12340p40123q0n11d4m24u3_8_10_0 (join5 p12340p40123q0n11d4m24u4_8_10_0 (join5 p12340p40123q0n11d4m24u5_8_10_0 (join5 p12340p40123q0n11d4m24u6_8_10_0 (join5 p12340p40123q0n11d4m24u7_8_10_0 (join5 p12340p40123q0n11d4m24u8_7 (join5 p12340p40123q0n11d4m24u9_7 (join5 p12340p40123q0n11d4m24u10_7 doneSum5)))))))))))
theorem p12340p40123q0n11d4m24u0_9_10 : value p12340 p40123 0 11 4 (.live [0, 9, 10] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [0, 9, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m24u1_9_10_0 : value p12340 p40123 0 11 4 (.live [1, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [1, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u2_9_10_0 : value p12340 p40123 0 11 4 (.live [2, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [2, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u3_9_10_0 : value p12340 p40123 0 11 4 (.live [3, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [3, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u4_9_10_0 : value p12340 p40123 0 11 4 (.live [4, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [4, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u5_9_10_0 : value p12340 p40123 0 11 4 (.live [5, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [5, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u6_9_10_0 : value p12340 p40123 0 11 4 (.live [6, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [6, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u7_9_10_0 : value p12340 p40123 0 11 4 (.live [7, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [7, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m24u8_9_10_0 : value p12340 p40123 0 11 4 (.live [8, 9, 10, 0] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [8, 9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m28u8_9_0 : value p12340 p40123 0 10 5 (.live [8, 9, 0] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9, 10] 24), (.live [1, 9, 10, 0] 24), (.live [2, 9, 10, 0] 24), (.live [3, 9, 10, 0] 24), (.live [4, 9, 10, 0] 24), (.live [5, 9, 10, 0] 24), (.live [6, 9, 10, 0] 24), (.live [7, 9, 10, 0] 24), (.live [8, 9, 10, 0] 24), (.live [9, 8] 24), (.live [10, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_9_10 (join5 p12340p40123q0n11d4m24u1_9_10_0 (join5 p12340p40123q0n11d4m24u2_9_10_0 (join5 p12340p40123q0n11d4m24u3_9_10_0 (join5 p12340p40123q0n11d4m24u4_9_10_0 (join5 p12340p40123q0n11d4m24u5_9_10_0 (join5 p12340p40123q0n11d4m24u6_9_10_0 (join5 p12340p40123q0n11d4m24u7_9_10_0 (join5 p12340p40123q0n11d4m24u8_9_10_0 (join5 p12340p40123q0n11d4m24u9_8 (join5 p12340p40123q0n11d4m24u10_8 doneSum5)))))))))))
theorem p12340p40123q0n11d4m24u8_10 : value p12340 p40123 0 11 4 (.live [8, 10] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [8, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m24u9_10_8 : value p12340 p40123 0 11 4 (.live [9, 10, 8] 24) = 0 :=
  forced_value p12340 p40123 0 11 4 24 [9, 10, 8] (by decide +kernel)
theorem p12340p40123q0n10d5m28u9_8 : value p12340 p40123 0 10 5 (.live [9, 8] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 24), (.live [1, 10] 24), (.live [2, 10] 24), (.live [3, 10] 24), (.live [4, 10] 24), (.live [5, 10] 24), (.live [6, 10] 24), (.live [7, 10] 24), (.live [8, 10] 24), (.live [9, 10, 8] 24), (.live [10, 9] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m24u0_10 (join5 p12340p40123q0n11d4m24u1_10 (join5 p12340p40123q0n11d4m24u2_10 (join5 p12340p40123q0n11d4m24u3_10 (join5 p12340p40123q0n11d4m24u4_10 (join5 p12340p40123q0n11d4m24u5_10 (join5 p12340p40123q0n11d4m24u6_10 (join5 p12340p40123q0n11d4m24u7_10 (join5 p12340p40123q0n11d4m24u8_10 (join5 p12340p40123q0n11d4m24u9_10_8 (join5 p12340p40123q0n11d4m24u10_9 doneSum5)))))))))))
theorem p12340p40123q0n9d6m30u8_0 : value p12340 p40123 0 9 6 (.live [8, 0] 30) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 28), (.live [1, 9, 0] 28), (.live [2, 9, 0] 28), (.live [3, 9, 0] 28), (.live [4, 9, 0] 28), (.live [5, 9, 0] 28), (.live [6, 9, 0] 28), (.live [7, 9, 0] 28), (.live [8, 9, 0] 28), (.live [9, 8] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n10d5m28u0_9 (join5 p12340p40123q0n10d5m28u1_9_0 (join5 p12340p40123q0n10d5m28u2_9_0 (join5 p12340p40123q0n10d5m28u3_9_0 (join5 p12340p40123q0n10d5m28u4_9_0 (join5 p12340p40123q0n10d5m28u5_9_0 (join5 p12340p40123q0n10d5m28u6_9_0 (join5 p12340p40123q0n10d5m28u7_9_0 (join5 p12340p40123q0n10d5m28u8_9_0 (join5 p12340p40123q0n10d5m28u9_8 doneSum5))))))))))
theorem p12340p40123q0n8d7m15u0_1_2_4 : value p12340 p40123 0 8 7 (.live [0, 1, 2, 4] 15) = 18018000 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, (.live [5, 0] 30), (.live [6, 0] 30), (.live [7, 0] 30), (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 p12340p40123q0n9d6m30u5_0 (join5 p12340p40123q0n9d6m30u6_0 (join5 p12340p40123q0n9d6m30u7_0 (join5 p12340p40123q0n9d6m30u8_0 doneSum5)))))))))
theorem p12340p40123q0n8d7m15u1_0 : value p12340 p40123 0 8 7 (.live [1, 0] 15) = 32432400 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) doneSum5)))))))))
theorem p12340p40123q0n8d7m15u2_0 : value p12340 p40123 0 8 7 (.live [2, 0] 15) = 32432400 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) doneSum5)))))))))
theorem p12340p40123q0n8d7m15u3_0 : value p12340 p40123 0 8 7 (.live [3, 0] 15) = 32432400 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) doneSum5)))))))))
theorem p12340p40123q0n8d7m15u4_0 : value p12340 p40123 0 8 7 (.live [4, 0] 15) = 32432400 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) (join5 (full p12340 p40123 0 9 6) doneSum5)))))))))
theorem p12340p40123q0n11d4m16u0_1_2_8 : value p12340 p40123 0 11 4 (.live [0, 1, 2, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 1, 2, 8] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_0 : value p12340 p40123 0 11 4 (.live [1, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_0 : value p12340 p40123 0 11 4 (.live [2, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_0 : value p12340 p40123 0 11 4 (.live [3, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_0 : value p12340 p40123 0 11 4 (.live [4, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_0 : value p12340 p40123 0 11 4 (.live [5, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_0 : value p12340 p40123 0 11 4 (.live [6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_0 : value p12340 p40123 0 11 4 (.live [7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_0 : value p12340 p40123 0 11 4 (.live [8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_0 : value p12340 p40123 0 11 4 (.live [9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_0 : value p12340 p40123 0 11 4 (.live [10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 0] (by decide +kernel)
theorem p12340p40123q0n10d5m24u0_1_7 : value p12340 p40123 0 10 5 (.live [0, 1, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 2, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_1_2_8 (join5 p12340p40123q0n11d4m16u1_0 (join5 p12340p40123q0n11d4m16u2_0 (join5 p12340p40123q0n11d4m16u3_0 (join5 p12340p40123q0n11d4m16u4_0 (join5 p12340p40123q0n11d4m16u5_0 (join5 p12340p40123q0n11d4m16u6_0 (join5 p12340p40123q0n11d4m16u7_0 (join5 p12340p40123q0n11d4m16u8_0 (join5 p12340p40123q0n11d4m16u9_0 (join5 p12340p40123q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_2 : value p12340 p40123 0 11 4 (.live [0, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_2_0 : value p12340 p40123 0 11 4 (.live [1, 2, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 2, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_1 : value p12340 p40123 0 11 4 (.live [2, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_1 : value p12340 p40123 0 11 4 (.live [3, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_1 : value p12340 p40123 0 11 4 (.live [4, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_1 : value p12340 p40123 0 11 4 (.live [5, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_1 : value p12340 p40123 0 11 4 (.live [6, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_1 : value p12340 p40123 0 11 4 (.live [7, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_1 : value p12340 p40123 0 11 4 (.live [8, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_1 : value p12340 p40123 0 11 4 (.live [9, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 1] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_1 : value p12340 p40123 0 11 4 (.live [10, 1] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 1] (by decide +kernel)
theorem p12340p40123q0n10d5m24u1_0 : value p12340 p40123 0 10 5 (.live [1, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 2] 16), (.live [1, 2, 0] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 16), (.live [10, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_2 (join5 p12340p40123q0n11d4m16u1_2_0 (join5 p12340p40123q0n11d4m16u2_1 (join5 p12340p40123q0n11d4m16u3_1 (join5 p12340p40123q0n11d4m16u4_1 (join5 p12340p40123q0n11d4m16u5_1 (join5 p12340p40123q0n11d4m16u6_1 (join5 p12340p40123q0n11d4m16u7_1 (join5 p12340p40123q0n11d4m16u8_1 (join5 p12340p40123q0n11d4m16u9_1 (join5 p12340p40123q0n11d4m16u10_1 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_3 : value p12340 p40123 0 11 4 (.live [0, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_3_0 : value p12340 p40123 0 11 4 (.live [1, 3, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 3, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_3_0 : value p12340 p40123 0 11 4 (.live [2, 3, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 3, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_2 : value p12340 p40123 0 11 4 (.live [3, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_2 : value p12340 p40123 0 11 4 (.live [4, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_2 : value p12340 p40123 0 11 4 (.live [5, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_2 : value p12340 p40123 0 11 4 (.live [6, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_2 : value p12340 p40123 0 11 4 (.live [7, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_2 : value p12340 p40123 0 11 4 (.live [8, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_2 : value p12340 p40123 0 11 4 (.live [9, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 2] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_2 : value p12340 p40123 0 11 4 (.live [10, 2] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 2] (by decide +kernel)
theorem p12340p40123q0n10d5m24u2_0 : value p12340 p40123 0 10 5 (.live [2, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 3] 16), (.live [1, 3, 0] 16), (.live [2, 3, 0] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_3 (join5 p12340p40123q0n11d4m16u1_3_0 (join5 p12340p40123q0n11d4m16u2_3_0 (join5 p12340p40123q0n11d4m16u3_2 (join5 p12340p40123q0n11d4m16u4_2 (join5 p12340p40123q0n11d4m16u5_2 (join5 p12340p40123q0n11d4m16u6_2 (join5 p12340p40123q0n11d4m16u7_2 (join5 p12340p40123q0n11d4m16u8_2 (join5 p12340p40123q0n11d4m16u9_2 (join5 p12340p40123q0n11d4m16u10_2 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_4 : value p12340 p40123 0 11 4 (.live [0, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_4_0 : value p12340 p40123 0 11 4 (.live [1, 4, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 4, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_4_0 : value p12340 p40123 0 11 4 (.live [2, 4, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 4, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_4_0 : value p12340 p40123 0 11 4 (.live [3, 4, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 4, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_3 : value p12340 p40123 0 11 4 (.live [4, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_3 : value p12340 p40123 0 11 4 (.live [5, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_3 : value p12340 p40123 0 11 4 (.live [6, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_3 : value p12340 p40123 0 11 4 (.live [7, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_3 : value p12340 p40123 0 11 4 (.live [8, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_3 : value p12340 p40123 0 11 4 (.live [9, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 3] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_3 : value p12340 p40123 0 11 4 (.live [10, 3] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 3] (by decide +kernel)
theorem p12340p40123q0n10d5m24u3_0 : value p12340 p40123 0 10 5 (.live [3, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 16), (.live [1, 4, 0] 16), (.live [2, 4, 0] 16), (.live [3, 4, 0] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_4 (join5 p12340p40123q0n11d4m16u1_4_0 (join5 p12340p40123q0n11d4m16u2_4_0 (join5 p12340p40123q0n11d4m16u3_4_0 (join5 p12340p40123q0n11d4m16u4_3 (join5 p12340p40123q0n11d4m16u5_3 (join5 p12340p40123q0n11d4m16u6_3 (join5 p12340p40123q0n11d4m16u7_3 (join5 p12340p40123q0n11d4m16u8_3 (join5 p12340p40123q0n11d4m16u9_3 (join5 p12340p40123q0n11d4m16u10_3 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_5 : value p12340 p40123 0 11 4 (.live [0, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 5] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_5_0 : value p12340 p40123 0 11 4 (.live [1, 5, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 5, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_5_0 : value p12340 p40123 0 11 4 (.live [2, 5, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 5, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_5_0 : value p12340 p40123 0 11 4 (.live [3, 5, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 5, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_5_0 : value p12340 p40123 0 11 4 (.live [4, 5, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 5, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_4 : value p12340 p40123 0 11 4 (.live [5, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_4 : value p12340 p40123 0 11 4 (.live [6, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_4 : value p12340 p40123 0 11 4 (.live [7, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_4 : value p12340 p40123 0 11 4 (.live [8, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_4 : value p12340 p40123 0 11 4 (.live [9, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 4] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_4 : value p12340 p40123 0 11 4 (.live [10, 4] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 4] (by decide +kernel)
theorem p12340p40123q0n10d5m24u4_0 : value p12340 p40123 0 10 5 (.live [4, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 5] 16), (.live [1, 5, 0] 16), (.live [2, 5, 0] 16), (.live [3, 5, 0] 16), (.live [4, 5, 0] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_5 (join5 p12340p40123q0n11d4m16u1_5_0 (join5 p12340p40123q0n11d4m16u2_5_0 (join5 p12340p40123q0n11d4m16u3_5_0 (join5 p12340p40123q0n11d4m16u4_5_0 (join5 p12340p40123q0n11d4m16u5_4 (join5 p12340p40123q0n11d4m16u6_4 (join5 p12340p40123q0n11d4m16u7_4 (join5 p12340p40123q0n11d4m16u8_4 (join5 p12340p40123q0n11d4m16u9_4 (join5 p12340p40123q0n11d4m16u10_4 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_6 : value p12340 p40123 0 11 4 (.live [0, 6] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 6] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_6_0 : value p12340 p40123 0 11 4 (.live [1, 6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_6_0 : value p12340 p40123 0 11 4 (.live [2, 6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_6_0 : value p12340 p40123 0 11 4 (.live [3, 6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_6_0 : value p12340 p40123 0 11 4 (.live [4, 6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_6_0 : value p12340 p40123 0 11 4 (.live [5, 6, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 6, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_5 : value p12340 p40123 0 11 4 (.live [6, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 5] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_5 : value p12340 p40123 0 11 4 (.live [7, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 5] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_5 : value p12340 p40123 0 11 4 (.live [8, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 5] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_5 : value p12340 p40123 0 11 4 (.live [9, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 5] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_5 : value p12340 p40123 0 11 4 (.live [10, 5] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 5] (by decide +kernel)
theorem p12340p40123q0n10d5m24u5_0 : value p12340 p40123 0 10 5 (.live [5, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 16), (.live [1, 6, 0] 16), (.live [2, 6, 0] 16), (.live [3, 6, 0] 16), (.live [4, 6, 0] 16), (.live [5, 6, 0] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_6 (join5 p12340p40123q0n11d4m16u1_6_0 (join5 p12340p40123q0n11d4m16u2_6_0 (join5 p12340p40123q0n11d4m16u3_6_0 (join5 p12340p40123q0n11d4m16u4_6_0 (join5 p12340p40123q0n11d4m16u5_6_0 (join5 p12340p40123q0n11d4m16u6_5 (join5 p12340p40123q0n11d4m16u7_5 (join5 p12340p40123q0n11d4m16u8_5 (join5 p12340p40123q0n11d4m16u9_5 (join5 p12340p40123q0n11d4m16u10_5 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_7 : value p12340 p40123 0 11 4 (.live [0, 7] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 7] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_7_0 : value p12340 p40123 0 11 4 (.live [1, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_7_0 : value p12340 p40123 0 11 4 (.live [2, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_7_0 : value p12340 p40123 0 11 4 (.live [3, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_7_0 : value p12340 p40123 0 11 4 (.live [4, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_7_0 : value p12340 p40123 0 11 4 (.live [5, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_7_0 : value p12340 p40123 0 11 4 (.live [6, 7, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 7, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_6 : value p12340 p40123 0 11 4 (.live [7, 6] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 6] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_6 : value p12340 p40123 0 11 4 (.live [8, 6] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 6] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_6 : value p12340 p40123 0 11 4 (.live [9, 6] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 6] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_6 : value p12340 p40123 0 11 4 (.live [10, 6] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 6] (by decide +kernel)
theorem p12340p40123q0n10d5m24u6_0 : value p12340 p40123 0 10 5 (.live [6, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 7] 16), (.live [1, 7, 0] 16), (.live [2, 7, 0] 16), (.live [3, 7, 0] 16), (.live [4, 7, 0] 16), (.live [5, 7, 0] 16), (.live [6, 7, 0] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_7 (join5 p12340p40123q0n11d4m16u1_7_0 (join5 p12340p40123q0n11d4m16u2_7_0 (join5 p12340p40123q0n11d4m16u3_7_0 (join5 p12340p40123q0n11d4m16u4_7_0 (join5 p12340p40123q0n11d4m16u5_7_0 (join5 p12340p40123q0n11d4m16u6_7_0 (join5 p12340p40123q0n11d4m16u7_6 (join5 p12340p40123q0n11d4m16u8_6 (join5 p12340p40123q0n11d4m16u9_6 (join5 p12340p40123q0n11d4m16u10_6 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_8 : value p12340 p40123 0 11 4 (.live [0, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 8] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_8_0 : value p12340 p40123 0 11 4 (.live [1, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_8_0 : value p12340 p40123 0 11 4 (.live [2, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_8_0 : value p12340 p40123 0 11 4 (.live [3, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_8_0 : value p12340 p40123 0 11 4 (.live [4, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_8_0 : value p12340 p40123 0 11 4 (.live [5, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_8_0 : value p12340 p40123 0 11 4 (.live [6, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_8_0 : value p12340 p40123 0 11 4 (.live [7, 8, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 8, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_7 : value p12340 p40123 0 11 4 (.live [8, 7] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 7] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_7 : value p12340 p40123 0 11 4 (.live [9, 7] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 7] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_7 : value p12340 p40123 0 11 4 (.live [10, 7] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 7] (by decide +kernel)
theorem p12340p40123q0n10d5m24u7_0 : value p12340 p40123 0 10 5 (.live [7, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 8] 16), (.live [1, 8, 0] 16), (.live [2, 8, 0] 16), (.live [3, 8, 0] 16), (.live [4, 8, 0] 16), (.live [5, 8, 0] 16), (.live [6, 8, 0] 16), (.live [7, 8, 0] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_8 (join5 p12340p40123q0n11d4m16u1_8_0 (join5 p12340p40123q0n11d4m16u2_8_0 (join5 p12340p40123q0n11d4m16u3_8_0 (join5 p12340p40123q0n11d4m16u4_8_0 (join5 p12340p40123q0n11d4m16u5_8_0 (join5 p12340p40123q0n11d4m16u6_8_0 (join5 p12340p40123q0n11d4m16u7_8_0 (join5 p12340p40123q0n11d4m16u8_7 (join5 p12340p40123q0n11d4m16u9_7 (join5 p12340p40123q0n11d4m16u10_7 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_9 : value p12340 p40123 0 11 4 (.live [0, 9] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 9] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_9_0 : value p12340 p40123 0 11 4 (.live [1, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_9_0 : value p12340 p40123 0 11 4 (.live [2, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_9_0 : value p12340 p40123 0 11 4 (.live [3, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_9_0 : value p12340 p40123 0 11 4 (.live [4, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u5_9_0 : value p12340 p40123 0 11 4 (.live [5, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_9_0 : value p12340 p40123 0 11 4 (.live [6, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_9_0 : value p12340 p40123 0 11 4 (.live [7, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_9_0 : value p12340 p40123 0 11 4 (.live [8, 9, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 9, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_8 : value p12340 p40123 0 11 4 (.live [9, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 8] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_8 : value p12340 p40123 0 11 4 (.live [10, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 8] (by decide +kernel)
theorem p12340p40123q0n10d5m24u8_0 : value p12340 p40123 0 10 5 (.live [8, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 16), (.live [1, 9, 0] 16), (.live [2, 9, 0] 16), (.live [3, 9, 0] 16), (.live [4, 9, 0] 16), (.live [5, 9, 0] 16), (.live [6, 9, 0] 16), (.live [7, 9, 0] 16), (.live [8, 9, 0] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_9 (join5 p12340p40123q0n11d4m16u1_9_0 (join5 p12340p40123q0n11d4m16u2_9_0 (join5 p12340p40123q0n11d4m16u3_9_0 (join5 p12340p40123q0n11d4m16u4_9_0 (join5 p12340p40123q0n11d4m16u5_9_0 (join5 p12340p40123q0n11d4m16u6_9_0 (join5 p12340p40123q0n11d4m16u7_9_0 (join5 p12340p40123q0n11d4m16u8_9_0 (join5 p12340p40123q0n11d4m16u9_8 (join5 p12340p40123q0n11d4m16u10_8 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_10 : value p12340 p40123 0 11 4 (.live [0, 10] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 10] (by decide +kernel)
theorem p12340p40123q0n11d4m16u1_10_0 : value p12340 p40123 0 11 4 (.live [1, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [1, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u2_10_0 : value p12340 p40123 0 11 4 (.live [2, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [2, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u3_10_0 : value p12340 p40123 0 11 4 (.live [3, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [3, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u4_10_0 : value p12340 p40123 0 11 4 (.live [4, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [4, 10, 0] (by decide +kernel)
end Races.Cert
