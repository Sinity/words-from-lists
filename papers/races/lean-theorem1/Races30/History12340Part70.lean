import Races30.History12340Part69
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q0n11d4m16u5_10_0 : value p12340 p40123 0 11 4 (.live [5, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [5, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u6_10_0 : value p12340 p40123 0 11 4 (.live [6, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [6, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u7_10_0 : value p12340 p40123 0 11 4 (.live [7, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [7, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u8_10_0 : value p12340 p40123 0 11 4 (.live [8, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [8, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u9_10_0 : value p12340 p40123 0 11 4 (.live [9, 10, 0] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [9, 10, 0] (by decide +kernel)
theorem p12340p40123q0n11d4m16u10_9 : value p12340 p40123 0 11 4 (.live [10, 9] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [10, 9] (by decide +kernel)
theorem p12340p40123q0n10d5m24u9_0 : value p12340 p40123 0 10 5 (.live [9, 0] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 10] 16), (.live [1, 10, 0] 16), (.live [2, 10, 0] 16), (.live [3, 10, 0] 16), (.live [4, 10, 0] 16), (.live [5, 10, 0] 16), (.live [6, 10, 0] 16), (.live [7, 10, 0] 16), (.live [8, 10, 0] 16), (.live [9, 10, 0] 16), (.live [10, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_10 (join5 p12340p40123q0n11d4m16u1_10_0 (join5 p12340p40123q0n11d4m16u2_10_0 (join5 p12340p40123q0n11d4m16u3_10_0 (join5 p12340p40123q0n11d4m16u4_10_0 (join5 p12340p40123q0n11d4m16u5_10_0 (join5 p12340p40123q0n11d4m16u6_10_0 (join5 p12340p40123q0n11d4m16u7_10_0 (join5 p12340p40123q0n11d4m16u8_10_0 (join5 p12340p40123q0n11d4m16u9_10_0 (join5 p12340p40123q0n11d4m16u10_9 doneSum5)))))))))))
theorem p12340p40123q0n9d6m28u0_6 : value p12340 p40123 0 9 6 (.live [0, 6] 28) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 7] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n10d5m24u0_1_7 (join5 p12340p40123q0n10d5m24u1_0 (join5 p12340p40123q0n10d5m24u2_0 (join5 p12340p40123q0n10d5m24u3_0 (join5 p12340p40123q0n10d5m24u4_0 (join5 p12340p40123q0n10d5m24u5_0 (join5 p12340p40123q0n10d5m24u6_0 (join5 p12340p40123q0n10d5m24u7_0 (join5 p12340p40123q0n10d5m24u8_0 (join5 p12340p40123q0n10d5m24u9_0 doneSum5))))))))))
theorem p12340p40123q0n11d4m16u0_1_3_8 : value p12340 p40123 0 11 4 (.live [0, 1, 3, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 1, 3, 8] (by decide +kernel)
theorem p12340p40123q0n10d5m24u0_2_7 : value p12340 p40123 0 10 5 (.live [0, 2, 7] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16), (.live [10, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n11d4m16u0_1_3_8 (join5 p12340p40123q0n11d4m16u1_0 (join5 p12340p40123q0n11d4m16u2_0 (join5 p12340p40123q0n11d4m16u3_0 (join5 p12340p40123q0n11d4m16u4_0 (join5 p12340p40123q0n11d4m16u5_0 (join5 p12340p40123q0n11d4m16u6_0 (join5 p12340p40123q0n11d4m16u7_0 (join5 p12340p40123q0n11d4m16u8_0 (join5 p12340p40123q0n11d4m16u9_0 (join5 p12340p40123q0n11d4m16u10_0 doneSum5)))))))))))
theorem p12340p40123q0n11d4m16u0_2_3_8 : value p12340 p40123 0 11 4 (.live [0, 2, 3, 8] 16) = 0 :=
  forced_value p12340 p40123 0 11 4 16 [0, 2, 3, 8] (by decide +kernel)
theorem p12340p40123q0n14d1m15u0_1_2_4 : value p12340 p40123 0 14 1 (.live [0, 1, 2, 4] 15) = 5 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_0 : value p12340 p40123 0 14 1 (.live [1, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_0 : value p12340 p40123 0 14 1 (.live [2, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_0 : value p12340 p40123 0 14 1 (.live [3, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_0 : value p12340 p40123 0 14 1 (.live [4, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u5_0 : value p12340 p40123 0 14 1 (.live [5, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u6_0 : value p12340 p40123 0 14 1 (.live [6, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [6, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u7_0 : value p12340 p40123 0 14 1 (.live [7, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [7, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u8_0 : value p12340 p40123 0 14 1 (.live [8, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [8, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u9_0 : value p12340 p40123 0 14 1 (.live [9, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [9, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u10_0 : value p12340 p40123 0 14 1 (.live [10, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [10, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u11_0 : value p12340 p40123 0 14 1 (.live [11, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [11, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u12_0 : value p12340 p40123 0 14 1 (.live [12, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [12, 0] (by decide +kernel)
theorem p12340p40123q0n14d1m14u13_0 : value p12340 p40123 0 14 1 (.live [13, 0] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [13, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m7u0_1_3_4 : value p12340 p40123 0 13 2 (.live [0, 1, 3, 4] 7) = 65 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 2, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 14), (.live [6, 0] 14), (.live [7, 0] 14), (.live [8, 0] 14), (.live [9, 0] 14), (.live [10, 0] 14), (.live [11, 0] 14), (.live [12, 0] 14), (.live [13, 0] 14)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_2_4 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m14u5_0 (join5 p12340p40123q0n14d1m14u6_0 (join5 p12340p40123q0n14d1m14u7_0 (join5 p12340p40123q0n14d1m14u8_0 (join5 p12340p40123q0n14d1m14u9_0 (join5 p12340p40123q0n14d1m14u10_0 (join5 p12340p40123q0n14d1m14u11_0 (join5 p12340p40123q0n14d1m14u12_0 (join5 p12340p40123q0n14d1m14u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2 : value p12340 p40123 0 14 1 (.live [0, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_2_0 : value p12340 p40123 0 14 1 (.live [1, 2, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_1 : value p12340 p40123 0 14 1 (.live [2, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_1 : value p12340 p40123 0 14 1 (.live [3, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_1 : value p12340 p40123 0 14 1 (.live [4, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u5_1 : value p12340 p40123 0 14 1 (.live [5, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u6_1 : value p12340 p40123 0 14 1 (.live [6, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u7_1 : value p12340 p40123 0 14 1 (.live [7, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u8_1 : value p12340 p40123 0 14 1 (.live [8, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u9_1 : value p12340 p40123 0 14 1 (.live [9, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u10_1 : value p12340 p40123 0 14 1 (.live [10, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u11_1 : value p12340 p40123 0 14 1 (.live [11, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u12_1 : value p12340 p40123 0 14 1 (.live [12, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u13_1 : value p12340 p40123 0 14 1 (.live [13, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u1_0 : value p12340 p40123 0 13 2 (.live [1, 0] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 2] 15), (.live [1, 2, 0] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2 (join5 p12340p40123q0n14d1m15u1_2_0 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3 : value p12340 p40123 0 14 1 (.live [0, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_3_0 : value p12340 p40123 0 14 1 (.live [1, 3, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_3_0 : value p12340 p40123 0 14 1 (.live [2, 3, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_2 : value p12340 p40123 0 14 1 (.live [3, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_2 : value p12340 p40123 0 14 1 (.live [4, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u5_2 : value p12340 p40123 0 14 1 (.live [5, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u6_2 : value p12340 p40123 0 14 1 (.live [6, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u7_2 : value p12340 p40123 0 14 1 (.live [7, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u8_2 : value p12340 p40123 0 14 1 (.live [8, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u9_2 : value p12340 p40123 0 14 1 (.live [9, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u10_2 : value p12340 p40123 0 14 1 (.live [10, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u11_2 : value p12340 p40123 0 14 1 (.live [11, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u12_2 : value p12340 p40123 0 14 1 (.live [12, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u13_2 : value p12340 p40123 0 14 1 (.live [13, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u2_0 : value p12340 p40123 0 13 2 (.live [2, 0] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 3] 15), (.live [1, 3, 0] 15), (.live [2, 3, 0] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3 (join5 p12340p40123q0n14d1m15u1_3_0 (join5 p12340p40123q0n14d1m15u2_3_0 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4 : value p12340 p40123 0 14 1 (.live [0, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_4_0 : value p12340 p40123 0 14 1 (.live [1, 4, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_4_0 : value p12340 p40123 0 14 1 (.live [2, 4, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_4_0 : value p12340 p40123 0 14 1 (.live [3, 4, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_3 : value p12340 p40123 0 14 1 (.live [4, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u5_3 : value p12340 p40123 0 14 1 (.live [5, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u6_3 : value p12340 p40123 0 14 1 (.live [6, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u7_3 : value p12340 p40123 0 14 1 (.live [7, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u8_3 : value p12340 p40123 0 14 1 (.live [8, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u9_3 : value p12340 p40123 0 14 1 (.live [9, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u10_3 : value p12340 p40123 0 14 1 (.live [10, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u11_3 : value p12340 p40123 0 14 1 (.live [11, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u12_3 : value p12340 p40123 0 14 1 (.live [12, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u13_3 : value p12340 p40123 0 14 1 (.live [13, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u3_0 : value p12340 p40123 0 13 2 (.live [3, 0] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 15), (.live [1, 4, 0] 15), (.live [2, 4, 0] 15), (.live [3, 4, 0] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4 (join5 p12340p40123q0n14d1m15u1_4_0 (join5 p12340p40123q0n14d1m15u2_4_0 (join5 p12340p40123q0n14d1m15u3_4_0 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_5 : value p12340 p40123 0 14 1 (.live [0, 5] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_5_0 : value p12340 p40123 0 14 1 (.live [1, 5, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_5_0 : value p12340 p40123 0 14 1 (.live [2, 5, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_5_0 : value p12340 p40123 0 14 1 (.live [3, 5, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_5_0 : value p12340 p40123 0 14 1 (.live [4, 5, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u5_4 : value p12340 p40123 0 14 1 (.live [5, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u6_4 : value p12340 p40123 0 14 1 (.live [6, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u7_4 : value p12340 p40123 0 14 1 (.live [7, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u8_4 : value p12340 p40123 0 14 1 (.live [8, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u9_4 : value p12340 p40123 0 14 1 (.live [9, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u10_4 : value p12340 p40123 0 14 1 (.live [10, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u11_4 : value p12340 p40123 0 14 1 (.live [11, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u12_4 : value p12340 p40123 0 14 1 (.live [12, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u13_4 : value p12340 p40123 0 14 1 (.live [13, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u4_0 : value p12340 p40123 0 13 2 (.live [4, 0] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 5] 15), (.live [1, 5, 0] 15), (.live [2, 5, 0] 15), (.live [3, 5, 0] 15), (.live [4, 5, 0] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5 (join5 p12340p40123q0n14d1m15u1_5_0 (join5 p12340p40123q0n14d1m15u2_5_0 (join5 p12340p40123q0n14d1m15u3_5_0 (join5 p12340p40123q0n14d1m15u4_5_0 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n13d2m6u5_0 : value p12340 p40123 0 13 2 (.live [5, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [5, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u6_0 : value p12340 p40123 0 13 2 (.live [6, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [6, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u7_0 : value p12340 p40123 0 13 2 (.live [7, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [7, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u8_0 : value p12340 p40123 0 13 2 (.live [8, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [8, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u9_0 : value p12340 p40123 0 13 2 (.live [9, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [9, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u10_0 : value p12340 p40123 0 13 2 (.live [10, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [10, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u11_0 : value p12340 p40123 0 13 2 (.live [11, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [11, 0] (by decide +kernel)
theorem p12340p40123q0n13d2m6u12_0 : value p12340 p40123 0 13 2 (.live [12, 0] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [12, 0] (by decide +kernel)
theorem p12340p40123q0n12d3m3u0_2_3_4 : value p12340 p40123 0 12 3 (.live [0, 2, 3, 4] 3) = 905 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 6), (.live [6, 0] 6), (.live [7, 0] 6), (.live [8, 0] 6), (.live [9, 0] 6), (.live [10, 0] 6), (.live [11, 0] 6), (.live [12, 0] 6)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_1_3_4 (join5 p12340p40123q0n13d2m7u1_0 (join5 p12340p40123q0n13d2m7u2_0 (join5 p12340p40123q0n13d2m7u3_0 (join5 p12340p40123q0n13d2m7u4_0 (join5 p12340p40123q0n13d2m6u5_0 (join5 p12340p40123q0n13d2m6u6_0 (join5 p12340p40123q0n13d2m6u7_0 (join5 p12340p40123q0n13d2m6u8_0 (join5 p12340p40123q0n13d2m6u9_0 (join5 p12340p40123q0n13d2m6u10_0 (join5 p12340p40123q0n13d2m6u11_0 (join5 p12340p40123q0n13d2m6u12_0 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_3_4 : value p12340 p40123 0 14 1 (.live [0, 1, 3, 4] 15) = 5 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_2_3_4 : value p12340 p40123 0 13 2 (.live [0, 2, 3, 4] 7) = 65 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 14), (.live [6, 0] 14), (.live [7, 0] 14), (.live [8, 0] 14), (.live [9, 0] 14), (.live [10, 0] 14), (.live [11, 0] 14), (.live [12, 0] 14), (.live [13, 0] 14)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_3_4 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m14u5_0 (join5 p12340p40123q0n14d1m14u6_0 (join5 p12340p40123q0n14d1m14u7_0 (join5 p12340p40123q0n14d1m14u8_0 (join5 p12340p40123q0n14d1m14u9_0 (join5 p12340p40123q0n14d1m14u10_0 (join5 p12340p40123q0n14d1m14u11_0 (join5 p12340p40123q0n14d1m14u12_0 (join5 p12340p40123q0n14d1m14u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_3_4 : value p12340 p40123 0 14 1 (.live [0, 2, 3, 4] 15) = 5 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_2_3_4 : value p12340 p40123 0 14 1 (.live [1, 2, 3, 4] 15) = 5 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u5_1 : value p12340 p40123 0 14 1 (.live [5, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u6_1 : value p12340 p40123 0 14 1 (.live [6, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [6, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u7_1 : value p12340 p40123 0 14 1 (.live [7, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [7, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u8_1 : value p12340 p40123 0 14 1 (.live [8, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [8, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u9_1 : value p12340 p40123 0 14 1 (.live [9, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [9, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u10_1 : value p12340 p40123 0 14 1 (.live [10, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [10, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u11_1 : value p12340 p40123 0 14 1 (.live [11, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [11, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u12_1 : value p12340 p40123 0 14 1 (.live [12, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [12, 1] (by decide +kernel)
theorem p12340p40123q0n14d1m14u13_1 : value p12340 p40123 0 14 1 (.live [13, 1] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [13, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_2_3_4 : value p12340 p40123 0 13 2 (.live [1, 2, 3, 4] 7) = 55 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 4] 15), (.live [1, 2, 3, 4] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 14), (.live [6, 1] 14), (.live [7, 1] 14), (.live [8, 1] 14), (.live [9, 1] 14), (.live [10, 1] 14), (.live [11, 1] 14), (.live [12, 1] 14), (.live [13, 1] 14)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_3_4 (join5 p12340p40123q0n14d1m15u1_2_3_4 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m14u5_1 (join5 p12340p40123q0n14d1m14u6_1 (join5 p12340p40123q0n14d1m14u7_1 (join5 p12340p40123q0n14d1m14u8_1 (join5 p12340p40123q0n14d1m14u9_1 (join5 p12340p40123q0n14d1m14u10_1 (join5 p12340p40123q0n14d1m14u11_1 (join5 p12340p40123q0n14d1m14u12_1 (join5 p12340p40123q0n14d1m14u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u1_3 : value p12340 p40123 0 14 1 (.live [1, 3] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_3_1 : value p12340 p40123 0 14 1 (.live [2, 3, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u2_1 : value p12340 p40123 0 13 2 (.live [2, 1] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3 (join5 p12340p40123q0n14d1m15u1_3 (join5 p12340p40123q0n14d1m15u2_3_1 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u1_4 : value p12340 p40123 0 14 1 (.live [1, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_4_1 : value p12340 p40123 0 14 1 (.live [2, 4, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_4_1 : value p12340 p40123 0 14 1 (.live [3, 4, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u3_1 : value p12340 p40123 0 13 2 (.live [3, 1] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4, 1] 15), (.live [3, 4, 1] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4 (join5 p12340p40123q0n14d1m15u1_4 (join5 p12340p40123q0n14d1m15u2_4_1 (join5 p12340p40123q0n14d1m15u3_4_1 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u1_5 : value p12340 p40123 0 14 1 (.live [1, 5] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_5_1 : value p12340 p40123 0 14 1 (.live [2, 5, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_5_1 : value p12340 p40123 0 14 1 (.live [3, 5, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_5_1 : value p12340 p40123 0 14 1 (.live [4, 5, 1] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u4_1 : value p12340 p40123 0 13 2 (.live [4, 1] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5, 1] 15), (.live [3, 5, 1] 15), (.live [4, 5, 1] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5 (join5 p12340p40123q0n14d1m15u1_5 (join5 p12340p40123q0n14d1m15u2_5_1 (join5 p12340p40123q0n14d1m15u3_5_1 (join5 p12340p40123q0n14d1m15u4_5_1 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n13d2m6u5_1 : value p12340 p40123 0 13 2 (.live [5, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [5, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u6_1 : value p12340 p40123 0 13 2 (.live [6, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [6, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u7_1 : value p12340 p40123 0 13 2 (.live [7, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [7, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u8_1 : value p12340 p40123 0 13 2 (.live [8, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [8, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u9_1 : value p12340 p40123 0 13 2 (.live [9, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [9, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u10_1 : value p12340 p40123 0 13 2 (.live [10, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [10, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u11_1 : value p12340 p40123 0 13 2 (.live [11, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [11, 1] (by decide +kernel)
theorem p12340p40123q0n13d2m6u12_1 : value p12340 p40123 0 13 2 (.live [12, 1] 6) = 0 :=
  forced_value p12340 p40123 0 13 2 6 [12, 1] (by decide +kernel)
theorem p12340p40123q0n12d3m3u1_2_3_4 : value p12340 p40123 0 12 3 (.live [1, 2, 3, 4] 3) = 750 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 4] 7), (.live [1, 2, 3, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 6), (.live [6, 1] 6), (.live [7, 1] 6), (.live [8, 1] 6), (.live [9, 1] 6), (.live [10, 1] 6), (.live [11, 1] 6), (.live [12, 1] 6)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_2_3_4 (join5 p12340p40123q0n13d2m7u1_2_3_4 (join5 p12340p40123q0n13d2m7u2_1 (join5 p12340p40123q0n13d2m7u3_1 (join5 p12340p40123q0n13d2m7u4_1 (join5 p12340p40123q0n13d2m6u5_1 (join5 p12340p40123q0n13d2m6u6_1 (join5 p12340p40123q0n13d2m6u7_1 (join5 p12340p40123q0n13d2m6u8_1 (join5 p12340p40123q0n13d2m6u9_1 (join5 p12340p40123q0n13d2m6u10_1 (join5 p12340p40123q0n13d2m6u11_1 (join5 p12340p40123q0n13d2m6u12_1 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_4 : value p12340 p40123 0 14 1 (.live [0, 1, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u5_0 : value p12340 p40123 0 14 1 (.live [5, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u6_0 : value p12340 p40123 0 14 1 (.live [6, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u7_0 : value p12340 p40123 0 14 1 (.live [7, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u8_0 : value p12340 p40123 0 14 1 (.live [8, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u9_0 : value p12340 p40123 0 14 1 (.live [9, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u10_0 : value p12340 p40123 0 14 1 (.live [10, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u11_0 : value p12340 p40123 0 14 1 (.live [11, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u12_0 : value p12340 p40123 0 14 1 (.live [12, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u13_0 : value p12340 p40123 0 14 1 (.live [13, 0] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_3 : value p12340 p40123 0 13 2 (.live [0, 3] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 4] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_4 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_4 : value p12340 p40123 0 14 1 (.live [0, 2, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_2_4 : value p12340 p40123 0 14 1 (.live [1, 2, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u1_3 : value p12340 p40123 0 13 2 (.live [1, 3] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4] 15), (.live [1, 2, 4] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_4 (join5 p12340p40123q0n14d1m15u1_2_4 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_4 : value p12340 p40123 0 14 1 (.live [0, 3, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_3_4 : value p12340 p40123 0 14 1 (.live [1, 3, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_3_4_1 : value p12340 p40123 0 14 1 (.live [2, 3, 4, 1] 15) = 14 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u2_3_1 : value p12340 p40123 0 13 2 (.live [2, 3, 1] 7) = 209 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 4] 15), (.live [1, 3, 4] 15), (.live [2, 3, 4, 1] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_4 (join5 p12340p40123q0n14d1m15u1_3_4 (join5 p12340p40123q0n14d1m15u2_3_4_1 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u2_4 : value p12340 p40123 0 14 1 (.live [2, 4] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_4_2 : value p12340 p40123 0 14 1 (.live [3, 4, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u3_2 : value p12340 p40123 0 13 2 (.live [3, 2] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4, 2] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4 (join5 p12340p40123q0n14d1m15u1_4 (join5 p12340p40123q0n14d1m15u2_4 (join5 p12340p40123q0n14d1m15u3_4_2 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u2_5 : value p12340 p40123 0 14 1 (.live [2, 5] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_5_2 : value p12340 p40123 0 14 1 (.live [3, 5, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_5_2 : value p12340 p40123 0 14 1 (.live [4, 5, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u4_2 : value p12340 p40123 0 13 2 (.live [4, 2] 7) = 210 := by
  refine node p12340 p40123 (states := [(.live [0, 5] 15), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5, 2] 15), (.live [4, 5, 2] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5 (join5 p12340p40123q0n14d1m15u1_5 (join5 p12340p40123q0n14d1m15u2_5 (join5 p12340p40123q0n14d1m15u3_5_2 (join5 p12340p40123q0n14d1m15u4_5_2 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_6 : value p12340 p40123 0 14 1 (.live [0, 6] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u1_6 : value p12340 p40123 0 14 1 (.live [1, 6] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u2_6 : value p12340 p40123 0 14 1 (.live [2, 6] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u3_6_2 : value p12340 p40123 0 14 1 (.live [3, 6, 2] 15) = 15 := by
  decide +kernel
theorem p12340p40123q0n14d1m15u4_6_2 : value p12340 p40123 0 14 1 (.live [4, 6, 2] 15) = 15 := by
  decide +kernel
end Races.Cert
