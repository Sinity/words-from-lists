import Races30.History12340Part122
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q0n14d1m14u1_2_4_11 : value p12340 p40123 0 14 1 (.live [1, 2, 4, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 4, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_3_10_0 : value p12340 p40123 0 13 2 (.live [1, 3, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 11] 15), (.live [1, 2, 4, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_4_11 (join5 p12340p40123q0n14d1m14u1_2_4_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_4_11 : value p12340 p40123 0 14 1 (.live [0, 3, 4, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_4_11 : value p12340 p40123 0 14 1 (.live [1, 3, 4, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 4, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_4_11 : value p12340 p40123 0 14 1 (.live [2, 3, 4, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 4, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_3_10_0 : value p12340 p40123 0 13 2 (.live [2, 3, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 4, 11] 15), (.live [1, 3, 4, 11] 14), (.live [2, 3, 4, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_4_11 (join5 p12340p40123q0n14d1m14u1_3_4_11 (join5 p12340p40123q0n14d1m14u2_3_4_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u2_9_0 : value p12340 p40123 0 12 3 (.live [2, 9, 0] 19) = 2676 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 10] 7), (.live [1, 3, 10, 0] 7), (.live [2, 3, 10, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7), (.live [10, 2] 7), (.live [11, 2] 7), (.live [12, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_3_10 (join5 p12340p40123q0n13d2m7u1_3_10_0 (join5 p12340p40123q0n13d2m7u2_3_10_0 (join5 p12340p40123q0n13d2m7u3_2 (join5 p12340p40123q0n13d2m7u4_2 (join5 p12340p40123q0n13d2m7u5_2 (join5 p12340p40123q0n13d2m7u6_2 (join5 p12340p40123q0n13d2m7u7_2 (join5 p12340p40123q0n13d2m7u8_2 (join5 p12340p40123q0n13d2m7u9_2 (join5 p12340p40123q0n13d2m7u10_2 (join5 p12340p40123q0n13d2m7u11_2 (join5 p12340p40123q0n13d2m7u12_2 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_5_11 : value p12340 p40123 0 14 1 (.live [0, 1, 5, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_4_10 : value p12340 p40123 0 13 2 (.live [0, 4, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 5, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_5_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_5_11 : value p12340 p40123 0 14 1 (.live [0, 2, 5, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_5_11 : value p12340 p40123 0 14 1 (.live [1, 2, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 5, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_4_10_0 : value p12340 p40123 0 13 2 (.live [1, 4, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 5, 11] 15), (.live [1, 2, 5, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_5_11 (join5 p12340p40123q0n14d1m14u1_2_5_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_5_11 : value p12340 p40123 0 14 1 (.live [0, 3, 5, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_5_11 : value p12340 p40123 0 14 1 (.live [1, 3, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 5, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_5_11 : value p12340 p40123 0 14 1 (.live [2, 3, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 5, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_4_10_0 : value p12340 p40123 0 13 2 (.live [2, 4, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 5, 11] 15), (.live [1, 3, 5, 11] 14), (.live [2, 3, 5, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_5_11 (join5 p12340p40123q0n14d1m14u1_3_5_11 (join5 p12340p40123q0n14d1m14u2_3_5_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4_5_11 : value p12340 p40123 0 14 1 (.live [0, 4, 5, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_4_5_11 : value p12340 p40123 0 14 1 (.live [1, 4, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 4, 5, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_4_5_11 : value p12340 p40123 0 14 1 (.live [2, 4, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 4, 5, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_4_5_11 : value p12340 p40123 0 14 1 (.live [3, 4, 5, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 4, 5, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u3_4_10_0 : value p12340 p40123 0 13 2 (.live [3, 4, 10, 0] 7) = 162 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 5, 11] 15), (.live [1, 4, 5, 11] 14), (.live [2, 4, 5, 11] 14), (.live [3, 4, 5, 11] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4_5_11 (join5 p12340p40123q0n14d1m14u1_4_5_11 (join5 p12340p40123q0n14d1m14u2_4_5_11 (join5 p12340p40123q0n14d1m14u3_4_5_11 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u3_9_0 : value p12340 p40123 0 12 3 (.live [3, 9, 0] 19) = 2628 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 10] 7), (.live [1, 4, 10, 0] 7), (.live [2, 4, 10, 0] 7), (.live [3, 4, 10, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7), (.live [10, 3] 7), (.live [11, 3] 7), (.live [12, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_4_10 (join5 p12340p40123q0n13d2m7u1_4_10_0 (join5 p12340p40123q0n13d2m7u2_4_10_0 (join5 p12340p40123q0n13d2m7u3_4_10_0 (join5 p12340p40123q0n13d2m7u4_3 (join5 p12340p40123q0n13d2m7u5_3 (join5 p12340p40123q0n13d2m7u6_3 (join5 p12340p40123q0n13d2m7u7_3 (join5 p12340p40123q0n13d2m7u8_3 (join5 p12340p40123q0n13d2m7u9_3 (join5 p12340p40123q0n13d2m7u10_3 (join5 p12340p40123q0n13d2m7u11_3 (join5 p12340p40123q0n13d2m7u12_3 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_6_11 : value p12340 p40123 0 14 1 (.live [0, 1, 6, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_5_10 : value p12340 p40123 0 13 2 (.live [0, 5, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 6, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_6_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_6_11 : value p12340 p40123 0 14 1 (.live [0, 2, 6, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_6_11 : value p12340 p40123 0 14 1 (.live [1, 2, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 6, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_5_10_0 : value p12340 p40123 0 13 2 (.live [1, 5, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 6, 11] 15), (.live [1, 2, 6, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_6_11 (join5 p12340p40123q0n14d1m14u1_2_6_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_6_11 : value p12340 p40123 0 14 1 (.live [0, 3, 6, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_6_11 : value p12340 p40123 0 14 1 (.live [1, 3, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_6_11 : value p12340 p40123 0 14 1 (.live [2, 3, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 6, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_5_10_0 : value p12340 p40123 0 13 2 (.live [2, 5, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 6, 11] 15), (.live [1, 3, 6, 11] 14), (.live [2, 3, 6, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_6_11 (join5 p12340p40123q0n14d1m14u1_3_6_11 (join5 p12340p40123q0n14d1m14u2_3_6_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4_6_11 : value p12340 p40123 0 14 1 (.live [0, 4, 6, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_4_6_11 : value p12340 p40123 0 14 1 (.live [1, 4, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 4, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_4_6_11 : value p12340 p40123 0 14 1 (.live [2, 4, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 4, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_4_6_11 : value p12340 p40123 0 14 1 (.live [3, 4, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 4, 6, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u3_5_10_0 : value p12340 p40123 0 13 2 (.live [3, 5, 10, 0] 7) = 162 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 6, 11] 15), (.live [1, 4, 6, 11] 14), (.live [2, 4, 6, 11] 14), (.live [3, 4, 6, 11] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4_6_11 (join5 p12340p40123q0n14d1m14u1_4_6_11 (join5 p12340p40123q0n14d1m14u2_4_6_11 (join5 p12340p40123q0n14d1m14u3_4_6_11 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_5_6_11 : value p12340 p40123 0 14 1 (.live [0, 5, 6, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_5_6_11 : value p12340 p40123 0 14 1 (.live [1, 5, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 5, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_5_6_11 : value p12340 p40123 0 14 1 (.live [2, 5, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 5, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_5_6_11 : value p12340 p40123 0 14 1 (.live [3, 5, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 5, 6, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_5_6_11 : value p12340 p40123 0 14 1 (.live [4, 5, 6, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 5, 6, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u4_5_10_0 : value p12340 p40123 0 13 2 (.live [4, 5, 10, 0] 7) = 147 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 6, 11] 15), (.live [1, 5, 6, 11] 14), (.live [2, 5, 6, 11] 14), (.live [3, 5, 6, 11] 14), (.live [4, 5, 6, 11] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5_6_11 (join5 p12340p40123q0n14d1m14u1_5_6_11 (join5 p12340p40123q0n14d1m14u2_5_6_11 (join5 p12340p40123q0n14d1m14u3_5_6_11 (join5 p12340p40123q0n14d1m14u4_5_6_11 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u4_9_0 : value p12340 p40123 0 12 3 (.live [4, 9, 0] 19) = 2565 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 10] 7), (.live [1, 5, 10, 0] 7), (.live [2, 5, 10, 0] 7), (.live [3, 5, 10, 0] 7), (.live [4, 5, 10, 0] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7), (.live [10, 4] 7), (.live [11, 4] 7), (.live [12, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_5_10 (join5 p12340p40123q0n13d2m7u1_5_10_0 (join5 p12340p40123q0n13d2m7u2_5_10_0 (join5 p12340p40123q0n13d2m7u3_5_10_0 (join5 p12340p40123q0n13d2m7u4_5_10_0 (join5 p12340p40123q0n13d2m7u5_4 (join5 p12340p40123q0n13d2m7u6_4 (join5 p12340p40123q0n13d2m7u7_4 (join5 p12340p40123q0n13d2m7u8_4 (join5 p12340p40123q0n13d2m7u9_4 (join5 p12340p40123q0n13d2m7u10_4 (join5 p12340p40123q0n13d2m7u11_4 (join5 p12340p40123q0n13d2m7u12_4 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_7_11 : value p12340 p40123 0 14 1 (.live [0, 1, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_6_10 : value p12340 p40123 0 13 2 (.live [0, 6, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 7, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_7_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_7_11 : value p12340 p40123 0 14 1 (.live [0, 2, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_7_11 : value p12340 p40123 0 14 1 (.live [1, 2, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 7, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_6_10_0 : value p12340 p40123 0 13 2 (.live [1, 6, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 7, 11] 15), (.live [1, 2, 7, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_7_11 (join5 p12340p40123q0n14d1m14u1_2_7_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_7_11 : value p12340 p40123 0 14 1 (.live [0, 3, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_7_11 : value p12340 p40123 0 14 1 (.live [1, 3, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_7_11 : value p12340 p40123 0 14 1 (.live [2, 3, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 7, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_6_10_0 : value p12340 p40123 0 13 2 (.live [2, 6, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 7, 11] 15), (.live [1, 3, 7, 11] 14), (.live [2, 3, 7, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_7_11 (join5 p12340p40123q0n14d1m14u1_3_7_11 (join5 p12340p40123q0n14d1m14u2_3_7_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4_7_11 : value p12340 p40123 0 14 1 (.live [0, 4, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_4_7_11 : value p12340 p40123 0 14 1 (.live [1, 4, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 4, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_4_7_11 : value p12340 p40123 0 14 1 (.live [2, 4, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 4, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_4_7_11 : value p12340 p40123 0 14 1 (.live [3, 4, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 4, 7, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u3_6_10_0 : value p12340 p40123 0 13 2 (.live [3, 6, 10, 0] 7) = 162 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 7, 11] 15), (.live [1, 4, 7, 11] 14), (.live [2, 4, 7, 11] 14), (.live [3, 4, 7, 11] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4_7_11 (join5 p12340p40123q0n14d1m14u1_4_7_11 (join5 p12340p40123q0n14d1m14u2_4_7_11 (join5 p12340p40123q0n14d1m14u3_4_7_11 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_5_7_11 : value p12340 p40123 0 14 1 (.live [0, 5, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_5_7_11 : value p12340 p40123 0 14 1 (.live [1, 5, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 5, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_5_7_11 : value p12340 p40123 0 14 1 (.live [2, 5, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 5, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_5_7_11 : value p12340 p40123 0 14 1 (.live [3, 5, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 5, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_5_7_11 : value p12340 p40123 0 14 1 (.live [4, 5, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 5, 7, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u4_6_10_0 : value p12340 p40123 0 13 2 (.live [4, 6, 10, 0] 7) = 147 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 7, 11] 15), (.live [1, 5, 7, 11] 14), (.live [2, 5, 7, 11] 14), (.live [3, 5, 7, 11] 14), (.live [4, 5, 7, 11] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5_7_11 (join5 p12340p40123q0n14d1m14u1_5_7_11 (join5 p12340p40123q0n14d1m14u2_5_7_11 (join5 p12340p40123q0n14d1m14u3_5_7_11 (join5 p12340p40123q0n14d1m14u4_5_7_11 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_6_7_11 : value p12340 p40123 0 14 1 (.live [0, 6, 7, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_6_7_11 : value p12340 p40123 0 14 1 (.live [1, 6, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 6, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_6_7_11 : value p12340 p40123 0 14 1 (.live [2, 6, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 6, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_6_7_11 : value p12340 p40123 0 14 1 (.live [3, 6, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 6, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_6_7_11 : value p12340 p40123 0 14 1 (.live [4, 6, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 6, 7, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_6_7_11 : value p12340 p40123 0 14 1 (.live [5, 6, 7, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 6, 7, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u5_6_10_0 : value p12340 p40123 0 13 2 (.live [5, 6, 10, 0] 7) = 132 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 7, 11] 15), (.live [1, 6, 7, 11] 14), (.live [2, 6, 7, 11] 14), (.live [3, 6, 7, 11] 14), (.live [4, 6, 7, 11] 14), (.live [5, 6, 7, 11] 14), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_6_7_11 (join5 p12340p40123q0n14d1m14u1_6_7_11 (join5 p12340p40123q0n14d1m14u2_6_7_11 (join5 p12340p40123q0n14d1m14u3_6_7_11 (join5 p12340p40123q0n14d1m14u4_6_7_11 (join5 p12340p40123q0n14d1m14u5_6_7_11 (join5 p12340p40123q0n14d1m15u6_5 (join5 p12340p40123q0n14d1m15u7_5 (join5 p12340p40123q0n14d1m15u8_5 (join5 p12340p40123q0n14d1m15u9_5 (join5 p12340p40123q0n14d1m15u10_5 (join5 p12340p40123q0n14d1m15u11_5 (join5 p12340p40123q0n14d1m15u12_5 (join5 p12340p40123q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u5_9_0 : value p12340 p40123 0 12 3 (.live [5, 9, 0] 19) = 2487 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 10] 7), (.live [1, 6, 10, 0] 7), (.live [2, 6, 10, 0] 7), (.live [3, 6, 10, 0] 7), (.live [4, 6, 10, 0] 7), (.live [5, 6, 10, 0] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7), (.live [10, 5] 7), (.live [11, 5] 7), (.live [12, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_6_10 (join5 p12340p40123q0n13d2m7u1_6_10_0 (join5 p12340p40123q0n13d2m7u2_6_10_0 (join5 p12340p40123q0n13d2m7u3_6_10_0 (join5 p12340p40123q0n13d2m7u4_6_10_0 (join5 p12340p40123q0n13d2m7u5_6_10_0 (join5 p12340p40123q0n13d2m7u6_5 (join5 p12340p40123q0n13d2m7u7_5 (join5 p12340p40123q0n13d2m7u8_5 (join5 p12340p40123q0n13d2m7u9_5 (join5 p12340p40123q0n13d2m7u10_5 (join5 p12340p40123q0n13d2m7u11_5 (join5 p12340p40123q0n13d2m7u12_5 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_8_11 : value p12340 p40123 0 14 1 (.live [0, 1, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_7_10 : value p12340 p40123 0 13 2 (.live [0, 7, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 8, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_8_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_8_11 : value p12340 p40123 0 14 1 (.live [0, 2, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_8_11 : value p12340 p40123 0 14 1 (.live [1, 2, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_7_10_0 : value p12340 p40123 0 13 2 (.live [1, 7, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 8, 11] 15), (.live [1, 2, 8, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_8_11 (join5 p12340p40123q0n14d1m14u1_2_8_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_8_11 : value p12340 p40123 0 14 1 (.live [0, 3, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_8_11 : value p12340 p40123 0 14 1 (.live [1, 3, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_8_11 : value p12340 p40123 0 14 1 (.live [2, 3, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_7_10_0 : value p12340 p40123 0 13 2 (.live [2, 7, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 8, 11] 15), (.live [1, 3, 8, 11] 14), (.live [2, 3, 8, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_8_11 (join5 p12340p40123q0n14d1m14u1_3_8_11 (join5 p12340p40123q0n14d1m14u2_3_8_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4_8_11 : value p12340 p40123 0 14 1 (.live [0, 4, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_4_8_11 : value p12340 p40123 0 14 1 (.live [1, 4, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_4_8_11 : value p12340 p40123 0 14 1 (.live [2, 4, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_4_8_11 : value p12340 p40123 0 14 1 (.live [3, 4, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 4, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u3_7_10_0 : value p12340 p40123 0 13 2 (.live [3, 7, 10, 0] 7) = 162 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 8, 11] 15), (.live [1, 4, 8, 11] 14), (.live [2, 4, 8, 11] 14), (.live [3, 4, 8, 11] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4_8_11 (join5 p12340p40123q0n14d1m14u1_4_8_11 (join5 p12340p40123q0n14d1m14u2_4_8_11 (join5 p12340p40123q0n14d1m14u3_4_8_11 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_5_8_11 : value p12340 p40123 0 14 1 (.live [0, 5, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_5_8_11 : value p12340 p40123 0 14 1 (.live [1, 5, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_5_8_11 : value p12340 p40123 0 14 1 (.live [2, 5, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_5_8_11 : value p12340 p40123 0 14 1 (.live [3, 5, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_5_8_11 : value p12340 p40123 0 14 1 (.live [4, 5, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 5, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u4_7_10_0 : value p12340 p40123 0 13 2 (.live [4, 7, 10, 0] 7) = 147 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 8, 11] 15), (.live [1, 5, 8, 11] 14), (.live [2, 5, 8, 11] 14), (.live [3, 5, 8, 11] 14), (.live [4, 5, 8, 11] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5_8_11 (join5 p12340p40123q0n14d1m14u1_5_8_11 (join5 p12340p40123q0n14d1m14u2_5_8_11 (join5 p12340p40123q0n14d1m14u3_5_8_11 (join5 p12340p40123q0n14d1m14u4_5_8_11 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_6_8_11 : value p12340 p40123 0 14 1 (.live [0, 6, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_6_8_11 : value p12340 p40123 0 14 1 (.live [1, 6, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_6_8_11 : value p12340 p40123 0 14 1 (.live [2, 6, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_6_8_11 : value p12340 p40123 0 14 1 (.live [3, 6, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_6_8_11 : value p12340 p40123 0 14 1 (.live [4, 6, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_6_8_11 : value p12340 p40123 0 14 1 (.live [5, 6, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 6, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u5_7_10_0 : value p12340 p40123 0 13 2 (.live [5, 7, 10, 0] 7) = 132 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 8, 11] 15), (.live [1, 6, 8, 11] 14), (.live [2, 6, 8, 11] 14), (.live [3, 6, 8, 11] 14), (.live [4, 6, 8, 11] 14), (.live [5, 6, 8, 11] 14), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_6_8_11 (join5 p12340p40123q0n14d1m14u1_6_8_11 (join5 p12340p40123q0n14d1m14u2_6_8_11 (join5 p12340p40123q0n14d1m14u3_6_8_11 (join5 p12340p40123q0n14d1m14u4_6_8_11 (join5 p12340p40123q0n14d1m14u5_6_8_11 (join5 p12340p40123q0n14d1m15u6_5 (join5 p12340p40123q0n14d1m15u7_5 (join5 p12340p40123q0n14d1m15u8_5 (join5 p12340p40123q0n14d1m15u9_5 (join5 p12340p40123q0n14d1m15u10_5 (join5 p12340p40123q0n14d1m15u11_5 (join5 p12340p40123q0n14d1m15u12_5 (join5 p12340p40123q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_7_8_11 : value p12340 p40123 0 14 1 (.live [0, 7, 8, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_7_8_11 : value p12340 p40123 0 14 1 (.live [1, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_7_8_11 : value p12340 p40123 0 14 1 (.live [2, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_7_8_11 : value p12340 p40123 0 14 1 (.live [3, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_7_8_11 : value p12340 p40123 0 14 1 (.live [4, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_7_8_11 : value p12340 p40123 0 14 1 (.live [5, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u6_7_8_11 : value p12340 p40123 0 14 1 (.live [6, 7, 8, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [6, 7, 8, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u6_7_10_0 : value p12340 p40123 0 13 2 (.live [6, 7, 10, 0] 7) = 117 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 8, 11] 15), (.live [1, 7, 8, 11] 14), (.live [2, 7, 8, 11] 14), (.live [3, 7, 8, 11] 14), (.live [4, 7, 8, 11] 14), (.live [5, 7, 8, 11] 14), (.live [6, 7, 8, 11] 14), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_7_8_11 (join5 p12340p40123q0n14d1m14u1_7_8_11 (join5 p12340p40123q0n14d1m14u2_7_8_11 (join5 p12340p40123q0n14d1m14u3_7_8_11 (join5 p12340p40123q0n14d1m14u4_7_8_11 (join5 p12340p40123q0n14d1m14u5_7_8_11 (join5 p12340p40123q0n14d1m14u6_7_8_11 (join5 p12340p40123q0n14d1m15u7_6 (join5 p12340p40123q0n14d1m15u8_6 (join5 p12340p40123q0n14d1m15u9_6 (join5 p12340p40123q0n14d1m15u10_6 (join5 p12340p40123q0n14d1m15u11_6 (join5 p12340p40123q0n14d1m15u12_6 (join5 p12340p40123q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u6_9_0 : value p12340 p40123 0 12 3 (.live [6, 9, 0] 19) = 2394 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 10] 7), (.live [1, 7, 10, 0] 7), (.live [2, 7, 10, 0] 7), (.live [3, 7, 10, 0] 7), (.live [4, 7, 10, 0] 7), (.live [5, 7, 10, 0] 7), (.live [6, 7, 10, 0] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7), (.live [10, 6] 7), (.live [11, 6] 7), (.live [12, 6] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_7_10 (join5 p12340p40123q0n13d2m7u1_7_10_0 (join5 p12340p40123q0n13d2m7u2_7_10_0 (join5 p12340p40123q0n13d2m7u3_7_10_0 (join5 p12340p40123q0n13d2m7u4_7_10_0 (join5 p12340p40123q0n13d2m7u5_7_10_0 (join5 p12340p40123q0n13d2m7u6_7_10_0 (join5 p12340p40123q0n13d2m7u7_6 (join5 p12340p40123q0n13d2m7u8_6 (join5 p12340p40123q0n13d2m7u9_6 (join5 p12340p40123q0n13d2m7u10_6 (join5 p12340p40123q0n13d2m7u11_6 (join5 p12340p40123q0n13d2m7u12_6 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_9_11 : value p12340 p40123 0 14 1 (.live [0, 1, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_8_10 : value p12340 p40123 0 13 2 (.live [0, 8, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 9, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_9_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_9_11 : value p12340 p40123 0 14 1 (.live [0, 2, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_9_11 : value p12340 p40123 0 14 1 (.live [1, 2, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_8_10_0 : value p12340 p40123 0 13 2 (.live [1, 8, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 9, 11] 15), (.live [1, 2, 9, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_9_11 (join5 p12340p40123q0n14d1m14u1_2_9_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_9_11 : value p12340 p40123 0 14 1 (.live [0, 3, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_9_11 : value p12340 p40123 0 14 1 (.live [1, 3, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_9_11 : value p12340 p40123 0 14 1 (.live [2, 3, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u2_8_10_0 : value p12340 p40123 0 13 2 (.live [2, 8, 10, 0] 7) = 177 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 9, 11] 15), (.live [1, 3, 9, 11] 14), (.live [2, 3, 9, 11] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_3_9_11 (join5 p12340p40123q0n14d1m14u1_3_9_11 (join5 p12340p40123q0n14d1m14u2_3_9_11 (join5 p12340p40123q0n14d1m15u3_2 (join5 p12340p40123q0n14d1m15u4_2 (join5 p12340p40123q0n14d1m15u5_2 (join5 p12340p40123q0n14d1m15u6_2 (join5 p12340p40123q0n14d1m15u7_2 (join5 p12340p40123q0n14d1m15u8_2 (join5 p12340p40123q0n14d1m15u9_2 (join5 p12340p40123q0n14d1m15u10_2 (join5 p12340p40123q0n14d1m15u11_2 (join5 p12340p40123q0n14d1m15u12_2 (join5 p12340p40123q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_4_9_11 : value p12340 p40123 0 14 1 (.live [0, 4, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_4_9_11 : value p12340 p40123 0 14 1 (.live [1, 4, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_4_9_11 : value p12340 p40123 0 14 1 (.live [2, 4, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_4_9_11 : value p12340 p40123 0 14 1 (.live [3, 4, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 4, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u3_8_10_0 : value p12340 p40123 0 13 2 (.live [3, 8, 10, 0] 7) = 162 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 9, 11] 15), (.live [1, 4, 9, 11] 14), (.live [2, 4, 9, 11] 14), (.live [3, 4, 9, 11] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_4_9_11 (join5 p12340p40123q0n14d1m14u1_4_9_11 (join5 p12340p40123q0n14d1m14u2_4_9_11 (join5 p12340p40123q0n14d1m14u3_4_9_11 (join5 p12340p40123q0n14d1m15u4_3 (join5 p12340p40123q0n14d1m15u5_3 (join5 p12340p40123q0n14d1m15u6_3 (join5 p12340p40123q0n14d1m15u7_3 (join5 p12340p40123q0n14d1m15u8_3 (join5 p12340p40123q0n14d1m15u9_3 (join5 p12340p40123q0n14d1m15u10_3 (join5 p12340p40123q0n14d1m15u11_3 (join5 p12340p40123q0n14d1m15u12_3 (join5 p12340p40123q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_5_9_11 : value p12340 p40123 0 14 1 (.live [0, 5, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_5_9_11 : value p12340 p40123 0 14 1 (.live [1, 5, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_5_9_11 : value p12340 p40123 0 14 1 (.live [2, 5, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_5_9_11 : value p12340 p40123 0 14 1 (.live [3, 5, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_5_9_11 : value p12340 p40123 0 14 1 (.live [4, 5, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 5, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u4_8_10_0 : value p12340 p40123 0 13 2 (.live [4, 8, 10, 0] 7) = 147 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 9, 11] 15), (.live [1, 5, 9, 11] 14), (.live [2, 5, 9, 11] 14), (.live [3, 5, 9, 11] 14), (.live [4, 5, 9, 11] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_5_9_11 (join5 p12340p40123q0n14d1m14u1_5_9_11 (join5 p12340p40123q0n14d1m14u2_5_9_11 (join5 p12340p40123q0n14d1m14u3_5_9_11 (join5 p12340p40123q0n14d1m14u4_5_9_11 (join5 p12340p40123q0n14d1m15u5_4 (join5 p12340p40123q0n14d1m15u6_4 (join5 p12340p40123q0n14d1m15u7_4 (join5 p12340p40123q0n14d1m15u8_4 (join5 p12340p40123q0n14d1m15u9_4 (join5 p12340p40123q0n14d1m15u10_4 (join5 p12340p40123q0n14d1m15u11_4 (join5 p12340p40123q0n14d1m15u12_4 (join5 p12340p40123q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_6_9_11 : value p12340 p40123 0 14 1 (.live [0, 6, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_6_9_11 : value p12340 p40123 0 14 1 (.live [1, 6, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_6_9_11 : value p12340 p40123 0 14 1 (.live [2, 6, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_6_9_11 : value p12340 p40123 0 14 1 (.live [3, 6, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_6_9_11 : value p12340 p40123 0 14 1 (.live [4, 6, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_6_9_11 : value p12340 p40123 0 14 1 (.live [5, 6, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 6, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u5_8_10_0 : value p12340 p40123 0 13 2 (.live [5, 8, 10, 0] 7) = 132 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 9, 11] 15), (.live [1, 6, 9, 11] 14), (.live [2, 6, 9, 11] 14), (.live [3, 6, 9, 11] 14), (.live [4, 6, 9, 11] 14), (.live [5, 6, 9, 11] 14), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_6_9_11 (join5 p12340p40123q0n14d1m14u1_6_9_11 (join5 p12340p40123q0n14d1m14u2_6_9_11 (join5 p12340p40123q0n14d1m14u3_6_9_11 (join5 p12340p40123q0n14d1m14u4_6_9_11 (join5 p12340p40123q0n14d1m14u5_6_9_11 (join5 p12340p40123q0n14d1m15u6_5 (join5 p12340p40123q0n14d1m15u7_5 (join5 p12340p40123q0n14d1m15u8_5 (join5 p12340p40123q0n14d1m15u9_5 (join5 p12340p40123q0n14d1m15u10_5 (join5 p12340p40123q0n14d1m15u11_5 (join5 p12340p40123q0n14d1m15u12_5 (join5 p12340p40123q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_7_9_11 : value p12340 p40123 0 14 1 (.live [0, 7, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_7_9_11 : value p12340 p40123 0 14 1 (.live [1, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_7_9_11 : value p12340 p40123 0 14 1 (.live [2, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_7_9_11 : value p12340 p40123 0 14 1 (.live [3, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_7_9_11 : value p12340 p40123 0 14 1 (.live [4, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_7_9_11 : value p12340 p40123 0 14 1 (.live [5, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u6_7_9_11 : value p12340 p40123 0 14 1 (.live [6, 7, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [6, 7, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u6_8_10_0 : value p12340 p40123 0 13 2 (.live [6, 8, 10, 0] 7) = 117 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 9, 11] 15), (.live [1, 7, 9, 11] 14), (.live [2, 7, 9, 11] 14), (.live [3, 7, 9, 11] 14), (.live [4, 7, 9, 11] 14), (.live [5, 7, 9, 11] 14), (.live [6, 7, 9, 11] 14), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_7_9_11 (join5 p12340p40123q0n14d1m14u1_7_9_11 (join5 p12340p40123q0n14d1m14u2_7_9_11 (join5 p12340p40123q0n14d1m14u3_7_9_11 (join5 p12340p40123q0n14d1m14u4_7_9_11 (join5 p12340p40123q0n14d1m14u5_7_9_11 (join5 p12340p40123q0n14d1m14u6_7_9_11 (join5 p12340p40123q0n14d1m15u7_6 (join5 p12340p40123q0n14d1m15u8_6 (join5 p12340p40123q0n14d1m15u9_6 (join5 p12340p40123q0n14d1m15u10_6 (join5 p12340p40123q0n14d1m15u11_6 (join5 p12340p40123q0n14d1m15u12_6 (join5 p12340p40123q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_8_9_11 : value p12340 p40123 0 14 1 (.live [0, 8, 9, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_8_9_11 : value p12340 p40123 0 14 1 (.live [1, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_8_9_11 : value p12340 p40123 0 14 1 (.live [2, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u3_8_9_11 : value p12340 p40123 0 14 1 (.live [3, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [3, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u4_8_9_11 : value p12340 p40123 0 14 1 (.live [4, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [4, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u5_8_9_11 : value p12340 p40123 0 14 1 (.live [5, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [5, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u6_8_9_11 : value p12340 p40123 0 14 1 (.live [6, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [6, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u7_8_9_11 : value p12340 p40123 0 14 1 (.live [7, 8, 9, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [7, 8, 9, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u7_8_10_0 : value p12340 p40123 0 13 2 (.live [7, 8, 10, 0] 7) = 102 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 9, 11] 15), (.live [1, 8, 9, 11] 14), (.live [2, 8, 9, 11] 14), (.live [3, 8, 9, 11] 14), (.live [4, 8, 9, 11] 14), (.live [5, 8, 9, 11] 14), (.live [6, 8, 9, 11] 14), (.live [7, 8, 9, 11] 14), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_8_9_11 (join5 p12340p40123q0n14d1m14u1_8_9_11 (join5 p12340p40123q0n14d1m14u2_8_9_11 (join5 p12340p40123q0n14d1m14u3_8_9_11 (join5 p12340p40123q0n14d1m14u4_8_9_11 (join5 p12340p40123q0n14d1m14u5_8_9_11 (join5 p12340p40123q0n14d1m14u6_8_9_11 (join5 p12340p40123q0n14d1m14u7_8_9_11 (join5 p12340p40123q0n14d1m15u8_7 (join5 p12340p40123q0n14d1m15u9_7 (join5 p12340p40123q0n14d1m15u10_7 (join5 p12340p40123q0n14d1m15u11_7 (join5 p12340p40123q0n14d1m15u12_7 (join5 p12340p40123q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p40123q0n12d3m19u7_9_0 : value p12340 p40123 0 12 3 (.live [7, 9, 0] 19) = 2286 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 10] 7), (.live [1, 8, 10, 0] 7), (.live [2, 8, 10, 0] 7), (.live [3, 8, 10, 0] 7), (.live [4, 8, 10, 0] 7), (.live [5, 8, 10, 0] 7), (.live [6, 8, 10, 0] 7), (.live [7, 8, 10, 0] 7), (.live [8, 7] 7), (.live [9, 7] 7), (.live [10, 7] 7), (.live [11, 7] 7), (.live [12, 7] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n13d2m7u0_8_10 (join5 p12340p40123q0n13d2m7u1_8_10_0 (join5 p12340p40123q0n13d2m7u2_8_10_0 (join5 p12340p40123q0n13d2m7u3_8_10_0 (join5 p12340p40123q0n13d2m7u4_8_10_0 (join5 p12340p40123q0n13d2m7u5_8_10_0 (join5 p12340p40123q0n13d2m7u6_8_10_0 (join5 p12340p40123q0n13d2m7u7_8_10_0 (join5 p12340p40123q0n13d2m7u8_7 (join5 p12340p40123q0n13d2m7u9_7 (join5 p12340p40123q0n13d2m7u10_7 (join5 p12340p40123q0n13d2m7u11_7 (join5 p12340p40123q0n13d2m7u12_7 doneSum5)))))))))))))
theorem p12340p40123q0n14d1m15u0_1_10_11 : value p12340 p40123 0 14 1 (.live [0, 1, 10, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n13d2m7u0_9_10 : value p12340 p40123 0 13 2 (.live [0, 9, 10] 7) = 207 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 10, 11] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_1_10_11 (join5 p12340p40123q0n14d1m15u1_0 (join5 p12340p40123q0n14d1m15u2_0 (join5 p12340p40123q0n14d1m15u3_0 (join5 p12340p40123q0n14d1m15u4_0 (join5 p12340p40123q0n14d1m15u5_0 (join5 p12340p40123q0n14d1m15u6_0 (join5 p12340p40123q0n14d1m15u7_0 (join5 p12340p40123q0n14d1m15u8_0 (join5 p12340p40123q0n14d1m15u9_0 (join5 p12340p40123q0n14d1m15u10_0 (join5 p12340p40123q0n14d1m15u11_0 (join5 p12340p40123q0n14d1m15u12_0 (join5 p12340p40123q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_2_10_11 : value p12340 p40123 0 14 1 (.live [0, 2, 10, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_2_10_11 : value p12340 p40123 0 14 1 (.live [1, 2, 10, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 2, 10, 11] (by decide +kernel)
theorem p12340p40123q0n13d2m7u1_9_10_0 : value p12340 p40123 0 13 2 (.live [1, 9, 10, 0] 7) = 192 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 10, 11] 15), (.live [1, 2, 10, 11] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q0n14d1m15u0_2_10_11 (join5 p12340p40123q0n14d1m14u1_2_10_11 (join5 p12340p40123q0n14d1m15u2_1 (join5 p12340p40123q0n14d1m15u3_1 (join5 p12340p40123q0n14d1m15u4_1 (join5 p12340p40123q0n14d1m15u5_1 (join5 p12340p40123q0n14d1m15u6_1 (join5 p12340p40123q0n14d1m15u7_1 (join5 p12340p40123q0n14d1m15u8_1 (join5 p12340p40123q0n14d1m15u9_1 (join5 p12340p40123q0n14d1m15u10_1 (join5 p12340p40123q0n14d1m15u11_1 (join5 p12340p40123q0n14d1m15u12_1 (join5 p12340p40123q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p40123q0n14d1m15u0_3_10_11 : value p12340 p40123 0 14 1 (.live [0, 3, 10, 11] 15) = 12 := by
  decide +kernel
theorem p12340p40123q0n14d1m14u1_3_10_11 : value p12340 p40123 0 14 1 (.live [1, 3, 10, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [1, 3, 10, 11] (by decide +kernel)
theorem p12340p40123q0n14d1m14u2_3_10_11 : value p12340 p40123 0 14 1 (.live [2, 3, 10, 11] 14) = 0 :=
  forced_value p12340 p40123 0 14 1 14 [2, 3, 10, 11] (by decide +kernel)
end Races.Cert
