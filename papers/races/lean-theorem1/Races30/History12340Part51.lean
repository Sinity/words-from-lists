import Races30.History12340Part50
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q0n14d1m14u2_4_5_7 : value p12340 p10234 0 14 1 (.live [2, 4, 5, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 4, 5, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u3_4_5_7 : value p12340 p10234 0 14 1 (.live [3, 4, 5, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [3, 4, 5, 7] (by decide +kernel)
theorem p12340p10234q0n13d2m7u3_4_6_0 : value p12340 p10234 0 13 2 (.live [3, 4, 6, 0] 7) = 161 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5, 7] 15), (.live [1, 4, 5, 7] 14), (.live [2, 4, 5, 7] 14), (.live [3, 4, 5, 7] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_4_5_7 (join5 p12340p10234q0n14d1m14u1_4_5_7 (join5 p12340p10234q0n14d1m14u2_4_5_7 (join5 p12340p10234q0n14d1m14u3_4_5_7 (join5 p12340p10234q0n14d1m15u4_3 (join5 p12340p10234q0n14d1m15u5_3 (join5 p12340p10234q0n14d1m15u6_3 (join5 p12340p10234q0n14d1m15u7_3 (join5 p12340p10234q0n14d1m15u8_3 (join5 p12340p10234q0n14d1m15u9_3 (join5 p12340p10234q0n14d1m15u10_3 (join5 p12340p10234q0n14d1m15u11_3 (join5 p12340p10234q0n14d1m15u12_3 (join5 p12340p10234q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u3_5_0 : value p12340 p10234 0 12 3 (.live [3, 5, 0] 19) = 2630 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6] 7), (.live [1, 4, 6, 0] 7), (.live [2, 4, 6, 0] 7), (.live [3, 4, 6, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7), (.live [10, 3] 7), (.live [11, 3] 7), (.live [12, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_4_6 (join5 p12340p10234q0n13d2m7u1_4_6_0 (join5 p12340p10234q0n13d2m7u2_4_6_0 (join5 p12340p10234q0n13d2m7u3_4_6_0 (join5 p12340p10234q0n13d2m7u4_3 (join5 p12340p10234q0n13d2m7u5_3 (join5 p12340p10234q0n13d2m7u6_3 (join5 p12340p10234q0n13d2m7u7_3 (join5 p12340p10234q0n13d2m7u8_3 (join5 p12340p10234q0n13d2m7u9_3 (join5 p12340p10234q0n13d2m7u10_3 (join5 p12340p10234q0n13d2m7u11_3 (join5 p12340p10234q0n13d2m7u12_3 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u0_1_6_7 : value p12340 p10234 0 14 1 (.live [0, 1, 6, 7] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u0_5_6 : value p12340 p10234 0 13 2 (.live [0, 5, 6] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 6, 7] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15), (.live [13, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_1_6_7 (join5 p12340p10234q0n14d1m15u1_0 (join5 p12340p10234q0n14d1m15u2_0 (join5 p12340p10234q0n14d1m15u3_0 (join5 p12340p10234q0n14d1m15u4_0 (join5 p12340p10234q0n14d1m15u5_0 (join5 p12340p10234q0n14d1m15u6_0 (join5 p12340p10234q0n14d1m15u7_0 (join5 p12340p10234q0n14d1m15u8_0 (join5 p12340p10234q0n14d1m15u9_0 (join5 p12340p10234q0n14d1m15u10_0 (join5 p12340p10234q0n14d1m15u11_0 (join5 p12340p10234q0n14d1m15u12_0 (join5 p12340p10234q0n14d1m15u13_0 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_2_6_7 : value p12340 p10234 0 14 1 (.live [0, 2, 6, 7] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_2_6_7 : value p12340 p10234 0 14 1 (.live [1, 2, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 2, 6, 7] (by decide +kernel)
theorem p12340p10234q0n13d2m7u1_5_6_0 : value p12340 p10234 0 13 2 (.live [1, 5, 6, 0] 7) = 193 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 6, 7] 15), (.live [1, 2, 6, 7] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15), (.live [13, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_2_6_7 (join5 p12340p10234q0n14d1m14u1_2_6_7 (join5 p12340p10234q0n14d1m15u2_1 (join5 p12340p10234q0n14d1m15u3_1 (join5 p12340p10234q0n14d1m15u4_1 (join5 p12340p10234q0n14d1m15u5_1 (join5 p12340p10234q0n14d1m15u6_1 (join5 p12340p10234q0n14d1m15u7_1 (join5 p12340p10234q0n14d1m15u8_1 (join5 p12340p10234q0n14d1m15u9_1 (join5 p12340p10234q0n14d1m15u10_1 (join5 p12340p10234q0n14d1m15u11_1 (join5 p12340p10234q0n14d1m15u12_1 (join5 p12340p10234q0n14d1m15u13_1 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_3_6_7 : value p12340 p10234 0 14 1 (.live [0, 3, 6, 7] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_3_6_7 : value p12340 p10234 0 14 1 (.live [1, 3, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 3, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_3_6_7 : value p12340 p10234 0 14 1 (.live [2, 3, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 3, 6, 7] (by decide +kernel)
theorem p12340p10234q0n13d2m7u2_5_6_0 : value p12340 p10234 0 13 2 (.live [2, 5, 6, 0] 7) = 177 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 6, 7] 15), (.live [1, 3, 6, 7] 14), (.live [2, 3, 6, 7] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15), (.live [13, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_3_6_7 (join5 p12340p10234q0n14d1m14u1_3_6_7 (join5 p12340p10234q0n14d1m14u2_3_6_7 (join5 p12340p10234q0n14d1m15u3_2 (join5 p12340p10234q0n14d1m15u4_2 (join5 p12340p10234q0n14d1m15u5_2 (join5 p12340p10234q0n14d1m15u6_2 (join5 p12340p10234q0n14d1m15u7_2 (join5 p12340p10234q0n14d1m15u8_2 (join5 p12340p10234q0n14d1m15u9_2 (join5 p12340p10234q0n14d1m15u10_2 (join5 p12340p10234q0n14d1m15u11_2 (join5 p12340p10234q0n14d1m15u12_2 (join5 p12340p10234q0n14d1m15u13_2 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_4_6_7 : value p12340 p10234 0 14 1 (.live [0, 4, 6, 7] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_4_6_7 : value p12340 p10234 0 14 1 (.live [1, 4, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 4, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_4_6_7 : value p12340 p10234 0 14 1 (.live [2, 4, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 4, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u3_4_6_7 : value p12340 p10234 0 14 1 (.live [3, 4, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [3, 4, 6, 7] (by decide +kernel)
theorem p12340p10234q0n13d2m7u3_5_6_0 : value p12340 p10234 0 13 2 (.live [3, 5, 6, 0] 7) = 161 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6, 7] 15), (.live [1, 4, 6, 7] 14), (.live [2, 4, 6, 7] 14), (.live [3, 4, 6, 7] 14), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15), (.live [13, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_4_6_7 (join5 p12340p10234q0n14d1m14u1_4_6_7 (join5 p12340p10234q0n14d1m14u2_4_6_7 (join5 p12340p10234q0n14d1m14u3_4_6_7 (join5 p12340p10234q0n14d1m15u4_3 (join5 p12340p10234q0n14d1m15u5_3 (join5 p12340p10234q0n14d1m15u6_3 (join5 p12340p10234q0n14d1m15u7_3 (join5 p12340p10234q0n14d1m15u8_3 (join5 p12340p10234q0n14d1m15u9_3 (join5 p12340p10234q0n14d1m15u10_3 (join5 p12340p10234q0n14d1m15u11_3 (join5 p12340p10234q0n14d1m15u12_3 (join5 p12340p10234q0n14d1m15u13_3 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u0_5_6_7 : value p12340 p10234 0 14 1 (.live [0, 5, 6, 7] 15) = 10 := by
  decide +kernel
theorem p12340p10234q0n14d1m14u1_5_6_7 : value p12340 p10234 0 14 1 (.live [1, 5, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [1, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u2_5_6_7 : value p12340 p10234 0 14 1 (.live [2, 5, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [2, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u3_5_6_7 : value p12340 p10234 0 14 1 (.live [3, 5, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [3, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q0n14d1m14u4_5_6_7 : value p12340 p10234 0 14 1 (.live [4, 5, 6, 7] 14) = 0 :=
  forced_value p12340 p10234 0 14 1 14 [4, 5, 6, 7] (by decide +kernel)
theorem p12340p10234q0n13d2m7u4_5_6_0 : value p12340 p10234 0 13 2 (.live [4, 5, 6, 0] 7) = 145 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6, 7] 15), (.live [1, 5, 6, 7] 14), (.live [2, 5, 6, 7] 14), (.live [3, 5, 6, 7] 14), (.live [4, 5, 6, 7] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_6_7 (join5 p12340p10234q0n14d1m14u1_5_6_7 (join5 p12340p10234q0n14d1m14u2_5_6_7 (join5 p12340p10234q0n14d1m14u3_5_6_7 (join5 p12340p10234q0n14d1m14u4_5_6_7 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u4_5_0 : value p12340 p10234 0 12 3 (.live [4, 5, 0] 19) = 2565 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6] 7), (.live [1, 5, 6, 0] 7), (.live [2, 5, 6, 0] 7), (.live [3, 5, 6, 0] 7), (.live [4, 5, 6, 0] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7), (.live [10, 4] 7), (.live [11, 4] 7), (.live [12, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_5_6 (join5 p12340p10234q0n13d2m7u1_5_6_0 (join5 p12340p10234q0n13d2m7u2_5_6_0 (join5 p12340p10234q0n13d2m7u3_5_6_0 (join5 p12340p10234q0n13d2m7u4_5_6_0 (join5 p12340p10234q0n13d2m7u5_4 (join5 p12340p10234q0n13d2m7u6_4 (join5 p12340p10234q0n13d2m7u7_4 (join5 p12340p10234q0n13d2m7u8_4 (join5 p12340p10234q0n13d2m7u9_4 (join5 p12340p10234q0n13d2m7u10_4 (join5 p12340p10234q0n13d2m7u11_4 (join5 p12340p10234q0n13d2m7u12_4 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_7 : value p12340 p10234 0 14 1 (.live [4, 5, 7] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_6 : value p12340 p10234 0 13 2 (.live [4, 6] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 7] 15), (.live [1, 5, 7] 15), (.live [2, 5, 7] 15), (.live [3, 5, 7] 15), (.live [4, 5, 7] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_7 (join5 p12340p10234q0n14d1m15u1_5_7 (join5 p12340p10234q0n14d1m15u2_5_7 (join5 p12340p10234q0n14d1m15u3_5_7 (join5 p12340p10234q0n14d1m15u4_5_7 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_7 : value p12340 p10234 0 14 1 (.live [4, 6, 7] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_7_4 : value p12340 p10234 0 14 1 (.live [5, 6, 7, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_6_4 : value p12340 p10234 0 13 2 (.live [5, 6, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 7] 15), (.live [1, 6, 7] 15), (.live [2, 6, 7] 15), (.live [3, 6, 7] 15), (.live [4, 6, 7] 15), (.live [5, 6, 7, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_7 (join5 p12340p10234q0n14d1m15u1_6_7 (join5 p12340p10234q0n14d1m15u2_6_7 (join5 p12340p10234q0n14d1m15u3_6_7 (join5 p12340p10234q0n14d1m15u4_6_7 (join5 p12340p10234q0n14d1m15u5_6_7_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u5_4 : value p12340 p10234 0 12 3 (.live [5, 4] 19) = 2729 := by
  refine node p12340 p10234 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6, 4] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7), (.live [10, 5] 7), (.live [11, 5] 7), (.live [12, 5] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_6 (join5 p12340p10234q0n13d2m7u1_6 (join5 p12340p10234q0n13d2m7u2_6 (join5 p12340p10234q0n13d2m7u3_6 (join5 p12340p10234q0n13d2m7u4_6 (join5 p12340p10234q0n13d2m7u5_6_4 (join5 p12340p10234q0n13d2m7u6_5 (join5 p12340p10234q0n13d2m7u7_5 (join5 p12340p10234q0n13d2m7u8_5 (join5 p12340p10234q0n13d2m7u9_5 (join5 p12340p10234q0n13d2m7u10_5 (join5 p12340p10234q0n13d2m7u11_5 (join5 p12340p10234q0n13d2m7u12_5 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_8 : value p12340 p10234 0 14 1 (.live [4, 5, 8] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_7 : value p12340 p10234 0 13 2 (.live [4, 7] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 8] 15), (.live [1, 5, 8] 15), (.live [2, 5, 8] 15), (.live [3, 5, 8] 15), (.live [4, 5, 8] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_8 (join5 p12340p10234q0n14d1m15u1_5_8 (join5 p12340p10234q0n14d1m15u2_5_8 (join5 p12340p10234q0n14d1m15u3_5_8 (join5 p12340p10234q0n14d1m15u4_5_8 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_8 : value p12340 p10234 0 14 1 (.live [4, 6, 8] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_8_4 : value p12340 p10234 0 14 1 (.live [5, 6, 8, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_7_4 : value p12340 p10234 0 13 2 (.live [5, 7, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 8] 15), (.live [1, 6, 8] 15), (.live [2, 6, 8] 15), (.live [3, 6, 8] 15), (.live [4, 6, 8] 15), (.live [5, 6, 8, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_8 (join5 p12340p10234q0n14d1m15u1_6_8 (join5 p12340p10234q0n14d1m15u2_6_8 (join5 p12340p10234q0n14d1m15u3_6_8 (join5 p12340p10234q0n14d1m15u4_6_8 (join5 p12340p10234q0n14d1m15u5_6_8_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_8 : value p12340 p10234 0 14 1 (.live [4, 7, 8] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_8_4 : value p12340 p10234 0 14 1 (.live [5, 7, 8, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_8_4 : value p12340 p10234 0 14 1 (.live [6, 7, 8, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_7_4 : value p12340 p10234 0 13 2 (.live [6, 7, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 8] 15), (.live [1, 7, 8] 15), (.live [2, 7, 8] 15), (.live [3, 7, 8] 15), (.live [4, 7, 8] 15), (.live [5, 7, 8, 4] 15), (.live [6, 7, 8, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_8 (join5 p12340p10234q0n14d1m15u1_7_8 (join5 p12340p10234q0n14d1m15u2_7_8 (join5 p12340p10234q0n14d1m15u3_7_8 (join5 p12340p10234q0n14d1m15u4_7_8 (join5 p12340p10234q0n14d1m15u5_7_8_4 (join5 p12340p10234q0n14d1m15u6_7_8_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u6_4 : value p12340 p10234 0 12 3 (.live [6, 4] 19) = 2726 := by
  refine node p12340 p10234 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7, 4] 7), (.live [6, 7, 4] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7), (.live [10, 6] 7), (.live [11, 6] 7), (.live [12, 6] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_7 (join5 p12340p10234q0n13d2m7u1_7 (join5 p12340p10234q0n13d2m7u2_7 (join5 p12340p10234q0n13d2m7u3_7 (join5 p12340p10234q0n13d2m7u4_7 (join5 p12340p10234q0n13d2m7u5_7_4 (join5 p12340p10234q0n13d2m7u6_7_4 (join5 p12340p10234q0n13d2m7u7_6 (join5 p12340p10234q0n13d2m7u8_6 (join5 p12340p10234q0n13d2m7u9_6 (join5 p12340p10234q0n13d2m7u10_6 (join5 p12340p10234q0n13d2m7u11_6 (join5 p12340p10234q0n13d2m7u12_6 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_9 : value p12340 p10234 0 14 1 (.live [4, 5, 9] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_8 : value p12340 p10234 0 13 2 (.live [4, 8] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 9] 15), (.live [1, 5, 9] 15), (.live [2, 5, 9] 15), (.live [3, 5, 9] 15), (.live [4, 5, 9] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_9 (join5 p12340p10234q0n14d1m15u1_5_9 (join5 p12340p10234q0n14d1m15u2_5_9 (join5 p12340p10234q0n14d1m15u3_5_9 (join5 p12340p10234q0n14d1m15u4_5_9 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_9 : value p12340 p10234 0 14 1 (.live [4, 6, 9] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_9_4 : value p12340 p10234 0 14 1 (.live [5, 6, 9, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_8_4 : value p12340 p10234 0 13 2 (.live [5, 8, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 9] 15), (.live [1, 6, 9] 15), (.live [2, 6, 9] 15), (.live [3, 6, 9] 15), (.live [4, 6, 9] 15), (.live [5, 6, 9, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_9 (join5 p12340p10234q0n14d1m15u1_6_9 (join5 p12340p10234q0n14d1m15u2_6_9 (join5 p12340p10234q0n14d1m15u3_6_9 (join5 p12340p10234q0n14d1m15u4_6_9 (join5 p12340p10234q0n14d1m15u5_6_9_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_9 : value p12340 p10234 0 14 1 (.live [4, 7, 9] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_9_4 : value p12340 p10234 0 14 1 (.live [5, 7, 9, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_9_4 : value p12340 p10234 0 14 1 (.live [6, 7, 9, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_8_4 : value p12340 p10234 0 13 2 (.live [6, 8, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 9] 15), (.live [1, 7, 9] 15), (.live [2, 7, 9] 15), (.live [3, 7, 9] 15), (.live [4, 7, 9] 15), (.live [5, 7, 9, 4] 15), (.live [6, 7, 9, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_9 (join5 p12340p10234q0n14d1m15u1_7_9 (join5 p12340p10234q0n14d1m15u2_7_9 (join5 p12340p10234q0n14d1m15u3_7_9 (join5 p12340p10234q0n14d1m15u4_7_9 (join5 p12340p10234q0n14d1m15u5_7_9_4 (join5 p12340p10234q0n14d1m15u6_7_9_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_8_9 : value p12340 p10234 0 14 1 (.live [4, 8, 9] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_8_9_4 : value p12340 p10234 0 14 1 (.live [5, 8, 9, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_8_9_4 : value p12340 p10234 0 14 1 (.live [6, 8, 9, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_8_9_4 : value p12340 p10234 0 14 1 (.live [7, 8, 9, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u7_8_4 : value p12340 p10234 0 13 2 (.live [7, 8, 4] 7) = 204 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 9] 15), (.live [1, 8, 9] 15), (.live [2, 8, 9] 15), (.live [3, 8, 9] 15), (.live [4, 8, 9] 15), (.live [5, 8, 9, 4] 15), (.live [6, 8, 9, 4] 15), (.live [7, 8, 9, 4] 15), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_8_9 (join5 p12340p10234q0n14d1m15u1_8_9 (join5 p12340p10234q0n14d1m15u2_8_9 (join5 p12340p10234q0n14d1m15u3_8_9 (join5 p12340p10234q0n14d1m15u4_8_9 (join5 p12340p10234q0n14d1m15u5_8_9_4 (join5 p12340p10234q0n14d1m15u6_8_9_4 (join5 p12340p10234q0n14d1m15u7_8_9_4 (join5 p12340p10234q0n14d1m15u8_7 (join5 p12340p10234q0n14d1m15u9_7 (join5 p12340p10234q0n14d1m15u10_7 (join5 p12340p10234q0n14d1m15u11_7 (join5 p12340p10234q0n14d1m15u12_7 (join5 p12340p10234q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u7_4 : value p12340 p10234 0 12 3 (.live [7, 4] 19) = 2720 := by
  refine node p12340 p10234 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8, 4] 7), (.live [6, 8, 4] 7), (.live [7, 8, 4] 7), (.live [8, 7] 7), (.live [9, 7] 7), (.live [10, 7] 7), (.live [11, 7] 7), (.live [12, 7] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_8 (join5 p12340p10234q0n13d2m7u1_8 (join5 p12340p10234q0n13d2m7u2_8 (join5 p12340p10234q0n13d2m7u3_8 (join5 p12340p10234q0n13d2m7u4_8 (join5 p12340p10234q0n13d2m7u5_8_4 (join5 p12340p10234q0n13d2m7u6_8_4 (join5 p12340p10234q0n13d2m7u7_8_4 (join5 p12340p10234q0n13d2m7u8_7 (join5 p12340p10234q0n13d2m7u9_7 (join5 p12340p10234q0n13d2m7u10_7 (join5 p12340p10234q0n13d2m7u11_7 (join5 p12340p10234q0n13d2m7u12_7 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_10 : value p12340 p10234 0 14 1 (.live [4, 5, 10] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_9 : value p12340 p10234 0 13 2 (.live [4, 9] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 10] 15), (.live [1, 5, 10] 15), (.live [2, 5, 10] 15), (.live [3, 5, 10] 15), (.live [4, 5, 10] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_10 (join5 p12340p10234q0n14d1m15u1_5_10 (join5 p12340p10234q0n14d1m15u2_5_10 (join5 p12340p10234q0n14d1m15u3_5_10 (join5 p12340p10234q0n14d1m15u4_5_10 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_10 : value p12340 p10234 0 14 1 (.live [4, 6, 10] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_10_4 : value p12340 p10234 0 14 1 (.live [5, 6, 10, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_9_4 : value p12340 p10234 0 13 2 (.live [5, 9, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 10] 15), (.live [1, 6, 10] 15), (.live [2, 6, 10] 15), (.live [3, 6, 10] 15), (.live [4, 6, 10] 15), (.live [5, 6, 10, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_10 (join5 p12340p10234q0n14d1m15u1_6_10 (join5 p12340p10234q0n14d1m15u2_6_10 (join5 p12340p10234q0n14d1m15u3_6_10 (join5 p12340p10234q0n14d1m15u4_6_10 (join5 p12340p10234q0n14d1m15u5_6_10_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_10 : value p12340 p10234 0 14 1 (.live [4, 7, 10] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_10_4 : value p12340 p10234 0 14 1 (.live [5, 7, 10, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_10_4 : value p12340 p10234 0 14 1 (.live [6, 7, 10, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_9_4 : value p12340 p10234 0 13 2 (.live [6, 9, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 10] 15), (.live [1, 7, 10] 15), (.live [2, 7, 10] 15), (.live [3, 7, 10] 15), (.live [4, 7, 10] 15), (.live [5, 7, 10, 4] 15), (.live [6, 7, 10, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_10 (join5 p12340p10234q0n14d1m15u1_7_10 (join5 p12340p10234q0n14d1m15u2_7_10 (join5 p12340p10234q0n14d1m15u3_7_10 (join5 p12340p10234q0n14d1m15u4_7_10 (join5 p12340p10234q0n14d1m15u5_7_10_4 (join5 p12340p10234q0n14d1m15u6_7_10_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_8_10 : value p12340 p10234 0 14 1 (.live [4, 8, 10] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_8_10_4 : value p12340 p10234 0 14 1 (.live [5, 8, 10, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_8_10_4 : value p12340 p10234 0 14 1 (.live [6, 8, 10, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_8_10_4 : value p12340 p10234 0 14 1 (.live [7, 8, 10, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u7_9_4 : value p12340 p10234 0 13 2 (.live [7, 9, 4] 7) = 204 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 10] 15), (.live [1, 8, 10] 15), (.live [2, 8, 10] 15), (.live [3, 8, 10] 15), (.live [4, 8, 10] 15), (.live [5, 8, 10, 4] 15), (.live [6, 8, 10, 4] 15), (.live [7, 8, 10, 4] 15), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_8_10 (join5 p12340p10234q0n14d1m15u1_8_10 (join5 p12340p10234q0n14d1m15u2_8_10 (join5 p12340p10234q0n14d1m15u3_8_10 (join5 p12340p10234q0n14d1m15u4_8_10 (join5 p12340p10234q0n14d1m15u5_8_10_4 (join5 p12340p10234q0n14d1m15u6_8_10_4 (join5 p12340p10234q0n14d1m15u7_8_10_4 (join5 p12340p10234q0n14d1m15u8_7 (join5 p12340p10234q0n14d1m15u9_7 (join5 p12340p10234q0n14d1m15u10_7 (join5 p12340p10234q0n14d1m15u11_7 (join5 p12340p10234q0n14d1m15u12_7 (join5 p12340p10234q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_9_10 : value p12340 p10234 0 14 1 (.live [4, 9, 10] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_9_10_4 : value p12340 p10234 0 14 1 (.live [5, 9, 10, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_9_10_4 : value p12340 p10234 0 14 1 (.live [6, 9, 10, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_9_10_4 : value p12340 p10234 0 14 1 (.live [7, 9, 10, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_9_10_4 : value p12340 p10234 0 14 1 (.live [8, 9, 10, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u8_9_4 : value p12340 p10234 0 13 2 (.live [8, 9, 4] 7) = 200 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 10] 15), (.live [1, 9, 10] 15), (.live [2, 9, 10] 15), (.live [3, 9, 10] 15), (.live [4, 9, 10] 15), (.live [5, 9, 10, 4] 15), (.live [6, 9, 10, 4] 15), (.live [7, 9, 10, 4] 15), (.live [8, 9, 10, 4] 15), (.live [9, 8] 15), (.live [10, 8] 15), (.live [11, 8] 15), (.live [12, 8] 15), (.live [13, 8] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_9_10 (join5 p12340p10234q0n14d1m15u1_9_10 (join5 p12340p10234q0n14d1m15u2_9_10 (join5 p12340p10234q0n14d1m15u3_9_10 (join5 p12340p10234q0n14d1m15u4_9_10 (join5 p12340p10234q0n14d1m15u5_9_10_4 (join5 p12340p10234q0n14d1m15u6_9_10_4 (join5 p12340p10234q0n14d1m15u7_9_10_4 (join5 p12340p10234q0n14d1m15u8_9_10_4 (join5 p12340p10234q0n14d1m15u9_8 (join5 p12340p10234q0n14d1m15u10_8 (join5 p12340p10234q0n14d1m15u11_8 (join5 p12340p10234q0n14d1m15u12_8 (join5 p12340p10234q0n14d1m15u13_8 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u8_4 : value p12340 p10234 0 12 3 (.live [8, 4] 19) = 2710 := by
  refine node p12340 p10234 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9, 4] 7), (.live [6, 9, 4] 7), (.live [7, 9, 4] 7), (.live [8, 9, 4] 7), (.live [9, 8] 7), (.live [10, 8] 7), (.live [11, 8] 7), (.live [12, 8] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_9 (join5 p12340p10234q0n13d2m7u1_9 (join5 p12340p10234q0n13d2m7u2_9 (join5 p12340p10234q0n13d2m7u3_9 (join5 p12340p10234q0n13d2m7u4_9 (join5 p12340p10234q0n13d2m7u5_9_4 (join5 p12340p10234q0n13d2m7u6_9_4 (join5 p12340p10234q0n13d2m7u7_9_4 (join5 p12340p10234q0n13d2m7u8_9_4 (join5 p12340p10234q0n13d2m7u9_8 (join5 p12340p10234q0n13d2m7u10_8 (join5 p12340p10234q0n13d2m7u11_8 (join5 p12340p10234q0n13d2m7u12_8 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_11 : value p12340 p10234 0 14 1 (.live [4, 5, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_10 : value p12340 p10234 0 13 2 (.live [4, 10] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 11] 15), (.live [1, 5, 11] 15), (.live [2, 5, 11] 15), (.live [3, 5, 11] 15), (.live [4, 5, 11] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_11 (join5 p12340p10234q0n14d1m15u1_5_11 (join5 p12340p10234q0n14d1m15u2_5_11 (join5 p12340p10234q0n14d1m15u3_5_11 (join5 p12340p10234q0n14d1m15u4_5_11 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_11 : value p12340 p10234 0 14 1 (.live [4, 6, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_11_4 : value p12340 p10234 0 14 1 (.live [5, 6, 11, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_10_4 : value p12340 p10234 0 13 2 (.live [5, 10, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 11] 15), (.live [1, 6, 11] 15), (.live [2, 6, 11] 15), (.live [3, 6, 11] 15), (.live [4, 6, 11] 15), (.live [5, 6, 11, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_11 (join5 p12340p10234q0n14d1m15u1_6_11 (join5 p12340p10234q0n14d1m15u2_6_11 (join5 p12340p10234q0n14d1m15u3_6_11 (join5 p12340p10234q0n14d1m15u4_6_11 (join5 p12340p10234q0n14d1m15u5_6_11_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_11 : value p12340 p10234 0 14 1 (.live [4, 7, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_11_4 : value p12340 p10234 0 14 1 (.live [5, 7, 11, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_11_4 : value p12340 p10234 0 14 1 (.live [6, 7, 11, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_10_4 : value p12340 p10234 0 13 2 (.live [6, 10, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 11] 15), (.live [1, 7, 11] 15), (.live [2, 7, 11] 15), (.live [3, 7, 11] 15), (.live [4, 7, 11] 15), (.live [5, 7, 11, 4] 15), (.live [6, 7, 11, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_11 (join5 p12340p10234q0n14d1m15u1_7_11 (join5 p12340p10234q0n14d1m15u2_7_11 (join5 p12340p10234q0n14d1m15u3_7_11 (join5 p12340p10234q0n14d1m15u4_7_11 (join5 p12340p10234q0n14d1m15u5_7_11_4 (join5 p12340p10234q0n14d1m15u6_7_11_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_8_11 : value p12340 p10234 0 14 1 (.live [4, 8, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_8_11_4 : value p12340 p10234 0 14 1 (.live [5, 8, 11, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_8_11_4 : value p12340 p10234 0 14 1 (.live [6, 8, 11, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_8_11_4 : value p12340 p10234 0 14 1 (.live [7, 8, 11, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u7_10_4 : value p12340 p10234 0 13 2 (.live [7, 10, 4] 7) = 204 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 11] 15), (.live [1, 8, 11] 15), (.live [2, 8, 11] 15), (.live [3, 8, 11] 15), (.live [4, 8, 11] 15), (.live [5, 8, 11, 4] 15), (.live [6, 8, 11, 4] 15), (.live [7, 8, 11, 4] 15), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_8_11 (join5 p12340p10234q0n14d1m15u1_8_11 (join5 p12340p10234q0n14d1m15u2_8_11 (join5 p12340p10234q0n14d1m15u3_8_11 (join5 p12340p10234q0n14d1m15u4_8_11 (join5 p12340p10234q0n14d1m15u5_8_11_4 (join5 p12340p10234q0n14d1m15u6_8_11_4 (join5 p12340p10234q0n14d1m15u7_8_11_4 (join5 p12340p10234q0n14d1m15u8_7 (join5 p12340p10234q0n14d1m15u9_7 (join5 p12340p10234q0n14d1m15u10_7 (join5 p12340p10234q0n14d1m15u11_7 (join5 p12340p10234q0n14d1m15u12_7 (join5 p12340p10234q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_9_11 : value p12340 p10234 0 14 1 (.live [4, 9, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_9_11_4 : value p12340 p10234 0 14 1 (.live [5, 9, 11, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_9_11_4 : value p12340 p10234 0 14 1 (.live [6, 9, 11, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_9_11_4 : value p12340 p10234 0 14 1 (.live [7, 9, 11, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_9_11_4 : value p12340 p10234 0 14 1 (.live [8, 9, 11, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u8_10_4 : value p12340 p10234 0 13 2 (.live [8, 10, 4] 7) = 200 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 11] 15), (.live [1, 9, 11] 15), (.live [2, 9, 11] 15), (.live [3, 9, 11] 15), (.live [4, 9, 11] 15), (.live [5, 9, 11, 4] 15), (.live [6, 9, 11, 4] 15), (.live [7, 9, 11, 4] 15), (.live [8, 9, 11, 4] 15), (.live [9, 8] 15), (.live [10, 8] 15), (.live [11, 8] 15), (.live [12, 8] 15), (.live [13, 8] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_9_11 (join5 p12340p10234q0n14d1m15u1_9_11 (join5 p12340p10234q0n14d1m15u2_9_11 (join5 p12340p10234q0n14d1m15u3_9_11 (join5 p12340p10234q0n14d1m15u4_9_11 (join5 p12340p10234q0n14d1m15u5_9_11_4 (join5 p12340p10234q0n14d1m15u6_9_11_4 (join5 p12340p10234q0n14d1m15u7_9_11_4 (join5 p12340p10234q0n14d1m15u8_9_11_4 (join5 p12340p10234q0n14d1m15u9_8 (join5 p12340p10234q0n14d1m15u10_8 (join5 p12340p10234q0n14d1m15u11_8 (join5 p12340p10234q0n14d1m15u12_8 (join5 p12340p10234q0n14d1m15u13_8 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_10_11 : value p12340 p10234 0 14 1 (.live [4, 10, 11] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_10_11_4 : value p12340 p10234 0 14 1 (.live [5, 10, 11, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_10_11_4 : value p12340 p10234 0 14 1 (.live [6, 10, 11, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_10_11_4 : value p12340 p10234 0 14 1 (.live [7, 10, 11, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_10_11_4 : value p12340 p10234 0 14 1 (.live [8, 10, 11, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u9_10_11_4 : value p12340 p10234 0 14 1 (.live [9, 10, 11, 4] 15) = 10 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u9_10_4 : value p12340 p10234 0 13 2 (.live [9, 10, 4] 7) = 195 := by
  refine node p12340 p10234 (states := [(.live [0, 10, 11] 15), (.live [1, 10, 11] 15), (.live [2, 10, 11] 15), (.live [3, 10, 11] 15), (.live [4, 10, 11] 15), (.live [5, 10, 11, 4] 15), (.live [6, 10, 11, 4] 15), (.live [7, 10, 11, 4] 15), (.live [8, 10, 11, 4] 15), (.live [9, 10, 11, 4] 15), (.live [10, 9] 15), (.live [11, 9] 15), (.live [12, 9] 15), (.live [13, 9] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_10_11 (join5 p12340p10234q0n14d1m15u1_10_11 (join5 p12340p10234q0n14d1m15u2_10_11 (join5 p12340p10234q0n14d1m15u3_10_11 (join5 p12340p10234q0n14d1m15u4_10_11 (join5 p12340p10234q0n14d1m15u5_10_11_4 (join5 p12340p10234q0n14d1m15u6_10_11_4 (join5 p12340p10234q0n14d1m15u7_10_11_4 (join5 p12340p10234q0n14d1m15u8_10_11_4 (join5 p12340p10234q0n14d1m15u9_10_11_4 (join5 p12340p10234q0n14d1m15u10_9 (join5 p12340p10234q0n14d1m15u11_9 (join5 p12340p10234q0n14d1m15u12_9 (join5 p12340p10234q0n14d1m15u13_9 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u9_4 : value p12340 p10234 0 12 3 (.live [9, 4] 19) = 2695 := by
  refine node p12340 p10234 (states := [(.live [0, 10] 7), (.live [1, 10] 7), (.live [2, 10] 7), (.live [3, 10] 7), (.live [4, 10] 7), (.live [5, 10, 4] 7), (.live [6, 10, 4] 7), (.live [7, 10, 4] 7), (.live [8, 10, 4] 7), (.live [9, 10, 4] 7), (.live [10, 9] 7), (.live [11, 9] 7), (.live [12, 9] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_10 (join5 p12340p10234q0n13d2m7u1_10 (join5 p12340p10234q0n13d2m7u2_10 (join5 p12340p10234q0n13d2m7u3_10 (join5 p12340p10234q0n13d2m7u4_10 (join5 p12340p10234q0n13d2m7u5_10_4 (join5 p12340p10234q0n13d2m7u6_10_4 (join5 p12340p10234q0n13d2m7u7_10_4 (join5 p12340p10234q0n13d2m7u8_10_4 (join5 p12340p10234q0n13d2m7u9_10_4 (join5 p12340p10234q0n13d2m7u10_9 (join5 p12340p10234q0n13d2m7u11_9 (join5 p12340p10234q0n13d2m7u12_9 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_12 : value p12340 p10234 0 14 1 (.live [4, 5, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_11 : value p12340 p10234 0 13 2 (.live [4, 11] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 12] 15), (.live [1, 5, 12] 15), (.live [2, 5, 12] 15), (.live [3, 5, 12] 15), (.live [4, 5, 12] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_12 (join5 p12340p10234q0n14d1m15u1_5_12 (join5 p12340p10234q0n14d1m15u2_5_12 (join5 p12340p10234q0n14d1m15u3_5_12 (join5 p12340p10234q0n14d1m15u4_5_12 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_12 : value p12340 p10234 0 14 1 (.live [4, 6, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_12_4 : value p12340 p10234 0 14 1 (.live [5, 6, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_11_4 : value p12340 p10234 0 13 2 (.live [5, 11, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 12] 15), (.live [1, 6, 12] 15), (.live [2, 6, 12] 15), (.live [3, 6, 12] 15), (.live [4, 6, 12] 15), (.live [5, 6, 12, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_12 (join5 p12340p10234q0n14d1m15u1_6_12 (join5 p12340p10234q0n14d1m15u2_6_12 (join5 p12340p10234q0n14d1m15u3_6_12 (join5 p12340p10234q0n14d1m15u4_6_12 (join5 p12340p10234q0n14d1m15u5_6_12_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_12 : value p12340 p10234 0 14 1 (.live [4, 7, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_12_4 : value p12340 p10234 0 14 1 (.live [5, 7, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_12_4 : value p12340 p10234 0 14 1 (.live [6, 7, 12, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_11_4 : value p12340 p10234 0 13 2 (.live [6, 11, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 12] 15), (.live [1, 7, 12] 15), (.live [2, 7, 12] 15), (.live [3, 7, 12] 15), (.live [4, 7, 12] 15), (.live [5, 7, 12, 4] 15), (.live [6, 7, 12, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_12 (join5 p12340p10234q0n14d1m15u1_7_12 (join5 p12340p10234q0n14d1m15u2_7_12 (join5 p12340p10234q0n14d1m15u3_7_12 (join5 p12340p10234q0n14d1m15u4_7_12 (join5 p12340p10234q0n14d1m15u5_7_12_4 (join5 p12340p10234q0n14d1m15u6_7_12_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_8_12 : value p12340 p10234 0 14 1 (.live [4, 8, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_8_12_4 : value p12340 p10234 0 14 1 (.live [5, 8, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_8_12_4 : value p12340 p10234 0 14 1 (.live [6, 8, 12, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_8_12_4 : value p12340 p10234 0 14 1 (.live [7, 8, 12, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u7_11_4 : value p12340 p10234 0 13 2 (.live [7, 11, 4] 7) = 204 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 12] 15), (.live [1, 8, 12] 15), (.live [2, 8, 12] 15), (.live [3, 8, 12] 15), (.live [4, 8, 12] 15), (.live [5, 8, 12, 4] 15), (.live [6, 8, 12, 4] 15), (.live [7, 8, 12, 4] 15), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_8_12 (join5 p12340p10234q0n14d1m15u1_8_12 (join5 p12340p10234q0n14d1m15u2_8_12 (join5 p12340p10234q0n14d1m15u3_8_12 (join5 p12340p10234q0n14d1m15u4_8_12 (join5 p12340p10234q0n14d1m15u5_8_12_4 (join5 p12340p10234q0n14d1m15u6_8_12_4 (join5 p12340p10234q0n14d1m15u7_8_12_4 (join5 p12340p10234q0n14d1m15u8_7 (join5 p12340p10234q0n14d1m15u9_7 (join5 p12340p10234q0n14d1m15u10_7 (join5 p12340p10234q0n14d1m15u11_7 (join5 p12340p10234q0n14d1m15u12_7 (join5 p12340p10234q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_9_12 : value p12340 p10234 0 14 1 (.live [4, 9, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_9_12_4 : value p12340 p10234 0 14 1 (.live [5, 9, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_9_12_4 : value p12340 p10234 0 14 1 (.live [6, 9, 12, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_9_12_4 : value p12340 p10234 0 14 1 (.live [7, 9, 12, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_9_12_4 : value p12340 p10234 0 14 1 (.live [8, 9, 12, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u8_11_4 : value p12340 p10234 0 13 2 (.live [8, 11, 4] 7) = 200 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 12] 15), (.live [1, 9, 12] 15), (.live [2, 9, 12] 15), (.live [3, 9, 12] 15), (.live [4, 9, 12] 15), (.live [5, 9, 12, 4] 15), (.live [6, 9, 12, 4] 15), (.live [7, 9, 12, 4] 15), (.live [8, 9, 12, 4] 15), (.live [9, 8] 15), (.live [10, 8] 15), (.live [11, 8] 15), (.live [12, 8] 15), (.live [13, 8] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_9_12 (join5 p12340p10234q0n14d1m15u1_9_12 (join5 p12340p10234q0n14d1m15u2_9_12 (join5 p12340p10234q0n14d1m15u3_9_12 (join5 p12340p10234q0n14d1m15u4_9_12 (join5 p12340p10234q0n14d1m15u5_9_12_4 (join5 p12340p10234q0n14d1m15u6_9_12_4 (join5 p12340p10234q0n14d1m15u7_9_12_4 (join5 p12340p10234q0n14d1m15u8_9_12_4 (join5 p12340p10234q0n14d1m15u9_8 (join5 p12340p10234q0n14d1m15u10_8 (join5 p12340p10234q0n14d1m15u11_8 (join5 p12340p10234q0n14d1m15u12_8 (join5 p12340p10234q0n14d1m15u13_8 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_10_12 : value p12340 p10234 0 14 1 (.live [4, 10, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_10_12_4 : value p12340 p10234 0 14 1 (.live [5, 10, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_10_12_4 : value p12340 p10234 0 14 1 (.live [6, 10, 12, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_10_12_4 : value p12340 p10234 0 14 1 (.live [7, 10, 12, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_10_12_4 : value p12340 p10234 0 14 1 (.live [8, 10, 12, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u9_10_12_4 : value p12340 p10234 0 14 1 (.live [9, 10, 12, 4] 15) = 10 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u9_11_4 : value p12340 p10234 0 13 2 (.live [9, 11, 4] 7) = 195 := by
  refine node p12340 p10234 (states := [(.live [0, 10, 12] 15), (.live [1, 10, 12] 15), (.live [2, 10, 12] 15), (.live [3, 10, 12] 15), (.live [4, 10, 12] 15), (.live [5, 10, 12, 4] 15), (.live [6, 10, 12, 4] 15), (.live [7, 10, 12, 4] 15), (.live [8, 10, 12, 4] 15), (.live [9, 10, 12, 4] 15), (.live [10, 9] 15), (.live [11, 9] 15), (.live [12, 9] 15), (.live [13, 9] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_10_12 (join5 p12340p10234q0n14d1m15u1_10_12 (join5 p12340p10234q0n14d1m15u2_10_12 (join5 p12340p10234q0n14d1m15u3_10_12 (join5 p12340p10234q0n14d1m15u4_10_12 (join5 p12340p10234q0n14d1m15u5_10_12_4 (join5 p12340p10234q0n14d1m15u6_10_12_4 (join5 p12340p10234q0n14d1m15u7_10_12_4 (join5 p12340p10234q0n14d1m15u8_10_12_4 (join5 p12340p10234q0n14d1m15u9_10_12_4 (join5 p12340p10234q0n14d1m15u10_9 (join5 p12340p10234q0n14d1m15u11_9 (join5 p12340p10234q0n14d1m15u12_9 (join5 p12340p10234q0n14d1m15u13_9 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_11_12 : value p12340 p10234 0 14 1 (.live [4, 11, 12] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_11_12_4 : value p12340 p10234 0 14 1 (.live [5, 11, 12, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_11_12_4 : value p12340 p10234 0 14 1 (.live [6, 11, 12, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_11_12_4 : value p12340 p10234 0 14 1 (.live [7, 11, 12, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_11_12_4 : value p12340 p10234 0 14 1 (.live [8, 11, 12, 4] 15) = 11 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u9_11_12_4 : value p12340 p10234 0 14 1 (.live [9, 11, 12, 4] 15) = 10 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u10_11_12_4 : value p12340 p10234 0 14 1 (.live [10, 11, 12, 4] 15) = 9 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u10_11_4 : value p12340 p10234 0 13 2 (.live [10, 11, 4] 7) = 189 := by
  refine node p12340 p10234 (states := [(.live [0, 11, 12] 15), (.live [1, 11, 12] 15), (.live [2, 11, 12] 15), (.live [3, 11, 12] 15), (.live [4, 11, 12] 15), (.live [5, 11, 12, 4] 15), (.live [6, 11, 12, 4] 15), (.live [7, 11, 12, 4] 15), (.live [8, 11, 12, 4] 15), (.live [9, 11, 12, 4] 15), (.live [10, 11, 12, 4] 15), (.live [11, 10] 15), (.live [12, 10] 15), (.live [13, 10] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_11_12 (join5 p12340p10234q0n14d1m15u1_11_12 (join5 p12340p10234q0n14d1m15u2_11_12 (join5 p12340p10234q0n14d1m15u3_11_12 (join5 p12340p10234q0n14d1m15u4_11_12 (join5 p12340p10234q0n14d1m15u5_11_12_4 (join5 p12340p10234q0n14d1m15u6_11_12_4 (join5 p12340p10234q0n14d1m15u7_11_12_4 (join5 p12340p10234q0n14d1m15u8_11_12_4 (join5 p12340p10234q0n14d1m15u9_11_12_4 (join5 p12340p10234q0n14d1m15u10_11_12_4 (join5 p12340p10234q0n14d1m15u11_10 (join5 p12340p10234q0n14d1m15u12_10 (join5 p12340p10234q0n14d1m15u13_10 doneSum5))))))))))))))
theorem p12340p10234q0n12d3m19u10_4 : value p12340 p10234 0 12 3 (.live [10, 4] 19) = 2674 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 7), (.live [1, 11] 7), (.live [2, 11] 7), (.live [3, 11] 7), (.live [4, 11] 7), (.live [5, 11, 4] 7), (.live [6, 11, 4] 7), (.live [7, 11, 4] 7), (.live [8, 11, 4] 7), (.live [9, 11, 4] 7), (.live [10, 11, 4] 7), (.live [11, 10] 7), (.live [12, 10] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m7u0_11 (join5 p12340p10234q0n13d2m7u1_11 (join5 p12340p10234q0n13d2m7u2_11 (join5 p12340p10234q0n13d2m7u3_11 (join5 p12340p10234q0n13d2m7u4_11 (join5 p12340p10234q0n13d2m7u5_11_4 (join5 p12340p10234q0n13d2m7u6_11_4 (join5 p12340p10234q0n13d2m7u7_11_4 (join5 p12340p10234q0n13d2m7u8_11_4 (join5 p12340p10234q0n13d2m7u9_11_4 (join5 p12340p10234q0n13d2m7u10_11_4 (join5 p12340p10234q0n13d2m7u11_10 (join5 p12340p10234q0n13d2m7u12_10 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m15u4_5_13 : value p12340 p10234 0 14 1 (.live [4, 5, 13] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u4_12 : value p12340 p10234 0 13 2 (.live [4, 12] 7) = 210 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 13] 15), (.live [1, 5, 13] 15), (.live [2, 5, 13] 15), (.live [3, 5, 13] 15), (.live [4, 5, 13] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15), (.live [13, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_5_13 (join5 p12340p10234q0n14d1m15u1_5_13 (join5 p12340p10234q0n14d1m15u2_5_13 (join5 p12340p10234q0n14d1m15u3_5_13 (join5 p12340p10234q0n14d1m15u4_5_13 (join5 p12340p10234q0n14d1m15u5_4 (join5 p12340p10234q0n14d1m15u6_4 (join5 p12340p10234q0n14d1m15u7_4 (join5 p12340p10234q0n14d1m15u8_4 (join5 p12340p10234q0n14d1m15u9_4 (join5 p12340p10234q0n14d1m15u10_4 (join5 p12340p10234q0n14d1m15u11_4 (join5 p12340p10234q0n14d1m15u12_4 (join5 p12340p10234q0n14d1m15u13_4 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_6_13 : value p12340 p10234 0 14 1 (.live [4, 6, 13] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_6_13_4 : value p12340 p10234 0 14 1 (.live [5, 6, 13, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u5_12_4 : value p12340 p10234 0 13 2 (.live [5, 12, 4] 7) = 209 := by
  refine node p12340 p10234 (states := [(.live [0, 6, 13] 15), (.live [1, 6, 13] 15), (.live [2, 6, 13] 15), (.live [3, 6, 13] 15), (.live [4, 6, 13] 15), (.live [5, 6, 13, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15), (.live [8, 5] 15), (.live [9, 5] 15), (.live [10, 5] 15), (.live [11, 5] 15), (.live [12, 5] 15), (.live [13, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_6_13 (join5 p12340p10234q0n14d1m15u1_6_13 (join5 p12340p10234q0n14d1m15u2_6_13 (join5 p12340p10234q0n14d1m15u3_6_13 (join5 p12340p10234q0n14d1m15u4_6_13 (join5 p12340p10234q0n14d1m15u5_6_13_4 (join5 p12340p10234q0n14d1m15u6_5 (join5 p12340p10234q0n14d1m15u7_5 (join5 p12340p10234q0n14d1m15u8_5 (join5 p12340p10234q0n14d1m15u9_5 (join5 p12340p10234q0n14d1m15u10_5 (join5 p12340p10234q0n14d1m15u11_5 (join5 p12340p10234q0n14d1m15u12_5 (join5 p12340p10234q0n14d1m15u13_5 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_7_13 : value p12340 p10234 0 14 1 (.live [4, 7, 13] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_7_13_4 : value p12340 p10234 0 14 1 (.live [5, 7, 13, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_7_13_4 : value p12340 p10234 0 14 1 (.live [6, 7, 13, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u6_12_4 : value p12340 p10234 0 13 2 (.live [6, 12, 4] 7) = 207 := by
  refine node p12340 p10234 (states := [(.live [0, 7, 13] 15), (.live [1, 7, 13] 15), (.live [2, 7, 13] 15), (.live [3, 7, 13] 15), (.live [4, 7, 13] 15), (.live [5, 7, 13, 4] 15), (.live [6, 7, 13, 4] 15), (.live [7, 6] 15), (.live [8, 6] 15), (.live [9, 6] 15), (.live [10, 6] 15), (.live [11, 6] 15), (.live [12, 6] 15), (.live [13, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_7_13 (join5 p12340p10234q0n14d1m15u1_7_13 (join5 p12340p10234q0n14d1m15u2_7_13 (join5 p12340p10234q0n14d1m15u3_7_13 (join5 p12340p10234q0n14d1m15u4_7_13 (join5 p12340p10234q0n14d1m15u5_7_13_4 (join5 p12340p10234q0n14d1m15u6_7_13_4 (join5 p12340p10234q0n14d1m15u7_6 (join5 p12340p10234q0n14d1m15u8_6 (join5 p12340p10234q0n14d1m15u9_6 (join5 p12340p10234q0n14d1m15u10_6 (join5 p12340p10234q0n14d1m15u11_6 (join5 p12340p10234q0n14d1m15u12_6 (join5 p12340p10234q0n14d1m15u13_6 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_8_13 : value p12340 p10234 0 14 1 (.live [4, 8, 13] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_8_13_4 : value p12340 p10234 0 14 1 (.live [5, 8, 13, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_8_13_4 : value p12340 p10234 0 14 1 (.live [6, 8, 13, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_8_13_4 : value p12340 p10234 0 14 1 (.live [7, 8, 13, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n13d2m7u7_12_4 : value p12340 p10234 0 13 2 (.live [7, 12, 4] 7) = 204 := by
  refine node p12340 p10234 (states := [(.live [0, 8, 13] 15), (.live [1, 8, 13] 15), (.live [2, 8, 13] 15), (.live [3, 8, 13] 15), (.live [4, 8, 13] 15), (.live [5, 8, 13, 4] 15), (.live [6, 8, 13, 4] 15), (.live [7, 8, 13, 4] 15), (.live [8, 7] 15), (.live [9, 7] 15), (.live [10, 7] 15), (.live [11, 7] 15), (.live [12, 7] 15), (.live [13, 7] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n14d1m15u0_8_13 (join5 p12340p10234q0n14d1m15u1_8_13 (join5 p12340p10234q0n14d1m15u2_8_13 (join5 p12340p10234q0n14d1m15u3_8_13 (join5 p12340p10234q0n14d1m15u4_8_13 (join5 p12340p10234q0n14d1m15u5_8_13_4 (join5 p12340p10234q0n14d1m15u6_8_13_4 (join5 p12340p10234q0n14d1m15u7_8_13_4 (join5 p12340p10234q0n14d1m15u8_7 (join5 p12340p10234q0n14d1m15u9_7 (join5 p12340p10234q0n14d1m15u10_7 (join5 p12340p10234q0n14d1m15u11_7 (join5 p12340p10234q0n14d1m15u12_7 (join5 p12340p10234q0n14d1m15u13_7 doneSum5))))))))))))))
theorem p12340p10234q0n14d1m15u4_9_13 : value p12340 p10234 0 14 1 (.live [4, 9, 13] 15) = 15 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u5_9_13_4 : value p12340 p10234 0 14 1 (.live [5, 9, 13, 4] 15) = 14 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u6_9_13_4 : value p12340 p10234 0 14 1 (.live [6, 9, 13, 4] 15) = 13 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u7_9_13_4 : value p12340 p10234 0 14 1 (.live [7, 9, 13, 4] 15) = 12 := by
  decide +kernel
theorem p12340p10234q0n14d1m15u8_9_13_4 : value p12340 p10234 0 14 1 (.live [8, 9, 13, 4] 15) = 11 := by
  decide +kernel
end Races.Cert
