import Races30.History12340Part37
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p10234q0n13d2m15u7_9_12_1 : value p12340 p10234 0 13 2 (.live [7, 9, 12, 1] 15) = 120 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 8, 10, 13] 30), (.live [3, 8, 10, 13] 30), (.live [4, 8, 10, 13] 30), (.live [5, 8, 10, 13] 30), (.live [6, 8, 10, 13] 30), (.live [7, 8, 10, 13] 30), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_8_10_13 (join5 p12340p10234q0n14d1m30u3_8_10_13 (join5 p12340p10234q0n14d1m30u4_8_10_13 (join5 p12340p10234q0n14d1m30u5_8_10_13 (join5 p12340p10234q0n14d1m30u6_8_10_13 (join5 p12340p10234q0n14d1m30u7_8_10_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_9_10_13 : value p12340 p10234 0 14 1 (.live [2, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_9_10_13 : value p12340 p10234 0 14 1 (.live [3, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_9_10_13 : value p12340 p10234 0 14 1 (.live [4, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_9_10_13 : value p12340 p10234 0 14 1 (.live [5, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_9_10_13 : value p12340 p10234 0 14 1 (.live [6, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_9_10_13 : value p12340 p10234 0 14 1 (.live [7, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_9_10_13 : value p12340 p10234 0 14 1 (.live [8, 9, 10, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 9, 10, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u8_9_12_1 : value p12340 p10234 0 13 2 (.live [8, 9, 12, 1] 15) = 105 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 9, 10, 13] 30), (.live [3, 9, 10, 13] 30), (.live [4, 9, 10, 13] 30), (.live [5, 9, 10, 13] 30), (.live [6, 9, 10, 13] 30), (.live [7, 9, 10, 13] 30), (.live [8, 9, 10, 13] 30), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_9_10_13 (join5 p12340p10234q0n14d1m30u3_9_10_13 (join5 p12340p10234q0n14d1m30u4_9_10_13 (join5 p12340p10234q0n14d1m30u5_9_10_13 (join5 p12340p10234q0n14d1m30u6_9_10_13 (join5 p12340p10234q0n14d1m30u7_9_10_13 (join5 p12340p10234q0n14d1m30u8_9_10_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u8_11_1 : value p12340 p10234 0 12 3 (.live [8, 11, 1] 7) = 2310 := by
  refine node p12340 p10234 (states := [(.live [0, 9, 12] 15), (.live [1, 9, 12] 15), (.live [2, 9, 12, 1] 15), (.live [3, 9, 12, 1] 15), (.live [4, 9, 12, 1] 15), (.live [5, 9, 12, 1] 15), (.live [6, 9, 12, 1] 15), (.live [7, 9, 12, 1] 15), (.live [8, 9, 12, 1] 15), (.live [9, 8] 15), (.live [10, 8] 15), (.live [11, 8] 15), (.live [12, 8] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_9_12 (join5 p12340p10234q0n13d2m15u1_9_12 (join5 p12340p10234q0n13d2m15u2_9_12_1 (join5 p12340p10234q0n13d2m15u3_9_12_1 (join5 p12340p10234q0n13d2m15u4_9_12_1 (join5 p12340p10234q0n13d2m15u5_9_12_1 (join5 p12340p10234q0n13d2m15u6_9_12_1 (join5 p12340p10234q0n13d2m15u7_9_12_1 (join5 p12340p10234q0n13d2m15u8_9_12_1 (join5 p12340p10234q0n13d2m15u9_8 (join5 p12340p10234q0n13d2m15u10_8 (join5 p12340p10234q0n13d2m15u11_8 (join5 p12340p10234q0n13d2m15u12_8 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u0_10_12 : value p12340 p10234 0 13 2 (.live [0, 10, 12] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u1_10_12 : value p12340 p10234 0 13 2 (.live [1, 10, 12] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_3_11_13 : value p12340 p10234 0 14 1 (.live [2, 3, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 3, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u2_10_12_1 : value p12340 p10234 0 13 2 (.live [2, 10, 12, 1] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 3, 11, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_3_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_4_11_13 : value p12340 p10234 0 14 1 (.live [2, 4, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 4, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_4_11_13 : value p12340 p10234 0 14 1 (.live [3, 4, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 4, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u3_10_12_1 : value p12340 p10234 0 13 2 (.live [3, 10, 12, 1] 15) = 180 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 4, 11, 13] 30), (.live [3, 4, 11, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_4_11_13 (join5 p12340p10234q0n14d1m30u3_4_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_5_11_13 : value p12340 p10234 0 14 1 (.live [2, 5, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 5, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_5_11_13 : value p12340 p10234 0 14 1 (.live [3, 5, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 5, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_5_11_13 : value p12340 p10234 0 14 1 (.live [4, 5, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 5, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u4_10_12_1 : value p12340 p10234 0 13 2 (.live [4, 10, 12, 1] 15) = 165 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 5, 11, 13] 30), (.live [3, 5, 11, 13] 30), (.live [4, 5, 11, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_5_11_13 (join5 p12340p10234q0n14d1m30u3_5_11_13 (join5 p12340p10234q0n14d1m30u4_5_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_6_11_13 : value p12340 p10234 0 14 1 (.live [2, 6, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 6, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_6_11_13 : value p12340 p10234 0 14 1 (.live [3, 6, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 6, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_6_11_13 : value p12340 p10234 0 14 1 (.live [4, 6, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 6, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_6_11_13 : value p12340 p10234 0 14 1 (.live [5, 6, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 6, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u5_10_12_1 : value p12340 p10234 0 13 2 (.live [5, 10, 12, 1] 15) = 150 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 6, 11, 13] 30), (.live [3, 6, 11, 13] 30), (.live [4, 6, 11, 13] 30), (.live [5, 6, 11, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_6_11_13 (join5 p12340p10234q0n14d1m30u3_6_11_13 (join5 p12340p10234q0n14d1m30u4_6_11_13 (join5 p12340p10234q0n14d1m30u5_6_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_7_11_13 : value p12340 p10234 0 14 1 (.live [2, 7, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 7, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_7_11_13 : value p12340 p10234 0 14 1 (.live [3, 7, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 7, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_7_11_13 : value p12340 p10234 0 14 1 (.live [4, 7, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 7, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_7_11_13 : value p12340 p10234 0 14 1 (.live [5, 7, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 7, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_7_11_13 : value p12340 p10234 0 14 1 (.live [6, 7, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 7, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u6_10_12_1 : value p12340 p10234 0 13 2 (.live [6, 10, 12, 1] 15) = 135 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 7, 11, 13] 30), (.live [3, 7, 11, 13] 30), (.live [4, 7, 11, 13] 30), (.live [5, 7, 11, 13] 30), (.live [6, 7, 11, 13] 30), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_7_11_13 (join5 p12340p10234q0n14d1m30u3_7_11_13 (join5 p12340p10234q0n14d1m30u4_7_11_13 (join5 p12340p10234q0n14d1m30u5_7_11_13 (join5 p12340p10234q0n14d1m30u6_7_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_8_11_13 : value p12340 p10234 0 14 1 (.live [2, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_8_11_13 : value p12340 p10234 0 14 1 (.live [3, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_8_11_13 : value p12340 p10234 0 14 1 (.live [4, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_8_11_13 : value p12340 p10234 0 14 1 (.live [5, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_8_11_13 : value p12340 p10234 0 14 1 (.live [6, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_8_11_13 : value p12340 p10234 0 14 1 (.live [7, 8, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 8, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u7_10_12_1 : value p12340 p10234 0 13 2 (.live [7, 10, 12, 1] 15) = 120 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 8, 11, 13] 30), (.live [3, 8, 11, 13] 30), (.live [4, 8, 11, 13] 30), (.live [5, 8, 11, 13] 30), (.live [6, 8, 11, 13] 30), (.live [7, 8, 11, 13] 30), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_8_11_13 (join5 p12340p10234q0n14d1m30u3_8_11_13 (join5 p12340p10234q0n14d1m30u4_8_11_13 (join5 p12340p10234q0n14d1m30u5_8_11_13 (join5 p12340p10234q0n14d1m30u6_8_11_13 (join5 p12340p10234q0n14d1m30u7_8_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_9_11_13 : value p12340 p10234 0 14 1 (.live [2, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_9_11_13 : value p12340 p10234 0 14 1 (.live [3, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_9_11_13 : value p12340 p10234 0 14 1 (.live [4, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_9_11_13 : value p12340 p10234 0 14 1 (.live [5, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_9_11_13 : value p12340 p10234 0 14 1 (.live [6, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_9_11_13 : value p12340 p10234 0 14 1 (.live [7, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_9_11_13 : value p12340 p10234 0 14 1 (.live [8, 9, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 9, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u8_10_12_1 : value p12340 p10234 0 13 2 (.live [8, 10, 12, 1] 15) = 105 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 9, 11, 13] 30), (.live [3, 9, 11, 13] 30), (.live [4, 9, 11, 13] 30), (.live [5, 9, 11, 13] 30), (.live [6, 9, 11, 13] 30), (.live [7, 9, 11, 13] 30), (.live [8, 9, 11, 13] 30), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_9_11_13 (join5 p12340p10234q0n14d1m30u3_9_11_13 (join5 p12340p10234q0n14d1m30u4_9_11_13 (join5 p12340p10234q0n14d1m30u5_9_11_13 (join5 p12340p10234q0n14d1m30u6_9_11_13 (join5 p12340p10234q0n14d1m30u7_9_11_13 (join5 p12340p10234q0n14d1m30u8_9_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_10_11_13 : value p12340 p10234 0 14 1 (.live [2, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_10_11_13 : value p12340 p10234 0 14 1 (.live [3, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_10_11_13 : value p12340 p10234 0 14 1 (.live [4, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_10_11_13 : value p12340 p10234 0 14 1 (.live [5, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_10_11_13 : value p12340 p10234 0 14 1 (.live [6, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_10_11_13 : value p12340 p10234 0 14 1 (.live [7, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_10_11_13 : value p12340 p10234 0 14 1 (.live [8, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u9_10_11_13 : value p12340 p10234 0 14 1 (.live [9, 10, 11, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [9, 10, 11, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u9_10_12_1 : value p12340 p10234 0 13 2 (.live [9, 10, 12, 1] 15) = 90 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 10, 11, 13] 30), (.live [3, 10, 11, 13] 30), (.live [4, 10, 11, 13] 30), (.live [5, 10, 11, 13] 30), (.live [6, 10, 11, 13] 30), (.live [7, 10, 11, 13] 30), (.live [8, 10, 11, 13] 30), (.live [9, 10, 11, 13] 30), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_10_11_13 (join5 p12340p10234q0n14d1m30u3_10_11_13 (join5 p12340p10234q0n14d1m30u4_10_11_13 (join5 p12340p10234q0n14d1m30u5_10_11_13 (join5 p12340p10234q0n14d1m30u6_10_11_13 (join5 p12340p10234q0n14d1m30u7_10_11_13 (join5 p12340p10234q0n14d1m30u8_10_11_13 (join5 p12340p10234q0n14d1m30u9_10_11_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u9_11_1 : value p12340 p10234 0 12 3 (.live [9, 11, 1] 7) = 2190 := by
  refine node p12340 p10234 (states := [(.live [0, 10, 12] 15), (.live [1, 10, 12] 15), (.live [2, 10, 12, 1] 15), (.live [3, 10, 12, 1] 15), (.live [4, 10, 12, 1] 15), (.live [5, 10, 12, 1] 15), (.live [6, 10, 12, 1] 15), (.live [7, 10, 12, 1] 15), (.live [8, 10, 12, 1] 15), (.live [9, 10, 12, 1] 15), (.live [10, 9] 15), (.live [11, 9] 15), (.live [12, 9] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_10_12 (join5 p12340p10234q0n13d2m15u1_10_12 (join5 p12340p10234q0n13d2m15u2_10_12_1 (join5 p12340p10234q0n13d2m15u3_10_12_1 (join5 p12340p10234q0n13d2m15u4_10_12_1 (join5 p12340p10234q0n13d2m15u5_10_12_1 (join5 p12340p10234q0n13d2m15u6_10_12_1 (join5 p12340p10234q0n13d2m15u7_10_12_1 (join5 p12340p10234q0n13d2m15u8_10_12_1 (join5 p12340p10234q0n13d2m15u9_10_12_1 (join5 p12340p10234q0n13d2m15u10_9 (join5 p12340p10234q0n13d2m15u11_9 (join5 p12340p10234q0n13d2m15u12_9 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u0_11_12 : value p12340 p10234 0 13 2 (.live [0, 11, 12] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u1_11_12 : value p12340 p10234 0 13 2 (.live [1, 11, 12] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_3_12_13 : value p12340 p10234 0 14 1 (.live [2, 3, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 3, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u2_11_12_1 : value p12340 p10234 0 13 2 (.live [2, 11, 12, 1] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 3, 12, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_3_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_4_12_13 : value p12340 p10234 0 14 1 (.live [2, 4, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 4, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_4_12_13 : value p12340 p10234 0 14 1 (.live [3, 4, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 4, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u3_11_12_1 : value p12340 p10234 0 13 2 (.live [3, 11, 12, 1] 15) = 180 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 4, 12, 13] 30), (.live [3, 4, 12, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_4_12_13 (join5 p12340p10234q0n14d1m30u3_4_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_5_12_13 : value p12340 p10234 0 14 1 (.live [2, 5, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 5, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_5_12_13 : value p12340 p10234 0 14 1 (.live [3, 5, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 5, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_5_12_13 : value p12340 p10234 0 14 1 (.live [4, 5, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 5, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u4_11_12_1 : value p12340 p10234 0 13 2 (.live [4, 11, 12, 1] 15) = 165 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 5, 12, 13] 30), (.live [3, 5, 12, 13] 30), (.live [4, 5, 12, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_5_12_13 (join5 p12340p10234q0n14d1m30u3_5_12_13 (join5 p12340p10234q0n14d1m30u4_5_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_6_12_13 : value p12340 p10234 0 14 1 (.live [2, 6, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 6, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_6_12_13 : value p12340 p10234 0 14 1 (.live [3, 6, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 6, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_6_12_13 : value p12340 p10234 0 14 1 (.live [4, 6, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 6, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_6_12_13 : value p12340 p10234 0 14 1 (.live [5, 6, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 6, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u5_11_12_1 : value p12340 p10234 0 13 2 (.live [5, 11, 12, 1] 15) = 150 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 6, 12, 13] 30), (.live [3, 6, 12, 13] 30), (.live [4, 6, 12, 13] 30), (.live [5, 6, 12, 13] 30), .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_6_12_13 (join5 p12340p10234q0n14d1m30u3_6_12_13 (join5 p12340p10234q0n14d1m30u4_6_12_13 (join5 p12340p10234q0n14d1m30u5_6_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_7_12_13 : value p12340 p10234 0 14 1 (.live [2, 7, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 7, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_7_12_13 : value p12340 p10234 0 14 1 (.live [3, 7, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 7, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_7_12_13 : value p12340 p10234 0 14 1 (.live [4, 7, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 7, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_7_12_13 : value p12340 p10234 0 14 1 (.live [5, 7, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 7, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_7_12_13 : value p12340 p10234 0 14 1 (.live [6, 7, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 7, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u6_11_12_1 : value p12340 p10234 0 13 2 (.live [6, 11, 12, 1] 15) = 135 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 7, 12, 13] 30), (.live [3, 7, 12, 13] 30), (.live [4, 7, 12, 13] 30), (.live [5, 7, 12, 13] 30), (.live [6, 7, 12, 13] 30), .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_7_12_13 (join5 p12340p10234q0n14d1m30u3_7_12_13 (join5 p12340p10234q0n14d1m30u4_7_12_13 (join5 p12340p10234q0n14d1m30u5_7_12_13 (join5 p12340p10234q0n14d1m30u6_7_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_8_12_13 : value p12340 p10234 0 14 1 (.live [2, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_8_12_13 : value p12340 p10234 0 14 1 (.live [3, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_8_12_13 : value p12340 p10234 0 14 1 (.live [4, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_8_12_13 : value p12340 p10234 0 14 1 (.live [5, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_8_12_13 : value p12340 p10234 0 14 1 (.live [6, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_8_12_13 : value p12340 p10234 0 14 1 (.live [7, 8, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 8, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u7_11_12_1 : value p12340 p10234 0 13 2 (.live [7, 11, 12, 1] 15) = 120 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 8, 12, 13] 30), (.live [3, 8, 12, 13] 30), (.live [4, 8, 12, 13] 30), (.live [5, 8, 12, 13] 30), (.live [6, 8, 12, 13] 30), (.live [7, 8, 12, 13] 30), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_8_12_13 (join5 p12340p10234q0n14d1m30u3_8_12_13 (join5 p12340p10234q0n14d1m30u4_8_12_13 (join5 p12340p10234q0n14d1m30u5_8_12_13 (join5 p12340p10234q0n14d1m30u6_8_12_13 (join5 p12340p10234q0n14d1m30u7_8_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_9_12_13 : value p12340 p10234 0 14 1 (.live [2, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_9_12_13 : value p12340 p10234 0 14 1 (.live [3, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_9_12_13 : value p12340 p10234 0 14 1 (.live [4, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_9_12_13 : value p12340 p10234 0 14 1 (.live [5, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_9_12_13 : value p12340 p10234 0 14 1 (.live [6, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_9_12_13 : value p12340 p10234 0 14 1 (.live [7, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_9_12_13 : value p12340 p10234 0 14 1 (.live [8, 9, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 9, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u8_11_12_1 : value p12340 p10234 0 13 2 (.live [8, 11, 12, 1] 15) = 105 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 9, 12, 13] 30), (.live [3, 9, 12, 13] 30), (.live [4, 9, 12, 13] 30), (.live [5, 9, 12, 13] 30), (.live [6, 9, 12, 13] 30), (.live [7, 9, 12, 13] 30), (.live [8, 9, 12, 13] 30), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_9_12_13 (join5 p12340p10234q0n14d1m30u3_9_12_13 (join5 p12340p10234q0n14d1m30u4_9_12_13 (join5 p12340p10234q0n14d1m30u5_9_12_13 (join5 p12340p10234q0n14d1m30u6_9_12_13 (join5 p12340p10234q0n14d1m30u7_9_12_13 (join5 p12340p10234q0n14d1m30u8_9_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_10_12_13 : value p12340 p10234 0 14 1 (.live [2, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_10_12_13 : value p12340 p10234 0 14 1 (.live [3, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_10_12_13 : value p12340 p10234 0 14 1 (.live [4, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_10_12_13 : value p12340 p10234 0 14 1 (.live [5, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_10_12_13 : value p12340 p10234 0 14 1 (.live [6, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_10_12_13 : value p12340 p10234 0 14 1 (.live [7, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_10_12_13 : value p12340 p10234 0 14 1 (.live [8, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u9_10_12_13 : value p12340 p10234 0 14 1 (.live [9, 10, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [9, 10, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u9_11_12_1 : value p12340 p10234 0 13 2 (.live [9, 11, 12, 1] 15) = 90 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 10, 12, 13] 30), (.live [3, 10, 12, 13] 30), (.live [4, 10, 12, 13] 30), (.live [5, 10, 12, 13] 30), (.live [6, 10, 12, 13] 30), (.live [7, 10, 12, 13] 30), (.live [8, 10, 12, 13] 30), (.live [9, 10, 12, 13] 30), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_10_12_13 (join5 p12340p10234q0n14d1m30u3_10_12_13 (join5 p12340p10234q0n14d1m30u4_10_12_13 (join5 p12340p10234q0n14d1m30u5_10_12_13 (join5 p12340p10234q0n14d1m30u6_10_12_13 (join5 p12340p10234q0n14d1m30u7_10_12_13 (join5 p12340p10234q0n14d1m30u8_10_12_13 (join5 p12340p10234q0n14d1m30u9_10_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n14d1m30u2_11_12_13 : value p12340 p10234 0 14 1 (.live [2, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [2, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u3_11_12_13 : value p12340 p10234 0 14 1 (.live [3, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u4_11_12_13 : value p12340 p10234 0 14 1 (.live [4, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [4, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u5_11_12_13 : value p12340 p10234 0 14 1 (.live [5, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [5, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u6_11_12_13 : value p12340 p10234 0 14 1 (.live [6, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [6, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u7_11_12_13 : value p12340 p10234 0 14 1 (.live [7, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [7, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u8_11_12_13 : value p12340 p10234 0 14 1 (.live [8, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [8, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u9_11_12_13 : value p12340 p10234 0 14 1 (.live [9, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [9, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n14d1m30u10_11_12_13 : value p12340 p10234 0 14 1 (.live [10, 11, 12, 13] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [10, 11, 12, 13] (by decide +kernel)
theorem p12340p10234q0n13d2m15u10_11_12_1 : value p12340 p10234 0 13 2 (.live [10, 11, 12, 1] 15) = 75 := by
  refine node p12340 p10234 (states := [.full, .full, (.live [2, 11, 12, 13] 30), (.live [3, 11, 12, 13] 30), (.live [4, 11, 12, 13] 30), (.live [5, 11, 12, 13] 30), (.live [6, 11, 12, 13] 30), (.live [7, 11, 12, 13] 30), (.live [8, 11, 12, 13] 30), (.live [9, 11, 12, 13] 30), (.live [10, 11, 12, 13] 30), .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u2_11_12_13 (join5 p12340p10234q0n14d1m30u3_11_12_13 (join5 p12340p10234q0n14d1m30u4_11_12_13 (join5 p12340p10234q0n14d1m30u5_11_12_13 (join5 p12340p10234q0n14d1m30u6_11_12_13 (join5 p12340p10234q0n14d1m30u7_11_12_13 (join5 p12340p10234q0n14d1m30u8_11_12_13 (join5 p12340p10234q0n14d1m30u9_11_12_13 (join5 p12340p10234q0n14d1m30u10_11_12_13 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u10_11_1 : value p12340 p10234 0 12 3 (.live [10, 11, 1] 7) = 2055 := by
  refine node p12340 p10234 (states := [(.live [0, 11, 12] 15), (.live [1, 11, 12] 15), (.live [2, 11, 12, 1] 15), (.live [3, 11, 12, 1] 15), (.live [4, 11, 12, 1] 15), (.live [5, 11, 12, 1] 15), (.live [6, 11, 12, 1] 15), (.live [7, 11, 12, 1] 15), (.live [8, 11, 12, 1] 15), (.live [9, 11, 12, 1] 15), (.live [10, 11, 12, 1] 15), (.live [11, 10] 15), (.live [12, 10] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_11_12 (join5 p12340p10234q0n13d2m15u1_11_12 (join5 p12340p10234q0n13d2m15u2_11_12_1 (join5 p12340p10234q0n13d2m15u3_11_12_1 (join5 p12340p10234q0n13d2m15u4_11_12_1 (join5 p12340p10234q0n13d2m15u5_11_12_1 (join5 p12340p10234q0n13d2m15u6_11_12_1 (join5 p12340p10234q0n13d2m15u7_11_12_1 (join5 p12340p10234q0n13d2m15u8_11_12_1 (join5 p12340p10234q0n13d2m15u9_11_12_1 (join5 p12340p10234q0n13d2m15u10_11_12_1 (join5 p12340p10234q0n13d2m15u11_10 (join5 p12340p10234q0n13d2m15u12_10 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u10_12 : value p12340 p10234 0 13 2 (.live [10, 12] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u11_12_10 : value p12340 p10234 0 13 2 (.live [11, 12, 10] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u11_10 : value p12340 p10234 0 12 3 (.live [11, 10] 7) = 2730 := by
  refine node p12340 p10234 (states := [(.live [0, 12] 15), (.live [1, 12] 15), (.live [2, 12] 15), (.live [3, 12] 15), (.live [4, 12] 15), (.live [5, 12] 15), (.live [6, 12] 15), (.live [7, 12] 15), (.live [8, 12] 15), (.live [9, 12] 15), (.live [10, 12] 15), (.live [11, 12, 10] 15), (.live [12, 11] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_12 (join5 p12340p10234q0n13d2m15u1_12 (join5 p12340p10234q0n13d2m15u2_12 (join5 p12340p10234q0n13d2m15u3_12 (join5 p12340p10234q0n13d2m15u4_12 (join5 p12340p10234q0n13d2m15u5_12 (join5 p12340p10234q0n13d2m15u6_12 (join5 p12340p10234q0n13d2m15u7_12 (join5 p12340p10234q0n13d2m15u8_12 (join5 p12340p10234q0n13d2m15u9_12 (join5 p12340p10234q0n13d2m15u10_12 (join5 p12340p10234q0n13d2m15u11_12_10 (join5 p12340p10234q0n13d2m15u12_11 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u10_1 : value p12340 p10234 0 11 4 (.live [10, 1] 19) = 30285 := by
  refine node p12340 p10234 (states := [(.live [0, 11] 7), (.live [1, 11] 7), (.live [2, 11, 1] 7), (.live [3, 11, 1] 7), (.live [4, 11, 1] 7), (.live [5, 11, 1] 7), (.live [6, 11, 1] 7), (.live [7, 11, 1] 7), (.live [8, 11, 1] 7), (.live [9, 11, 1] 7), (.live [10, 11, 1] 7), (.live [11, 10] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_11 (join5 p12340p10234q0n12d3m7u1_11 (join5 p12340p10234q0n12d3m7u2_11_1 (join5 p12340p10234q0n12d3m7u3_11_1 (join5 p12340p10234q0n12d3m7u4_11_1 (join5 p12340p10234q0n12d3m7u5_11_1 (join5 p12340p10234q0n12d3m7u6_11_1 (join5 p12340p10234q0n12d3m7u7_11_1 (join5 p12340p10234q0n12d3m7u8_11_1 (join5 p12340p10234q0n12d3m7u9_11_1 (join5 p12340p10234q0n12d3m7u10_11_1 (join5 p12340p10234q0n12d3m7u11_10 doneSum5))))))))))))
theorem p12340p10234q0n10d5m25u1_0 : value p12340 p10234 0 10 5 (.live [1, 0] 25) = 352665 := by
  refine node p12340 p10234 (states := [(.live [0, 2] 19), (.live [1, 2, 0] 19), (.live [2, 1] 19), (.live [3, 1] 19), (.live [4, 1] 19), (.live [5, 1] 19), (.live [6, 1] 19), (.live [7, 1] 19), (.live [8, 1] 19), (.live [9, 1] 19), (.live [10, 1] 19)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n11d4m19u0_2 (join5 p12340p10234q0n11d4m19u1_2_0 (join5 p12340p10234q0n11d4m19u2_1 (join5 p12340p10234q0n11d4m19u3_1 (join5 p12340p10234q0n11d4m19u4_1 (join5 p12340p10234q0n11d4m19u5_1 (join5 p12340p10234q0n11d4m19u6_1 (join5 p12340p10234q0n11d4m19u7_1 (join5 p12340p10234q0n11d4m19u8_1 (join5 p12340p10234q0n11d4m19u9_1 (join5 p12340p10234q0n11d4m19u10_1 doneSum5)))))))))))
theorem p12340p10234q0n13d2m15u0_1_2_5 : value p12340 p10234 0 13 2 (.live [0, 1, 2, 5] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u0_1_4 : value p12340 p10234 0 12 3 (.live [0, 1, 4] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 2, 5] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_1_2_5 (join5 p12340p10234q0n13d2m15u1_0 (join5 p12340p10234q0n13d2m15u2_0 (join5 p12340p10234q0n13d2m15u3_0 (join5 p12340p10234q0n13d2m15u4_0 (join5 p12340p10234q0n13d2m15u5_0 (join5 p12340p10234q0n13d2m15u6_0 (join5 p12340p10234q0n13d2m15u7_0 (join5 p12340p10234q0n13d2m15u8_0 (join5 p12340p10234q0n13d2m15u9_0 (join5 p12340p10234q0n13d2m15u10_0 (join5 p12340p10234q0n13d2m15u11_0 (join5 p12340p10234q0n13d2m15u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u0_3 : value p12340 p10234 0 11 4 (.live [0, 3] 19) = 32745 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7), (.live [10, 0] 7), (.live [11, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_1_4 (join5 p12340p10234q0n12d3m7u1_0 (join5 p12340p10234q0n12d3m7u2_0 (join5 p12340p10234q0n12d3m7u3_0 (join5 p12340p10234q0n12d3m7u4_0 (join5 p12340p10234q0n12d3m7u5_0 (join5 p12340p10234q0n12d3m7u6_0 (join5 p12340p10234q0n12d3m7u7_0 (join5 p12340p10234q0n12d3m7u8_0 (join5 p12340p10234q0n12d3m7u9_0 (join5 p12340p10234q0n12d3m7u10_0 (join5 p12340p10234q0n12d3m7u11_0 doneSum5))))))))))))
theorem p12340p10234q0n13d2m15u0_1_3_5 : value p12340 p10234 0 13 2 (.live [0, 1, 3, 5] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u0_2_4 : value p12340 p10234 0 12 3 (.live [0, 2, 4] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 3, 5] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_1_3_5 (join5 p12340p10234q0n13d2m15u1_0 (join5 p12340p10234q0n13d2m15u2_0 (join5 p12340p10234q0n13d2m15u3_0 (join5 p12340p10234q0n13d2m15u4_0 (join5 p12340p10234q0n13d2m15u5_0 (join5 p12340p10234q0n13d2m15u6_0 (join5 p12340p10234q0n13d2m15u7_0 (join5 p12340p10234q0n13d2m15u8_0 (join5 p12340p10234q0n13d2m15u9_0 (join5 p12340p10234q0n13d2m15u10_0 (join5 p12340p10234q0n13d2m15u11_0 (join5 p12340p10234q0n13d2m15u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u0_2_3_5 : value p12340 p10234 0 13 2 (.live [0, 2, 3, 5] 15) = 180 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), (.live [2, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 p12340p10234q0n14d1m30u2_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m14u1_2_3_5 : value p12340 p10234 0 13 2 (.live [1, 2, 3, 5] 14) = 0 :=
  forced_value p12340 p10234 0 13 2 14 [1, 2, 3, 5] (by decide +kernel)
theorem p12340p10234q0n12d3m7u1_2_4_0 : value p12340 p10234 0 12 3 (.live [1, 2, 4, 0] 7) = 2490 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 3, 5] 15), (.live [1, 2, 3, 5] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_2_3_5 (join5 p12340p10234q0n13d2m14u1_2_3_5 (join5 p12340p10234q0n13d2m15u2_1 (join5 p12340p10234q0n13d2m15u3_1 (join5 p12340p10234q0n13d2m15u4_1 (join5 p12340p10234q0n13d2m15u5_1 (join5 p12340p10234q0n13d2m15u6_1 (join5 p12340p10234q0n13d2m15u7_1 (join5 p12340p10234q0n13d2m15u8_1 (join5 p12340p10234q0n13d2m15u9_1 (join5 p12340p10234q0n13d2m15u10_1 (join5 p12340p10234q0n13d2m15u11_1 (join5 p12340p10234q0n13d2m15u12_1 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u1_3_0 : value p12340 p10234 0 11 4 (.live [1, 3, 0] 19) = 32505 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7), (.live [10, 1] 7), (.live [11, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_2_4 (join5 p12340p10234q0n12d3m7u1_2_4_0 (join5 p12340p10234q0n12d3m7u2_1 (join5 p12340p10234q0n12d3m7u3_1 (join5 p12340p10234q0n12d3m7u4_1 (join5 p12340p10234q0n12d3m7u5_1 (join5 p12340p10234q0n12d3m7u6_1 (join5 p12340p10234q0n12d3m7u7_1 (join5 p12340p10234q0n12d3m7u8_1 (join5 p12340p10234q0n12d3m7u9_1 (join5 p12340p10234q0n12d3m7u10_1 (join5 p12340p10234q0n12d3m7u11_1 doneSum5))))))))))))
theorem p12340p10234q0n13d2m15u0_1_4_5 : value p12340 p10234 0 13 2 (.live [0, 1, 4, 5] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u0_3_4 : value p12340 p10234 0 12 3 (.live [0, 3, 4] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 1, 4, 5] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15), (.live [8, 0] 15), (.live [9, 0] 15), (.live [10, 0] 15), (.live [11, 0] 15), (.live [12, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_1_4_5 (join5 p12340p10234q0n13d2m15u1_0 (join5 p12340p10234q0n13d2m15u2_0 (join5 p12340p10234q0n13d2m15u3_0 (join5 p12340p10234q0n13d2m15u4_0 (join5 p12340p10234q0n13d2m15u5_0 (join5 p12340p10234q0n13d2m15u6_0 (join5 p12340p10234q0n13d2m15u7_0 (join5 p12340p10234q0n13d2m15u8_0 (join5 p12340p10234q0n13d2m15u9_0 (join5 p12340p10234q0n13d2m15u10_0 (join5 p12340p10234q0n13d2m15u11_0 (join5 p12340p10234q0n13d2m15u12_0 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u0_2_4_5 : value p12340 p10234 0 13 2 (.live [0, 2, 4, 5] 15) = 180 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), (.live [2, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 p12340p10234q0n14d1m30u2_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m14u1_2_4_5 : value p12340 p10234 0 13 2 (.live [1, 2, 4, 5] 14) = 0 :=
  forced_value p12340 p10234 0 13 2 14 [1, 2, 4, 5] (by decide +kernel)
theorem p12340p10234q0n12d3m7u1_3_4_0 : value p12340 p10234 0 12 3 (.live [1, 3, 4, 0] 7) = 2490 := by
  refine node p12340 p10234 (states := [(.live [0, 2, 4, 5] 15), (.live [1, 2, 4, 5] 14), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15), (.live [8, 1] 15), (.live [9, 1] 15), (.live [10, 1] 15), (.live [11, 1] 15), (.live [12, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_2_4_5 (join5 p12340p10234q0n13d2m14u1_2_4_5 (join5 p12340p10234q0n13d2m15u2_1 (join5 p12340p10234q0n13d2m15u3_1 (join5 p12340p10234q0n13d2m15u4_1 (join5 p12340p10234q0n13d2m15u5_1 (join5 p12340p10234q0n13d2m15u6_1 (join5 p12340p10234q0n13d2m15u7_1 (join5 p12340p10234q0n13d2m15u8_1 (join5 p12340p10234q0n13d2m15u9_1 (join5 p12340p10234q0n13d2m15u10_1 (join5 p12340p10234q0n13d2m15u11_1 (join5 p12340p10234q0n13d2m15u12_1 doneSum5)))))))))))))
theorem p12340p10234q0n14d1m30u3_0 : value p12340 p10234 0 14 1 (.live [3, 0] 30) = 0 :=
  forced_value p12340 p10234 0 14 1 30 [3, 0] (by decide +kernel)
theorem p12340p10234q0n13d2m15u0_3_4_5 : value p12340 p10234 0 13 2 (.live [0, 3, 4, 5] 15) = 165 := by
  refine node p12340 p10234 (states := [.full, (.live [1, 0] 30), (.live [2, 0] 30), (.live [3, 0] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u1_0 (join5 p12340p10234q0n14d1m30u2_0 (join5 p12340p10234q0n14d1m30u3_0 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m14u1_3_4_5 : value p12340 p10234 0 13 2 (.live [1, 3, 4, 5] 14) = 0 :=
  forced_value p12340 p10234 0 13 2 14 [1, 3, 4, 5] (by decide +kernel)
theorem p12340p10234q0n13d2m14u2_3_4_5 : value p12340 p10234 0 13 2 (.live [2, 3, 4, 5] 14) = 0 :=
  forced_value p12340 p10234 0 13 2 14 [2, 3, 4, 5] (by decide +kernel)
theorem p12340p10234q0n12d3m7u2_3_4_0 : value p12340 p10234 0 12 3 (.live [2, 3, 4, 0] 7) = 2265 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4, 5] 15), (.live [1, 3, 4, 5] 14), (.live [2, 3, 4, 5] 14), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_3_4_5 (join5 p12340p10234q0n13d2m14u1_3_4_5 (join5 p12340p10234q0n13d2m14u2_3_4_5 (join5 p12340p10234q0n13d2m15u3_2 (join5 p12340p10234q0n13d2m15u4_2 (join5 p12340p10234q0n13d2m15u5_2 (join5 p12340p10234q0n13d2m15u6_2 (join5 p12340p10234q0n13d2m15u7_2 (join5 p12340p10234q0n13d2m15u8_2 (join5 p12340p10234q0n13d2m15u9_2 (join5 p12340p10234q0n13d2m15u10_2 (join5 p12340p10234q0n13d2m15u11_2 (join5 p12340p10234q0n13d2m15u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u2_3_0 : value p12340 p10234 0 11 4 (.live [2, 3, 0] 19) = 32040 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4, 0] 7), (.live [2, 3, 4, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7), (.live [10, 2] 7), (.live [11, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_3_4 (join5 p12340p10234q0n12d3m7u1_3_4_0 (join5 p12340p10234q0n12d3m7u2_3_4_0 (join5 p12340p10234q0n12d3m7u3_2 (join5 p12340p10234q0n12d3m7u4_2 (join5 p12340p10234q0n12d3m7u5_2 (join5 p12340p10234q0n12d3m7u6_2 (join5 p12340p10234q0n12d3m7u7_2 (join5 p12340p10234q0n12d3m7u8_2 (join5 p12340p10234q0n12d3m7u9_2 (join5 p12340p10234q0n12d3m7u10_2 (join5 p12340p10234q0n12d3m7u11_2 doneSum5))))))))))))
theorem p12340p10234q0n13d2m15u2_3_5 : value p12340 p10234 0 13 2 (.live [2, 3, 5] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u2_4 : value p12340 p10234 0 12 3 (.live [2, 4] 7) = 2730 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 5] 15), (.live [1, 3, 5] 15), (.live [2, 3, 5] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_3_5 (join5 p12340p10234q0n13d2m15u1_3_5 (join5 p12340p10234q0n13d2m15u2_3_5 (join5 p12340p10234q0n13d2m15u3_2 (join5 p12340p10234q0n13d2m15u4_2 (join5 p12340p10234q0n13d2m15u5_2 (join5 p12340p10234q0n13d2m15u6_2 (join5 p12340p10234q0n13d2m15u7_2 (join5 p12340p10234q0n13d2m15u8_2 (join5 p12340p10234q0n13d2m15u9_2 (join5 p12340p10234q0n13d2m15u10_2 (join5 p12340p10234q0n13d2m15u11_2 (join5 p12340p10234q0n13d2m15u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u2_4_5 : value p12340 p10234 0 13 2 (.live [2, 4, 5] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u3_4_5_2 : value p12340 p10234 0 13 2 (.live [3, 4, 5, 2] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, .full, (.live [3, 4, 5, 6] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u3_4_5_6 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u3_4_2 : value p12340 p10234 0 12 3 (.live [3, 4, 2] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 5] 15), (.live [1, 4, 5] 15), (.live [2, 4, 5] 15), (.live [3, 4, 5, 2] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_4_5 (join5 p12340p10234q0n13d2m15u1_4_5 (join5 p12340p10234q0n13d2m15u2_4_5 (join5 p12340p10234q0n13d2m15u3_4_5_2 (join5 p12340p10234q0n13d2m15u4_3 (join5 p12340p10234q0n13d2m15u5_3 (join5 p12340p10234q0n13d2m15u6_3 (join5 p12340p10234q0n13d2m15u7_3 (join5 p12340p10234q0n13d2m15u8_3 (join5 p12340p10234q0n13d2m15u9_3 (join5 p12340p10234q0n13d2m15u10_3 (join5 p12340p10234q0n13d2m15u11_3 (join5 p12340p10234q0n13d2m15u12_3 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u3_2 : value p12340 p10234 0 11 4 (.live [3, 2] 19) = 32745 := by
  refine node p12340 p10234 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4, 2] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7), (.live [10, 3] 7), (.live [11, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_4 (join5 p12340p10234q0n12d3m7u1_4 (join5 p12340p10234q0n12d3m7u2_4 (join5 p12340p10234q0n12d3m7u3_4_2 (join5 p12340p10234q0n12d3m7u4_3 (join5 p12340p10234q0n12d3m7u5_3 (join5 p12340p10234q0n12d3m7u6_3 (join5 p12340p10234q0n12d3m7u7_3 (join5 p12340p10234q0n12d3m7u8_3 (join5 p12340p10234q0n12d3m7u9_3 (join5 p12340p10234q0n12d3m7u10_3 (join5 p12340p10234q0n12d3m7u11_3 doneSum5))))))))))))
theorem p12340p10234q0n13d2m15u2_3_6 : value p12340 p10234 0 13 2 (.live [2, 3, 6] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u2_5 : value p12340 p10234 0 12 3 (.live [2, 5] 7) = 2730 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 6] 15), (.live [1, 3, 6] 15), (.live [2, 3, 6] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_3_6 (join5 p12340p10234q0n13d2m15u1_3_6 (join5 p12340p10234q0n13d2m15u2_3_6 (join5 p12340p10234q0n13d2m15u3_2 (join5 p12340p10234q0n13d2m15u4_2 (join5 p12340p10234q0n13d2m15u5_2 (join5 p12340p10234q0n13d2m15u6_2 (join5 p12340p10234q0n13d2m15u7_2 (join5 p12340p10234q0n13d2m15u8_2 (join5 p12340p10234q0n13d2m15u9_2 (join5 p12340p10234q0n13d2m15u10_2 (join5 p12340p10234q0n13d2m15u11_2 (join5 p12340p10234q0n13d2m15u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u2_4_6 : value p12340 p10234 0 13 2 (.live [2, 4, 6] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u3_4_6_2 : value p12340 p10234 0 13 2 (.live [3, 4, 6, 2] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, .full, (.live [3, 4, 5, 7] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u3_4_5_7 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u3_5_2 : value p12340 p10234 0 12 3 (.live [3, 5, 2] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 6] 15), (.live [1, 4, 6] 15), (.live [2, 4, 6] 15), (.live [3, 4, 6, 2] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_4_6 (join5 p12340p10234q0n13d2m15u1_4_6 (join5 p12340p10234q0n13d2m15u2_4_6 (join5 p12340p10234q0n13d2m15u3_4_6_2 (join5 p12340p10234q0n13d2m15u4_3 (join5 p12340p10234q0n13d2m15u5_3 (join5 p12340p10234q0n13d2m15u6_3 (join5 p12340p10234q0n13d2m15u7_3 (join5 p12340p10234q0n13d2m15u8_3 (join5 p12340p10234q0n13d2m15u9_3 (join5 p12340p10234q0n13d2m15u10_3 (join5 p12340p10234q0n13d2m15u11_3 (join5 p12340p10234q0n13d2m15u12_3 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u2_5_6 : value p12340 p10234 0 13 2 (.live [2, 5, 6] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u3_5_6_2 : value p12340 p10234 0 13 2 (.live [3, 5, 6, 2] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, .full, (.live [3, 4, 6, 7] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u3_4_6_7 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u4_5_6_2 : value p12340 p10234 0 13 2 (.live [4, 5, 6, 2] 15) = 180 := by
  refine node p12340 p10234 (states := [.full, .full, .full, (.live [3, 5, 6, 7] 30), (.live [4, 5, 6, 7] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u3_5_6_7 (join5 p12340p10234q0n14d1m30u4_5_6_7 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u4_5_2 : value p12340 p10234 0 12 3 (.live [4, 5, 2] 7) = 2685 := by
  refine node p12340 p10234 (states := [(.live [0, 5, 6] 15), (.live [1, 5, 6] 15), (.live [2, 5, 6] 15), (.live [3, 5, 6, 2] 15), (.live [4, 5, 6, 2] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15), (.live [8, 4] 15), (.live [9, 4] 15), (.live [10, 4] 15), (.live [11, 4] 15), (.live [12, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_5_6 (join5 p12340p10234q0n13d2m15u1_5_6 (join5 p12340p10234q0n13d2m15u2_5_6 (join5 p12340p10234q0n13d2m15u3_5_6_2 (join5 p12340p10234q0n13d2m15u4_5_6_2 (join5 p12340p10234q0n13d2m15u5_4 (join5 p12340p10234q0n13d2m15u6_4 (join5 p12340p10234q0n13d2m15u7_4 (join5 p12340p10234q0n13d2m15u8_4 (join5 p12340p10234q0n13d2m15u9_4 (join5 p12340p10234q0n13d2m15u10_4 (join5 p12340p10234q0n13d2m15u11_4 (join5 p12340p10234q0n13d2m15u12_4 doneSum5)))))))))))))
theorem p12340p10234q0n11d4m19u4_2 : value p12340 p10234 0 11 4 (.live [4, 2] 19) = 32700 := by
  refine node p12340 p10234 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5, 2] 7), (.live [4, 5, 2] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7), (.live [10, 4] 7), (.live [11, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n12d3m7u0_5 (join5 p12340p10234q0n12d3m7u1_5 (join5 p12340p10234q0n12d3m7u2_5 (join5 p12340p10234q0n12d3m7u3_5_2 (join5 p12340p10234q0n12d3m7u4_5_2 (join5 p12340p10234q0n12d3m7u5_4 (join5 p12340p10234q0n12d3m7u6_4 (join5 p12340p10234q0n12d3m7u7_4 (join5 p12340p10234q0n12d3m7u8_4 (join5 p12340p10234q0n12d3m7u9_4 (join5 p12340p10234q0n12d3m7u10_4 (join5 p12340p10234q0n12d3m7u11_4 doneSum5))))))))))))
theorem p12340p10234q0n13d2m15u2_3_7 : value p12340 p10234 0 13 2 (.live [2, 3, 7] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u2_6 : value p12340 p10234 0 12 3 (.live [2, 6] 7) = 2730 := by
  refine node p12340 p10234 (states := [(.live [0, 3, 7] 15), (.live [1, 3, 7] 15), (.live [2, 3, 7] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15), (.live [8, 2] 15), (.live [9, 2] 15), (.live [10, 2] 15), (.live [11, 2] 15), (.live [12, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_3_7 (join5 p12340p10234q0n13d2m15u1_3_7 (join5 p12340p10234q0n13d2m15u2_3_7 (join5 p12340p10234q0n13d2m15u3_2 (join5 p12340p10234q0n13d2m15u4_2 (join5 p12340p10234q0n13d2m15u5_2 (join5 p12340p10234q0n13d2m15u6_2 (join5 p12340p10234q0n13d2m15u7_2 (join5 p12340p10234q0n13d2m15u8_2 (join5 p12340p10234q0n13d2m15u9_2 (join5 p12340p10234q0n13d2m15u10_2 (join5 p12340p10234q0n13d2m15u11_2 (join5 p12340p10234q0n13d2m15u12_2 doneSum5)))))))))))))
theorem p12340p10234q0n13d2m15u2_4_7 : value p12340 p10234 0 13 2 (.live [2, 4, 7] 15) = 210 := by
  refine node p12340 p10234 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n13d2m15u3_4_7_2 : value p12340 p10234 0 13 2 (.live [3, 4, 7, 2] 15) = 195 := by
  refine node p12340 p10234 (states := [.full, .full, .full, (.live [3, 4, 5, 8] 30), .full, .full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 p12340p10234q0n14d1m30u3_4_5_8 (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) (join5 (full p12340 p10234 0 14 1) doneSum5))))))))))))))
theorem p12340p10234q0n12d3m7u3_6_2 : value p12340 p10234 0 12 3 (.live [3, 6, 2] 7) = 2715 := by
  refine node p12340 p10234 (states := [(.live [0, 4, 7] 15), (.live [1, 4, 7] 15), (.live [2, 4, 7] 15), (.live [3, 4, 7, 2] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15), (.live [8, 3] 15), (.live [9, 3] 15), (.live [10, 3] 15), (.live [11, 3] 15), (.live [12, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p10234q0n13d2m15u0_4_7 (join5 p12340p10234q0n13d2m15u1_4_7 (join5 p12340p10234q0n13d2m15u2_4_7 (join5 p12340p10234q0n13d2m15u3_4_7_2 (join5 p12340p10234q0n13d2m15u4_3 (join5 p12340p10234q0n13d2m15u5_3 (join5 p12340p10234q0n13d2m15u6_3 (join5 p12340p10234q0n13d2m15u7_3 (join5 p12340p10234q0n13d2m15u8_3 (join5 p12340p10234q0n13d2m15u9_3 (join5 p12340p10234q0n13d2m15u10_3 (join5 p12340p10234q0n13d2m15u11_3 (join5 p12340p10234q0n13d2m15u12_3 doneSum5)))))))))))))
end Races.Cert
