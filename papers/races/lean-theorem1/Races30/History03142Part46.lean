import Races30.History03142Part45
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p40213q1n9d4m28u3_0_5_1 : value p03142 p40213 1 9 4 (.live [3, 0, 5, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 6] 25), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_4_1_6 (join5 p03142p40213q1n10d3m24u1_4 (join5 p03142p40213q1n10d3m24u2_4 (join5 p03142p40213q1n10d3m24u3_4 (join5 p03142p40213q1n10d3m24u4_3 (join5 p03142p40213q1n10d3m24u5_3 (join5 p03142p40213q1n10d3m24u6_3 (join5 p03142p40213q1n10d3m24u7_3 (join5 p03142p40213q1n10d3m24u8_3 (join5 p03142p40213q1n10d3m24u9_3 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_5_1_6 : value p03142 p40213 1 10 3 (.live [0, 5, 1, 6] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 5, 1, 6] (by decide +kernel)
theorem p03142p40213q1n9d4m28u4_0_5_1 : value p03142 p40213 1 9 4 (.live [4, 0, 5, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 6] 25), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_5_1_6 (join5 p03142p40213q1n10d3m24u1_5 (join5 p03142p40213q1n10d3m24u2_5 (join5 p03142p40213q1n10d3m24u3_5 (join5 p03142p40213q1n10d3m24u4_5 (join5 p03142p40213q1n10d3m24u5_4 (join5 p03142p40213q1n10d3m24u6_4 (join5 p03142p40213q1n10d3m24u7_4 (join5 p03142p40213q1n10d3m24u8_4 (join5 p03142p40213q1n10d3m24u9_4 doneSum5))))))))))
theorem p03142p40213q1n8d5m14u0_4_1_7 : value p03142 p40213 1 8 5 (.live [0, 4, 1, 7] 14) = 6227 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 28), (.live [1, 0, 5] 28), (.live [2, 0, 5, 1] 28), (.live [3, 0, 5, 1] 28), (.live [4, 0, 5, 1] 28), (.live [5, 0] 28), (.live [6, 0] 28), (.live [7, 0] 28), (.live [8, 0] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n9d4m28u0_1 (join5 p03142p40213q1n9d4m28u1_0_5 (join5 p03142p40213q1n9d4m28u2_0_5_1 (join5 p03142p40213q1n9d4m28u3_0_5_1 (join5 p03142p40213q1n9d4m28u4_0_5_1 (join5 p03142p40213q1n9d4m28u5_0 (join5 p03142p40213q1n9d4m28u6_0 (join5 p03142p40213q1n9d4m28u7_0 (join5 p03142p40213q1n9d4m28u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_4 : value p03142 p40213 1 8 5 (.live [1, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_4 : value p03142 p40213 1 8 5 (.live [2, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_4 : value p03142 p40213 1 8 5 (.live [3, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_3 : value p03142 p40213 1 8 5 (.live [4, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_3 : value p03142 p40213 1 8 5 (.live [5, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_3 : value p03142 p40213 1 8 5 (.live [6, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u7_3 : value p03142 p40213 1 8 5 (.live [7, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u3_0_6_1 : value p03142 p40213 1 7 6 (.live [3, 0, 6, 1] 7) = 1087307 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 7] 14), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m14u0_4_1_7 (join5 p03142p40213q1n8d5m15u1_4 (join5 p03142p40213q1n8d5m15u2_4 (join5 p03142p40213q1n8d5m15u3_4 (join5 p03142p40213q1n8d5m15u4_3 (join5 p03142p40213q1n8d5m15u5_3 (join5 p03142p40213q1n8d5m15u6_3 (join5 p03142p40213q1n8d5m15u7_3 doneSum5))))))))
theorem p03142p40213q1n10d3m24u0_2_1_7 : value p03142 p40213 1 10 3 (.live [0, 2, 1, 7] 24) = 481 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 16), (.live [1, 0, 3] 16), (.live [2, 0, 3, 1] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 17), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_1 (join5 p03142p40213q1n11d2m16u1_0_3 (join5 p03142p40213q1n11d2m16u2_0_3_1 (join5 p03142p40213q1n11d2m16u3_0 (join5 p03142p40213q1n11d2m16u4_0 (join5 p03142p40213q1n11d2m16u5_0 (join5 p03142p40213q1n11d2m16u6_0 (join5 p03142p40213q1n11d2m16u7_0 (join5 p03142p40213q1n11d2m17u8_0 (join5 p03142p40213q1n11d2m17u9_0 (join5 p03142p40213q1n11d2m17u10_0 doneSum5)))))))))))
theorem p03142p40213q1n9d4m28u1_0_6 : value p03142 p40213 1 9 4 (.live [1, 0, 6] 28) = 481 := by
  refine node p03142 p40213 (states := [(.live [0, 2, 1, 7] 24), (.live [1, 2] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m24u0_2_1_7 (join5 p03142p40213q1n10d3m24u1_2 (join5 p03142p40213q1n10d3m24u2_1 (join5 p03142p40213q1n10d3m24u3_1 (join5 p03142p40213q1n10d3m24u4_1 (join5 p03142p40213q1n10d3m24u5_1 (join5 p03142p40213q1n10d3m24u6_1 (join5 p03142p40213q1n10d3m24u7_1 (join5 p03142p40213q1n10d3m24u8_1 (join5 p03142p40213q1n10d3m24u9_1 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_3_1_7 : value p03142 p40213 1 10 3 (.live [0, 3, 1, 7] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 3, 1, 7] (by decide +kernel)
theorem p03142p40213q1n9d4m28u2_0_6_1 : value p03142 p40213 1 9 4 (.live [2, 0, 6, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 3, 1, 7] 25), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_3_1_7 (join5 p03142p40213q1n10d3m24u1_3 (join5 p03142p40213q1n10d3m24u2_3 (join5 p03142p40213q1n10d3m24u3_2 (join5 p03142p40213q1n10d3m24u4_2 (join5 p03142p40213q1n10d3m24u5_2 (join5 p03142p40213q1n10d3m24u6_2 (join5 p03142p40213q1n10d3m24u7_2 (join5 p03142p40213q1n10d3m24u8_2 (join5 p03142p40213q1n10d3m24u9_2 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_4_1_7 : value p03142 p40213 1 10 3 (.live [0, 4, 1, 7] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 4, 1, 7] (by decide +kernel)
theorem p03142p40213q1n9d4m28u3_0_6_1 : value p03142 p40213 1 9 4 (.live [3, 0, 6, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 7] 25), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_4_1_7 (join5 p03142p40213q1n10d3m24u1_4 (join5 p03142p40213q1n10d3m24u2_4 (join5 p03142p40213q1n10d3m24u3_4 (join5 p03142p40213q1n10d3m24u4_3 (join5 p03142p40213q1n10d3m24u5_3 (join5 p03142p40213q1n10d3m24u6_3 (join5 p03142p40213q1n10d3m24u7_3 (join5 p03142p40213q1n10d3m24u8_3 (join5 p03142p40213q1n10d3m24u9_3 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_5_1_7 : value p03142 p40213 1 10 3 (.live [0, 5, 1, 7] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 5, 1, 7] (by decide +kernel)
theorem p03142p40213q1n9d4m28u4_0_6_1 : value p03142 p40213 1 9 4 (.live [4, 0, 6, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 7] 25), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_5_1_7 (join5 p03142p40213q1n10d3m24u1_5 (join5 p03142p40213q1n10d3m24u2_5 (join5 p03142p40213q1n10d3m24u3_5 (join5 p03142p40213q1n10d3m24u4_5 (join5 p03142p40213q1n10d3m24u5_4 (join5 p03142p40213q1n10d3m24u6_4 (join5 p03142p40213q1n10d3m24u7_4 (join5 p03142p40213q1n10d3m24u8_4 (join5 p03142p40213q1n10d3m24u9_4 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_6_1_7 : value p03142 p40213 1 10 3 (.live [0, 6, 1, 7] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 6, 1, 7] (by decide +kernel)
theorem p03142p40213q1n9d4m28u5_0_6_1 : value p03142 p40213 1 9 4 (.live [5, 0, 6, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1, 7] 25), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6] 24), (.live [5, 6] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_6_1_7 (join5 p03142p40213q1n10d3m24u1_6 (join5 p03142p40213q1n10d3m24u2_6 (join5 p03142p40213q1n10d3m24u3_6 (join5 p03142p40213q1n10d3m24u4_6 (join5 p03142p40213q1n10d3m24u5_6 (join5 p03142p40213q1n10d3m24u6_5 (join5 p03142p40213q1n10d3m24u7_5 (join5 p03142p40213q1n10d3m24u8_5 (join5 p03142p40213q1n10d3m24u9_5 doneSum5))))))))))
theorem p03142p40213q1n8d5m14u0_5_1_7 : value p03142 p40213 1 8 5 (.live [0, 5, 1, 7] 14) = 7722 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 28), (.live [1, 0, 6] 28), (.live [2, 0, 6, 1] 28), (.live [3, 0, 6, 1] 28), (.live [4, 0, 6, 1] 28), (.live [5, 0, 6, 1] 28), (.live [6, 0] 28), (.live [7, 0] 28), (.live [8, 0] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n9d4m28u0_1 (join5 p03142p40213q1n9d4m28u1_0_6 (join5 p03142p40213q1n9d4m28u2_0_6_1 (join5 p03142p40213q1n9d4m28u3_0_6_1 (join5 p03142p40213q1n9d4m28u4_0_6_1 (join5 p03142p40213q1n9d4m28u5_0_6_1 (join5 p03142p40213q1n9d4m28u6_0 (join5 p03142p40213q1n9d4m28u7_0 (join5 p03142p40213q1n9d4m28u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_5 : value p03142 p40213 1 8 5 (.live [1, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_5 : value p03142 p40213 1 8 5 (.live [2, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_5 : value p03142 p40213 1 8 5 (.live [3, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_5 : value p03142 p40213 1 8 5 (.live [4, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_4 : value p03142 p40213 1 8 5 (.live [5, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_4 : value p03142 p40213 1 8 5 (.live [6, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u7_4 : value p03142 p40213 1 8 5 (.live [7, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u4_0_6_1 : value p03142 p40213 1 7 6 (.live [4, 0, 6, 1] 7) = 1088802 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 7] 14), (.live [1, 5] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m14u0_5_1_7 (join5 p03142p40213q1n8d5m15u1_5 (join5 p03142p40213q1n8d5m15u2_5 (join5 p03142p40213q1n8d5m15u3_5 (join5 p03142p40213q1n8d5m15u4_5 (join5 p03142p40213q1n8d5m15u5_4 (join5 p03142p40213q1n8d5m15u6_4 (join5 p03142p40213q1n8d5m15u7_4 doneSum5))))))))
theorem p03142p40213q1n10d3m24u0_2_1_8 : value p03142 p40213 1 10 3 (.live [0, 2, 1, 8] 24) = 325 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 16), (.live [1, 0, 3] 16), (.live [2, 0, 3, 1] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m16u0_1 (join5 p03142p40213q1n11d2m16u1_0_3 (join5 p03142p40213q1n11d2m16u2_0_3_1 (join5 p03142p40213q1n11d2m16u3_0 (join5 p03142p40213q1n11d2m16u4_0 (join5 p03142p40213q1n11d2m16u5_0 (join5 p03142p40213q1n11d2m16u6_0 (join5 p03142p40213q1n11d2m16u7_0 (join5 p03142p40213q1n11d2m16u8_0 (join5 p03142p40213q1n11d2m17u9_0 (join5 p03142p40213q1n11d2m17u10_0 doneSum5)))))))))))
theorem p03142p40213q1n9d4m28u1_0_7 : value p03142 p40213 1 9 4 (.live [1, 0, 7] 28) = 325 := by
  refine node p03142 p40213 (states := [(.live [0, 2, 1, 8] 24), (.live [1, 2] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m24u0_2_1_8 (join5 p03142p40213q1n10d3m24u1_2 (join5 p03142p40213q1n10d3m24u2_1 (join5 p03142p40213q1n10d3m24u3_1 (join5 p03142p40213q1n10d3m24u4_1 (join5 p03142p40213q1n10d3m24u5_1 (join5 p03142p40213q1n10d3m24u6_1 (join5 p03142p40213q1n10d3m24u7_1 (join5 p03142p40213q1n10d3m24u8_1 (join5 p03142p40213q1n10d3m24u9_1 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_3_1_8 : value p03142 p40213 1 10 3 (.live [0, 3, 1, 8] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 3, 1, 8] (by decide +kernel)
theorem p03142p40213q1n9d4m28u2_0_7_1 : value p03142 p40213 1 9 4 (.live [2, 0, 7, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 3, 1, 8] 25), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_3_1_8 (join5 p03142p40213q1n10d3m24u1_3 (join5 p03142p40213q1n10d3m24u2_3 (join5 p03142p40213q1n10d3m24u3_2 (join5 p03142p40213q1n10d3m24u4_2 (join5 p03142p40213q1n10d3m24u5_2 (join5 p03142p40213q1n10d3m24u6_2 (join5 p03142p40213q1n10d3m24u7_2 (join5 p03142p40213q1n10d3m24u8_2 (join5 p03142p40213q1n10d3m24u9_2 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_4_1_8 : value p03142 p40213 1 10 3 (.live [0, 4, 1, 8] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 4, 1, 8] (by decide +kernel)
theorem p03142p40213q1n9d4m28u3_0_7_1 : value p03142 p40213 1 9 4 (.live [3, 0, 7, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 8] 25), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_4_1_8 (join5 p03142p40213q1n10d3m24u1_4 (join5 p03142p40213q1n10d3m24u2_4 (join5 p03142p40213q1n10d3m24u3_4 (join5 p03142p40213q1n10d3m24u4_3 (join5 p03142p40213q1n10d3m24u5_3 (join5 p03142p40213q1n10d3m24u6_3 (join5 p03142p40213q1n10d3m24u7_3 (join5 p03142p40213q1n10d3m24u8_3 (join5 p03142p40213q1n10d3m24u9_3 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_5_1_8 : value p03142 p40213 1 10 3 (.live [0, 5, 1, 8] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 5, 1, 8] (by decide +kernel)
theorem p03142p40213q1n9d4m28u4_0_7_1 : value p03142 p40213 1 9 4 (.live [4, 0, 7, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 8] 25), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_5_1_8 (join5 p03142p40213q1n10d3m24u1_5 (join5 p03142p40213q1n10d3m24u2_5 (join5 p03142p40213q1n10d3m24u3_5 (join5 p03142p40213q1n10d3m24u4_5 (join5 p03142p40213q1n10d3m24u5_4 (join5 p03142p40213q1n10d3m24u6_4 (join5 p03142p40213q1n10d3m24u7_4 (join5 p03142p40213q1n10d3m24u8_4 (join5 p03142p40213q1n10d3m24u9_4 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_6_1_8 : value p03142 p40213 1 10 3 (.live [0, 6, 1, 8] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 6, 1, 8] (by decide +kernel)
theorem p03142p40213q1n9d4m28u5_0_7_1 : value p03142 p40213 1 9 4 (.live [5, 0, 7, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1, 8] 25), (.live [1, 6] 24), (.live [2, 6] 24), (.live [3, 6] 24), (.live [4, 6] 24), (.live [5, 6] 24), (.live [6, 5] 24), (.live [7, 5] 24), (.live [8, 5] 24), (.live [9, 5] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_6_1_8 (join5 p03142p40213q1n10d3m24u1_6 (join5 p03142p40213q1n10d3m24u2_6 (join5 p03142p40213q1n10d3m24u3_6 (join5 p03142p40213q1n10d3m24u4_6 (join5 p03142p40213q1n10d3m24u5_6 (join5 p03142p40213q1n10d3m24u6_5 (join5 p03142p40213q1n10d3m24u7_5 (join5 p03142p40213q1n10d3m24u8_5 (join5 p03142p40213q1n10d3m24u9_5 doneSum5))))))))))
theorem p03142p40213q1n10d3m25u0_7_1_8 : value p03142 p40213 1 10 3 (.live [0, 7, 1, 8] 25) = 1716 :=
  forced_value p03142 p40213 1 10 3 25 [0, 7, 1, 8] (by decide +kernel)
theorem p03142p40213q1n9d4m28u6_0_7_1 : value p03142 p40213 1 9 4 (.live [6, 0, 7, 1] 28) = 1716 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 1, 8] 25), (.live [1, 7] 24), (.live [2, 7] 24), (.live [3, 7] 24), (.live [4, 7] 24), (.live [5, 7] 24), (.live [6, 7] 24), (.live [7, 6] 24), (.live [8, 6] 24), (.live [9, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m25u0_7_1_8 (join5 p03142p40213q1n10d3m24u1_7 (join5 p03142p40213q1n10d3m24u2_7 (join5 p03142p40213q1n10d3m24u3_7 (join5 p03142p40213q1n10d3m24u4_7 (join5 p03142p40213q1n10d3m24u5_7 (join5 p03142p40213q1n10d3m24u6_7 (join5 p03142p40213q1n10d3m24u7_6 (join5 p03142p40213q1n10d3m24u8_6 (join5 p03142p40213q1n10d3m24u9_6 doneSum5))))))))))
theorem p03142p40213q1n8d5m14u0_6_1_7 : value p03142 p40213 1 8 5 (.live [0, 6, 1, 7] 14) = 9204 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 28), (.live [1, 0, 7] 28), (.live [2, 0, 7, 1] 28), (.live [3, 0, 7, 1] 28), (.live [4, 0, 7, 1] 28), (.live [5, 0, 7, 1] 28), (.live [6, 0, 7, 1] 28), (.live [7, 0] 28), (.live [8, 0] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n9d4m28u0_1 (join5 p03142p40213q1n9d4m28u1_0_7 (join5 p03142p40213q1n9d4m28u2_0_7_1 (join5 p03142p40213q1n9d4m28u3_0_7_1 (join5 p03142p40213q1n9d4m28u4_0_7_1 (join5 p03142p40213q1n9d4m28u5_0_7_1 (join5 p03142p40213q1n9d4m28u6_0_7_1 (join5 p03142p40213q1n9d4m28u7_0 (join5 p03142p40213q1n9d4m28u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_6 : value p03142 p40213 1 8 5 (.live [1, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_6 : value p03142 p40213 1 8 5 (.live [2, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_6 : value p03142 p40213 1 8 5 (.live [3, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_6 : value p03142 p40213 1 8 5 (.live [4, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_6 : value p03142 p40213 1 8 5 (.live [5, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_5 : value p03142 p40213 1 8 5 (.live [6, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u7_5 : value p03142 p40213 1 8 5 (.live [7, 5] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u5_0_6_1 : value p03142 p40213 1 7 6 (.live [5, 0, 6, 1] 7) = 1090284 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1, 7] 14), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m14u0_6_1_7 (join5 p03142p40213q1n8d5m15u1_6 (join5 p03142p40213q1n8d5m15u2_6 (join5 p03142p40213q1n8d5m15u3_6 (join5 p03142p40213q1n8d5m15u4_6 (join5 p03142p40213q1n8d5m15u5_6 (join5 p03142p40213q1n8d5m15u6_5 (join5 p03142p40213q1n8d5m15u7_5 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_7_1 : value p03142 p40213 1 8 5 (.live [0, 7, 1] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_7 : value p03142 p40213 1 8 5 (.live [1, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_7 : value p03142 p40213 1 8 5 (.live [2, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_7 : value p03142 p40213 1 8 5 (.live [3, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u4_7 : value p03142 p40213 1 8 5 (.live [4, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u5_7 : value p03142 p40213 1 8 5 (.live [5, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u6_7 : value p03142 p40213 1 8 5 (.live [6, 7] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u7_6 : value p03142 p40213 1 8 5 (.live [7, 6] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u6_0 : value p03142 p40213 1 7 6 (.live [6, 0] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 1] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_7_1 (join5 p03142p40213q1n8d5m15u1_7 (join5 p03142p40213q1n8d5m15u2_7 (join5 p03142p40213q1n8d5m15u3_7 (join5 p03142p40213q1n8d5m15u4_7 (join5 p03142p40213q1n8d5m15u5_7 (join5 p03142p40213q1n8d5m15u6_7 (join5 p03142p40213q1n8d5m15u7_6 doneSum5))))))))
theorem p03142p40213q1n6d7m3u0_5_1 : value p03142 p40213 1 6 7 (.live [0, 5, 1] 3) = 8041898 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 7), (.live [1, 0, 6] 7), (.live [2, 0, 6, 1] 7), (.live [3, 0, 6, 1] 7), (.live [4, 0, 6, 1] 7), (.live [5, 0, 6, 1] 7), (.live [6, 0] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n7d6m7u0_1 (join5 p03142p40213q1n7d6m7u1_0_6 (join5 p03142p40213q1n7d6m7u2_0_6_1 (join5 p03142p40213q1n7d6m7u3_0_6_1 (join5 p03142p40213q1n7d6m7u4_0_6_1 (join5 p03142p40213q1n7d6m7u5_0_6_1 (join5 p03142p40213q1n7d6m7u6_0 doneSum5)))))))
theorem p03142p40213q1n8d5m15u1_0_3 : value p03142 p40213 1 8 5 (.live [1, 0, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_0_3 : value p03142 p40213 1 8 5 (.live [2, 0, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u0_2 : value p03142 p40213 1 7 6 (.live [0, 2] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 15), (.live [1, 0, 3] 15), (.live [2, 0, 3] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_1 (join5 p03142p40213q1n8d5m15u1_0_3 (join5 p03142p40213q1n8d5m15u2_0_3 (join5 p03142p40213q1n8d5m15u3_0 (join5 p03142p40213q1n8d5m15u4_0 (join5 p03142p40213q1n8d5m15u5_0 (join5 p03142p40213q1n8d5m15u6_0 (join5 p03142p40213q1n8d5m15u7_0 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_2 : value p03142 p40213 1 8 5 (.live [0, 2] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_1_3 : value p03142 p40213 1 8 5 (.live [2, 1, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u1_2 : value p03142 p40213 1 7 6 (.live [1, 2] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 3] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_2 (join5 p03142p40213q1n8d5m15u1_2 (join5 p03142p40213q1n8d5m15u2_1_3 (join5 p03142p40213q1n8d5m15u3_1 (join5 p03142p40213q1n8d5m15u4_1 (join5 p03142p40213q1n8d5m15u5_1 (join5 p03142p40213q1n8d5m15u6_1 (join5 p03142p40213q1n8d5m15u7_1 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_3_2_7 : value p03142 p40213 1 8 5 (.live [0, 3, 2, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n12d1m16u0_3_1_11 : value p03142 p40213 1 12 1 (.live [0, 3, 1, 11] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u2_0_10 : value p03142 p40213 1 11 2 (.live [2, 0, 10] 24) = 1 := by
  refine node p03142 p40213 (states := [(.live [0, 3, 1, 11] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 16), (.live [10, 2] 16), (.live [11, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_3_1_11 (join5 p03142p40213q1n12d1m16u1_3 (join5 p03142p40213q1n12d1m16u2_3 (join5 p03142p40213q1n12d1m16u3_2 (join5 p03142p40213q1n12d1m16u4_2 (join5 p03142p40213q1n12d1m16u5_2 (join5 p03142p40213q1n12d1m16u6_2 (join5 p03142p40213q1n12d1m16u7_2 (join5 p03142p40213q1n12d1m16u8_2 (join5 p03142p40213q1n12d1m16u9_2 (join5 p03142p40213q1n12d1m16u10_2 (join5 p03142p40213q1n12d1m16u11_2 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u3_0_10_2 : value p03142 p40213 1 11 2 (.live [3, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 11] 17), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_4_1_11 (join5 p03142p40213q1n12d1m16u1_4 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3 (join5 p03142p40213q1n12d1m16u5_3 (join5 p03142p40213q1n12d1m16u6_3 (join5 p03142p40213q1n12d1m16u7_3 (join5 p03142p40213q1n12d1m16u8_3 (join5 p03142p40213q1n12d1m16u9_3 (join5 p03142p40213q1n12d1m16u10_3 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u4_0_10_2 : value p03142 p40213 1 11 2 (.live [4, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 11] 17), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_5_1_11 (join5 p03142p40213q1n12d1m16u1_5 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u5_0_10_2 : value p03142 p40213 1 11 2 (.live [5, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1, 11] 17), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_6_1_11 (join5 p03142p40213q1n12d1m16u1_6 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u6_0_10_2 : value p03142 p40213 1 11 2 (.live [6, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 1, 11] 17), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_7_1_11 (join5 p03142p40213q1n12d1m16u1_7 (join5 p03142p40213q1n12d1m16u2_7 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6 (join5 p03142p40213q1n12d1m16u8_6 (join5 p03142p40213q1n12d1m16u9_6 (join5 p03142p40213q1n12d1m16u10_6 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u7_0_10_2 : value p03142 p40213 1 11 2 (.live [7, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 1, 11] 17), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_8_1_11 (join5 p03142p40213q1n12d1m16u1_8 (join5 p03142p40213q1n12d1m16u2_8 (join5 p03142p40213q1n12d1m16u3_8 (join5 p03142p40213q1n12d1m16u4_8 (join5 p03142p40213q1n12d1m16u5_8 (join5 p03142p40213q1n12d1m16u6_8 (join5 p03142p40213q1n12d1m16u7_8 (join5 p03142p40213q1n12d1m16u8_7 (join5 p03142p40213q1n12d1m16u9_7 (join5 p03142p40213q1n12d1m16u10_7 (join5 p03142p40213q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u8_0_10_2 : value p03142 p40213 1 11 2 (.live [8, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 1, 11] 17), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_9_1_11 (join5 p03142p40213q1n12d1m16u1_9 (join5 p03142p40213q1n12d1m16u2_9 (join5 p03142p40213q1n12d1m16u3_9 (join5 p03142p40213q1n12d1m16u4_9 (join5 p03142p40213q1n12d1m16u5_9 (join5 p03142p40213q1n12d1m16u6_9 (join5 p03142p40213q1n12d1m16u7_9 (join5 p03142p40213q1n12d1m16u8_9 (join5 p03142p40213q1n12d1m16u9_8 (join5 p03142p40213q1n12d1m16u10_8 (join5 p03142p40213q1n12d1m16u11_8 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u9_0_10_2 : value p03142 p40213 1 11 2 (.live [9, 0, 10, 2] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 10, 1, 11] 17), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_10_1_11 (join5 p03142p40213q1n12d1m16u1_10 (join5 p03142p40213q1n12d1m16u2_10 (join5 p03142p40213q1n12d1m16u3_10 (join5 p03142p40213q1n12d1m16u4_10 (join5 p03142p40213q1n12d1m16u5_10 (join5 p03142p40213q1n12d1m16u6_10 (join5 p03142p40213q1n12d1m16u7_10 (join5 p03142p40213q1n12d1m16u8_10 (join5 p03142p40213q1n12d1m16u9_10 (join5 p03142p40213q1n12d1m16u10_9 (join5 p03142p40213q1n12d1m16u11_9 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u0_9_2 : value p03142 p40213 1 10 3 (.live [0, 9, 2] 28) = 93 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 24), (.live [1, 0, 10] 24), (.live [2, 0, 10] 24), (.live [3, 0, 10, 2] 24), (.live [4, 0, 10, 2] 24), (.live [5, 0, 10, 2] 24), (.live [6, 0, 10, 2] 24), (.live [7, 0, 10, 2] 24), (.live [8, 0, 10, 2] 24), (.live [9, 0, 10, 2] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_1 (join5 p03142p40213q1n11d2m24u1_0_10 (join5 p03142p40213q1n11d2m24u2_0_10 (join5 p03142p40213q1n11d2m24u3_0_10_2 (join5 p03142p40213q1n11d2m24u4_0_10_2 (join5 p03142p40213q1n11d2m24u5_0_10_2 (join5 p03142p40213q1n11d2m24u6_0_10_2 (join5 p03142p40213q1n11d2m24u7_0_10_2 (join5 p03142p40213q1n11d2m24u8_0_10_2 (join5 p03142p40213q1n11d2m24u9_0_10_2 (join5 p03142p40213q1n11d2m24u10_0 doneSum5)))))))))))
theorem p03142p40213q1n12d1m17u0_4_2_11 : value p03142 p40213 1 12 1 (.live [0, 4, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 4, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_4_2_11 : value p03142 p40213 1 12 1 (.live [1, 4, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 4, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u3_1_10_2 : value p03142 p40213 1 11 2 (.live [3, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 2, 11] 17), (.live [1, 4, 2, 11] 17), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_4_2_11 (join5 p03142p40213q1n12d1m17u1_4_2_11 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3 (join5 p03142p40213q1n12d1m16u5_3 (join5 p03142p40213q1n12d1m16u6_3 (join5 p03142p40213q1n12d1m16u7_3 (join5 p03142p40213q1n12d1m16u8_3 (join5 p03142p40213q1n12d1m16u9_3 (join5 p03142p40213q1n12d1m16u10_3 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_5_2_11 : value p03142 p40213 1 12 1 (.live [0, 5, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 5, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_5_2_11 : value p03142 p40213 1 12 1 (.live [1, 5, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 5, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u4_1_10_2 : value p03142 p40213 1 11 2 (.live [4, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 2, 11] 17), (.live [1, 5, 2, 11] 17), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_5_2_11 (join5 p03142p40213q1n12d1m17u1_5_2_11 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_6_2_11 : value p03142 p40213 1 12 1 (.live [0, 6, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 6, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_6_2_11 : value p03142 p40213 1 12 1 (.live [1, 6, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 6, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u5_1_10_2 : value p03142 p40213 1 11 2 (.live [5, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 2, 11] 17), (.live [1, 6, 2, 11] 17), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_6_2_11 (join5 p03142p40213q1n12d1m17u1_6_2_11 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_7_2_11 : value p03142 p40213 1 12 1 (.live [0, 7, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 7, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_7_2_11 : value p03142 p40213 1 12 1 (.live [1, 7, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 7, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u6_1_10_2 : value p03142 p40213 1 11 2 (.live [6, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 2, 11] 17), (.live [1, 7, 2, 11] 17), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_7_2_11 (join5 p03142p40213q1n12d1m17u1_7_2_11 (join5 p03142p40213q1n12d1m16u2_7 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6 (join5 p03142p40213q1n12d1m16u8_6 (join5 p03142p40213q1n12d1m16u9_6 (join5 p03142p40213q1n12d1m16u10_6 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_8_2_11 : value p03142 p40213 1 12 1 (.live [0, 8, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 8, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_8_2_11 : value p03142 p40213 1 12 1 (.live [1, 8, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 8, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u7_1_10_2 : value p03142 p40213 1 11 2 (.live [7, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 2, 11] 17), (.live [1, 8, 2, 11] 17), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_8_2_11 (join5 p03142p40213q1n12d1m17u1_8_2_11 (join5 p03142p40213q1n12d1m16u2_8 (join5 p03142p40213q1n12d1m16u3_8 (join5 p03142p40213q1n12d1m16u4_8 (join5 p03142p40213q1n12d1m16u5_8 (join5 p03142p40213q1n12d1m16u6_8 (join5 p03142p40213q1n12d1m16u7_8 (join5 p03142p40213q1n12d1m16u8_7 (join5 p03142p40213q1n12d1m16u9_7 (join5 p03142p40213q1n12d1m16u10_7 (join5 p03142p40213q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_9_2_11 : value p03142 p40213 1 12 1 (.live [0, 9, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 9, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_9_2_11 : value p03142 p40213 1 12 1 (.live [1, 9, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 9, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u8_1_10_2 : value p03142 p40213 1 11 2 (.live [8, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 2, 11] 17), (.live [1, 9, 2, 11] 17), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_9_2_11 (join5 p03142p40213q1n12d1m17u1_9_2_11 (join5 p03142p40213q1n12d1m16u2_9 (join5 p03142p40213q1n12d1m16u3_9 (join5 p03142p40213q1n12d1m16u4_9 (join5 p03142p40213q1n12d1m16u5_9 (join5 p03142p40213q1n12d1m16u6_9 (join5 p03142p40213q1n12d1m16u7_9 (join5 p03142p40213q1n12d1m16u8_9 (join5 p03142p40213q1n12d1m16u9_8 (join5 p03142p40213q1n12d1m16u10_8 (join5 p03142p40213q1n12d1m16u11_8 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_10_2_11 : value p03142 p40213 1 12 1 (.live [0, 10, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 10, 2, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_10_2_11 : value p03142 p40213 1 12 1 (.live [1, 10, 2, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 10, 2, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u9_1_10_2 : value p03142 p40213 1 11 2 (.live [9, 1, 10, 2] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 10, 2, 11] 17), (.live [1, 10, 2, 11] 17), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_10_2_11 (join5 p03142p40213q1n12d1m17u1_10_2_11 (join5 p03142p40213q1n12d1m16u2_10 (join5 p03142p40213q1n12d1m16u3_10 (join5 p03142p40213q1n12d1m16u4_10 (join5 p03142p40213q1n12d1m16u5_10 (join5 p03142p40213q1n12d1m16u6_10 (join5 p03142p40213q1n12d1m16u7_10 (join5 p03142p40213q1n12d1m16u8_10 (join5 p03142p40213q1n12d1m16u9_10 (join5 p03142p40213q1n12d1m16u10_9 (join5 p03142p40213q1n12d1m16u11_9 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u1_9_2 : value p03142 p40213 1 10 3 (.live [1, 9, 2] 28) = 184 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 24), (.live [1, 2] 24), (.live [2, 1, 10] 24), (.live [3, 1, 10, 2] 24), (.live [4, 1, 10, 2] 24), (.live [5, 1, 10, 2] 24), (.live [6, 1, 10, 2] 24), (.live [7, 1, 10, 2] 24), (.live [8, 1, 10, 2] 24), (.live [9, 1, 10, 2] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_2 (join5 p03142p40213q1n11d2m24u1_2 (join5 p03142p40213q1n11d2m24u2_1_10 (join5 p03142p40213q1n11d2m24u3_1_10_2 (join5 p03142p40213q1n11d2m24u4_1_10_2 (join5 p03142p40213q1n11d2m24u5_1_10_2 (join5 p03142p40213q1n11d2m24u6_1_10_2 (join5 p03142p40213q1n11d2m24u7_1_10_2 (join5 p03142p40213q1n11d2m24u8_1_10_2 (join5 p03142p40213q1n11d2m24u9_1_10_2 (join5 p03142p40213q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p40213q1n9d4m30u8_1 : value p03142 p40213 1 9 4 (.live [8, 1] 30) = 462 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 2] 28), (.live [1, 9, 2] 28), (.live [2, 9] 28), (.live [3, 9] 28), (.live [4, 9] 28), (.live [5, 9] 28), (.live [6, 9] 28), (.live [7, 9] 28), (.live [8, 9] 28), (.live [9, 8] 28)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n10d3m28u0_9_2 (join5 p03142p40213q1n10d3m28u1_9_2 (join5 p03142p40213q1n10d3m28u2_9 (join5 p03142p40213q1n10d3m28u3_9 (join5 p03142p40213q1n10d3m28u4_9 (join5 p03142p40213q1n10d3m28u5_9 (join5 p03142p40213q1n10d3m28u6_9 (join5 p03142p40213q1n10d3m28u7_9 (join5 p03142p40213q1n10d3m28u8_9 (join5 p03142p40213q1n10d3m28u9_8 doneSum5))))))))))
theorem p03142p40213q1n8d5m15u1_3_2_7 : value p03142 p40213 1 8 5 (.live [1, 3, 2, 7] 15) = 137742 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 1] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_1 doneSum5)))))))))
theorem p03142p40213q1n7d6m7u2_1_6 : value p03142 p40213 1 7 6 (.live [2, 1, 6] 7) = 1201968 := by
  refine node p03142 p40213 (states := [(.live [0, 3, 2, 7] 15), (.live [1, 3, 2, 7] 15), (.live [2, 3] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_3_2_7 (join5 p03142p40213q1n8d5m15u1_3_2_7 (join5 p03142p40213q1n8d5m15u2_3 (join5 p03142p40213q1n8d5m15u3_2 (join5 p03142p40213q1n8d5m15u4_2 (join5 p03142p40213q1n8d5m15u5_2 (join5 p03142p40213q1n8d5m15u6_2 (join5 p03142p40213q1n8d5m15u7_2 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_4_2_7 : value p03142 p40213 1 8 5 (.live [0, 4, 2, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_4_2_7 : value p03142 p40213 1 8 5 (.live [1, 4, 2, 7] 15) = 137742 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 1] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_1 doneSum5)))))))))
theorem p03142p40213q1n7d6m7u3_1_6 : value p03142 p40213 1 7 6 (.live [3, 1, 6] 7) = 1201968 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 2, 7] 15), (.live [1, 4, 2, 7] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_4_2_7 (join5 p03142p40213q1n8d5m15u1_4_2_7 (join5 p03142p40213q1n8d5m15u2_4 (join5 p03142p40213q1n8d5m15u3_4 (join5 p03142p40213q1n8d5m15u4_3 (join5 p03142p40213q1n8d5m15u5_3 (join5 p03142p40213q1n8d5m15u6_3 (join5 p03142p40213q1n8d5m15u7_3 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_5_2_7 : value p03142 p40213 1 8 5 (.live [0, 5, 2, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_5_2_7 : value p03142 p40213 1 8 5 (.live [1, 5, 2, 7] 15) = 137742 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 1] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_1 doneSum5)))))))))
theorem p03142p40213q1n7d6m7u4_1_6 : value p03142 p40213 1 7 6 (.live [4, 1, 6] 7) = 1201968 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 2, 7] 15), (.live [1, 5, 2, 7] 15), (.live [2, 5] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_5_2_7 (join5 p03142p40213q1n8d5m15u1_5_2_7 (join5 p03142p40213q1n8d5m15u2_5 (join5 p03142p40213q1n8d5m15u3_5 (join5 p03142p40213q1n8d5m15u4_5 (join5 p03142p40213q1n8d5m15u5_4 (join5 p03142p40213q1n8d5m15u6_4 (join5 p03142p40213q1n8d5m15u7_4 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_6_2_7 : value p03142 p40213 1 8 5 (.live [0, 6, 2, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_6_2_7 : value p03142 p40213 1 8 5 (.live [1, 6, 2, 7] 15) = 137742 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 1] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_1 doneSum5)))))))))
theorem p03142p40213q1n7d6m7u5_1_6 : value p03142 p40213 1 7 6 (.live [5, 1, 6] 7) = 1201968 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 2, 7] 15), (.live [1, 6, 2, 7] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_6_2_7 (join5 p03142p40213q1n8d5m15u1_6_2_7 (join5 p03142p40213q1n8d5m15u2_6 (join5 p03142p40213q1n8d5m15u3_6 (join5 p03142p40213q1n8d5m15u4_6 (join5 p03142p40213q1n8d5m15u5_6 (join5 p03142p40213q1n8d5m15u6_5 (join5 p03142p40213q1n8d5m15u7_5 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_7_2 : value p03142 p40213 1 8 5 (.live [0, 7, 2] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_7_2 : value p03142 p40213 1 8 5 (.live [1, 7, 2] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u6_1 : value p03142 p40213 1 7 6 (.live [6, 1] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 2] 15), (.live [1, 7, 2] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_7_2 (join5 p03142p40213q1n8d5m15u1_7_2 (join5 p03142p40213q1n8d5m15u2_7 (join5 p03142p40213q1n8d5m15u3_7 (join5 p03142p40213q1n8d5m15u4_7 (join5 p03142p40213q1n8d5m15u5_7 (join5 p03142p40213q1n8d5m15u6_7 (join5 p03142p40213q1n8d5m15u7_6 doneSum5))))))))
theorem p03142p40213q1n6d7m3u1_5 : value p03142 p40213 1 6 7 (.live [1, 5] 3) = 8514432 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 6] 7), (.live [3, 1, 6] 7), (.live [4, 1, 6] 7), (.live [5, 1, 6] 7), (.live [6, 1] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n7d6m7u0_2 (join5 p03142p40213q1n7d6m7u1_2 (join5 p03142p40213q1n7d6m7u2_1_6 (join5 p03142p40213q1n7d6m7u3_1_6 (join5 p03142p40213q1n7d6m7u4_1_6 (join5 p03142p40213q1n7d6m7u5_1_6 (join5 p03142p40213q1n7d6m7u6_1 doneSum5)))))))
theorem p03142p40213q1n8d5m15u1_0_4 : value p03142 p40213 1 8 5 (.live [1, 0, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u2_0_4 : value p03142 p40213 1 8 5 (.live [2, 0, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_0_4 : value p03142 p40213 1 8 5 (.live [3, 0, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u0_3 : value p03142 p40213 1 7 6 (.live [0, 3] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 15), (.live [1, 0, 4] 15), (.live [2, 0, 4] 15), (.live [3, 0, 4] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_1 (join5 p03142p40213q1n8d5m15u1_0_4 (join5 p03142p40213q1n8d5m15u2_0_4 (join5 p03142p40213q1n8d5m15u3_0_4 (join5 p03142p40213q1n8d5m15u4_0 (join5 p03142p40213q1n8d5m15u5_0 (join5 p03142p40213q1n8d5m15u6_0 (join5 p03142p40213q1n8d5m15u7_0 doneSum5))))))))
theorem p03142p40213q1n8d5m15u2_1_4 : value p03142 p40213 1 8 5 (.live [2, 1, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_1_4 : value p03142 p40213 1 8 5 (.live [3, 1, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u1_3 : value p03142 p40213 1 7 6 (.live [1, 3] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 4] 15), (.live [3, 1, 4] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_2 (join5 p03142p40213q1n8d5m15u1_2 (join5 p03142p40213q1n8d5m15u2_1_4 (join5 p03142p40213q1n8d5m15u3_1_4 (join5 p03142p40213q1n8d5m15u4_1 (join5 p03142p40213q1n8d5m15u5_1 (join5 p03142p40213q1n8d5m15u6_1 (join5 p03142p40213q1n8d5m15u7_1 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_3 : value p03142 p40213 1 8 5 (.live [0, 3] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n8d5m15u3_2_4 : value p03142 p40213 1 8 5 (.live [3, 2, 4] 15) = 154440 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) doneSum5)))))))))
theorem p03142p40213q1n7d6m7u2_3 : value p03142 p40213 1 7 6 (.live [2, 3] 7) = 1235520 := by
  refine node p03142 p40213 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 4] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n8d5m15u0_3 (join5 p03142p40213q1n8d5m15u1_3 (join5 p03142p40213q1n8d5m15u2_3 (join5 p03142p40213q1n8d5m15u3_2_4 (join5 p03142p40213q1n8d5m15u4_2 (join5 p03142p40213q1n8d5m15u5_2 (join5 p03142p40213q1n8d5m15u6_2 (join5 p03142p40213q1n8d5m15u7_2 doneSum5))))))))
theorem p03142p40213q1n8d5m15u0_4_3_7 : value p03142 p40213 1 8 5 (.live [0, 4, 3, 7] 15) = 137586 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 0] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_0 doneSum5)))))))))
theorem p03142p40213q1n8d5m15u1_4_3_7 : value p03142 p40213 1 8 5 (.live [1, 4, 3, 7] 15) = 137742 := by
  refine node p03142 p40213 (states := [.full, .full, .full, .full, .full, .full, .full, .full, (.live [8, 1] 30)]) (by decide +kernel) ?_
  exact (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 (full p03142 p40213 1 9 4) (join5 p03142p40213q1n9d4m30u8_1 doneSum5)))))))))
theorem p03142p40213q1n12d1m16u0_4_1_11 : value p03142 p40213 1 12 1 (.live [0, 4, 1, 11] 16) = 1 := by
  decide +kernel
theorem p03142p40213q1n11d2m24u3_0_10 : value p03142 p40213 1 11 2 (.live [3, 0, 10] 24) = 1 := by
  refine node p03142 p40213 (states := [(.live [0, 4, 1, 11] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 16), (.live [10, 3] 16), (.live [11, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m16u0_4_1_11 (join5 p03142p40213q1n12d1m16u1_4 (join5 p03142p40213q1n12d1m16u2_4 (join5 p03142p40213q1n12d1m16u3_4 (join5 p03142p40213q1n12d1m16u4_3 (join5 p03142p40213q1n12d1m16u5_3 (join5 p03142p40213q1n12d1m16u6_3 (join5 p03142p40213q1n12d1m16u7_3 (join5 p03142p40213q1n12d1m16u8_3 (join5 p03142p40213q1n12d1m16u9_3 (join5 p03142p40213q1n12d1m16u10_3 (join5 p03142p40213q1n12d1m16u11_3 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u4_0_10_3 : value p03142 p40213 1 11 2 (.live [4, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 1, 11] 17), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_5_1_11 (join5 p03142p40213q1n12d1m16u1_5 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u5_0_10_3 : value p03142 p40213 1 11 2 (.live [5, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 1, 11] 17), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_6_1_11 (join5 p03142p40213q1n12d1m16u1_6 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u6_0_10_3 : value p03142 p40213 1 11 2 (.live [6, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 1, 11] 17), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_7_1_11 (join5 p03142p40213q1n12d1m16u1_7 (join5 p03142p40213q1n12d1m16u2_7 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6 (join5 p03142p40213q1n12d1m16u8_6 (join5 p03142p40213q1n12d1m16u9_6 (join5 p03142p40213q1n12d1m16u10_6 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u7_0_10_3 : value p03142 p40213 1 11 2 (.live [7, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 1, 11] 17), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_8_1_11 (join5 p03142p40213q1n12d1m16u1_8 (join5 p03142p40213q1n12d1m16u2_8 (join5 p03142p40213q1n12d1m16u3_8 (join5 p03142p40213q1n12d1m16u4_8 (join5 p03142p40213q1n12d1m16u5_8 (join5 p03142p40213q1n12d1m16u6_8 (join5 p03142p40213q1n12d1m16u7_8 (join5 p03142p40213q1n12d1m16u8_7 (join5 p03142p40213q1n12d1m16u9_7 (join5 p03142p40213q1n12d1m16u10_7 (join5 p03142p40213q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u8_0_10_3 : value p03142 p40213 1 11 2 (.live [8, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 1, 11] 17), (.live [1, 9] 16), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_9_1_11 (join5 p03142p40213q1n12d1m16u1_9 (join5 p03142p40213q1n12d1m16u2_9 (join5 p03142p40213q1n12d1m16u3_9 (join5 p03142p40213q1n12d1m16u4_9 (join5 p03142p40213q1n12d1m16u5_9 (join5 p03142p40213q1n12d1m16u6_9 (join5 p03142p40213q1n12d1m16u7_9 (join5 p03142p40213q1n12d1m16u8_9 (join5 p03142p40213q1n12d1m16u9_8 (join5 p03142p40213q1n12d1m16u10_8 (join5 p03142p40213q1n12d1m16u11_8 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u9_0_10_3 : value p03142 p40213 1 11 2 (.live [9, 0, 10, 3] 24) = 13 := by
  refine node p03142 p40213 (states := [(.live [0, 10, 1, 11] 17), (.live [1, 10] 16), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_10_1_11 (join5 p03142p40213q1n12d1m16u1_10 (join5 p03142p40213q1n12d1m16u2_10 (join5 p03142p40213q1n12d1m16u3_10 (join5 p03142p40213q1n12d1m16u4_10 (join5 p03142p40213q1n12d1m16u5_10 (join5 p03142p40213q1n12d1m16u6_10 (join5 p03142p40213q1n12d1m16u7_10 (join5 p03142p40213q1n12d1m16u8_10 (join5 p03142p40213q1n12d1m16u9_10 (join5 p03142p40213q1n12d1m16u10_9 (join5 p03142p40213q1n12d1m16u11_9 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u0_9_3 : value p03142 p40213 1 10 3 (.live [0, 9, 3] 28) = 81 := by
  refine node p03142 p40213 (states := [(.live [0, 1] 24), (.live [1, 0, 10] 24), (.live [2, 0, 10] 24), (.live [3, 0, 10] 24), (.live [4, 0, 10, 3] 24), (.live [5, 0, 10, 3] 24), (.live [6, 0, 10, 3] 24), (.live [7, 0, 10, 3] 24), (.live [8, 0, 10, 3] 24), (.live [9, 0, 10, 3] 24), (.live [10, 0] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_1 (join5 p03142p40213q1n11d2m24u1_0_10 (join5 p03142p40213q1n11d2m24u2_0_10 (join5 p03142p40213q1n11d2m24u3_0_10 (join5 p03142p40213q1n11d2m24u4_0_10_3 (join5 p03142p40213q1n11d2m24u5_0_10_3 (join5 p03142p40213q1n11d2m24u6_0_10_3 (join5 p03142p40213q1n11d2m24u7_0_10_3 (join5 p03142p40213q1n11d2m24u8_0_10_3 (join5 p03142p40213q1n11d2m24u9_0_10_3 (join5 p03142p40213q1n11d2m24u10_0 doneSum5)))))))))))
theorem p03142p40213q1n11d2m24u4_1_10_3 : value p03142 p40213 1 11 2 (.live [4, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 2, 11] 17), (.live [1, 5, 2, 11] 17), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_5_2_11 (join5 p03142p40213q1n12d1m17u1_5_2_11 (join5 p03142p40213q1n12d1m16u2_5 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u5_1_10_3 : value p03142 p40213 1 11 2 (.live [5, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 2, 11] 17), (.live [1, 6, 2, 11] 17), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_6_2_11 (join5 p03142p40213q1n12d1m17u1_6_2_11 (join5 p03142p40213q1n12d1m16u2_6 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u6_1_10_3 : value p03142 p40213 1 11 2 (.live [6, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 2, 11] 17), (.live [1, 7, 2, 11] 17), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_7_2_11 (join5 p03142p40213q1n12d1m17u1_7_2_11 (join5 p03142p40213q1n12d1m16u2_7 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6 (join5 p03142p40213q1n12d1m16u8_6 (join5 p03142p40213q1n12d1m16u9_6 (join5 p03142p40213q1n12d1m16u10_6 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u7_1_10_3 : value p03142 p40213 1 11 2 (.live [7, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 8, 2, 11] 17), (.live [1, 8, 2, 11] 17), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16), (.live [11, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_8_2_11 (join5 p03142p40213q1n12d1m17u1_8_2_11 (join5 p03142p40213q1n12d1m16u2_8 (join5 p03142p40213q1n12d1m16u3_8 (join5 p03142p40213q1n12d1m16u4_8 (join5 p03142p40213q1n12d1m16u5_8 (join5 p03142p40213q1n12d1m16u6_8 (join5 p03142p40213q1n12d1m16u7_8 (join5 p03142p40213q1n12d1m16u8_7 (join5 p03142p40213q1n12d1m16u9_7 (join5 p03142p40213q1n12d1m16u10_7 (join5 p03142p40213q1n12d1m16u11_7 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u8_1_10_3 : value p03142 p40213 1 11 2 (.live [8, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 9, 2, 11] 17), (.live [1, 9, 2, 11] 17), (.live [2, 9] 16), (.live [3, 9] 16), (.live [4, 9] 16), (.live [5, 9] 16), (.live [6, 9] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16), (.live [10, 8] 16), (.live [11, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_9_2_11 (join5 p03142p40213q1n12d1m17u1_9_2_11 (join5 p03142p40213q1n12d1m16u2_9 (join5 p03142p40213q1n12d1m16u3_9 (join5 p03142p40213q1n12d1m16u4_9 (join5 p03142p40213q1n12d1m16u5_9 (join5 p03142p40213q1n12d1m16u6_9 (join5 p03142p40213q1n12d1m16u7_9 (join5 p03142p40213q1n12d1m16u8_9 (join5 p03142p40213q1n12d1m16u9_8 (join5 p03142p40213q1n12d1m16u10_8 (join5 p03142p40213q1n12d1m16u11_8 doneSum5))))))))))))
theorem p03142p40213q1n11d2m24u9_1_10_3 : value p03142 p40213 1 11 2 (.live [9, 1, 10, 3] 24) = 26 := by
  refine node p03142 p40213 (states := [(.live [0, 10, 2, 11] 17), (.live [1, 10, 2, 11] 17), (.live [2, 10] 16), (.live [3, 10] 16), (.live [4, 10] 16), (.live [5, 10] 16), (.live [6, 10] 16), (.live [7, 10] 16), (.live [8, 10] 16), (.live [9, 10] 16), (.live [10, 9] 16), (.live [11, 9] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_10_2_11 (join5 p03142p40213q1n12d1m17u1_10_2_11 (join5 p03142p40213q1n12d1m16u2_10 (join5 p03142p40213q1n12d1m16u3_10 (join5 p03142p40213q1n12d1m16u4_10 (join5 p03142p40213q1n12d1m16u5_10 (join5 p03142p40213q1n12d1m16u6_10 (join5 p03142p40213q1n12d1m16u7_10 (join5 p03142p40213q1n12d1m16u8_10 (join5 p03142p40213q1n12d1m16u9_10 (join5 p03142p40213q1n12d1m16u10_9 (join5 p03142p40213q1n12d1m16u11_9 doneSum5))))))))))))
theorem p03142p40213q1n10d3m28u1_9_3 : value p03142 p40213 1 10 3 (.live [1, 9, 3] 28) = 160 := by
  refine node p03142 p40213 (states := [(.live [0, 2] 24), (.live [1, 2] 24), (.live [2, 1, 10] 24), (.live [3, 1, 10] 24), (.live [4, 1, 10, 3] 24), (.live [5, 1, 10, 3] 24), (.live [6, 1, 10, 3] 24), (.live [7, 1, 10, 3] 24), (.live [8, 1, 10, 3] 24), (.live [9, 1, 10, 3] 24), (.live [10, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n11d2m24u0_2 (join5 p03142p40213q1n11d2m24u1_2 (join5 p03142p40213q1n11d2m24u2_1_10 (join5 p03142p40213q1n11d2m24u3_1_10 (join5 p03142p40213q1n11d2m24u4_1_10_3 (join5 p03142p40213q1n11d2m24u5_1_10_3 (join5 p03142p40213q1n11d2m24u6_1_10_3 (join5 p03142p40213q1n11d2m24u7_1_10_3 (join5 p03142p40213q1n11d2m24u8_1_10_3 (join5 p03142p40213q1n11d2m24u9_1_10_3 (join5 p03142p40213q1n11d2m24u10_1 doneSum5)))))))))))
theorem p03142p40213q1n12d1m17u0_5_3_11 : value p03142 p40213 1 12 1 (.live [0, 5, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 5, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_5_3_11 : value p03142 p40213 1 12 1 (.live [1, 5, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 5, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u2_5_3_11 : value p03142 p40213 1 12 1 (.live [2, 5, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [2, 5, 3, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u4_2_10_3 : value p03142 p40213 1 11 2 (.live [4, 2, 10, 3] 24) = 39 := by
  refine node p03142 p40213 (states := [(.live [0, 5, 3, 11] 17), (.live [1, 5, 3, 11] 17), (.live [2, 5, 3, 11] 17), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16), (.live [11, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_5_3_11 (join5 p03142p40213q1n12d1m17u1_5_3_11 (join5 p03142p40213q1n12d1m17u2_5_3_11 (join5 p03142p40213q1n12d1m16u3_5 (join5 p03142p40213q1n12d1m16u4_5 (join5 p03142p40213q1n12d1m16u5_4 (join5 p03142p40213q1n12d1m16u6_4 (join5 p03142p40213q1n12d1m16u7_4 (join5 p03142p40213q1n12d1m16u8_4 (join5 p03142p40213q1n12d1m16u9_4 (join5 p03142p40213q1n12d1m16u10_4 (join5 p03142p40213q1n12d1m16u11_4 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_6_3_11 : value p03142 p40213 1 12 1 (.live [0, 6, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 6, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_6_3_11 : value p03142 p40213 1 12 1 (.live [1, 6, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 6, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u2_6_3_11 : value p03142 p40213 1 12 1 (.live [2, 6, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [2, 6, 3, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u5_2_10_3 : value p03142 p40213 1 11 2 (.live [5, 2, 10, 3] 24) = 39 := by
  refine node p03142 p40213 (states := [(.live [0, 6, 3, 11] 17), (.live [1, 6, 3, 11] 17), (.live [2, 6, 3, 11] 17), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16), (.live [11, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_6_3_11 (join5 p03142p40213q1n12d1m17u1_6_3_11 (join5 p03142p40213q1n12d1m17u2_6_3_11 (join5 p03142p40213q1n12d1m16u3_6 (join5 p03142p40213q1n12d1m16u4_6 (join5 p03142p40213q1n12d1m16u5_6 (join5 p03142p40213q1n12d1m16u6_5 (join5 p03142p40213q1n12d1m16u7_5 (join5 p03142p40213q1n12d1m16u8_5 (join5 p03142p40213q1n12d1m16u9_5 (join5 p03142p40213q1n12d1m16u10_5 (join5 p03142p40213q1n12d1m16u11_5 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_7_3_11 : value p03142 p40213 1 12 1 (.live [0, 7, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 7, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_7_3_11 : value p03142 p40213 1 12 1 (.live [1, 7, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 7, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u2_7_3_11 : value p03142 p40213 1 12 1 (.live [2, 7, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [2, 7, 3, 11] (by decide +kernel)
theorem p03142p40213q1n11d2m24u6_2_10_3 : value p03142 p40213 1 11 2 (.live [6, 2, 10, 3] 24) = 39 := by
  refine node p03142 p40213 (states := [(.live [0, 7, 3, 11] 17), (.live [1, 7, 3, 11] 17), (.live [2, 7, 3, 11] 17), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16), (.live [11, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p40213q1n12d1m17u0_7_3_11 (join5 p03142p40213q1n12d1m17u1_7_3_11 (join5 p03142p40213q1n12d1m17u2_7_3_11 (join5 p03142p40213q1n12d1m16u3_7 (join5 p03142p40213q1n12d1m16u4_7 (join5 p03142p40213q1n12d1m16u5_7 (join5 p03142p40213q1n12d1m16u6_7 (join5 p03142p40213q1n12d1m16u7_6 (join5 p03142p40213q1n12d1m16u8_6 (join5 p03142p40213q1n12d1m16u9_6 (join5 p03142p40213q1n12d1m16u10_6 (join5 p03142p40213q1n12d1m16u11_6 doneSum5))))))))))))
theorem p03142p40213q1n12d1m17u0_8_3_11 : value p03142 p40213 1 12 1 (.live [0, 8, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [0, 8, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u1_8_3_11 : value p03142 p40213 1 12 1 (.live [1, 8, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [1, 8, 3, 11] (by decide +kernel)
theorem p03142p40213q1n12d1m17u2_8_3_11 : value p03142 p40213 1 12 1 (.live [2, 8, 3, 11] 17) = 13 :=
  forced_value p03142 p40213 1 12 1 17 [2, 8, 3, 11] (by decide +kernel)
end Races.Cert
