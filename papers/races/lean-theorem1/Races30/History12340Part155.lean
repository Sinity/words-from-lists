import Races30.History12340Part154
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p12340p40123q1n11d2m16u5_8_9_4 : value p12340 p40123 1 11 2 (.live [5, 8, 9, 4] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 9, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_6_9_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_8_9_4 : value p12340 p40123 1 11 2 (.live [6, 8, 9, 4] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 9, 10] 1), (.live [6, 7, 9, 10] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_7_9_10 (join5 p12340p40123q1n12d1m1u6_7_9_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_8_9_4 : value p12340 p40123 1 11 2 (.live [7, 8, 9, 4] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 8, 9, 10] 1), (.live [6, 8, 9, 10] 1), (.live [7, 8, 9, 10] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_8_9_10 (join5 p12340p40123q1n12d1m1u6_8_9_10 (join5 p12340p40123q1n12d1m1u7_8_9_10 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u7_8_4 : value p12340 p40123 1 10 3 (.live [7, 8, 4] 24) = 78 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 9] 16), (.live [1, 8, 9] 16), (.live [2, 8, 9] 16), (.live [3, 8, 9] 16), (.live [4, 8, 9] 16), (.live [5, 8, 9, 4] 16), (.live [6, 8, 9, 4] 16), (.live [7, 8, 9, 4] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_8_9 (join5 p12340p40123q1n11d2m16u1_8_9 (join5 p12340p40123q1n11d2m16u2_8_9 (join5 p12340p40123q1n11d2m16u3_8_9 (join5 p12340p40123q1n11d2m16u4_8_9 (join5 p12340p40123q1n11d2m16u5_8_9_4 (join5 p12340p40123q1n11d2m16u6_8_9_4 (join5 p12340p40123q1n11d2m16u7_8_9_4 (join5 p12340p40123q1n11d2m16u8_7 (join5 p12340p40123q1n11d2m16u9_7 (join5 p12340p40123q1n11d2m16u10_7 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u7_4 : value p12340 p40123 1 9 4 (.live [7, 4] 28) = 130 := by
  refine node p12340 p40123 (states := [(.live [0, 8] 24), (.live [1, 8] 24), (.live [2, 8] 24), (.live [3, 8] 24), (.live [4, 8] 24), (.live [5, 8, 4] 24), (.live [6, 8, 4] 24), (.live [7, 8, 4] 24), (.live [8, 7] 24), (.live [9, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_8 (join5 p12340p40123q1n10d3m24u1_8 (join5 p12340p40123q1n10d3m24u2_8 (join5 p12340p40123q1n10d3m24u3_8 (join5 p12340p40123q1n10d3m24u4_8 (join5 p12340p40123q1n10d3m24u5_8_4 (join5 p12340p40123q1n10d3m24u6_8_4 (join5 p12340p40123q1n10d3m24u7_8_4 (join5 p12340p40123q1n10d3m24u8_7 (join5 p12340p40123q1n10d3m24u9_7 doneSum5))))))))))
theorem p12340p40123q1n11d2m16u4_5_10 : value p12340 p40123 1 11 2 (.live [4, 5, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u4_9 : value p12340 p40123 1 10 3 (.live [4, 9] 24) = 0 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 10] 16), (.live [1, 5, 10] 16), (.live [2, 5, 10] 16), (.live [3, 5, 10] 16), (.live [4, 5, 10] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 16), (.live [10, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_5_10 (join5 p12340p40123q1n11d2m16u1_5_10 (join5 p12340p40123q1n11d2m16u2_5_10 (join5 p12340p40123q1n11d2m16u3_5_10 (join5 p12340p40123q1n11d2m16u4_5_10 (join5 p12340p40123q1n11d2m16u5_4 (join5 p12340p40123q1n11d2m16u6_4 (join5 p12340p40123q1n11d2m16u7_4 (join5 p12340p40123q1n11d2m16u8_4 (join5 p12340p40123q1n11d2m16u9_4 (join5 p12340p40123q1n11d2m16u10_4 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u4_6_10 : value p12340 p40123 1 11 2 (.live [4, 6, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_6_10_4 : value p12340 p40123 1 11 2 (.live [5, 6, 10, 4] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 7, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_6_7_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u5_9_4 : value p12340 p40123 1 10 3 (.live [5, 9, 4] 24) = 13 := by
  refine node p12340 p40123 (states := [(.live [0, 6, 10] 16), (.live [1, 6, 10] 16), (.live [2, 6, 10] 16), (.live [3, 6, 10] 16), (.live [4, 6, 10] 16), (.live [5, 6, 10, 4] 16), (.live [6, 5] 16), (.live [7, 5] 16), (.live [8, 5] 16), (.live [9, 5] 16), (.live [10, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_6_10 (join5 p12340p40123q1n11d2m16u1_6_10 (join5 p12340p40123q1n11d2m16u2_6_10 (join5 p12340p40123q1n11d2m16u3_6_10 (join5 p12340p40123q1n11d2m16u4_6_10 (join5 p12340p40123q1n11d2m16u5_6_10_4 (join5 p12340p40123q1n11d2m16u6_5 (join5 p12340p40123q1n11d2m16u7_5 (join5 p12340p40123q1n11d2m16u8_5 (join5 p12340p40123q1n11d2m16u9_5 (join5 p12340p40123q1n11d2m16u10_5 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u4_7_10 : value p12340 p40123 1 11 2 (.live [4, 7, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_7_10_4 : value p12340 p40123 1 11 2 (.live [5, 7, 10, 4] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 8, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_6_8_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_7_10_4 : value p12340 p40123 1 11 2 (.live [6, 7, 10, 4] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 8, 11] 1), (.live [6, 7, 8, 11] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_7_8_11 (join5 p12340p40123q1n12d1m1u6_7_8_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u6_9_4 : value p12340 p40123 1 10 3 (.live [6, 9, 4] 24) = 39 := by
  refine node p12340 p40123 (states := [(.live [0, 7, 10] 16), (.live [1, 7, 10] 16), (.live [2, 7, 10] 16), (.live [3, 7, 10] 16), (.live [4, 7, 10] 16), (.live [5, 7, 10, 4] 16), (.live [6, 7, 10, 4] 16), (.live [7, 6] 16), (.live [8, 6] 16), (.live [9, 6] 16), (.live [10, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_7_10 (join5 p12340p40123q1n11d2m16u1_7_10 (join5 p12340p40123q1n11d2m16u2_7_10 (join5 p12340p40123q1n11d2m16u3_7_10 (join5 p12340p40123q1n11d2m16u4_7_10 (join5 p12340p40123q1n11d2m16u5_7_10_4 (join5 p12340p40123q1n11d2m16u6_7_10_4 (join5 p12340p40123q1n11d2m16u7_6 (join5 p12340p40123q1n11d2m16u8_6 (join5 p12340p40123q1n11d2m16u9_6 (join5 p12340p40123q1n11d2m16u10_6 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u4_8_10 : value p12340 p40123 1 11 2 (.live [4, 8, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_8_10_4 : value p12340 p40123 1 11 2 (.live [5, 8, 10, 4] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 9, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_6_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_8_10_4 : value p12340 p40123 1 11 2 (.live [6, 8, 10, 4] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 9, 11] 1), (.live [6, 7, 9, 11] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_7_9_11 (join5 p12340p40123q1n12d1m1u6_7_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_8_10_4 : value p12340 p40123 1 11 2 (.live [7, 8, 10, 4] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 8, 9, 11] 1), (.live [6, 8, 9, 11] 1), (.live [7, 8, 9, 11] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_8_9_11 (join5 p12340p40123q1n12d1m1u6_8_9_11 (join5 p12340p40123q1n12d1m1u7_8_9_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u7_9_4 : value p12340 p40123 1 10 3 (.live [7, 9, 4] 24) = 78 := by
  refine node p12340 p40123 (states := [(.live [0, 8, 10] 16), (.live [1, 8, 10] 16), (.live [2, 8, 10] 16), (.live [3, 8, 10] 16), (.live [4, 8, 10] 16), (.live [5, 8, 10, 4] 16), (.live [6, 8, 10, 4] 16), (.live [7, 8, 10, 4] 16), (.live [8, 7] 16), (.live [9, 7] 16), (.live [10, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_8_10 (join5 p12340p40123q1n11d2m16u1_8_10 (join5 p12340p40123q1n11d2m16u2_8_10 (join5 p12340p40123q1n11d2m16u3_8_10 (join5 p12340p40123q1n11d2m16u4_8_10 (join5 p12340p40123q1n11d2m16u5_8_10_4 (join5 p12340p40123q1n11d2m16u6_8_10_4 (join5 p12340p40123q1n11d2m16u7_8_10_4 (join5 p12340p40123q1n11d2m16u8_7 (join5 p12340p40123q1n11d2m16u9_7 (join5 p12340p40123q1n11d2m16u10_7 doneSum5)))))))))))
theorem p12340p40123q1n11d2m16u4_9_10 : value p12340 p40123 1 11 2 (.live [4, 9, 10] 16) = 0 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u5_9_10_4 : value p12340 p40123 1 11 2 (.live [5, 9, 10, 4] 16) = 13 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 6, 10, 11] 1), .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_6_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u6_9_10_4 : value p12340 p40123 1 11 2 (.live [6, 9, 10, 4] 16) = 26 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 7, 10, 11] 1), (.live [6, 7, 10, 11] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_7_10_11 (join5 p12340p40123q1n12d1m1u6_7_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u7_9_10_4 : value p12340 p40123 1 11 2 (.live [7, 9, 10, 4] 16) = 39 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 8, 10, 11] 1), (.live [6, 8, 10, 11] 1), (.live [7, 8, 10, 11] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_8_10_11 (join5 p12340p40123q1n12d1m1u6_8_10_11 (join5 p12340p40123q1n12d1m1u7_8_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n11d2m16u8_9_10_4 : value p12340 p40123 1 11 2 (.live [8, 9, 10, 4] 16) = 52 := by
  refine node p12340 p40123 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 9, 10, 11] 1), (.live [6, 9, 10, 11] 1), (.live [7, 9, 10, 11] 1), (.live [8, 9, 10, 11] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 p12340p40123q1n12d1m1u5_9_10_11 (join5 p12340p40123q1n12d1m1u6_9_10_11 (join5 p12340p40123q1n12d1m1u7_9_10_11 (join5 p12340p40123q1n12d1m1u8_9_10_11 (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) (join5 (dead p12340 p40123 1 12 1) doneSum5))))))))))))
theorem p12340p40123q1n10d3m24u8_9_4 : value p12340 p40123 1 10 3 (.live [8, 9, 4] 24) = 130 := by
  refine node p12340 p40123 (states := [(.live [0, 9, 10] 16), (.live [1, 9, 10] 16), (.live [2, 9, 10] 16), (.live [3, 9, 10] 16), (.live [4, 9, 10] 16), (.live [5, 9, 10, 4] 16), (.live [6, 9, 10, 4] 16), (.live [7, 9, 10, 4] 16), (.live [8, 9, 10, 4] 16), (.live [9, 8] 16), (.live [10, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m16u0_9_10 (join5 p12340p40123q1n11d2m16u1_9_10 (join5 p12340p40123q1n11d2m16u2_9_10 (join5 p12340p40123q1n11d2m16u3_9_10 (join5 p12340p40123q1n11d2m16u4_9_10 (join5 p12340p40123q1n11d2m16u5_9_10_4 (join5 p12340p40123q1n11d2m16u6_9_10_4 (join5 p12340p40123q1n11d2m16u7_9_10_4 (join5 p12340p40123q1n11d2m16u8_9_10_4 (join5 p12340p40123q1n11d2m16u9_8 (join5 p12340p40123q1n11d2m16u10_8 doneSum5)))))))))))
theorem p12340p40123q1n9d4m28u8_4 : value p12340 p40123 1 9 4 (.live [8, 4] 28) = 260 := by
  refine node p12340 p40123 (states := [(.live [0, 9] 24), (.live [1, 9] 24), (.live [2, 9] 24), (.live [3, 9] 24), (.live [4, 9] 24), (.live [5, 9, 4] 24), (.live [6, 9, 4] 24), (.live [7, 9, 4] 24), (.live [8, 9, 4] 24), (.live [9, 8] 24)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n10d3m24u0_9 (join5 p12340p40123q1n10d3m24u1_9 (join5 p12340p40123q1n10d3m24u2_9 (join5 p12340p40123q1n10d3m24u3_9 (join5 p12340p40123q1n10d3m24u4_9 (join5 p12340p40123q1n10d3m24u5_9_4 (join5 p12340p40123q1n10d3m24u6_9_4 (join5 p12340p40123q1n10d3m24u7_9_4 (join5 p12340p40123q1n10d3m24u8_9_4 (join5 p12340p40123q1n10d3m24u9_8 doneSum5))))))))))
theorem p12340p40123q1n8d5m14u4_5_6_7 : value p12340 p40123 1 8 5 (.live [4, 5, 6, 7] 14) = 26455 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 6, 7] 28), (.live [1, 5, 6, 7] 28), (.live [2, 5, 6, 7] 28), (.live [3, 5, 6, 7] 28), (.live [4, 5, 6, 7] 28), (.live [5, 4] 28), (.live [6, 4] 28), (.live [7, 4] 28), (.live [8, 4] 28)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n9d4m28u0_5_6_7 (join5 p12340p40123q1n9d4m28u1_5_6_7 (join5 p12340p40123q1n9d4m28u2_5_6_7 (join5 p12340p40123q1n9d4m28u3_5_6_7 (join5 p12340p40123q1n9d4m28u4_5_6_7 (join5 p12340p40123q1n9d4m28u5_4 (join5 p12340p40123q1n9d4m28u6_4 (join5 p12340p40123q1n9d4m28u7_4 (join5 p12340p40123q1n9d4m28u8_4 doneSum5)))))))))
theorem p12340p40123q1n7d6m7u4_5_6_0 : value p12340 p40123 1 7 6 (.live [4, 5, 6, 0] 7) = 676163 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 6, 7] 15), (.live [1, 5, 6, 7] 14), (.live [2, 5, 6, 7] 14), (.live [3, 5, 6, 7] 14), (.live [4, 5, 6, 7] 14), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_5_6_7 (join5 p12340p40123q1n8d5m14u1_5_6_7 (join5 p12340p40123q1n8d5m14u2_5_6_7 (join5 p12340p40123q1n8d5m14u3_5_6_7 (join5 p12340p40123q1n8d5m14u4_5_6_7 (join5 p12340p40123q1n8d5m15u5_4 (join5 p12340p40123q1n8d5m15u6_4 (join5 p12340p40123q1n8d5m15u7_4 doneSum5))))))))
theorem p12340p40123q1n8d5m15u4_6 : value p12340 p40123 1 8 5 (.live [4, 6] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u5_6_4 : value p12340 p40123 1 8 5 (.live [5, 6, 4] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u5_4 : value p12340 p40123 1 7 6 (.live [5, 4] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 6] 15), (.live [1, 6] 15), (.live [2, 6] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6, 4] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_6 (join5 p12340p40123q1n8d5m15u1_6 (join5 p12340p40123q1n8d5m15u2_6 (join5 p12340p40123q1n8d5m15u3_6 (join5 p12340p40123q1n8d5m15u4_6 (join5 p12340p40123q1n8d5m15u5_6_4 (join5 p12340p40123q1n8d5m15u6_5 (join5 p12340p40123q1n8d5m15u7_5 doneSum5))))))))
theorem p12340p40123q1n8d5m15u4_7 : value p12340 p40123 1 8 5 (.live [4, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u5_7_4 : value p12340 p40123 1 8 5 (.live [5, 7, 4] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u6_7_4 : value p12340 p40123 1 8 5 (.live [6, 7, 4] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u6_4 : value p12340 p40123 1 7 6 (.live [6, 4] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 7] 15), (.live [1, 7] 15), (.live [2, 7] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7, 4] 15), (.live [6, 7, 4] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_7 (join5 p12340p40123q1n8d5m15u1_7 (join5 p12340p40123q1n8d5m15u2_7 (join5 p12340p40123q1n8d5m15u3_7 (join5 p12340p40123q1n8d5m15u4_7 (join5 p12340p40123q1n8d5m15u5_7_4 (join5 p12340p40123q1n8d5m15u6_7_4 (join5 p12340p40123q1n8d5m15u7_6 doneSum5))))))))
theorem p12340p40123q1n6d7m3u4_5_0 : value p12340 p40123 1 6 7 (.live [4, 5, 0] 3) = 7193351 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 6] 7), (.live [1, 5, 6, 0] 7), (.live [2, 5, 6, 0] 7), (.live [3, 5, 6, 0] 7), (.live [4, 5, 6, 0] 7), (.live [5, 4] 7), (.live [6, 4] 7)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n7d6m7u0_5_6 (join5 p12340p40123q1n7d6m7u1_5_6_0 (join5 p12340p40123q1n7d6m7u2_5_6_0 (join5 p12340p40123q1n7d6m7u3_5_6_0 (join5 p12340p40123q1n7d6m7u4_5_6_0 (join5 p12340p40123q1n7d6m7u5_4 (join5 p12340p40123q1n7d6m7u6_4 doneSum5)))))))
theorem p12340p40123q1n8d5m15u0_1_7 : value p12340 p40123 1 8 5 (.live [0, 1, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u0_6 : value p12340 p40123 1 7 6 (.live [0, 6] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 7] 15), (.live [1, 0] 15), (.live [2, 0] 15), (.live [3, 0] 15), (.live [4, 0] 15), (.live [5, 0] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_1_7 (join5 p12340p40123q1n8d5m15u1_0 (join5 p12340p40123q1n8d5m15u2_0 (join5 p12340p40123q1n8d5m15u3_0 (join5 p12340p40123q1n8d5m15u4_0 (join5 p12340p40123q1n8d5m15u5_0 (join5 p12340p40123q1n8d5m15u6_0 (join5 p12340p40123q1n8d5m15u7_0 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_2_7 : value p12340 p40123 1 8 5 (.live [0, 2, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u1_2_7 : value p12340 p40123 1 8 5 (.live [1, 2, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u1_6 : value p12340 p40123 1 7 6 (.live [1, 6] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 7] 15), (.live [1, 2, 7] 15), (.live [2, 1] 15), (.live [3, 1] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_2_7 (join5 p12340p40123q1n8d5m15u1_2_7 (join5 p12340p40123q1n8d5m15u2_1 (join5 p12340p40123q1n8d5m15u3_1 (join5 p12340p40123q1n8d5m15u4_1 (join5 p12340p40123q1n8d5m15u5_1 (join5 p12340p40123q1n8d5m15u6_1 (join5 p12340p40123q1n8d5m15u7_1 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_3_7 : value p12340 p40123 1 8 5 (.live [0, 3, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u1_3_7 : value p12340 p40123 1 8 5 (.live [1, 3, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_3_7 : value p12340 p40123 1 8 5 (.live [2, 3, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u2_6 : value p12340 p40123 1 7 6 (.live [2, 6] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 7] 15), (.live [1, 3, 7] 15), (.live [2, 3, 7] 15), (.live [3, 2] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_3_7 (join5 p12340p40123q1n8d5m15u1_3_7 (join5 p12340p40123q1n8d5m15u2_3_7 (join5 p12340p40123q1n8d5m15u3_2 (join5 p12340p40123q1n8d5m15u4_2 (join5 p12340p40123q1n8d5m15u5_2 (join5 p12340p40123q1n8d5m15u6_2 (join5 p12340p40123q1n8d5m15u7_2 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_4_7 : value p12340 p40123 1 8 5 (.live [0, 4, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u1_4_7 : value p12340 p40123 1 8 5 (.live [1, 4, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_4_7 : value p12340 p40123 1 8 5 (.live [2, 4, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_4_7 : value p12340 p40123 1 8 5 (.live [3, 4, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u3_6 : value p12340 p40123 1 7 6 (.live [3, 6] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 7] 15), (.live [1, 4, 7] 15), (.live [2, 4, 7] 15), (.live [3, 4, 7] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_4_7 (join5 p12340p40123q1n8d5m15u1_4_7 (join5 p12340p40123q1n8d5m15u2_4_7 (join5 p12340p40123q1n8d5m15u3_4_7 (join5 p12340p40123q1n8d5m15u4_3 (join5 p12340p40123q1n8d5m15u5_3 (join5 p12340p40123q1n8d5m15u6_3 (join5 p12340p40123q1n8d5m15u7_3 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_5_7 : value p12340 p40123 1 8 5 (.live [0, 5, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u1_5_7 : value p12340 p40123 1 8 5 (.live [1, 5, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_5_7 : value p12340 p40123 1 8 5 (.live [2, 5, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_5_7 : value p12340 p40123 1 8 5 (.live [3, 5, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u4_5_7 : value p12340 p40123 1 8 5 (.live [4, 5, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n7d6m7u4_6 : value p12340 p40123 1 7 6 (.live [4, 6] 7) = 1235520 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 7] 15), (.live [1, 5, 7] 15), (.live [2, 5, 7] 15), (.live [3, 5, 7] 15), (.live [4, 5, 7] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n8d5m15u0_5_7 (join5 p12340p40123q1n8d5m15u1_5_7 (join5 p12340p40123q1n8d5m15u2_5_7 (join5 p12340p40123q1n8d5m15u3_5_7 (join5 p12340p40123q1n8d5m15u4_5_7 (join5 p12340p40123q1n8d5m15u5_4 (join5 p12340p40123q1n8d5m15u6_4 (join5 p12340p40123q1n8d5m15u7_4 doneSum5))))))))
theorem p12340p40123q1n8d5m15u0_6_7 : value p12340 p40123 1 8 5 (.live [0, 6, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u1_6_7 : value p12340 p40123 1 8 5 (.live [1, 6, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u2_6_7 : value p12340 p40123 1 8 5 (.live [2, 6, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u3_6_7 : value p12340 p40123 1 8 5 (.live [3, 6, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n8d5m15u4_6_7 : value p12340 p40123 1 8 5 (.live [4, 6, 7] 15) = 154440 := by
  refine node p12340 p40123 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) (join5 (full p12340 p40123 1 9 4) doneSum5)))))))))
theorem p12340p40123q1n12d1m16u0_1_2_8 : value p12340 p40123 1 12 1 (.live [0, 1, 2, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u9_0 : value p12340 p40123 1 12 1 (.live [9, 0] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [9, 0] (by decide +kernel)
theorem p12340p40123q1n12d1m17u10_0 : value p12340 p40123 1 12 1 (.live [10, 0] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [10, 0] (by decide +kernel)
theorem p12340p40123q1n12d1m17u11_0 : value p12340 p40123 1 12 1 (.live [11, 0] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [11, 0] (by decide +kernel)
theorem p12340p40123q1n11d2m24u0_1_7_8 : value p12340 p40123 1 11 2 (.live [0, 1, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 2, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_2_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n11d2m25u9_0 : value p12340 p40123 1 11 2 (.live [9, 0] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [9, 0] (by decide +kernel)
theorem p12340p40123q1n11d2m25u10_0 : value p12340 p40123 1 11 2 (.live [10, 0] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [10, 0] (by decide +kernel)
theorem p12340p40123q1n10d3m28u0_6_7_8 : value p12340 p40123 1 10 3 (.live [0, 6, 7, 8] 28) = 355 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 7, 8] 24), (.live [1, 0] 24), (.live [2, 0] 24), (.live [3, 0] 24), (.live [4, 0] 24), (.live [5, 0] 24), (.live [6, 0] 24), (.live [7, 0] 24), (.live [8, 0] 24), (.live [9, 0] 25), (.live [10, 0] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_1_7_8 (join5 p12340p40123q1n11d2m24u1_0 (join5 p12340p40123q1n11d2m24u2_0 (join5 p12340p40123q1n11d2m24u3_0 (join5 p12340p40123q1n11d2m24u4_0 (join5 p12340p40123q1n11d2m24u5_0 (join5 p12340p40123q1n11d2m24u6_0 (join5 p12340p40123q1n11d2m24u7_0 (join5 p12340p40123q1n11d2m24u8_0 (join5 p12340p40123q1n11d2m25u9_0 (join5 p12340p40123q1n11d2m25u10_0 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_3_8 : value p12340 p40123 1 12 1 (.live [0, 1, 3, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_2_7_8 : value p12340 p40123 1 11 2 (.live [0, 2, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 3, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_3_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_3_8 : value p12340 p40123 1 12 1 (.live [0, 2, 3, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_2_3_8 : value p12340 p40123 1 12 1 (.live [1, 2, 3, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u9_1 : value p12340 p40123 1 12 1 (.live [9, 1] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [9, 1] (by decide +kernel)
theorem p12340p40123q1n12d1m17u10_1 : value p12340 p40123 1 12 1 (.live [10, 1] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [10, 1] (by decide +kernel)
theorem p12340p40123q1n12d1m17u11_1 : value p12340 p40123 1 12 1 (.live [11, 1] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [11, 1] (by decide +kernel)
theorem p12340p40123q1n11d2m24u1_2_7_8 : value p12340 p40123 1 11 2 (.live [1, 2, 7, 8] 24) = 47 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 3, 8] 16), (.live [1, 2, 3, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 17), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_3_8 (join5 p12340p40123q1n12d1m16u1_2_3_8 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m17u9_1 (join5 p12340p40123q1n12d1m17u10_1 (join5 p12340p40123q1n12d1m17u11_1 doneSum5))))))))))))
theorem p12340p40123q1n11d2m25u9_1 : value p12340 p40123 1 11 2 (.live [9, 1] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [9, 1] (by decide +kernel)
theorem p12340p40123q1n11d2m25u10_1 : value p12340 p40123 1 11 2 (.live [10, 1] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [10, 1] (by decide +kernel)
theorem p12340p40123q1n10d3m28u1_6_7_8 : value p12340 p40123 1 10 3 (.live [1, 6, 7, 8] 28) = 402 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 7, 8] 24), (.live [1, 2, 7, 8] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24), (.live [9, 1] 25), (.live [10, 1] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_2_7_8 (join5 p12340p40123q1n11d2m24u1_2_7_8 (join5 p12340p40123q1n11d2m24u2_1 (join5 p12340p40123q1n11d2m24u3_1 (join5 p12340p40123q1n11d2m24u4_1 (join5 p12340p40123q1n11d2m24u5_1 (join5 p12340p40123q1n11d2m24u6_1 (join5 p12340p40123q1n11d2m24u7_1 (join5 p12340p40123q1n11d2m24u8_1 (join5 p12340p40123q1n11d2m25u9_1 (join5 p12340p40123q1n11d2m25u10_1 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_4_8 : value p12340 p40123 1 12 1 (.live [0, 1, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_3_7_8 : value p12340 p40123 1 11 2 (.live [0, 3, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 4, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_4_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_4_8 : value p12340 p40123 1 12 1 (.live [0, 2, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_2_4_8 : value p12340 p40123 1 12 1 (.live [1, 2, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u1_3_7_8 : value p12340 p40123 1 11 2 (.live [1, 3, 7, 8] 24) = 47 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 4, 8] 16), (.live [1, 2, 4, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 17), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_4_8 (join5 p12340p40123q1n12d1m16u1_2_4_8 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m17u9_1 (join5 p12340p40123q1n12d1m17u10_1 (join5 p12340p40123q1n12d1m17u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_4_8 : value p12340 p40123 1 12 1 (.live [0, 3, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_3_4_8 : value p12340 p40123 1 12 1 (.live [1, 3, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_3_4_8 : value p12340 p40123 1 12 1 (.live [2, 3, 4, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u9_2 : value p12340 p40123 1 12 1 (.live [9, 2] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [9, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m17u10_2 : value p12340 p40123 1 12 1 (.live [10, 2] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [10, 2] (by decide +kernel)
theorem p12340p40123q1n12d1m17u11_2 : value p12340 p40123 1 12 1 (.live [11, 2] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [11, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m24u2_3_7_8 : value p12340 p40123 1 11 2 (.live [2, 3, 7, 8] 24) = 51 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 4, 8] 16), (.live [1, 3, 4, 8] 16), (.live [2, 3, 4, 8] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 17), (.live [10, 2] 17), (.live [11, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_4_8 (join5 p12340p40123q1n12d1m16u1_3_4_8 (join5 p12340p40123q1n12d1m16u2_3_4_8 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m17u9_2 (join5 p12340p40123q1n12d1m17u10_2 (join5 p12340p40123q1n12d1m17u11_2 doneSum5))))))))))))
theorem p12340p40123q1n11d2m25u9_2 : value p12340 p40123 1 11 2 (.live [9, 2] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [9, 2] (by decide +kernel)
theorem p12340p40123q1n11d2m25u10_2 : value p12340 p40123 1 11 2 (.live [10, 2] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [10, 2] (by decide +kernel)
theorem p12340p40123q1n10d3m28u2_6_7_8 : value p12340 p40123 1 10 3 (.live [2, 6, 7, 8] 28) = 453 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 7, 8] 24), (.live [1, 3, 7, 8] 24), (.live [2, 3, 7, 8] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24), (.live [9, 2] 25), (.live [10, 2] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_3_7_8 (join5 p12340p40123q1n11d2m24u1_3_7_8 (join5 p12340p40123q1n11d2m24u2_3_7_8 (join5 p12340p40123q1n11d2m24u3_2 (join5 p12340p40123q1n11d2m24u4_2 (join5 p12340p40123q1n11d2m24u5_2 (join5 p12340p40123q1n11d2m24u6_2 (join5 p12340p40123q1n11d2m24u7_2 (join5 p12340p40123q1n11d2m24u8_2 (join5 p12340p40123q1n11d2m25u9_2 (join5 p12340p40123q1n11d2m25u10_2 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_5_8 : value p12340 p40123 1 12 1 (.live [0, 1, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_4_7_8 : value p12340 p40123 1 11 2 (.live [0, 4, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 5, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_5_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_5_8 : value p12340 p40123 1 12 1 (.live [0, 2, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_2_5_8 : value p12340 p40123 1 12 1 (.live [1, 2, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u1_4_7_8 : value p12340 p40123 1 11 2 (.live [1, 4, 7, 8] 24) = 47 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 5, 8] 16), (.live [1, 2, 5, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 17), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_5_8 (join5 p12340p40123q1n12d1m16u1_2_5_8 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m17u9_1 (join5 p12340p40123q1n12d1m17u10_1 (join5 p12340p40123q1n12d1m17u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_5_8 : value p12340 p40123 1 12 1 (.live [0, 3, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_3_5_8 : value p12340 p40123 1 12 1 (.live [1, 3, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_3_5_8 : value p12340 p40123 1 12 1 (.live [2, 3, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u2_4_7_8 : value p12340 p40123 1 11 2 (.live [2, 4, 7, 8] 24) = 51 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 5, 8] 16), (.live [1, 3, 5, 8] 16), (.live [2, 3, 5, 8] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 17), (.live [10, 2] 17), (.live [11, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_5_8 (join5 p12340p40123q1n12d1m16u1_3_5_8 (join5 p12340p40123q1n12d1m16u2_3_5_8 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m17u9_2 (join5 p12340p40123q1n12d1m17u10_2 (join5 p12340p40123q1n12d1m17u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_5_8 : value p12340 p40123 1 12 1 (.live [0, 4, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_4_5_8 : value p12340 p40123 1 12 1 (.live [1, 4, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_4_5_8 : value p12340 p40123 1 12 1 (.live [2, 4, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u3_4_5_8 : value p12340 p40123 1 12 1 (.live [3, 4, 5, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u9_3 : value p12340 p40123 1 12 1 (.live [9, 3] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [9, 3] (by decide +kernel)
theorem p12340p40123q1n12d1m17u10_3 : value p12340 p40123 1 12 1 (.live [10, 3] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [10, 3] (by decide +kernel)
theorem p12340p40123q1n12d1m17u11_3 : value p12340 p40123 1 12 1 (.live [11, 3] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [11, 3] (by decide +kernel)
theorem p12340p40123q1n11d2m24u3_4_7_8 : value p12340 p40123 1 11 2 (.live [3, 4, 7, 8] 24) = 55 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 5, 8] 16), (.live [1, 4, 5, 8] 16), (.live [2, 4, 5, 8] 16), (.live [3, 4, 5, 8] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 17), (.live [10, 3] 17), (.live [11, 3] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_5_8 (join5 p12340p40123q1n12d1m16u1_4_5_8 (join5 p12340p40123q1n12d1m16u2_4_5_8 (join5 p12340p40123q1n12d1m16u3_4_5_8 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m17u9_3 (join5 p12340p40123q1n12d1m17u10_3 (join5 p12340p40123q1n12d1m17u11_3 doneSum5))))))))))))
theorem p12340p40123q1n11d2m25u9_3 : value p12340 p40123 1 11 2 (.live [9, 3] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [9, 3] (by decide +kernel)
theorem p12340p40123q1n11d2m25u10_3 : value p12340 p40123 1 11 2 (.live [10, 3] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [10, 3] (by decide +kernel)
theorem p12340p40123q1n10d3m28u3_6_7_8 : value p12340 p40123 1 10 3 (.live [3, 6, 7, 8] 28) = 508 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 7, 8] 24), (.live [1, 4, 7, 8] 24), (.live [2, 4, 7, 8] 24), (.live [3, 4, 7, 8] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24), (.live [9, 3] 25), (.live [10, 3] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_4_7_8 (join5 p12340p40123q1n11d2m24u1_4_7_8 (join5 p12340p40123q1n11d2m24u2_4_7_8 (join5 p12340p40123q1n11d2m24u3_4_7_8 (join5 p12340p40123q1n11d2m24u4_3 (join5 p12340p40123q1n11d2m24u5_3 (join5 p12340p40123q1n11d2m24u6_3 (join5 p12340p40123q1n11d2m24u7_3 (join5 p12340p40123q1n11d2m24u8_3 (join5 p12340p40123q1n11d2m25u9_3 (join5 p12340p40123q1n11d2m25u10_3 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_6_8 : value p12340 p40123 1 12 1 (.live [0, 1, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_5_7_8 : value p12340 p40123 1 11 2 (.live [0, 5, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 6, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_6_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_6_8 : value p12340 p40123 1 12 1 (.live [0, 2, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_2_6_8 : value p12340 p40123 1 12 1 (.live [1, 2, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u1_5_7_8 : value p12340 p40123 1 11 2 (.live [1, 5, 7, 8] 24) = 47 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 6, 8] 16), (.live [1, 2, 6, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 17), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_6_8 (join5 p12340p40123q1n12d1m16u1_2_6_8 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m17u9_1 (join5 p12340p40123q1n12d1m17u10_1 (join5 p12340p40123q1n12d1m17u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_6_8 : value p12340 p40123 1 12 1 (.live [0, 3, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_3_6_8 : value p12340 p40123 1 12 1 (.live [1, 3, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_3_6_8 : value p12340 p40123 1 12 1 (.live [2, 3, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u2_5_7_8 : value p12340 p40123 1 11 2 (.live [2, 5, 7, 8] 24) = 51 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 6, 8] 16), (.live [1, 3, 6, 8] 16), (.live [2, 3, 6, 8] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 17), (.live [10, 2] 17), (.live [11, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_6_8 (join5 p12340p40123q1n12d1m16u1_3_6_8 (join5 p12340p40123q1n12d1m16u2_3_6_8 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m17u9_2 (join5 p12340p40123q1n12d1m17u10_2 (join5 p12340p40123q1n12d1m17u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_6_8 : value p12340 p40123 1 12 1 (.live [0, 4, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_4_6_8 : value p12340 p40123 1 12 1 (.live [1, 4, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_4_6_8 : value p12340 p40123 1 12 1 (.live [2, 4, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u3_4_6_8 : value p12340 p40123 1 12 1 (.live [3, 4, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u3_5_7_8 : value p12340 p40123 1 11 2 (.live [3, 5, 7, 8] 24) = 55 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 6, 8] 16), (.live [1, 4, 6, 8] 16), (.live [2, 4, 6, 8] 16), (.live [3, 4, 6, 8] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 17), (.live [10, 3] 17), (.live [11, 3] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_6_8 (join5 p12340p40123q1n12d1m16u1_4_6_8 (join5 p12340p40123q1n12d1m16u2_4_6_8 (join5 p12340p40123q1n12d1m16u3_4_6_8 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m17u9_3 (join5 p12340p40123q1n12d1m17u10_3 (join5 p12340p40123q1n12d1m17u11_3 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_5_6_8 : value p12340 p40123 1 12 1 (.live [0, 5, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_5_6_8 : value p12340 p40123 1 12 1 (.live [1, 5, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_5_6_8 : value p12340 p40123 1 12 1 (.live [2, 5, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u3_5_6_8 : value p12340 p40123 1 12 1 (.live [3, 5, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u4_5_6_8 : value p12340 p40123 1 12 1 (.live [4, 5, 6, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m17u9_4 : value p12340 p40123 1 12 1 (.live [9, 4] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [9, 4] (by decide +kernel)
theorem p12340p40123q1n12d1m17u10_4 : value p12340 p40123 1 12 1 (.live [10, 4] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [10, 4] (by decide +kernel)
theorem p12340p40123q1n12d1m17u11_4 : value p12340 p40123 1 12 1 (.live [11, 4] 17) = 13 :=
  forced_value p12340 p40123 1 12 1 17 [11, 4] (by decide +kernel)
theorem p12340p40123q1n11d2m24u4_5_7_8 : value p12340 p40123 1 11 2 (.live [4, 5, 7, 8] 24) = 59 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 6, 8] 16), (.live [1, 5, 6, 8] 16), (.live [2, 5, 6, 8] 16), (.live [3, 5, 6, 8] 16), (.live [4, 5, 6, 8] 16), (.live [5, 4] 16), (.live [6, 4] 16), (.live [7, 4] 16), (.live [8, 4] 16), (.live [9, 4] 17), (.live [10, 4] 17), (.live [11, 4] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_5_6_8 (join5 p12340p40123q1n12d1m16u1_5_6_8 (join5 p12340p40123q1n12d1m16u2_5_6_8 (join5 p12340p40123q1n12d1m16u3_5_6_8 (join5 p12340p40123q1n12d1m16u4_5_6_8 (join5 p12340p40123q1n12d1m16u5_4 (join5 p12340p40123q1n12d1m16u6_4 (join5 p12340p40123q1n12d1m16u7_4 (join5 p12340p40123q1n12d1m16u8_4 (join5 p12340p40123q1n12d1m17u9_4 (join5 p12340p40123q1n12d1m17u10_4 (join5 p12340p40123q1n12d1m17u11_4 doneSum5))))))))))))
theorem p12340p40123q1n11d2m25u9_4 : value p12340 p40123 1 11 2 (.live [9, 4] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [9, 4] (by decide +kernel)
theorem p12340p40123q1n11d2m25u10_4 : value p12340 p40123 1 11 2 (.live [10, 4] 25) = 156 :=
  forced_value p12340 p40123 1 11 2 25 [10, 4] (by decide +kernel)
theorem p12340p40123q1n10d3m28u4_6_7_8 : value p12340 p40123 1 10 3 (.live [4, 6, 7, 8] 28) = 567 := by
  refine node p12340 p40123 (states := [(.live [0, 5, 7, 8] 24), (.live [1, 5, 7, 8] 24), (.live [2, 5, 7, 8] 24), (.live [3, 5, 7, 8] 24), (.live [4, 5, 7, 8] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24), (.live [9, 4] 25), (.live [10, 4] 25)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n11d2m24u0_5_7_8 (join5 p12340p40123q1n11d2m24u1_5_7_8 (join5 p12340p40123q1n11d2m24u2_5_7_8 (join5 p12340p40123q1n11d2m24u3_5_7_8 (join5 p12340p40123q1n11d2m24u4_5_7_8 (join5 p12340p40123q1n11d2m24u5_4 (join5 p12340p40123q1n11d2m24u6_4 (join5 p12340p40123q1n11d2m24u7_4 (join5 p12340p40123q1n11d2m24u8_4 (join5 p12340p40123q1n11d2m25u9_4 (join5 p12340p40123q1n11d2m25u10_4 doneSum5)))))))))))
theorem p12340p40123q1n12d1m16u0_1_7_8 : value p12340 p40123 1 12 1 (.live [0, 1, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u0_6_7_8 : value p12340 p40123 1 11 2 (.live [0, 6, 7, 8] 24) = 43 := by
  refine node p12340 p40123 (states := [(.live [0, 1, 7, 8] 16), (.live [1, 0] 16), (.live [2, 0] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 17), (.live [10, 0] 17), (.live [11, 0] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_1_7_8 (join5 p12340p40123q1n12d1m16u1_0 (join5 p12340p40123q1n12d1m16u2_0 (join5 p12340p40123q1n12d1m16u3_0 (join5 p12340p40123q1n12d1m16u4_0 (join5 p12340p40123q1n12d1m16u5_0 (join5 p12340p40123q1n12d1m16u6_0 (join5 p12340p40123q1n12d1m16u7_0 (join5 p12340p40123q1n12d1m16u8_0 (join5 p12340p40123q1n12d1m17u9_0 (join5 p12340p40123q1n12d1m17u10_0 (join5 p12340p40123q1n12d1m17u11_0 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_2_7_8 : value p12340 p40123 1 12 1 (.live [0, 2, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_2_7_8 : value p12340 p40123 1 12 1 (.live [1, 2, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u1_6_7_8 : value p12340 p40123 1 11 2 (.live [1, 6, 7, 8] 24) = 47 := by
  refine node p12340 p40123 (states := [(.live [0, 2, 7, 8] 16), (.live [1, 2, 7, 8] 16), (.live [2, 1] 16), (.live [3, 1] 16), (.live [4, 1] 16), (.live [5, 1] 16), (.live [6, 1] 16), (.live [7, 1] 16), (.live [8, 1] 16), (.live [9, 1] 17), (.live [10, 1] 17), (.live [11, 1] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_2_7_8 (join5 p12340p40123q1n12d1m16u1_2_7_8 (join5 p12340p40123q1n12d1m16u2_1 (join5 p12340p40123q1n12d1m16u3_1 (join5 p12340p40123q1n12d1m16u4_1 (join5 p12340p40123q1n12d1m16u5_1 (join5 p12340p40123q1n12d1m16u6_1 (join5 p12340p40123q1n12d1m16u7_1 (join5 p12340p40123q1n12d1m16u8_1 (join5 p12340p40123q1n12d1m17u9_1 (join5 p12340p40123q1n12d1m17u10_1 (join5 p12340p40123q1n12d1m17u11_1 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_3_7_8 : value p12340 p40123 1 12 1 (.live [0, 3, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_3_7_8 : value p12340 p40123 1 12 1 (.live [1, 3, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_3_7_8 : value p12340 p40123 1 12 1 (.live [2, 3, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u2_6_7_8 : value p12340 p40123 1 11 2 (.live [2, 6, 7, 8] 24) = 51 := by
  refine node p12340 p40123 (states := [(.live [0, 3, 7, 8] 16), (.live [1, 3, 7, 8] 16), (.live [2, 3, 7, 8] 16), (.live [3, 2] 16), (.live [4, 2] 16), (.live [5, 2] 16), (.live [6, 2] 16), (.live [7, 2] 16), (.live [8, 2] 16), (.live [9, 2] 17), (.live [10, 2] 17), (.live [11, 2] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_3_7_8 (join5 p12340p40123q1n12d1m16u1_3_7_8 (join5 p12340p40123q1n12d1m16u2_3_7_8 (join5 p12340p40123q1n12d1m16u3_2 (join5 p12340p40123q1n12d1m16u4_2 (join5 p12340p40123q1n12d1m16u5_2 (join5 p12340p40123q1n12d1m16u6_2 (join5 p12340p40123q1n12d1m16u7_2 (join5 p12340p40123q1n12d1m16u8_2 (join5 p12340p40123q1n12d1m17u9_2 (join5 p12340p40123q1n12d1m17u10_2 (join5 p12340p40123q1n12d1m17u11_2 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_4_7_8 : value p12340 p40123 1 12 1 (.live [0, 4, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_4_7_8 : value p12340 p40123 1 12 1 (.live [1, 4, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_4_7_8 : value p12340 p40123 1 12 1 (.live [2, 4, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u3_4_7_8 : value p12340 p40123 1 12 1 (.live [3, 4, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n11d2m24u3_6_7_8 : value p12340 p40123 1 11 2 (.live [3, 6, 7, 8] 24) = 55 := by
  refine node p12340 p40123 (states := [(.live [0, 4, 7, 8] 16), (.live [1, 4, 7, 8] 16), (.live [2, 4, 7, 8] 16), (.live [3, 4, 7, 8] 16), (.live [4, 3] 16), (.live [5, 3] 16), (.live [6, 3] 16), (.live [7, 3] 16), (.live [8, 3] 16), (.live [9, 3] 17), (.live [10, 3] 17), (.live [11, 3] 17)]) (by decide +kernel) ?_
  exact (join5 p12340p40123q1n12d1m16u0_4_7_8 (join5 p12340p40123q1n12d1m16u1_4_7_8 (join5 p12340p40123q1n12d1m16u2_4_7_8 (join5 p12340p40123q1n12d1m16u3_4_7_8 (join5 p12340p40123q1n12d1m16u4_3 (join5 p12340p40123q1n12d1m16u5_3 (join5 p12340p40123q1n12d1m16u6_3 (join5 p12340p40123q1n12d1m16u7_3 (join5 p12340p40123q1n12d1m16u8_3 (join5 p12340p40123q1n12d1m17u9_3 (join5 p12340p40123q1n12d1m17u10_3 (join5 p12340p40123q1n12d1m17u11_3 doneSum5))))))))))))
theorem p12340p40123q1n12d1m16u0_5_7_8 : value p12340 p40123 1 12 1 (.live [0, 5, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u1_5_7_8 : value p12340 p40123 1 12 1 (.live [1, 5, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u2_5_7_8 : value p12340 p40123 1 12 1 (.live [2, 5, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u3_5_7_8 : value p12340 p40123 1 12 1 (.live [3, 5, 7, 8] 16) = 4 := by
  decide +kernel
theorem p12340p40123q1n12d1m16u4_5_7_8 : value p12340 p40123 1 12 1 (.live [4, 5, 7, 8] 16) = 4 := by
  decide +kernel
end Races.Cert
