import Races30.Numeric3Part10
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p021p120q0n10d3m4u7_4 : value p021 p120 0 10 3 (.live [7, 4] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_4 : value p021 p120 0 10 3 (.live [8, 4] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_4 : value p021 p120 0 10 3 (.live [9, 4] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u4 : value p021 p120 0 9 4 (.live [4] 6) = 3765 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4), (.live [9, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3 (join p021p120q0n10d3m4u4 (join p021p120q0n10d3m4u5_4 (join p021p120q0n10d3m4u6_4 (join p021p120q0n10d3m4u7_4 (join p021p120q0n10d3m4u8_4 (join p021p120q0n10d3m4u9_4 doneSum))))))))))
theorem p021p120q0n8d5m3u4_0 : value p021 p120 0 8 5 (.live [4, 0] 3) = 90809 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u5 : value p021 p120 0 10 3 (.live [5] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u6_5 : value p021 p120 0 10 3 (.live [6, 5] 4) = 630 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u7_5 : value p021 p120 0 10 3 (.live [7, 5] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_5 : value p021 p120 0 10 3 (.live [8, 5] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_5 : value p021 p120 0 10 3 (.live [9, 5] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u5 : value p021 p120 0 9 4 (.live [5] 6) = 3241 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4), (.live [9, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3 (join p021p120q0n10d3m4u4 (join p021p120q0n10d3m4u5 (join p021p120q0n10d3m4u6_5 (join p021p120q0n10d3m4u7_5 (join p021p120q0n10d3m4u8_5 (join p021p120q0n10d3m4u9_5 doneSum))))))))))
theorem p021p120q0n8d5m3u5_0 : value p021 p120 0 8 5 (.live [5, 0] 3) = 76890 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u6 : value p021 p120 0 10 3 (.live [6] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u7_6 : value p021 p120 0 10 3 (.live [7, 6] 4) = 744 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_6 : value p021 p120 0 10 3 (.live [8, 6] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_6 : value p021 p120 0 10 3 (.live [9, 6] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u6 : value p021 p120 0 9 4 (.live [6] 6) = 2611 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7, 6] 4), (.live [8, 6] 4), (.live [9, 6] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3 (join p021p120q0n10d3m4u4 (join p021p120q0n10d3m4u5 (join p021p120q0n10d3m4u6 (join p021p120q0n10d3m4u7_6 (join p021p120q0n10d3m4u8_6 (join p021p120q0n10d3m4u9_6 doneSum))))))))))
theorem p021p120q0n8d5m3u6_0 : value p021 p120 0 8 5 (.live [6, 0] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n10d3m4u7 : value p021 p120 0 10 3 (.live [7] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u8_7 : value p021 p120 0 10 3 (.live [8, 7] 4) = 867 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join (dead p021 p120 0 11 2) (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n10d3m4u9_7 : value p021 p120 0 10 3 (.live [9, 7] 4) = 1000 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), (.live [6] 1), (.live [7] 1), (.live [8] 1), (.live [9] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n11d2m1u0 (join p021p120q0n11d2m1u1 (join p021p120q0n11d2m1u2 (join p021p120q0n11d2m1u3 (join p021p120q0n11d2m1u4 (join p021p120q0n11d2m1u5 (join p021p120q0n11d2m1u6 (join p021p120q0n11d2m1u7 (join p021p120q0n11d2m1u8 (join p021p120q0n11d2m1u9 (join (dead p021 p120 0 11 2) doneSum)))))))))))
theorem p021p120q0n9d4m6u7 : value p021 p120 0 9 4 (.live [7] 6) = 1867 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4), (.live [8, 7] 4), (.live [9, 7] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n10d3m4u0 (join p021p120q0n10d3m4u1 (join p021p120q0n10d3m4u2 (join p021p120q0n10d3m4u3 (join p021p120q0n10d3m4u4 (join p021p120q0n10d3m4u5 (join p021p120q0n10d3m4u6 (join p021p120q0n10d3m4u7 (join p021p120q0n10d3m4u8_7 (join p021p120q0n10d3m4u9_7 doneSum))))))))))
theorem p021p120q0n8d5m3u7_0 : value p021 p120 0 8 5 (.live [7, 0] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u0 : value p021 p120 0 7 6 (.live [0] 1) = 782718 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1_0 (join p021p120q0n8d5m3u2_0 (join p021p120q0n8d5m3u3_0 (join p021p120q0n8d5m3u4_0 (join p021p120q0n8d5m3u5_0 (join p021p120q0n8d5m3u6_0 (join p021p120q0n8d5m3u7_0 doneSum))))))))
theorem p021p120q0n8d5m3u1 : value p021 p120 0 8 5 (.live [1] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u2_1 : value p021 p120 0 8 5 (.live [2, 1] 3) = 117174 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u3_1 : value p021 p120 0 8 5 (.live [3, 1] 3) = 104204 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u4_1 : value p021 p120 0 8 5 (.live [4, 1] 3) = 90809 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u5_1 : value p021 p120 0 8 5 (.live [5, 1] 3) = 76890 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u6_1 : value p021 p120 0 8 5 (.live [6, 1] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u7_1 : value p021 p120 0 8 5 (.live [7, 1] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u1 : value p021 p120 0 7 6 (.live [1] 1) = 807346 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3), (.live [5, 1] 3), (.live [6, 1] 3), (.live [7, 1] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1 (join p021p120q0n8d5m3u2_1 (join p021p120q0n8d5m3u3_1 (join p021p120q0n8d5m3u4_1 (join p021p120q0n8d5m3u5_1 (join p021p120q0n8d5m3u6_1 (join p021p120q0n8d5m3u7_1 doneSum))))))))
theorem p021p120q0n6d7m4u1_0 : value p021 p120 0 6 7 (.live [1, 0] 4) = 1590064 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n8d5m3u2 : value p021 p120 0 8 5 (.live [2] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u3_2 : value p021 p120 0 8 5 (.live [3, 2] 3) = 104204 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u4_2 : value p021 p120 0 8 5 (.live [4, 2] 3) = 90809 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u5_2 : value p021 p120 0 8 5 (.live [5, 2] 3) = 76890 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u6_2 : value p021 p120 0 8 5 (.live [6, 2] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u7_2 : value p021 p120 0 8 5 (.live [7, 2] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u2 : value p021 p120 0 7 6 (.live [2] 1) = 844612 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3), (.live [7, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1 (join p021p120q0n8d5m3u2 (join p021p120q0n8d5m3u3_2 (join p021p120q0n8d5m3u4_2 (join p021p120q0n8d5m3u5_2 (join p021p120q0n8d5m3u6_2 (join p021p120q0n8d5m3u7_2 doneSum))))))))
theorem p021p120q0n6d7m4u2_0 : value p021 p120 0 6 7 (.live [2, 0] 4) = 2434676 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n8d5m3u3 : value p021 p120 0 8 5 (.live [3] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u4_3 : value p021 p120 0 8 5 (.live [4, 3] 3) = 90809 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u5_3 : value p021 p120 0 8 5 (.live [5, 3] 3) = 76890 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u6_3 : value p021 p120 0 8 5 (.live [6, 3] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u7_3 : value p021 p120 0 8 5 (.live [7, 3] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u3 : value p021 p120 0 7 6 (.live [3] 1) = 894848 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3), (.live [7, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1 (join p021p120q0n8d5m3u2 (join p021p120q0n8d5m3u3 (join p021p120q0n8d5m3u4_3 (join p021p120q0n8d5m3u5_3 (join p021p120q0n8d5m3u6_3 (join p021p120q0n8d5m3u7_3 doneSum))))))))
theorem p021p120q0n6d7m4u3_0 : value p021 p120 0 6 7 (.live [3, 0] 4) = 3329524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n8d5m3u4 : value p021 p120 0 8 5 (.live [4] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u5_4 : value p021 p120 0 8 5 (.live [5, 4] 3) = 76890 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u6_4 : value p021 p120 0 8 5 (.live [6, 4] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u7_4 : value p021 p120 0 8 5 (.live [7, 4] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u4 : value p021 p120 0 7 6 (.live [4] 1) = 958479 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5, 4] 3), (.live [6, 4] 3), (.live [7, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1 (join p021p120q0n8d5m3u2 (join p021p120q0n8d5m3u3 (join p021p120q0n8d5m3u4 (join p021p120q0n8d5m3u5_4 (join p021p120q0n8d5m3u6_4 (join p021p120q0n8d5m3u7_4 doneSum))))))))
theorem p021p120q0n6d7m4u4_0 : value p021 p120 0 6 7 (.live [4, 0] 4) = 4288003 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n8d5m3u5 : value p021 p120 0 8 5 (.live [5] 3) = 154440 := by
  refine node p021 p120 (states := [.full, .full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u6_5 : value p021 p120 0 8 5 (.live [6, 5] 3) = 62341 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join (full p021 p120 0 9 4) (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n8d5m3u7_5 : value p021 p120 0 8 5 (.live [7, 5] 3) = 47048 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n9d4m6u0 (join p021p120q0n9d4m6u1 (join p021p120q0n9d4m6u2 (join p021p120q0n9d4m6u3 (join p021p120q0n9d4m6u4 (join p021p120q0n9d4m6u5 (join p021p120q0n9d4m6u6 (join p021p120q0n9d4m6u7 (join (full p021 p120 0 9 4) doneSum)))))))))
theorem p021p120q0n7d6m1u5 : value p021 p120 0 7 6 (.live [5] 1) = 1036029 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6, 5] 3), (.live [7, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n8d5m3u0 (join p021p120q0n8d5m3u1 (join p021p120q0n8d5m3u2 (join p021p120q0n8d5m3u3 (join p021p120q0n8d5m3u4 (join p021p120q0n8d5m3u5 (join p021p120q0n8d5m3u6_5 (join p021p120q0n8d5m3u7_5 doneSum))))))))
theorem p021p120q0n6d7m4u5_0 : value p021 p120 0 6 7 (.live [5, 0] 4) = 5324032 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join p021p120q0n7d6m1u5 (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n5d8m6u0 : value p021 p120 0 5 8 (.live [0] 6) = 16966299 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n6d7m4u0 (join p021p120q0n6d7m4u1_0 (join p021p120q0n6d7m4u2_0 (join p021p120q0n6d7m4u3_0 (join p021p120q0n6d7m4u4_0 (join p021p120q0n6d7m4u5_0 doneSum))))))
theorem p021p120q0n6d7m4u1 : value p021 p120 0 6 7 (.live [1] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u2_1 : value p021 p120 0 6 7 (.live [2, 1] 4) = 2434676 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u3_1 : value p021 p120 0 6 7 (.live [3, 1] 4) = 3329524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u4_1 : value p021 p120 0 6 7 (.live [4, 1] 4) = 4288003 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u5_1 : value p021 p120 0 6 7 (.live [5, 1] 4) = 5324032 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join p021p120q0n7d6m1u5 (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n5d8m6u1 : value p021 p120 0 5 8 (.live [1] 6) = 15376235 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n6d7m4u0 (join p021p120q0n6d7m4u1 (join p021p120q0n6d7m4u2_1 (join p021p120q0n6d7m4u3_1 (join p021p120q0n6d7m4u4_1 (join p021p120q0n6d7m4u5_1 doneSum))))))
theorem p021p120q0n4d9m3u1_0 : value p021 p120 0 4 9 (.live [1, 0] 3) = 188018054 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n5d8m6u0 (join p021p120q0n5d8m6u1 (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) doneSum)))))
theorem p021p120q0n6d7m4u2 : value p021 p120 0 6 7 (.live [2] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u3_2 : value p021 p120 0 6 7 (.live [3, 2] 4) = 3329524 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u4_2 : value p021 p120 0 6 7 (.live [4, 2] 4) = 4288003 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u5_2 : value p021 p120 0 6 7 (.live [5, 2] 4) = 5324032 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join p021p120q0n7d6m1u5 (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n5d8m6u2 : value p021 p120 0 5 8 (.live [2] 6) = 12941559 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n6d7m4u0 (join p021p120q0n6d7m4u1 (join p021p120q0n6d7m4u2 (join p021p120q0n6d7m4u3_2 (join p021p120q0n6d7m4u4_2 (join p021p120q0n6d7m4u5_2 doneSum))))))
theorem p021p120q0n4d9m3u2_0 : value p021 p120 0 4 9 (.live [2, 0] 3) = 149067773 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join p021p120q0n5d8m6u0 (join p021p120q0n5d8m6u1 (join p021p120q0n5d8m6u2 (join (full p021 p120 0 5 8) (join (full p021 p120 0 5 8) doneSum)))))
theorem p021p120q0n6d7m4u3 : value p021 p120 0 6 7 (.live [3] 4) = 0 := by
  refine node p021 p120 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u4_3 : value p021 p120 0 6 7 (.live [4, 3] 4) = 4288003 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join (dead p021 p120 0 7 6) (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n6d7m4u5_3 : value p021 p120 0 6 7 (.live [5, 3] 4) = 5324032 := by
  refine node p021 p120 (states := [(.live [0] 1), (.live [1] 1), (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1), .dead]) (by decide +kernel) ?_
  exact (join p021p120q0n7d6m1u0 (join p021p120q0n7d6m1u1 (join p021p120q0n7d6m1u2 (join p021p120q0n7d6m1u3 (join p021p120q0n7d6m1u4 (join p021p120q0n7d6m1u5 (join (dead p021 p120 0 7 6) doneSum)))))))
theorem p021p120q0n5d8m6u3 : value p021 p120 0 5 8 (.live [3] 6) = 9612035 := by
  refine node p021 p120 (states := [(.live [0] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p120q0n6d7m4u0 (join p021p120q0n6d7m4u1 (join p021p120q0n6d7m4u2 (join p021p120q0n6d7m4u3 (join p021p120q0n6d7m4u4_3 (join p021p120q0n6d7m4u5_3 doneSum))))))
theorem p021p120q0n4d9m3u3_0 : value p021 p120 0 4 9 (.live [3, 0] 3) = 106787968 := by
  refine node p021 p120 (states := [(.live [0] 6), (.live [1] 6), (.live [2] 6), (.live [3] 6), .full]) (by decide +kernel) ?_
  exact (join p021p120q0n5d8m6u0 (join p021p120q0n5d8m6u1 (join p021p120q0n5d8m6u2 (join p021p120q0n5d8m6u3 (join (full p021 p120 0 5 8) doneSum)))))
theorem p021p120q0n3d10m1u0 : value p021 p120 0 3 10 (.live [0] 1) = 703332995 := by
  refine node p021 p120 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p021p120q0n4d9m3u0 (join p021p120q0n4d9m3u1_0 (join p021p120q0n4d9m3u2_0 (join p021p120q0n4d9m3u3_0 doneSum))))
theorem p021p120p021q0r10 : (dpRun 3 p021 p120 p021 10).1 = 703332995 := by
  exact low_end p021 p120 p021 10 (u := [0]) (by decide) (by decide +kernel) p021p120q0n3d10m1u0
theorem beatp021p120 :
    (dpRun 3 p021 p102 p021 8).2 * (dpRun 3 p021 p120 p120 10).2 <
    (dpRun 3 p021 p102 p102 8).1 * (dpRun 3 p021 p120 p021 10).1 := by
  exact strict p021p102p021q1r8 p021p120p120q1r10 p021p102p102q0r8 p021p120p021q0r10 (by decide)
theorem p021p201q1n8d1m4u0_1 : value p021 p201 1 8 1 (.live [0, 1] 4) = 7 := by
  decide +kernel
theorem p021p201q1n8d1m4u1_0 : value p021 p201 1 8 1 (.live [1, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u2_0 : value p021 p201 1 8 1 (.live [2, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u3_0 : value p021 p201 1 8 1 (.live [3, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u4_0 : value p021 p201 1 8 1 (.live [4, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u5_0 : value p021 p201 1 8 1 (.live [5, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u6_0 : value p021 p201 1 8 1 (.live [6, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u7_0 : value p021 p201 1 8 1 (.live [7, 0] 4) = 1 := by
  decide +kernel
theorem p021p201q1n7d2m2u0_3 : value p021 p201 1 7 2 (.live [0, 3] 2) = 14 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_1 (join p021p201q1n8d1m4u1_0 (join p021p201q1n8d1m4u2_0 (join p021p201q1n8d1m4u3_0 (join p021p201q1n8d1m4u4_0 (join p021p201q1n8d1m4u5_0 (join p021p201q1n8d1m4u6_0 (join p021p201q1n8d1m4u7_0 doneSum))))))))
theorem p021p201q1n7d2m3u1_3 : value p021 p201 1 7 2 (.live [1, 3] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [1, 3] (by decide +kernel)
theorem p021p201q1n7d2m3u2_3 : value p021 p201 1 7 2 (.live [2, 3] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [2, 3] (by decide +kernel)
theorem p021p201q1n7d2m3u3_2 : value p021 p201 1 7 2 (.live [3, 2] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [3, 2] (by decide +kernel)
theorem p021p201q1n7d2m3u4_2 : value p021 p201 1 7 2 (.live [4, 2] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [4, 2] (by decide +kernel)
theorem p021p201q1n7d2m3u5_2 : value p021 p201 1 7 2 (.live [5, 2] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [5, 2] (by decide +kernel)
theorem p021p201q1n7d2m3u6_2 : value p021 p201 1 7 2 (.live [6, 2] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [6, 2] (by decide +kernel)
theorem p021p201q1n6d3m1u2_0 : value p021 p201 1 6 3 (.live [2, 0] 1) = 446 := by
  refine node p021 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m2u0_3 (join p021p201q1n7d2m3u1_3 (join p021p201q1n7d2m3u2_3 (join p021p201q1n7d2m3u3_2 (join p021p201q1n7d2m3u4_2 (join p021p201q1n7d2m3u5_2 (join p021p201q1n7d2m3u6_2 doneSum)))))))
theorem p021p201q1n7d2m2u0_4 : value p021 p201 1 7 2 (.live [0, 4] 2) = 14 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_1 (join p021p201q1n8d1m4u1_0 (join p021p201q1n8d1m4u2_0 (join p021p201q1n8d1m4u3_0 (join p021p201q1n8d1m4u4_0 (join p021p201q1n8d1m4u5_0 (join p021p201q1n8d1m4u6_0 (join p021p201q1n8d1m4u7_0 doneSum))))))))
theorem p021p201q1n7d2m3u1_4 : value p021 p201 1 7 2 (.live [1, 4] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [1, 4] (by decide +kernel)
theorem p021p201q1n7d2m3u2_4 : value p021 p201 1 7 2 (.live [2, 4] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [2, 4] (by decide +kernel)
theorem p021p201q1n7d2m3u3_4 : value p021 p201 1 7 2 (.live [3, 4] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [3, 4] (by decide +kernel)
theorem p021p201q1n7d2m3u4_3 : value p021 p201 1 7 2 (.live [4, 3] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [4, 3] (by decide +kernel)
theorem p021p201q1n7d2m3u5_3 : value p021 p201 1 7 2 (.live [5, 3] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [5, 3] (by decide +kernel)
theorem p021p201q1n7d2m3u6_3 : value p021 p201 1 7 2 (.live [6, 3] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [6, 3] (by decide +kernel)
theorem p021p201q1n6d3m1u3_0 : value p021 p201 1 6 3 (.live [3, 0] 1) = 446 := by
  refine node p021 p201 (states := [(.live [0, 4] 2), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m2u0_4 (join p021p201q1n7d2m3u1_4 (join p021p201q1n7d2m3u2_4 (join p021p201q1n7d2m3u3_4 (join p021p201q1n7d2m3u4_3 (join p021p201q1n7d2m3u5_3 (join p021p201q1n7d2m3u6_3 doneSum)))))))
theorem p021p201q1n7d2m2u0_5 : value p021 p201 1 7 2 (.live [0, 5] 2) = 14 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_1 (join p021p201q1n8d1m4u1_0 (join p021p201q1n8d1m4u2_0 (join p021p201q1n8d1m4u3_0 (join p021p201q1n8d1m4u4_0 (join p021p201q1n8d1m4u5_0 (join p021p201q1n8d1m4u6_0 (join p021p201q1n8d1m4u7_0 doneSum))))))))
theorem p021p201q1n7d2m3u1_5 : value p021 p201 1 7 2 (.live [1, 5] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [1, 5] (by decide +kernel)
theorem p021p201q1n7d2m3u2_5 : value p021 p201 1 7 2 (.live [2, 5] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [2, 5] (by decide +kernel)
theorem p021p201q1n7d2m3u3_5 : value p021 p201 1 7 2 (.live [3, 5] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [3, 5] (by decide +kernel)
theorem p021p201q1n7d2m3u4_5 : value p021 p201 1 7 2 (.live [4, 5] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [4, 5] (by decide +kernel)
theorem p021p201q1n7d2m3u5_4 : value p021 p201 1 7 2 (.live [5, 4] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [5, 4] (by decide +kernel)
theorem p021p201q1n7d2m3u6_4 : value p021 p201 1 7 2 (.live [6, 4] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [6, 4] (by decide +kernel)
theorem p021p201q1n6d3m1u4_0 : value p021 p201 1 6 3 (.live [4, 0] 1) = 446 := by
  refine node p021 p201 (states := [(.live [0, 5] 2), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m2u0_5 (join p021p201q1n7d2m3u1_5 (join p021p201q1n7d2m3u2_5 (join p021p201q1n7d2m3u3_5 (join p021p201q1n7d2m3u4_5 (join p021p201q1n7d2m3u5_4 (join p021p201q1n7d2m3u6_4 doneSum)))))))
theorem p021p201q1n7d2m2u0_6 : value p021 p201 1 7 2 (.live [0, 6] 2) = 14 := by
  refine node p021 p201 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4), (.live [6, 0] 4), (.live [7, 0] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_1 (join p021p201q1n8d1m4u1_0 (join p021p201q1n8d1m4u2_0 (join p021p201q1n8d1m4u3_0 (join p021p201q1n8d1m4u4_0 (join p021p201q1n8d1m4u5_0 (join p021p201q1n8d1m4u6_0 (join p021p201q1n8d1m4u7_0 doneSum))))))))
theorem p021p201q1n7d2m3u1_6 : value p021 p201 1 7 2 (.live [1, 6] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [1, 6] (by decide +kernel)
theorem p021p201q1n7d2m3u2_6 : value p021 p201 1 7 2 (.live [2, 6] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [2, 6] (by decide +kernel)
theorem p021p201q1n7d2m3u3_6 : value p021 p201 1 7 2 (.live [3, 6] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [3, 6] (by decide +kernel)
theorem p021p201q1n7d2m3u4_6 : value p021 p201 1 7 2 (.live [4, 6] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [4, 6] (by decide +kernel)
theorem p021p201q1n7d2m3u5_6 : value p021 p201 1 7 2 (.live [5, 6] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [5, 6] (by decide +kernel)
theorem p021p201q1n7d2m3u6_5 : value p021 p201 1 7 2 (.live [6, 5] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [6, 5] (by decide +kernel)
theorem p021p201q1n6d3m1u5_0 : value p021 p201 1 6 3 (.live [5, 0] 1) = 446 := by
  refine node p021 p201 (states := [(.live [0, 6] 2), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p021p201q1n7d2m2u0_6 (join p021p201q1n7d2m3u1_6 (join p021p201q1n7d2m3u2_6 (join p021p201q1n7d2m3u3_6 (join p021p201q1n7d2m3u4_6 (join p021p201q1n7d2m3u5_6 (join p021p201q1n7d2m3u6_5 doneSum)))))))
theorem p021p201q1n5d4m4u0_1 : value p021 p201 1 5 4 (.live [0, 1] 4) = 1784 := by
  refine node p021 p201 (states := [.dead, .dead, (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1)]) (by decide +kernel) ?_
  exact (join (dead p021 p201 1 6 3) (join (dead p021 p201 1 6 3) (join p021p201q1n6d3m1u2_0 (join p021p201q1n6d3m1u3_0 (join p021p201q1n6d3m1u4_0 (join p021p201q1n6d3m1u5_0 doneSum))))))
theorem p021p201q1n7d2m3u0_1 : value p021 p201 1 7 2 (.live [0, 1] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [0, 1] (by decide +kernel)
theorem p021p201q1n7d2m3u1_0 : value p021 p201 1 7 2 (.live [1, 0] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [1, 0] (by decide +kernel)
theorem p021p201q1n7d2m3u2_0 : value p021 p201 1 7 2 (.live [2, 0] 3) = 72 :=
  forced_value p021 p201 1 7 2 3 [2, 0] (by decide +kernel)
theorem p021p201q1n8d1m4u0_4 : value p021 p201 1 8 1 (.live [0, 4] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u1_4 : value p021 p201 1 8 1 (.live [1, 4] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u2_4 : value p021 p201 1 8 1 (.live [2, 4] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u3_4 : value p021 p201 1 8 1 (.live [3, 4] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u4_3 : value p021 p201 1 8 1 (.live [4, 3] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u5_3 : value p021 p201 1 8 1 (.live [5, 3] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u6_3 : value p021 p201 1 8 1 (.live [6, 3] 4) = 4 := by
  decide +kernel
theorem p021p201q1n8d1m4u7_3 : value p021 p201 1 8 1 (.live [7, 3] 4) = 4 := by
  decide +kernel
theorem p021p201q1n7d2m2u3_0 : value p021 p201 1 7 2 (.live [3, 0] 2) = 32 := by
  refine node p021 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_4 (join p021p201q1n8d1m4u1_4 (join p021p201q1n8d1m4u2_4 (join p021p201q1n8d1m4u3_4 (join p021p201q1n8d1m4u4_3 (join p021p201q1n8d1m4u5_3 (join p021p201q1n8d1m4u6_3 (join p021p201q1n8d1m4u7_3 doneSum))))))))
theorem p021p201q1n8d1m4u0_5 : value p021 p201 1 8 1 (.live [0, 5] 4) = 3 := by
  decide +kernel
theorem p021p201q1n8d1m4u1_5 : value p021 p201 1 8 1 (.live [1, 5] 4) = 3 := by
  decide +kernel
theorem p021p201q1n8d1m4u2_5 : value p021 p201 1 8 1 (.live [2, 5] 4) = 3 := by
  decide +kernel
theorem p021p201q1n8d1m4u3_5 : value p021 p201 1 8 1 (.live [3, 5] 4) = 3 := by
  decide +kernel
theorem p021p201q1n8d1m4u4_5 : value p021 p201 1 8 1 (.live [4, 5] 4) = 3 := by
  decide +kernel
theorem p021p201q1n8d1m4u5_4 : value p021 p201 1 8 1 (.live [5, 4] 4) = 5 := by
  decide +kernel
theorem p021p201q1n8d1m4u6_4 : value p021 p201 1 8 1 (.live [6, 4] 4) = 5 := by
  decide +kernel
theorem p021p201q1n8d1m4u7_4 : value p021 p201 1 8 1 (.live [7, 4] 4) = 5 := by
  decide +kernel
theorem p021p201q1n7d2m2u4_0 : value p021 p201 1 7 2 (.live [4, 0] 2) = 30 := by
  refine node p021 p201 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_5 (join p021p201q1n8d1m4u1_5 (join p021p201q1n8d1m4u2_5 (join p021p201q1n8d1m4u3_5 (join p021p201q1n8d1m4u4_5 (join p021p201q1n8d1m4u5_4 (join p021p201q1n8d1m4u6_4 (join p021p201q1n8d1m4u7_4 doneSum))))))))
theorem p021p201q1n8d1m4u0_6 : value p021 p201 1 8 1 (.live [0, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u1_6 : value p021 p201 1 8 1 (.live [1, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u2_6 : value p021 p201 1 8 1 (.live [2, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u3_6 : value p021 p201 1 8 1 (.live [3, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u4_6 : value p021 p201 1 8 1 (.live [4, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u5_6 : value p021 p201 1 8 1 (.live [5, 6] 4) = 2 := by
  decide +kernel
theorem p021p201q1n8d1m4u6_5 : value p021 p201 1 8 1 (.live [6, 5] 4) = 6 := by
  decide +kernel
theorem p021p201q1n8d1m4u7_5 : value p021 p201 1 8 1 (.live [7, 5] 4) = 6 := by
  decide +kernel
theorem p021p201q1n7d2m2u5_0 : value p021 p201 1 7 2 (.live [5, 0] 2) = 24 := by
  refine node p021 p201 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p021p201q1n8d1m4u0_6 (join p021p201q1n8d1m4u1_6 (join p021p201q1n8d1m4u2_6 (join p021p201q1n8d1m4u3_6 (join p021p201q1n8d1m4u4_6 (join p021p201q1n8d1m4u5_6 (join p021p201q1n8d1m4u6_5 (join p021p201q1n8d1m4u7_5 doneSum))))))))
theorem p021p201q1n8d1m4u0_7 : value p021 p201 1 8 1 (.live [0, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u1_7 : value p021 p201 1 8 1 (.live [1, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u2_7 : value p021 p201 1 8 1 (.live [2, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u3_7 : value p021 p201 1 8 1 (.live [3, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u4_7 : value p021 p201 1 8 1 (.live [4, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u5_7 : value p021 p201 1 8 1 (.live [5, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u6_7 : value p021 p201 1 8 1 (.live [6, 7] 4) = 1 := by
  decide +kernel
theorem p021p201q1n8d1m4u7_6 : value p021 p201 1 8 1 (.live [7, 6] 4) = 7 := by
  decide +kernel
end Races.Cert
