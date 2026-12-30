import Races30.Numeric3Part14
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p102p210q1n8d2m6u7_5 : value p102 p210 1 8 2 (.live [7, 5] 6) = 46 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m5u8_7 doneSum)))))))))
theorem p102p210q1n7d3m3u5_2 : value p102 p210 1 7 3 (.live [5, 2] 3) = 634 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u6_5 (join p102p210q1n8d2m6u7_5 doneSum))))))))
theorem p102p210q1n8d2m6u7_6 : value p102 p210 1 8 2 (.live [7, 6] 6) = 46 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m5u8_7 doneSum)))))))))
theorem p102p210q1n7d3m3u6_2 : value p102 p210 1 7 3 (.live [6, 2] 3) = 676 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u7_6 doneSum))))))))
theorem p102p210q1n6d4m5u2_1 : value p102 p210 1 6 4 (.live [2, 1] 5) = 4470 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3), (.live [5, 2] 3), (.live [6, 2] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_3 (join p102p210q1n7d3m3u1_3 (join p102p210q1n7d3m3u2_3 (join p102p210q1n7d3m3u3_2 (join p102p210q1n7d3m3u4_2 (join p102p210q1n7d3m3u5_2 (join p102p210q1n7d3m3u6_2 doneSum)))))))
theorem p102p210q1n8d2m6u4_0 : value p102 p210 1 8 2 (.live [4, 0] 6) = 55 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m5u5_4 (join p102p210q1n9d1m5u6_4 (join p102p210q1n9d1m5u7_4 (join p102p210q1n9d1m5u8_4 doneSum)))))))))
theorem p102p210q1n7d3m3u0_4 : value p102 p210 1 7 3 (.live [0, 4] 3) = 614 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u1_0 (join p102p210q1n8d2m6u2_0 (join p102p210q1n8d2m6u3_0 (join p102p210q1n8d2m6u4_0 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u4_1 : value p102 p210 1 8 2 (.live [4, 1] 6) = 55 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m5u5_4 (join p102p210q1n9d1m5u6_4 (join p102p210q1n9d1m5u7_4 (join p102p210q1n9d1m5u8_4 doneSum)))))))))
theorem p102p210q1n7d3m3u1_4 : value p102 p210 1 7 3 (.live [1, 4] 3) = 631 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u2_1 (join p102p210q1n8d2m6u3_1 (join p102p210q1n8d2m6u4_1 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u4_2 : value p102 p210 1 8 2 (.live [4, 2] 6) = 55 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 5), (.live [6, 4] 5), (.live [7, 4] 5), (.live [8, 4] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m5u5_4 (join p102p210q1n9d1m5u6_4 (join p102p210q1n9d1m5u7_4 (join p102p210q1n9d1m5u8_4 doneSum)))))))))
theorem p102p210q1n7d3m3u2_4 : value p102 p210 1 7 3 (.live [2, 4] 3) = 655 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u3_2 (join p102p210q1n8d2m6u4_2 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u3_4 : value p102 p210 1 7 3 (.live [3, 4] 3) = 685 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u4_3 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u4_3 : value p102 p210 1 7 3 (.live [4, 3] 3) = 595 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), (.live [7, 4] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u5_4 (join p102p210q1n8d2m6u6_4 (join p102p210q1n8d2m6u7_4 doneSum))))))))
theorem p102p210q1n7d3m3u5_3 : value p102 p210 1 7 3 (.live [5, 3] 3) = 634 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u6_5 (join p102p210q1n8d2m6u7_5 doneSum))))))))
theorem p102p210q1n7d3m3u6_3 : value p102 p210 1 7 3 (.live [6, 3] 3) = 676 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u7_6 doneSum))))))))
theorem p102p210q1n6d4m5u3_1 : value p102 p210 1 6 4 (.live [3, 1] 5) = 4490 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_4 (join p102p210q1n7d3m3u1_4 (join p102p210q1n7d3m3u2_4 (join p102p210q1n7d3m3u3_4 (join p102p210q1n7d3m3u4_3 (join p102p210q1n7d3m3u5_3 (join p102p210q1n7d3m3u6_3 doneSum)))))))
theorem p102p210q1n8d2m6u5_0 : value p102 p210 1 8 2 (.live [5, 0] 6) = 51 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m5u6_5 (join p102p210q1n9d1m5u7_5 (join p102p210q1n9d1m5u8_5 doneSum)))))))))
theorem p102p210q1n7d3m3u0_5 : value p102 p210 1 7 3 (.live [0, 5] 3) = 575 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u1_0 (join p102p210q1n8d2m6u2_0 (join p102p210q1n8d2m6u3_0 (join p102p210q1n8d2m6u4_0 (join p102p210q1n8d2m6u5_0 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u5_1 : value p102 p210 1 8 2 (.live [5, 1] 6) = 51 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m5u6_5 (join p102p210q1n9d1m5u7_5 (join p102p210q1n9d1m5u8_5 doneSum)))))))))
theorem p102p210q1n7d3m3u1_5 : value p102 p210 1 7 3 (.live [1, 5] 3) = 592 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u2_1 (join p102p210q1n8d2m6u3_1 (join p102p210q1n8d2m6u4_1 (join p102p210q1n8d2m6u5_1 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u5_2 : value p102 p210 1 8 2 (.live [5, 2] 6) = 51 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 5), (.live [7, 5] 5), (.live [8, 5] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m5u6_5 (join p102p210q1n9d1m5u7_5 (join p102p210q1n9d1m5u8_5 doneSum)))))))))
theorem p102p210q1n7d3m3u2_5 : value p102 p210 1 7 3 (.live [2, 5] 3) = 616 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u3_2 (join p102p210q1n8d2m6u4_2 (join p102p210q1n8d2m6u5_2 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u3_5 : value p102 p210 1 7 3 (.live [3, 5] 3) = 646 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u4_3 (join p102p210q1n8d2m6u5_3 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u4_5 : value p102 p210 1 7 3 (.live [4, 5] 3) = 681 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u5_4 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u5_4 : value p102 p210 1 7 3 (.live [5, 4] 3) = 634 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), (.live [7, 5] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u6_5 (join p102p210q1n8d2m6u7_5 doneSum))))))))
theorem p102p210q1n7d3m3u6_4 : value p102 p210 1 7 3 (.live [6, 4] 3) = 676 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u7_6 doneSum))))))))
theorem p102p210q1n6d4m5u4_1 : value p102 p210 1 6 4 (.live [4, 1] 5) = 4420 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m3u5_4 (join p102p210q1n7d3m3u6_4 doneSum)))))))
theorem p102p210q1n8d2m6u6_0 : value p102 p210 1 8 2 (.live [6, 0] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
theorem p102p210q1n7d3m3u0_6 : value p102 p210 1 7 3 (.live [0, 6] 3) = 533 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), (.live [3, 0] 6), (.live [4, 0] 6), (.live [5, 0] 6), (.live [6, 0] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u1_0 (join p102p210q1n8d2m6u2_0 (join p102p210q1n8d2m6u3_0 (join p102p210q1n8d2m6u4_0 (join p102p210q1n8d2m6u5_0 (join p102p210q1n8d2m6u6_0 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u6_1 : value p102 p210 1 8 2 (.live [6, 1] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
theorem p102p210q1n7d3m3u1_6 : value p102 p210 1 7 3 (.live [1, 6] 3) = 550 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), (.live [3, 1] 6), (.live [4, 1] 6), (.live [5, 1] 6), (.live [6, 1] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u2_1 (join p102p210q1n8d2m6u3_1 (join p102p210q1n8d2m6u4_1 (join p102p210q1n8d2m6u5_1 (join p102p210q1n8d2m6u6_1 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n8d2m6u6_2 : value p102 p210 1 8 2 (.live [6, 2] 6) = 48 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 5), (.live [8, 6] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m5u7_6 (join p102p210q1n9d1m5u8_6 doneSum)))))))))
theorem p102p210q1n7d3m3u2_6 : value p102 p210 1 7 3 (.live [2, 6] 3) = 574 := by
  refine node p102 p210 (states := [.full, .full, .full, (.live [3, 2] 6), (.live [4, 2] 6), (.live [5, 2] 6), (.live [6, 2] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u3_2 (join p102p210q1n8d2m6u4_2 (join p102p210q1n8d2m6u5_2 (join p102p210q1n8d2m6u6_2 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u3_6 : value p102 p210 1 7 3 (.live [3, 6] 3) = 604 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, (.live [4, 3] 6), (.live [5, 3] 6), (.live [6, 3] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u4_3 (join p102p210q1n8d2m6u5_3 (join p102p210q1n8d2m6u6_3 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u4_6 : value p102 p210 1 7 3 (.live [4, 6] 3) = 639 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, (.live [5, 4] 6), (.live [6, 4] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u5_4 (join p102p210q1n8d2m6u6_4 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u5_6 : value p102 p210 1 7 3 (.live [5, 6] 3) = 678 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 5] 6), .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u6_5 (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u6_5 : value p102 p210 1 7 3 (.live [6, 5] 3) = 676 := by
  refine node p102 p210 (states := [.full, .full, .full, .full, .full, .full, .full, (.live [7, 6] 6)]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u7_6 doneSum))))))))
theorem p102p210q1n6d4m5u5_1 : value p102 p210 1 6 4 (.live [5, 1] 5) = 4254 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_6 (join p102p210q1n7d3m3u1_6 (join p102p210q1n7d3m3u2_6 (join p102p210q1n7d3m3u3_6 (join p102p210q1n7d3m3u4_6 (join p102p210q1n7d3m3u5_6 (join p102p210q1n7d3m3u6_5 doneSum)))))))
theorem p102p210q1n5d5m6u1_0 : value p102 p210 1 5 5 (.live [1, 0] 6) = 18816 := by
  refine node p102 p210 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2, 1] 5), (.live [3, 1] 5), (.live [4, 1] 5), (.live [5, 1] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n6d4m4u0_2 (join p102p210q1n6d4m4u1_2 (join p102p210q1n6d4m5u2_1 (join p102p210q1n6d4m5u3_1 (join p102p210q1n6d4m5u4_1 (join p102p210q1n6d4m5u5_1 doneSum))))))
theorem p102p210q1n8d2m3u0_4 : value p102 p210 1 8 2 (.live [0, 4] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [0, 4] (by decide +kernel)
theorem p102p210q1n8d2m3u1_4 : value p102 p210 1 8 2 (.live [1, 4] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [1, 4] (by decide +kernel)
theorem p102p210q1n8d2m3u2_4 : value p102 p210 1 8 2 (.live [2, 4] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [2, 4] (by decide +kernel)
theorem p102p210q1n8d2m3u3_4 : value p102 p210 1 8 2 (.live [3, 4] 3) = 90 :=
  forced_value p102 p210 1 8 2 3 [3, 4] (by decide +kernel)
theorem p102p210q1n8d2m2u4_3 : value p102 p210 1 8 2 (.live [4, 3] 2) = 25 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4), (.live [8, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_5 (join p102p210q1n9d1m4u1_5 (join p102p210q1n9d1m4u2_5 (join p102p210q1n9d1m4u3_5 (join p102p210q1n9d1m4u4_5 (join p102p210q1n9d1m4u5_4 (join p102p210q1n9d1m4u6_4 (join p102p210q1n9d1m4u7_4 (join p102p210q1n9d1m4u8_4 doneSum)))))))))
theorem p102p210q1n8d2m2u5_3 : value p102 p210 1 8 2 (.live [5, 3] 2) = 27 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4), (.live [8, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_6 (join p102p210q1n9d1m4u1_6 (join p102p210q1n9d1m4u2_6 (join p102p210q1n9d1m4u3_6 (join p102p210q1n9d1m4u4_6 (join p102p210q1n9d1m4u5_6 (join p102p210q1n9d1m4u6_5 (join p102p210q1n9d1m4u7_5 (join p102p210q1n9d1m4u8_5 doneSum)))))))))
theorem p102p210q1n8d2m2u6_3 : value p102 p210 1 8 2 (.live [6, 3] 2) = 31 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4), (.live [8, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_7 (join p102p210q1n9d1m4u1_7 (join p102p210q1n9d1m4u2_7 (join p102p210q1n9d1m4u3_7 (join p102p210q1n9d1m4u4_7 (join p102p210q1n9d1m4u5_7 (join p102p210q1n9d1m4u6_7 (join p102p210q1n9d1m4u7_6 (join p102p210q1n9d1m4u8_6 doneSum)))))))))
theorem p102p210q1n8d2m2u7_3 : value p102 p210 1 8 2 (.live [7, 3] 2) = 37 := by
  refine node p102 p210 (states := [(.live [0, 8] 4), (.live [1, 8] 4), (.live [2, 8] 4), (.live [3, 8] 4), (.live [4, 8] 4), (.live [5, 8] 4), (.live [6, 8] 4), (.live [7, 8] 4), (.live [8, 7] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n9d1m4u0_8 (join p102p210q1n9d1m4u1_8 (join p102p210q1n9d1m4u2_8 (join p102p210q1n9d1m4u3_8 (join p102p210q1n9d1m4u4_8 (join p102p210q1n9d1m4u5_8 (join p102p210q1n9d1m4u6_8 (join p102p210q1n9d1m4u7_8 (join p102p210q1n9d1m4u8_7 doneSum)))))))))
theorem p102p210q1n7d3m1u3_0 : value p102 p210 1 7 3 (.live [3, 0] 1) = 480 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_4 (join p102p210q1n8d2m3u1_4 (join p102p210q1n8d2m3u2_4 (join p102p210q1n8d2m3u3_4 (join p102p210q1n8d2m2u4_3 (join p102p210q1n8d2m2u5_3 (join p102p210q1n8d2m2u6_3 (join p102p210q1n8d2m2u7_3 doneSum))))))))
theorem p102p210q1n6d4m4u0_3 : value p102 p210 1 6 4 (.live [0, 3] 4) = 1247 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 7 3) (join p102p210q1n7d3m1u1_0 (join p102p210q1n7d3m1u2_0 (join p102p210q1n7d3m1u3_0 (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) doneSum)))))))
theorem p102p210q1n7d3m1u3_1 : value p102 p210 1 7 3 (.live [3, 1] 1) = 480 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_4 (join p102p210q1n8d2m3u1_4 (join p102p210q1n8d2m3u2_4 (join p102p210q1n8d2m3u3_4 (join p102p210q1n8d2m2u4_3 (join p102p210q1n8d2m2u5_3 (join p102p210q1n8d2m2u6_3 (join p102p210q1n8d2m2u7_3 doneSum))))))))
theorem p102p210q1n6d4m4u1_3 : value p102 p210 1 6 4 (.live [1, 3] 4) = 895 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join p102p210q1n7d3m1u2_1 (join p102p210q1n7d3m1u3_1 (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) doneSum)))))))
theorem p102p210q1n7d3m1u3_2 : value p102 p210 1 7 3 (.live [3, 2] 1) = 480 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2), (.live [7, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m3u0_4 (join p102p210q1n8d2m3u1_4 (join p102p210q1n8d2m3u2_4 (join p102p210q1n8d2m3u3_4 (join p102p210q1n8d2m2u4_3 (join p102p210q1n8d2m2u5_3 (join p102p210q1n8d2m2u6_3 (join p102p210q1n8d2m2u7_3 doneSum))))))))
theorem p102p210q1n6d4m4u2_3 : value p102 p210 1 6 4 (.live [2, 3] 4) = 480 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join p102p210q1n7d3m1u3_2 (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) (join (dead p102 p210 1 7 3) doneSum)))))))
theorem p102p210q1n6d4m5u3_2 : value p102 p210 1 6 4 (.live [3, 2] 5) = 4490 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 3), (.live [5, 3] 3), (.live [6, 3] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_4 (join p102p210q1n7d3m3u1_4 (join p102p210q1n7d3m3u2_4 (join p102p210q1n7d3m3u3_4 (join p102p210q1n7d3m3u4_3 (join p102p210q1n7d3m3u5_3 (join p102p210q1n7d3m3u6_3 doneSum)))))))
theorem p102p210q1n6d4m5u4_2 : value p102 p210 1 6 4 (.live [4, 2] 5) = 4420 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 3), (.live [6, 4] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m3u5_4 (join p102p210q1n7d3m3u6_4 doneSum)))))))
theorem p102p210q1n6d4m5u5_2 : value p102 p210 1 6 4 (.live [5, 2] 5) = 4254 := by
  refine node p102 p210 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6, 5] 3)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_6 (join p102p210q1n7d3m3u1_6 (join p102p210q1n7d3m3u2_6 (join p102p210q1n7d3m3u3_6 (join p102p210q1n7d3m3u4_6 (join p102p210q1n7d3m3u5_6 (join p102p210q1n7d3m3u6_5 doneSum)))))))
theorem p102p210q1n5d5m6u2_0 : value p102 p210 1 5 5 (.live [2, 0] 6) = 15786 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n6d4m4u0_3 (join p102p210q1n6d4m4u1_3 (join p102p210q1n6d4m4u2_3 (join p102p210q1n6d4m5u3_2 (join p102p210q1n6d4m5u4_2 (join p102p210q1n6d4m5u5_2 doneSum))))))
theorem p102p210q1n4d6m3u0_2 : value p102 p210 1 4 6 (.live [0, 2] 3) = 125322 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 5 5) (join p102p210q1n5d5m6u1_0 (join p102p210q1n5d5m6u2_0 (join (full p102 p210 1 5 5) (join (full p102 p210 1 5 5) doneSum)))))
theorem p102p210q1n5d5m6u2_1 : value p102 p210 1 5 5 (.live [2, 1] 6) = 15786 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 5), (.live [4, 2] 5), (.live [5, 2] 5)]) (by decide +kernel) ?_
  exact (join p102p210q1n6d4m4u0_3 (join p102p210q1n6d4m4u1_3 (join p102p210q1n6d4m4u2_3 (join p102p210q1n6d4m5u3_2 (join p102p210q1n6d4m5u4_2 (join p102p210q1n6d4m5u5_2 doneSum))))))
theorem p102p210q1n4d6m3u1_2 : value p102 p210 1 4 6 (.live [1, 2] 3) = 136746 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 5 5) (join (full p102 p210 1 5 5) (join p102p210q1n5d5m6u2_1 (join (full p102 p210 1 5 5) (join (full p102 p210 1 5 5) doneSum)))))
theorem p102p210q1n7d3m3u0_2 : value p102 p210 1 7 3 (.live [0, 2] 3) = 679 := by
  refine node p102 p210 (states := [.full, (.live [1, 0] 6), (.live [2, 0] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u1_0 (join p102p210q1n8d2m6u2_0 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n7d3m3u1_2 : value p102 p210 1 7 3 (.live [1, 2] 3) = 696 := by
  refine node p102 p210 (states := [.full, .full, (.live [2, 1] 6), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join p102p210q1n8d2m6u2_1 (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) (join (full p102 p210 1 8 2) doneSum))))))))
theorem p102p210q1n9d1m1u1_0 : value p102 p210 1 9 1 (.live [1, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [1, 0] (by decide +kernel)
theorem p102p210q1n9d1m1u2_0 : value p102 p210 1 9 1 (.live [2, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [2, 0] (by decide +kernel)
theorem p102p210q1n9d1m1u3_0 : value p102 p210 1 9 1 (.live [3, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [3, 0] (by decide +kernel)
theorem p102p210q1n8d2m4u0_3 : value p102 p210 1 8 2 (.live [0, 3] 4) = 30 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u1_0 (join p102p210q1n9d1m1u2_0 (join p102p210q1n9d1m1u3_0 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u2_1 : value p102 p210 1 9 1 (.live [2, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [2, 1] (by decide +kernel)
theorem p102p210q1n9d1m1u3_1 : value p102 p210 1 9 1 (.live [3, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [3, 1] (by decide +kernel)
theorem p102p210q1n8d2m4u1_3 : value p102 p210 1 8 2 (.live [1, 3] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u2_1 (join p102p210q1n9d1m1u3_1 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u3_2 : value p102 p210 1 9 1 (.live [3, 2] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [3, 2] (by decide +kernel)
theorem p102p210q1n8d2m4u2_3 : value p102 p210 1 8 2 (.live [2, 3] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u3_2 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u4_3 : value p102 p210 1 9 1 (.live [4, 3] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [4, 3] (by decide +kernel)
theorem p102p210q1n9d1m1u5_3 : value p102 p210 1 9 1 (.live [5, 3] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [5, 3] (by decide +kernel)
theorem p102p210q1n9d1m1u6_3 : value p102 p210 1 9 1 (.live [6, 3] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 3] (by decide +kernel)
theorem p102p210q1n9d1m1u7_3 : value p102 p210 1 9 1 (.live [7, 3] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 3] (by decide +kernel)
theorem p102p210q1n9d1m1u8_3 : value p102 p210 1 9 1 (.live [8, 3] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [8, 3] (by decide +kernel)
theorem p102p210q1n8d2m4u3_2 : value p102 p210 1 8 2 (.live [3, 2] 4) = 50 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), (.live [7, 3] 1), (.live [8, 3] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u4_3 (join p102p210q1n9d1m1u5_3 (join p102p210q1n9d1m1u6_3 (join p102p210q1n9d1m1u7_3 (join p102p210q1n9d1m1u8_3 doneSum)))))))))
theorem p102p210q1n9d1m1u5_4 : value p102 p210 1 9 1 (.live [5, 4] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [5, 4] (by decide +kernel)
theorem p102p210q1n9d1m1u6_4 : value p102 p210 1 9 1 (.live [6, 4] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 4] (by decide +kernel)
theorem p102p210q1n9d1m1u7_4 : value p102 p210 1 9 1 (.live [7, 4] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 4] (by decide +kernel)
theorem p102p210q1n9d1m1u8_4 : value p102 p210 1 9 1 (.live [8, 4] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [8, 4] (by decide +kernel)
theorem p102p210q1n8d2m4u4_2 : value p102 p210 1 8 2 (.live [4, 2] 4) = 40 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), (.live [7, 4] 1), (.live [8, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u5_4 (join p102p210q1n9d1m1u6_4 (join p102p210q1n9d1m1u7_4 (join p102p210q1n9d1m1u8_4 doneSum)))))))))
theorem p102p210q1n9d1m1u6_5 : value p102 p210 1 9 1 (.live [6, 5] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 5] (by decide +kernel)
theorem p102p210q1n9d1m1u7_5 : value p102 p210 1 9 1 (.live [7, 5] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 5] (by decide +kernel)
theorem p102p210q1n9d1m1u8_5 : value p102 p210 1 9 1 (.live [8, 5] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [8, 5] (by decide +kernel)
theorem p102p210q1n8d2m4u5_2 : value p102 p210 1 8 2 (.live [5, 2] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), (.live [7, 5] 1), (.live [8, 5] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u6_5 (join p102p210q1n9d1m1u7_5 (join p102p210q1n9d1m1u8_5 doneSum)))))))))
theorem p102p210q1n9d1m1u7_6 : value p102 p210 1 9 1 (.live [7, 6] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 6] (by decide +kernel)
theorem p102p210q1n9d1m1u8_6 : value p102 p210 1 9 1 (.live [8, 6] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [8, 6] (by decide +kernel)
theorem p102p210q1n8d2m4u6_2 : value p102 p210 1 8 2 (.live [6, 2] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), (.live [8, 6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u7_6 (join p102p210q1n9d1m1u8_6 doneSum)))))))))
theorem p102p210q1n9d1m1u8_7 : value p102 p210 1 9 1 (.live [8, 7] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [8, 7] (by decide +kernel)
theorem p102p210q1n8d2m4u7_2 : value p102 p210 1 8 2 (.live [7, 2] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 7] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u8_7 doneSum)))))))))
theorem p102p210q1n7d3m2u2_1 : value p102 p210 1 7 3 (.live [2, 1] 2) = 210 := by
  refine node p102 p210 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4), (.live [6, 2] 4), (.live [7, 2] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_3 (join p102p210q1n8d2m4u1_3 (join p102p210q1n8d2m4u2_3 (join p102p210q1n8d2m4u3_2 (join p102p210q1n8d2m4u4_2 (join p102p210q1n8d2m4u5_2 (join p102p210q1n8d2m4u6_2 (join p102p210q1n8d2m4u7_2 doneSum))))))))
theorem p102p210q1n9d1m1u4_0 : value p102 p210 1 9 1 (.live [4, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [4, 0] (by decide +kernel)
theorem p102p210q1n8d2m4u0_4 : value p102 p210 1 8 2 (.live [0, 4] 4) = 40 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u1_0 (join p102p210q1n9d1m1u2_0 (join p102p210q1n9d1m1u3_0 (join p102p210q1n9d1m1u4_0 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u4_1 : value p102 p210 1 9 1 (.live [4, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [4, 1] (by decide +kernel)
theorem p102p210q1n8d2m4u1_4 : value p102 p210 1 8 2 (.live [1, 4] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u2_1 (join p102p210q1n9d1m1u3_1 (join p102p210q1n9d1m1u4_1 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u4_2 : value p102 p210 1 9 1 (.live [4, 2] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [4, 2] (by decide +kernel)
theorem p102p210q1n8d2m4u2_4 : value p102 p210 1 8 2 (.live [2, 4] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u3_2 (join p102p210q1n9d1m1u4_2 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u3_4 : value p102 p210 1 8 2 (.live [3, 4] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u4_3 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u4_3 : value p102 p210 1 8 2 (.live [4, 3] 4) = 40 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), (.live [7, 4] 1), (.live [8, 4] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u5_4 (join p102p210q1n9d1m1u6_4 (join p102p210q1n9d1m1u7_4 (join p102p210q1n9d1m1u8_4 doneSum)))))))))
theorem p102p210q1n8d2m4u5_3 : value p102 p210 1 8 2 (.live [5, 3] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), (.live [7, 5] 1), (.live [8, 5] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u6_5 (join p102p210q1n9d1m1u7_5 (join p102p210q1n9d1m1u8_5 doneSum)))))))))
theorem p102p210q1n8d2m4u6_3 : value p102 p210 1 8 2 (.live [6, 3] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), (.live [8, 6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u7_6 (join p102p210q1n9d1m1u8_6 doneSum)))))))))
theorem p102p210q1n8d2m4u7_3 : value p102 p210 1 8 2 (.live [7, 3] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 7] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u8_7 doneSum)))))))))
theorem p102p210q1n7d3m2u3_1 : value p102 p210 1 7 3 (.live [3, 1] 2) = 200 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_4 (join p102p210q1n8d2m4u1_4 (join p102p210q1n8d2m4u2_4 (join p102p210q1n8d2m4u3_4 (join p102p210q1n8d2m4u4_3 (join p102p210q1n8d2m4u5_3 (join p102p210q1n8d2m4u6_3 (join p102p210q1n8d2m4u7_3 doneSum))))))))
theorem p102p210q1n9d1m1u5_0 : value p102 p210 1 9 1 (.live [5, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [5, 0] (by decide +kernel)
theorem p102p210q1n8d2m4u0_5 : value p102 p210 1 8 2 (.live [0, 5] 4) = 50 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u1_0 (join p102p210q1n9d1m1u2_0 (join p102p210q1n9d1m1u3_0 (join p102p210q1n9d1m1u4_0 (join p102p210q1n9d1m1u5_0 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u5_1 : value p102 p210 1 9 1 (.live [5, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [5, 1] (by decide +kernel)
theorem p102p210q1n8d2m4u1_5 : value p102 p210 1 8 2 (.live [1, 5] 4) = 40 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u2_1 (join p102p210q1n9d1m1u3_1 (join p102p210q1n9d1m1u4_1 (join p102p210q1n9d1m1u5_1 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u5_2 : value p102 p210 1 9 1 (.live [5, 2] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [5, 2] (by decide +kernel)
theorem p102p210q1n8d2m4u2_5 : value p102 p210 1 8 2 (.live [2, 5] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u3_2 (join p102p210q1n9d1m1u4_2 (join p102p210q1n9d1m1u5_2 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u3_5 : value p102 p210 1 8 2 (.live [3, 5] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u4_3 (join p102p210q1n9d1m1u5_3 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u4_5 : value p102 p210 1 8 2 (.live [4, 5] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u5_4 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u5_4 : value p102 p210 1 8 2 (.live [5, 4] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), (.live [7, 5] 1), (.live [8, 5] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u6_5 (join p102p210q1n9d1m1u7_5 (join p102p210q1n9d1m1u8_5 doneSum)))))))))
theorem p102p210q1n8d2m4u6_4 : value p102 p210 1 8 2 (.live [6, 4] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), (.live [8, 6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u7_6 (join p102p210q1n9d1m1u8_6 doneSum)))))))))
theorem p102p210q1n8d2m4u7_4 : value p102 p210 1 8 2 (.live [7, 4] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 7] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u8_7 doneSum)))))))))
theorem p102p210q1n7d3m2u4_1 : value p102 p210 1 7 3 (.live [4, 1] 2) = 210 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_5 (join p102p210q1n8d2m4u1_5 (join p102p210q1n8d2m4u2_5 (join p102p210q1n8d2m4u3_5 (join p102p210q1n8d2m4u4_5 (join p102p210q1n8d2m4u5_4 (join p102p210q1n8d2m4u6_4 (join p102p210q1n8d2m4u7_4 doneSum))))))))
theorem p102p210q1n9d1m1u6_0 : value p102 p210 1 9 1 (.live [6, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 0] (by decide +kernel)
theorem p102p210q1n8d2m4u0_6 : value p102 p210 1 8 2 (.live [0, 6] 4) = 60 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u1_0 (join p102p210q1n9d1m1u2_0 (join p102p210q1n9d1m1u3_0 (join p102p210q1n9d1m1u4_0 (join p102p210q1n9d1m1u5_0 (join p102p210q1n9d1m1u6_0 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u6_1 : value p102 p210 1 9 1 (.live [6, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 1] (by decide +kernel)
theorem p102p210q1n8d2m4u1_6 : value p102 p210 1 8 2 (.live [1, 6] 4) = 50 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u2_1 (join p102p210q1n9d1m1u3_1 (join p102p210q1n9d1m1u4_1 (join p102p210q1n9d1m1u5_1 (join p102p210q1n9d1m1u6_1 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u6_2 : value p102 p210 1 9 1 (.live [6, 2] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [6, 2] (by decide +kernel)
theorem p102p210q1n8d2m4u2_6 : value p102 p210 1 8 2 (.live [2, 6] 4) = 40 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u3_2 (join p102p210q1n9d1m1u4_2 (join p102p210q1n9d1m1u5_2 (join p102p210q1n9d1m1u6_2 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u3_6 : value p102 p210 1 8 2 (.live [3, 6] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u4_3 (join p102p210q1n9d1m1u5_3 (join p102p210q1n9d1m1u6_3 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u4_6 : value p102 p210 1 8 2 (.live [4, 6] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u5_4 (join p102p210q1n9d1m1u6_4 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u5_6 : value p102 p210 1 8 2 (.live [5, 6] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u6_5 (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u6_5 : value p102 p210 1 8 2 (.live [6, 5] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), (.live [8, 6] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u7_6 (join p102p210q1n9d1m1u8_6 doneSum)))))))))
theorem p102p210q1n8d2m4u7_5 : value p102 p210 1 8 2 (.live [7, 5] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 7] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u8_7 doneSum)))))))))
theorem p102p210q1n7d3m2u5_1 : value p102 p210 1 7 3 (.live [5, 1] 2) = 240 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_6 (join p102p210q1n8d2m4u1_6 (join p102p210q1n8d2m4u2_6 (join p102p210q1n8d2m4u3_6 (join p102p210q1n8d2m4u4_6 (join p102p210q1n8d2m4u5_6 (join p102p210q1n8d2m4u6_5 (join p102p210q1n8d2m4u7_5 doneSum))))))))
theorem p102p210q1n9d1m1u7_0 : value p102 p210 1 9 1 (.live [7, 0] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 0] (by decide +kernel)
theorem p102p210q1n8d2m4u0_7 : value p102 p210 1 8 2 (.live [0, 7] 4) = 70 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), (.live [4, 0] 1), (.live [5, 0] 1), (.live [6, 0] 1), (.live [7, 0] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u1_0 (join p102p210q1n9d1m1u2_0 (join p102p210q1n9d1m1u3_0 (join p102p210q1n9d1m1u4_0 (join p102p210q1n9d1m1u5_0 (join p102p210q1n9d1m1u6_0 (join p102p210q1n9d1m1u7_0 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u7_1 : value p102 p210 1 9 1 (.live [7, 1] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 1] (by decide +kernel)
theorem p102p210q1n8d2m4u1_7 : value p102 p210 1 8 2 (.live [1, 7] 4) = 60 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), (.live [4, 1] 1), (.live [5, 1] 1), (.live [6, 1] 1), (.live [7, 1] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u2_1 (join p102p210q1n9d1m1u3_1 (join p102p210q1n9d1m1u4_1 (join p102p210q1n9d1m1u5_1 (join p102p210q1n9d1m1u6_1 (join p102p210q1n9d1m1u7_1 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n9d1m1u7_2 : value p102 p210 1 9 1 (.live [7, 2] 1) = 10 :=
  forced_value p102 p210 1 9 1 1 [7, 2] (by decide +kernel)
theorem p102p210q1n8d2m4u2_7 : value p102 p210 1 8 2 (.live [2, 7] 4) = 50 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), (.live [4, 2] 1), (.live [5, 2] 1), (.live [6, 2] 1), (.live [7, 2] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u3_2 (join p102p210q1n9d1m1u4_2 (join p102p210q1n9d1m1u5_2 (join p102p210q1n9d1m1u6_2 (join p102p210q1n9d1m1u7_2 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u3_7 : value p102 p210 1 8 2 (.live [3, 7] 4) = 40 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, (.live [4, 3] 1), (.live [5, 3] 1), (.live [6, 3] 1), (.live [7, 3] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u4_3 (join p102p210q1n9d1m1u5_3 (join p102p210q1n9d1m1u6_3 (join p102p210q1n9d1m1u7_3 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u4_7 : value p102 p210 1 8 2 (.live [4, 7] 4) = 30 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, (.live [5, 4] 1), (.live [6, 4] 1), (.live [7, 4] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u5_4 (join p102p210q1n9d1m1u6_4 (join p102p210q1n9d1m1u7_4 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u5_7 : value p102 p210 1 8 2 (.live [5, 7] 4) = 20 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, (.live [6, 5] 1), (.live [7, 5] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u6_5 (join p102p210q1n9d1m1u7_5 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u6_7 : value p102 p210 1 8 2 (.live [6, 7] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [7, 6] 1), .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u7_6 (join (dead p102 p210 1 9 1) doneSum)))))))))
theorem p102p210q1n8d2m4u7_6 : value p102 p210 1 8 2 (.live [7, 6] 4) = 10 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [8, 7] 1)]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join (dead p102 p210 1 9 1) (join p102p210q1n9d1m1u8_7 doneSum)))))))))
theorem p102p210q1n7d3m2u6_1 : value p102 p210 1 7 3 (.live [6, 1] 2) = 290 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_7 (join p102p210q1n8d2m4u1_7 (join p102p210q1n8d2m4u2_7 (join p102p210q1n8d2m4u3_7 (join p102p210q1n8d2m4u4_7 (join p102p210q1n8d2m4u5_7 (join p102p210q1n8d2m4u6_7 (join p102p210q1n8d2m4u7_6 doneSum))))))))
theorem p102p210q1n6d4m1u1_0 : value p102 p210 1 6 4 (.live [1, 0] 1) = 2525 := by
  refine node p102 p210 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1] 2), (.live [3, 1] 2), (.live [4, 1] 2), (.live [5, 1] 2), (.live [6, 1] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_2 (join p102p210q1n7d3m3u1_2 (join p102p210q1n7d3m2u2_1 (join p102p210q1n7d3m2u3_1 (join p102p210q1n7d3m2u4_1 (join p102p210q1n7d3m2u5_1 (join p102p210q1n7d3m2u6_1 doneSum)))))))
theorem p102p210q1n7d3m2u3_2 : value p102 p210 1 7 3 (.live [3, 2] 2) = 200 := by
  refine node p102 p210 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4), (.live [6, 3] 4), (.live [7, 3] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_4 (join p102p210q1n8d2m4u1_4 (join p102p210q1n8d2m4u2_4 (join p102p210q1n8d2m4u3_4 (join p102p210q1n8d2m4u4_3 (join p102p210q1n8d2m4u5_3 (join p102p210q1n8d2m4u6_3 (join p102p210q1n8d2m4u7_3 doneSum))))))))
theorem p102p210q1n7d3m2u4_2 : value p102 p210 1 7 3 (.live [4, 2] 2) = 210 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_5 (join p102p210q1n8d2m4u1_5 (join p102p210q1n8d2m4u2_5 (join p102p210q1n8d2m4u3_5 (join p102p210q1n8d2m4u4_5 (join p102p210q1n8d2m4u5_4 (join p102p210q1n8d2m4u6_4 (join p102p210q1n8d2m4u7_4 doneSum))))))))
theorem p102p210q1n7d3m2u5_2 : value p102 p210 1 7 3 (.live [5, 2] 2) = 240 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_6 (join p102p210q1n8d2m4u1_6 (join p102p210q1n8d2m4u2_6 (join p102p210q1n8d2m4u3_6 (join p102p210q1n8d2m4u4_6 (join p102p210q1n8d2m4u5_6 (join p102p210q1n8d2m4u6_5 (join p102p210q1n8d2m4u7_5 doneSum))))))))
theorem p102p210q1n7d3m2u6_2 : value p102 p210 1 7 3 (.live [6, 2] 2) = 290 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_7 (join p102p210q1n8d2m4u1_7 (join p102p210q1n8d2m4u2_7 (join p102p210q1n8d2m4u3_7 (join p102p210q1n8d2m4u4_7 (join p102p210q1n8d2m4u5_7 (join p102p210q1n8d2m4u6_7 (join p102p210q1n8d2m4u7_6 doneSum))))))))
theorem p102p210q1n6d4m1u2_0 : value p102 p210 1 6 4 (.live [2, 0] 1) = 2945 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_3 (join p102p210q1n7d3m3u1_3 (join p102p210q1n7d3m3u2_3 (join p102p210q1n7d3m2u3_2 (join p102p210q1n7d3m2u4_2 (join p102p210q1n7d3m2u5_2 (join p102p210q1n7d3m2u6_2 doneSum)))))))
theorem p102p210q1n7d3m2u4_3 : value p102 p210 1 7 3 (.live [4, 3] 2) = 210 := by
  refine node p102 p210 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5, 4] 4), (.live [6, 4] 4), (.live [7, 4] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_5 (join p102p210q1n8d2m4u1_5 (join p102p210q1n8d2m4u2_5 (join p102p210q1n8d2m4u3_5 (join p102p210q1n8d2m4u4_5 (join p102p210q1n8d2m4u5_4 (join p102p210q1n8d2m4u6_4 (join p102p210q1n8d2m4u7_4 doneSum))))))))
theorem p102p210q1n7d3m2u5_3 : value p102 p210 1 7 3 (.live [5, 3] 2) = 240 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_6 (join p102p210q1n8d2m4u1_6 (join p102p210q1n8d2m4u2_6 (join p102p210q1n8d2m4u3_6 (join p102p210q1n8d2m4u4_6 (join p102p210q1n8d2m4u5_6 (join p102p210q1n8d2m4u6_5 (join p102p210q1n8d2m4u7_5 doneSum))))))))
theorem p102p210q1n7d3m2u6_3 : value p102 p210 1 7 3 (.live [6, 3] 2) = 290 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_7 (join p102p210q1n8d2m4u1_7 (join p102p210q1n8d2m4u2_7 (join p102p210q1n8d2m4u3_7 (join p102p210q1n8d2m4u4_7 (join p102p210q1n8d2m4u5_7 (join p102p210q1n8d2m4u6_7 (join p102p210q1n8d2m4u7_6 doneSum))))))))
theorem p102p210q1n6d4m1u3_0 : value p102 p210 1 6 4 (.live [3, 0] 1) = 3325 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_4 (join p102p210q1n7d3m3u1_4 (join p102p210q1n7d3m3u2_4 (join p102p210q1n7d3m3u3_4 (join p102p210q1n7d3m2u4_3 (join p102p210q1n7d3m2u5_3 (join p102p210q1n7d3m2u6_3 doneSum)))))))
theorem p102p210q1n5d5m4u0_3 : value p102 p210 1 5 5 (.live [0, 3] 4) = 8795 := by
  refine node p102 p210 (states := [.dead, (.live [1, 0] 1), (.live [2, 0] 1), (.live [3, 0] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u1_0 (join p102p210q1n6d4m1u2_0 (join p102p210q1n6d4m1u3_0 (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n6d4m1u2_1 : value p102 p210 1 6 4 (.live [2, 1] 1) = 2945 := by
  refine node p102 p210 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 2), (.live [4, 2] 2), (.live [5, 2] 2), (.live [6, 2] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_3 (join p102p210q1n7d3m3u1_3 (join p102p210q1n7d3m3u2_3 (join p102p210q1n7d3m2u3_2 (join p102p210q1n7d3m2u4_2 (join p102p210q1n7d3m2u5_2 (join p102p210q1n7d3m2u6_2 doneSum)))))))
theorem p102p210q1n6d4m1u3_1 : value p102 p210 1 6 4 (.live [3, 1] 1) = 3325 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_4 (join p102p210q1n7d3m3u1_4 (join p102p210q1n7d3m3u2_4 (join p102p210q1n7d3m3u3_4 (join p102p210q1n7d3m2u4_3 (join p102p210q1n7d3m2u5_3 (join p102p210q1n7d3m2u6_3 doneSum)))))))
theorem p102p210q1n5d5m4u1_3 : value p102 p210 1 5 5 (.live [1, 3] 4) = 6270 := by
  refine node p102 p210 (states := [.dead, .dead, (.live [2, 1] 1), (.live [3, 1] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u2_1 (join p102p210q1n6d4m1u3_1 (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n6d4m1u3_2 : value p102 p210 1 6 4 (.live [3, 2] 1) = 3325 := by
  refine node p102 p210 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4, 3] 2), (.live [5, 3] 2), (.live [6, 3] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_4 (join p102p210q1n7d3m3u1_4 (join p102p210q1n7d3m3u2_4 (join p102p210q1n7d3m3u3_4 (join p102p210q1n7d3m2u4_3 (join p102p210q1n7d3m2u5_3 (join p102p210q1n7d3m2u6_3 doneSum)))))))
theorem p102p210q1n5d5m4u2_3 : value p102 p210 1 5 5 (.live [2, 3] 4) = 3325 := by
  refine node p102 p210 (states := [.dead, .dead, .dead, (.live [3, 2] 1), .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) (join p102p210q1n6d4m1u3_2 (join (dead p102 p210 1 6 4) (join (dead p102 p210 1 6 4) doneSum))))))
theorem p102p210q1n7d3m2u5_4 : value p102 p210 1 7 3 (.live [5, 4] 2) = 240 := by
  refine node p102 p210 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6, 5] 4), (.live [7, 5] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_6 (join p102p210q1n8d2m4u1_6 (join p102p210q1n8d2m4u2_6 (join p102p210q1n8d2m4u3_6 (join p102p210q1n8d2m4u4_6 (join p102p210q1n8d2m4u5_6 (join p102p210q1n8d2m4u6_5 (join p102p210q1n8d2m4u7_5 doneSum))))))))
theorem p102p210q1n7d3m2u6_4 : value p102 p210 1 7 3 (.live [6, 4] 2) = 290 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_7 (join p102p210q1n8d2m4u1_7 (join p102p210q1n8d2m4u2_7 (join p102p210q1n8d2m4u3_7 (join p102p210q1n8d2m4u4_7 (join p102p210q1n8d2m4u5_7 (join p102p210q1n8d2m4u6_7 (join p102p210q1n8d2m4u7_6 doneSum))))))))
theorem p102p210q1n6d4m1u4_3 : value p102 p210 1 6 4 (.live [4, 3] 1) = 3640 := by
  refine node p102 p210 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5, 4] 2), (.live [6, 4] 2)]) (by decide +kernel) ?_
  exact (join p102p210q1n7d3m3u0_5 (join p102p210q1n7d3m3u1_5 (join p102p210q1n7d3m3u2_5 (join p102p210q1n7d3m3u3_5 (join p102p210q1n7d3m3u4_5 (join p102p210q1n7d3m2u5_4 (join p102p210q1n7d3m2u6_4 doneSum)))))))
theorem p102p210q1n7d3m2u6_5 : value p102 p210 1 7 3 (.live [6, 5] 2) = 290 := by
  refine node p102 p210 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7, 6] 4)]) (by decide +kernel) ?_
  exact (join p102p210q1n8d2m4u0_7 (join p102p210q1n8d2m4u1_7 (join p102p210q1n8d2m4u2_7 (join p102p210q1n8d2m4u3_7 (join p102p210q1n8d2m4u4_7 (join p102p210q1n8d2m4u5_7 (join p102p210q1n8d2m4u6_7 (join p102p210q1n8d2m4u7_6 doneSum))))))))
end Races.Cert
