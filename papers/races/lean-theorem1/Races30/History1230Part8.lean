import Races30.History1230Part7
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p0123q0n6d5m7u0_4 : value p1230 p0123 0 6 5 (.live [0, 4] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u1_4 : value p1230 p0123 0 6 5 (.live [1, 4] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n7d4m14u2_3_5 : value p1230 p0123 0 7 4 (.live [2, 3, 5] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_4 (join4 p1230p0123q0n8d3m13u1_3_4 (join4 p1230p0123q0n8d3m13u2_3_4 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n6d5m7u2_4_1 : value p1230 p0123 0 6 5 (.live [2, 4, 1] 7) = 50215 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_3_5 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n8d3m13u0_3_5 : value p1230 p0123 0 8 3 (.live [0, 3, 5] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_4 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u1_3_5 : value p1230 p0123 0 8 3 (.live [1, 3, 5] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 11), (.live [1, 2, 4] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_4 (join4 p1230p0123q0n9d2m11u1_2_4 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u2_3_5 : value p1230 p0123 0 8 3 (.live [2, 3, 5] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 11), (.live [1, 3, 4] 11), (.live [2, 3, 4] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_4 (join4 p1230p0123q0n9d2m11u1_3_4 (join4 p1230p0123q0n9d2m11u2_3_4 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n7d4m14u2_4_5 : value p1230 p0123 0 7 4 (.live [2, 4, 5] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 13), (.live [1, 3, 5] 13), (.live [2, 3, 5] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_5 (join4 p1230p0123q0n8d3m13u1_3_5 (join4 p1230p0123q0n8d3m13u2_3_5 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n9d2m11u0_1_5 : value p1230 p0123 0 9 2 (.live [0, 1, 5] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_2 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u0_4_5 : value p1230 p0123 0 8 3 (.live [0, 4, 5] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 5] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_5 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n9d2m11u0_2_5 : value p1230 p0123 0 9 2 (.live [0, 2, 5] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_3 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_2_5 : value p1230 p0123 0 9 2 (.live [1, 2, 5] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_3 (join4 p1230p0123q0n10d1m7u1_2_3 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u1_4_5 : value p1230 p0123 0 8 3 (.live [1, 4, 5] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 11), (.live [1, 2, 5] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_5 (join4 p1230p0123q0n9d2m11u1_2_5 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n9d2m11u0_3_5 : value p1230 p0123 0 9 2 (.live [0, 3, 5] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_4 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_3_5 : value p1230 p0123 0 9 2 (.live [1, 3, 5] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_4 (join4 p1230p0123q0n10d1m7u1_2_4 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u2_3_5 : value p1230 p0123 0 9 2 (.live [2, 3, 5] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 7), (.live [2, 3, 4] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_4 (join4 p1230p0123q0n10d1m7u1_3_4 (join4 p1230p0123q0n10d1m7u2_3_4 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u2_4_5 : value p1230 p0123 0 8 3 (.live [2, 4, 5] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 11), (.live [1, 3, 5] 11), (.live [2, 3, 5] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_5 (join4 p1230p0123q0n9d2m11u1_3_5 (join4 p1230p0123q0n9d2m11u2_3_5 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n10d1m7u0_1_5 : value p1230 p0123 0 10 1 (.live [0, 1, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u0_4_5 : value p1230 p0123 0 9 2 (.live [0, 4, 5] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 5] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_5 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_2_5 : value p1230 p0123 0 10 1 (.live [0, 2, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_2_5 : value p1230 p0123 0 10 1 (.live [1, 2, 5] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u1_4_5 : value p1230 p0123 0 9 2 (.live [1, 4, 5] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_5 (join4 p1230p0123q0n10d1m7u1_2_5 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_3_5 : value p1230 p0123 0 10 1 (.live [0, 3, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_3_5 : value p1230 p0123 0 10 1 (.live [1, 3, 5] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_3_5 : value p1230 p0123 0 10 1 (.live [2, 3, 5] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u2_4_5 : value p1230 p0123 0 9 2 (.live [2, 4, 5] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_5 (join4 p1230p0123q0n10d1m7u1_3_5 (join4 p1230p0123q0n10d1m7u2_3_5 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_4_5 : value p1230 p0123 0 10 1 (.live [0, 4, 5] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_4_5 : value p1230 p0123 0 10 1 (.live [1, 4, 5] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_4_5 : value p1230 p0123 0 10 1 (.live [2, 4, 5] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_4_5 : value p1230 p0123 0 10 1 (.live [3, 4, 5] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u3_4_5 : value p1230 p0123 0 9 2 (.live [3, 4, 5] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4_5 (join4 p1230p0123q0n10d1m7u1_4_5 (join4 p1230p0123q0n10d1m7u2_4_5 (join4 p1230p0123q0n10d1m7u3_4_5 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u4_3 : value p1230 p0123 0 9 2 (.live [4, 3] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5, 3] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5 (join4 p1230p0123q0n10d1m7u2_5 (join4 p1230p0123q0n10d1m7u3_5 (join4 p1230p0123q0n10d1m7u4_5_3 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u5_3 : value p1230 p0123 0 9 2 (.live [5, 3] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6, 3] 7), (.live [5, 6, 3] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6 (join4 p1230p0123q0n10d1m7u2_6 (join4 p1230p0123q0n10d1m7u3_6 (join4 p1230p0123q0n10d1m7u4_6_3 (join4 p1230p0123q0n10d1m7u5_6_3 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u6_3 : value p1230 p0123 0 9 2 (.live [6, 3] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7, 3] 7), (.live [5, 7, 3] 7), (.live [6, 7, 3] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7 (join4 p1230p0123q0n10d1m7u2_7 (join4 p1230p0123q0n10d1m7u3_7 (join4 p1230p0123q0n10d1m7u4_7_3 (join4 p1230p0123q0n10d1m7u5_7_3 (join4 p1230p0123q0n10d1m7u6_7_3 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u7_3 : value p1230 p0123 0 9 2 (.live [7, 3] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8, 3] 7), (.live [5, 8, 3] 7), (.live [6, 8, 3] 7), (.live [7, 8, 3] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8 (join4 p1230p0123q0n10d1m7u3_8 (join4 p1230p0123q0n10d1m7u4_8_3 (join4 p1230p0123q0n10d1m7u5_8_3 (join4 p1230p0123q0n10d1m7u6_8_3 (join4 p1230p0123q0n10d1m7u7_8_3 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u8_3 : value p1230 p0123 0 9 2 (.live [8, 3] 11) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9, 3] 7), (.live [5, 9, 3] 7), (.live [6, 9, 3] 7), (.live [7, 9, 3] 7), (.live [8, 9, 3] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9 (join4 p1230p0123q0n10d1m7u3_9 (join4 p1230p0123q0n10d1m7u4_9_3 (join4 p1230p0123q0n10d1m7u5_9_3 (join4 p1230p0123q0n10d1m7u6_9_3 (join4 p1230p0123q0n10d1m7u7_9_3 (join4 p1230p0123q0n10d1m7u8_9_3 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u3_4_5 : value p1230 p0123 0 8 3 (.live [3, 4, 5] 13) = 935 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 11), (.live [1, 4, 5] 11), (.live [2, 4, 5] 11), (.live [3, 4, 5] 11), (.live [4, 3] 11), (.live [5, 3] 11), (.live [6, 3] 11), (.live [7, 3] 11), (.live [8, 3] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_4_5 (join4 p1230p0123q0n9d2m11u1_4_5 (join4 p1230p0123q0n9d2m11u2_4_5 (join4 p1230p0123q0n9d2m11u3_4_5 (join4 p1230p0123q0n9d2m11u4_3 (join4 p1230p0123q0n9d2m11u5_3 (join4 p1230p0123q0n9d2m11u6_3 (join4 p1230p0123q0n9d2m11u7_3 (join4 p1230p0123q0n9d2m11u8_3 doneSum4)))))))))
theorem p1230p0123q0n8d3m12u4_3 : value p1230 p0123 0 8 3 (.live [4, 3] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [4, 3] (by decide +kernel)
theorem p1230p0123q0n8d3m12u5_3 : value p1230 p0123 0 8 3 (.live [5, 3] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [5, 3] (by decide +kernel)
theorem p1230p0123q0n8d3m12u6_3 : value p1230 p0123 0 8 3 (.live [6, 3] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [6, 3] (by decide +kernel)
theorem p1230p0123q0n8d3m12u7_3 : value p1230 p0123 0 8 3 (.live [7, 3] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [7, 3] (by decide +kernel)
theorem p1230p0123q0n7d4m14u3_4_5 : value p1230 p0123 0 7 4 (.live [3, 4, 5] 14) = 3630 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 13), (.live [1, 4, 5] 13), (.live [2, 4, 5] 13), (.live [3, 4, 5] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_4_5 (join4 p1230p0123q0n8d3m13u1_4_5 (join4 p1230p0123q0n8d3m13u2_4_5 (join4 p1230p0123q0n8d3m13u3_4_5 (join4 p1230p0123q0n8d3m12u4_3 (join4 p1230p0123q0n8d3m12u5_3 (join4 p1230p0123q0n8d3m12u6_3 (join4 p1230p0123q0n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q0n6d5m7u3_4_1 : value p1230 p0123 0 6 5 (.live [3, 4, 1] 7) = 45925 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_4_5 (join4 p1230p0123q0n7d4m14u3_4_5 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u4_3 : value p1230 p0123 0 6 5 (.live [4, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u5_3 : value p1230 p0123 0 6 5 (.live [5, 3] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n5d6m3u3_1 : value p1230 p0123 0 5 6 (.live [3, 1] 3) = 317900 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n6d5m7u0_4 (join4 p1230p0123q0n6d5m7u1_4 (join4 p1230p0123q0n6d5m7u2_4_1 (join4 p1230p0123q0n6d5m7u3_4_1 (join4 p1230p0123q0n6d5m7u4_3 (join4 p1230p0123q0n6d5m7u5_3 doneSum4))))))
theorem p1230p0123q0n6d5m7u0_5 : value p1230 p0123 0 6 5 (.live [0, 5] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u1_5 : value p1230 p0123 0 6 5 (.live [1, 5] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n7d4m14u2_3_6 : value p1230 p0123 0 7 4 (.live [2, 3, 6] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 13), (.live [1, 3, 4] 13), (.live [2, 3, 4] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_4 (join4 p1230p0123q0n8d3m13u1_3_4 (join4 p1230p0123q0n8d3m13u2_3_4 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n6d5m7u2_5_1 : value p1230 p0123 0 6 5 (.live [2, 5, 1] 7) = 50215 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_3_6 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n7d4m14u2_4_6 : value p1230 p0123 0 7 4 (.live [2, 4, 6] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 13), (.live [1, 3, 5] 13), (.live [2, 3, 5] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_5 (join4 p1230p0123q0n8d3m13u1_3_5 (join4 p1230p0123q0n8d3m13u2_3_5 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n7d4m14u3_4_6 : value p1230 p0123 0 7 4 (.live [3, 4, 6] 14) = 3630 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 13), (.live [1, 4, 5] 13), (.live [2, 4, 5] 13), (.live [3, 4, 5] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_4_5 (join4 p1230p0123q0n8d3m13u1_4_5 (join4 p1230p0123q0n8d3m13u2_4_5 (join4 p1230p0123q0n8d3m13u3_4_5 (join4 p1230p0123q0n8d3m12u4_3 (join4 p1230p0123q0n8d3m12u5_3 (join4 p1230p0123q0n8d3m12u6_3 (join4 p1230p0123q0n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q0n6d5m7u3_5_1 : value p1230 p0123 0 6 5 (.live [3, 5, 1] 7) = 45925 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_4_6 (join4 p1230p0123q0n7d4m14u3_4_6 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n8d3m13u0_3_6 : value p1230 p0123 0 8 3 (.live [0, 3, 6] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_4 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u1_3_6 : value p1230 p0123 0 8 3 (.live [1, 3, 6] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 11), (.live [1, 2, 4] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_4 (join4 p1230p0123q0n9d2m11u1_2_4 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u2_3_6 : value p1230 p0123 0 8 3 (.live [2, 3, 6] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 11), (.live [1, 3, 4] 11), (.live [2, 3, 4] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_4 (join4 p1230p0123q0n9d2m11u1_3_4 (join4 p1230p0123q0n9d2m11u2_3_4 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n7d4m14u2_5_6 : value p1230 p0123 0 7 4 (.live [2, 5, 6] 14) = 2695 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 6] 13), (.live [1, 3, 6] 13), (.live [2, 3, 6] 13), (.live [3, 2] 12), (.live [4, 2] 12), (.live [5, 2] 12), (.live [6, 2] 12), (.live [7, 2] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_3_6 (join4 p1230p0123q0n8d3m13u1_3_6 (join4 p1230p0123q0n8d3m13u2_3_6 (join4 p1230p0123q0n8d3m12u3_2 (join4 p1230p0123q0n8d3m12u4_2 (join4 p1230p0123q0n8d3m12u5_2 (join4 p1230p0123q0n8d3m12u6_2 (join4 p1230p0123q0n8d3m12u7_2 doneSum4))))))))
theorem p1230p0123q0n8d3m13u0_4_6 : value p1230 p0123 0 8 3 (.live [0, 4, 6] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 5] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_5 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u1_4_6 : value p1230 p0123 0 8 3 (.live [1, 4, 6] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 11), (.live [1, 2, 5] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_5 (join4 p1230p0123q0n9d2m11u1_2_5 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u2_4_6 : value p1230 p0123 0 8 3 (.live [2, 4, 6] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 11), (.live [1, 3, 5] 11), (.live [2, 3, 5] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_5 (join4 p1230p0123q0n9d2m11u1_3_5 (join4 p1230p0123q0n9d2m11u2_3_5 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n8d3m13u3_4_6 : value p1230 p0123 0 8 3 (.live [3, 4, 6] 13) = 935 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 11), (.live [1, 4, 5] 11), (.live [2, 4, 5] 11), (.live [3, 4, 5] 11), (.live [4, 3] 11), (.live [5, 3] 11), (.live [6, 3] 11), (.live [7, 3] 11), (.live [8, 3] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_4_5 (join4 p1230p0123q0n9d2m11u1_4_5 (join4 p1230p0123q0n9d2m11u2_4_5 (join4 p1230p0123q0n9d2m11u3_4_5 (join4 p1230p0123q0n9d2m11u4_3 (join4 p1230p0123q0n9d2m11u5_3 (join4 p1230p0123q0n9d2m11u6_3 (join4 p1230p0123q0n9d2m11u7_3 (join4 p1230p0123q0n9d2m11u8_3 doneSum4)))))))))
theorem p1230p0123q0n7d4m14u3_5_6 : value p1230 p0123 0 7 4 (.live [3, 5, 6] 14) = 3630 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 6] 13), (.live [1, 4, 6] 13), (.live [2, 4, 6] 13), (.live [3, 4, 6] 13), (.live [4, 3] 12), (.live [5, 3] 12), (.live [6, 3] 12), (.live [7, 3] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_4_6 (join4 p1230p0123q0n8d3m13u1_4_6 (join4 p1230p0123q0n8d3m13u2_4_6 (join4 p1230p0123q0n8d3m13u3_4_6 (join4 p1230p0123q0n8d3m12u4_3 (join4 p1230p0123q0n8d3m12u5_3 (join4 p1230p0123q0n8d3m12u6_3 (join4 p1230p0123q0n8d3m12u7_3 doneSum4))))))))
theorem p1230p0123q0n9d2m11u0_1_6 : value p1230 p0123 0 9 2 (.live [0, 1, 6] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_2 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u0_5_6 : value p1230 p0123 0 8 3 (.live [0, 5, 6] 13) = 869 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 6] 11), (.live [1, 0] 11), (.live [2, 0] 11), (.live [3, 0] 11), (.live [4, 0] 11), (.live [5, 0] 11), (.live [6, 0] 11), (.live [7, 0] 11), (.live [8, 0] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_1_6 (join4 p1230p0123q0n9d2m11u1_0 (join4 p1230p0123q0n9d2m11u2_0 (join4 p1230p0123q0n9d2m11u3_0 (join4 p1230p0123q0n9d2m11u4_0 (join4 p1230p0123q0n9d2m11u5_0 (join4 p1230p0123q0n9d2m11u6_0 (join4 p1230p0123q0n9d2m11u7_0 (join4 p1230p0123q0n9d2m11u8_0 doneSum4)))))))))
theorem p1230p0123q0n9d2m11u0_2_6 : value p1230 p0123 0 9 2 (.live [0, 2, 6] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 3] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_3 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_2_6 : value p1230 p0123 0 9 2 (.live [1, 2, 6] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_3 (join4 p1230p0123q0n10d1m7u1_2_3 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u1_5_6 : value p1230 p0123 0 8 3 (.live [1, 5, 6] 13) = 902 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 6] 11), (.live [1, 2, 6] 11), (.live [2, 1] 11), (.live [3, 1] 11), (.live [4, 1] 11), (.live [5, 1] 11), (.live [6, 1] 11), (.live [7, 1] 11), (.live [8, 1] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_2_6 (join4 p1230p0123q0n9d2m11u1_2_6 (join4 p1230p0123q0n9d2m11u2_1 (join4 p1230p0123q0n9d2m11u3_1 (join4 p1230p0123q0n9d2m11u4_1 (join4 p1230p0123q0n9d2m11u5_1 (join4 p1230p0123q0n9d2m11u6_1 (join4 p1230p0123q0n9d2m11u7_1 (join4 p1230p0123q0n9d2m11u8_1 doneSum4)))))))))
theorem p1230p0123q0n9d2m11u0_3_6 : value p1230 p0123 0 9 2 (.live [0, 3, 6] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 4] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_4 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_3_6 : value p1230 p0123 0 9 2 (.live [1, 3, 6] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_4 (join4 p1230p0123q0n10d1m7u1_2_4 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u2_3_6 : value p1230 p0123 0 9 2 (.live [2, 3, 6] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 7), (.live [2, 3, 4] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_4 (join4 p1230p0123q0n10d1m7u1_3_4 (join4 p1230p0123q0n10d1m7u2_3_4 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u2_5_6 : value p1230 p0123 0 8 3 (.live [2, 5, 6] 13) = 924 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 6] 11), (.live [1, 3, 6] 11), (.live [2, 3, 6] 11), (.live [3, 2] 11), (.live [4, 2] 11), (.live [5, 2] 11), (.live [6, 2] 11), (.live [7, 2] 11), (.live [8, 2] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_3_6 (join4 p1230p0123q0n9d2m11u1_3_6 (join4 p1230p0123q0n9d2m11u2_3_6 (join4 p1230p0123q0n9d2m11u3_2 (join4 p1230p0123q0n9d2m11u4_2 (join4 p1230p0123q0n9d2m11u5_2 (join4 p1230p0123q0n9d2m11u6_2 (join4 p1230p0123q0n9d2m11u7_2 (join4 p1230p0123q0n9d2m11u8_2 doneSum4)))))))))
theorem p1230p0123q0n9d2m11u0_4_6 : value p1230 p0123 0 9 2 (.live [0, 4, 6] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 5] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_5 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u1_4_6 : value p1230 p0123 0 9 2 (.live [1, 4, 6] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_5 (join4 p1230p0123q0n10d1m7u1_2_5 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u2_4_6 : value p1230 p0123 0 9 2 (.live [2, 4, 6] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_5 (join4 p1230p0123q0n10d1m7u1_3_5 (join4 p1230p0123q0n10d1m7u2_3_5 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u3_4_6 : value p1230 p0123 0 9 2 (.live [3, 4, 6] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4_5 (join4 p1230p0123q0n10d1m7u1_4_5 (join4 p1230p0123q0n10d1m7u2_4_5 (join4 p1230p0123q0n10d1m7u3_4_5 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u3_5_6 : value p1230 p0123 0 8 3 (.live [3, 5, 6] 13) = 935 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 6] 11), (.live [1, 4, 6] 11), (.live [2, 4, 6] 11), (.live [3, 4, 6] 11), (.live [4, 3] 11), (.live [5, 3] 11), (.live [6, 3] 11), (.live [7, 3] 11), (.live [8, 3] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_4_6 (join4 p1230p0123q0n9d2m11u1_4_6 (join4 p1230p0123q0n9d2m11u2_4_6 (join4 p1230p0123q0n9d2m11u3_4_6 (join4 p1230p0123q0n9d2m11u4_3 (join4 p1230p0123q0n9d2m11u5_3 (join4 p1230p0123q0n9d2m11u6_3 (join4 p1230p0123q0n9d2m11u7_3 (join4 p1230p0123q0n9d2m11u8_3 doneSum4)))))))))
theorem p1230p0123q0n10d1m7u0_1_6 : value p1230 p0123 0 10 1 (.live [0, 1, 6] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u0_5_6 : value p1230 p0123 0 9 2 (.live [0, 5, 6] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 6] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7), (.live [6, 0] 7), (.live [7, 0] 7), (.live [8, 0] 7), (.live [9, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_1_6 (join4 p1230p0123q0n10d1m7u1_0 (join4 p1230p0123q0n10d1m7u2_0 (join4 p1230p0123q0n10d1m7u3_0 (join4 p1230p0123q0n10d1m7u4_0 (join4 p1230p0123q0n10d1m7u5_0 (join4 p1230p0123q0n10d1m7u6_0 (join4 p1230p0123q0n10d1m7u7_0 (join4 p1230p0123q0n10d1m7u8_0 (join4 p1230p0123q0n10d1m7u9_0 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_2_6 : value p1230 p0123 0 10 1 (.live [0, 2, 6] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_2_6 : value p1230 p0123 0 10 1 (.live [1, 2, 6] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u1_5_6 : value p1230 p0123 0 9 2 (.live [1, 5, 6] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 6] 7), (.live [1, 2, 6] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2_6 (join4 p1230p0123q0n10d1m7u1_2_6 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_3_6 : value p1230 p0123 0 10 1 (.live [0, 3, 6] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_3_6 : value p1230 p0123 0 10 1 (.live [1, 3, 6] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_3_6 : value p1230 p0123 0 10 1 (.live [2, 3, 6] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u2_5_6 : value p1230 p0123 0 9 2 (.live [2, 5, 6] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 3, 6] 7), (.live [1, 3, 6] 7), (.live [2, 3, 6] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3_6 (join4 p1230p0123q0n10d1m7u1_3_6 (join4 p1230p0123q0n10d1m7u2_3_6 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_4_6 : value p1230 p0123 0 10 1 (.live [0, 4, 6] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_4_6 : value p1230 p0123 0 10 1 (.live [1, 4, 6] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_4_6 : value p1230 p0123 0 10 1 (.live [2, 4, 6] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_4_6 : value p1230 p0123 0 10 1 (.live [3, 4, 6] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u3_5_6 : value p1230 p0123 0 9 2 (.live [3, 5, 6] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 4, 6] 7), (.live [1, 4, 6] 7), (.live [2, 4, 6] 7), (.live [3, 4, 6] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4_6 (join4 p1230p0123q0n10d1m7u1_4_6 (join4 p1230p0123q0n10d1m7u2_4_6 (join4 p1230p0123q0n10d1m7u3_4_6 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_5_6 : value p1230 p0123 0 10 1 (.live [0, 5, 6] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_5_6 : value p1230 p0123 0 10 1 (.live [1, 5, 6] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_5_6 : value p1230 p0123 0 10 1 (.live [2, 5, 6] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_5_6 : value p1230 p0123 0 10 1 (.live [3, 5, 6] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_5_6 : value p1230 p0123 0 10 1 (.live [4, 5, 6] 7) = 6 := by
  decide +kernel
theorem p1230p0123q0n9d2m11u4_5_6 : value p1230 p0123 0 9 2 (.live [4, 5, 6] 11) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 7), (.live [1, 5, 6] 7), (.live [2, 5, 6] 7), (.live [3, 5, 6] 7), (.live [4, 5, 6] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5_6 (join4 p1230p0123q0n10d1m7u1_5_6 (join4 p1230p0123q0n10d1m7u2_5_6 (join4 p1230p0123q0n10d1m7u3_5_6 (join4 p1230p0123q0n10d1m7u4_5_6 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u5_4 : value p1230 p0123 0 9 2 (.live [5, 4] 11) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6] 7), (.live [3, 6] 7), (.live [4, 6] 7), (.live [5, 6, 4] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6 (join4 p1230p0123q0n10d1m7u2_6 (join4 p1230p0123q0n10d1m7u3_6 (join4 p1230p0123q0n10d1m7u4_6 (join4 p1230p0123q0n10d1m7u5_6_4 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u6_4 : value p1230 p0123 0 9 2 (.live [6, 4] 11) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7] 7), (.live [2, 7] 7), (.live [3, 7] 7), (.live [4, 7] 7), (.live [5, 7, 4] 7), (.live [6, 7, 4] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7 (join4 p1230p0123q0n10d1m7u2_7 (join4 p1230p0123q0n10d1m7u3_7 (join4 p1230p0123q0n10d1m7u4_7 (join4 p1230p0123q0n10d1m7u5_7_4 (join4 p1230p0123q0n10d1m7u6_7_4 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u7_4 : value p1230 p0123 0 9 2 (.live [7, 4] 11) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8] 7), (.live [2, 8] 7), (.live [3, 8] 7), (.live [4, 8] 7), (.live [5, 8, 4] 7), (.live [6, 8, 4] 7), (.live [7, 8, 4] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8 (join4 p1230p0123q0n10d1m7u2_8 (join4 p1230p0123q0n10d1m7u3_8 (join4 p1230p0123q0n10d1m7u4_8 (join4 p1230p0123q0n10d1m7u5_8_4 (join4 p1230p0123q0n10d1m7u6_8_4 (join4 p1230p0123q0n10d1m7u7_8_4 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n9d2m11u8_4 : value p1230 p0123 0 9 2 (.live [8, 4] 11) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9] 7), (.live [2, 9] 7), (.live [3, 9] 7), (.live [4, 9] 7), (.live [5, 9, 4] 7), (.live [6, 9, 4] 7), (.live [7, 9, 4] 7), (.live [8, 9, 4] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9 (join4 p1230p0123q0n10d1m7u2_9 (join4 p1230p0123q0n10d1m7u3_9 (join4 p1230p0123q0n10d1m7u4_9 (join4 p1230p0123q0n10d1m7u5_9_4 (join4 p1230p0123q0n10d1m7u6_9_4 (join4 p1230p0123q0n10d1m7u7_9_4 (join4 p1230p0123q0n10d1m7u8_9_4 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m13u4_5_6 : value p1230 p0123 0 8 3 (.live [4, 5, 6] 13) = 935 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 11), (.live [1, 5, 6] 11), (.live [2, 5, 6] 11), (.live [3, 5, 6] 11), (.live [4, 5, 6] 11), (.live [5, 4] 11), (.live [6, 4] 11), (.live [7, 4] 11), (.live [8, 4] 11)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m11u0_5_6 (join4 p1230p0123q0n9d2m11u1_5_6 (join4 p1230p0123q0n9d2m11u2_5_6 (join4 p1230p0123q0n9d2m11u3_5_6 (join4 p1230p0123q0n9d2m11u4_5_6 (join4 p1230p0123q0n9d2m11u5_4 (join4 p1230p0123q0n9d2m11u6_4 (join4 p1230p0123q0n9d2m11u7_4 (join4 p1230p0123q0n9d2m11u8_4 doneSum4)))))))))
theorem p1230p0123q0n8d3m12u5_4 : value p1230 p0123 0 8 3 (.live [5, 4] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [5, 4] (by decide +kernel)
theorem p1230p0123q0n8d3m12u6_4 : value p1230 p0123 0 8 3 (.live [6, 4] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [6, 4] (by decide +kernel)
theorem p1230p0123q0n8d3m12u7_4 : value p1230 p0123 0 8 3 (.live [7, 4] 12) = 0 :=
  forced_value p1230 p0123 0 8 3 12 [7, 4] (by decide +kernel)
theorem p1230p0123q0n7d4m14u4_5_6 : value p1230 p0123 0 7 4 (.live [4, 5, 6] 14) = 4565 := by
  refine node p1230 p0123 (states := [(.live [0, 5, 6] 13), (.live [1, 5, 6] 13), (.live [2, 5, 6] 13), (.live [3, 5, 6] 13), (.live [4, 5, 6] 13), (.live [5, 4] 12), (.live [6, 4] 12), (.live [7, 4] 12)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m13u0_5_6 (join4 p1230p0123q0n8d3m13u1_5_6 (join4 p1230p0123q0n8d3m13u2_5_6 (join4 p1230p0123q0n8d3m13u3_5_6 (join4 p1230p0123q0n8d3m13u4_5_6 (join4 p1230p0123q0n8d3m12u5_4 (join4 p1230p0123q0n8d3m12u6_4 (join4 p1230p0123q0n8d3m12u7_4 doneSum4))))))))
theorem p1230p0123q0n6d5m7u4_5_1 : value p1230 p0123 0 6 5 (.live [4, 5, 1] 7) = 42570 := by
  refine node p1230 p0123 (states := [.full, .full, (.live [2, 5, 6] 14), (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 p1230p0123q0n7d4m14u2_5_6 (join4 p1230p0123q0n7d4m14u3_5_6 (join4 p1230p0123q0n7d4m14u4_5_6 (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n6d5m7u5_4 : value p1230 p0123 0 6 5 (.live [5, 4] 7) = 55440 := by
  refine node p1230 p0123 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) (join4 (full p1230 p0123 0 7 4) doneSum4)))))))
theorem p1230p0123q0n5d6m3u4_1 : value p1230 p0123 0 5 6 (.live [4, 1] 3) = 305030 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n6d5m7u0_5 (join4 p1230p0123q0n6d5m7u1_5 (join4 p1230p0123q0n6d5m7u2_5_1 (join4 p1230p0123q0n6d5m7u3_5_1 (join4 p1230p0123q0n6d5m7u4_5_1 (join4 p1230p0123q0n6d5m7u5_4 doneSum4))))))
theorem p1230p0123q0n4d7m1u1_2_3 : value p1230 p0123 0 4 7 (.live [1, 2, 3] 1) = 985781 := by
  refine node p1230 p0123 (states := [(.live [0, 2, 3] 2), (.live [1, 2, 3] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n5d6m2u0_2_3 (join4 p1230p0123q0n5d6m2u1_2_3 (join4 p1230p0123q0n5d6m3u2_1 (join4 p1230p0123q0n5d6m3u3_1 (join4 p1230p0123q0n5d6m3u4_1 doneSum4)))))
theorem p1230p0123p1230q0r7 : (dpRun 4 p1230 p0123 p1230 7).1 = 985781 := by
  exact low_end p1230 p0123 p1230 7 (u := [1, 2, 3]) (by decide) (by decide +kernel) p1230p0123q0n4d7m1u1_2_3
theorem beatp1230p0123 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0123 p0123 7).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0123 p1230 7).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0123p0123q1r7 p1230p1023p1023q0r6 p1230p0123p1230q0r7 (by decide)
theorem p1230p0132q1n4d3m1u0 : value p1230 p0132 1 4 3 (.live [0] 1) = 210 :=
  forced_value p1230 p0132 1 4 3 1 [0] (by decide +kernel)
theorem p1230p0132p0132q1r3 : (dpRun 4 p1230 p0132 p0132 3).2 = 210 := by
  exact high_end p1230 p0132 p0132 3 (u := [0]) (by decide) (by decide +kernel) p1230p0132q1n4d3m1u0
theorem p1230p0132q0n6d1m7u0 : value p1230 p0132 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u1_0 : value p1230 p0132 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u2_0 : value p1230 p0132 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u3_0 : value p1230 p0132 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u4_0 : value p1230 p0132 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u5_0 : value p1230 p0132 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n5d2m3u0 : value p1230 p0132 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p0132 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n6d1m7u0 (join4 p1230p0132q0n6d1m7u1_0 (join4 p1230p0132q0n6d1m7u2_0 (join4 p1230p0132q0n6d1m7u3_0 (join4 p1230p0132q0n6d1m7u4_0 (join4 p1230p0132q0n6d1m7u5_0 doneSum4))))))
theorem p1230p0132q0n6d1m7u1 : value p1230 p0132 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u2_1 : value p1230 p0132 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u3_1 : value p1230 p0132 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u4_1 : value p1230 p0132 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u5_1 : value p1230 p0132 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n5d2m3u1 : value p1230 p0132 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p0132 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n6d1m7u0 (join4 p1230p0132q0n6d1m7u1 (join4 p1230p0132q0n6d1m7u2_1 (join4 p1230p0132q0n6d1m7u3_1 (join4 p1230p0132q0n6d1m7u4_1 (join4 p1230p0132q0n6d1m7u5_1 doneSum4))))))
theorem p1230p0132q0n6d1m7u0_3_2 : value p1230 p0132 0 6 1 (.live [0, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u1_3_2 : value p1230 p0132 0 6 1 (.live [1, 3, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u2_3_1 : value p1230 p0132 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u3_2 : value p1230 p0132 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u4_2 : value p1230 p0132 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u5_2 : value p1230 p0132 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n5d2m3u2_1 : value p1230 p0132 0 5 2 (.live [2, 1] 3) = 38 := by
  refine node p1230 p0132 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n6d1m7u0_3_2 (join4 p1230p0132q0n6d1m7u1_3_2 (join4 p1230p0132q0n6d1m7u2_3_1 (join4 p1230p0132q0n6d1m7u3_2 (join4 p1230p0132q0n6d1m7u4_2 (join4 p1230p0132q0n6d1m7u5_2 doneSum4))))))
theorem p1230p0132q0n6d1m7u0_4_2 : value p1230 p0132 0 6 1 (.live [0, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u1_4_2 : value p1230 p0132 0 6 1 (.live [1, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u2_4_1 : value p1230 p0132 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u3_4_1 : value p1230 p0132 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u4_3 : value p1230 p0132 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u5_3 : value p1230 p0132 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n5d2m3u3_1 : value p1230 p0132 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1230 p0132 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n6d1m7u0_4_2 (join4 p1230p0132q0n6d1m7u1_4_2 (join4 p1230p0132q0n6d1m7u2_4_1 (join4 p1230p0132q0n6d1m7u3_4_1 (join4 p1230p0132q0n6d1m7u4_3 (join4 p1230p0132q0n6d1m7u5_3 doneSum4))))))
theorem p1230p0132q0n6d1m7u0_5_2 : value p1230 p0132 0 6 1 (.live [0, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u1_5_2 : value p1230 p0132 0 6 1 (.live [1, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u2_5_1 : value p1230 p0132 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u3_5_1 : value p1230 p0132 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u4_5_1 : value p1230 p0132 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p0132q0n6d1m7u5_4 : value p1230 p0132 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p0132q0n5d2m3u4_1 : value p1230 p0132 0 5 2 (.live [4, 1] 3) = 33 := by
  refine node p1230 p0132 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n6d1m7u0_5_2 (join4 p1230p0132q0n6d1m7u1_5_2 (join4 p1230p0132q0n6d1m7u2_5_1 (join4 p1230p0132q0n6d1m7u3_5_1 (join4 p1230p0132q0n6d1m7u4_5_1 (join4 p1230p0132q0n6d1m7u5_4 doneSum4))))))
theorem p1230p0132q0n4d3m1u1 : value p1230 p0132 0 4 3 (.live [1] 1) = 191 := by
  refine node p1230 p0132 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0132q0n5d2m3u0 (join4 p1230p0132q0n5d2m3u1 (join4 p1230p0132q0n5d2m3u2_1 (join4 p1230p0132q0n5d2m3u3_1 (join4 p1230p0132q0n5d2m3u4_1 doneSum4)))))
theorem p1230p0132p1230q0r3 : (dpRun 4 p1230 p0132 p1230 3).1 = 191 := by
  exact low_end p1230 p0132 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p0132q0n4d3m1u1
theorem beatp1230p0132 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p0132 p0132 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p0132 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p0132p0132q1r3 p1230p1023p1023q0r6 p1230p0132p1230q0r3 (by decide)
theorem p1230p0213q1n4d3m1u0_2 : value p1230 p0213 1 4 3 (.live [0, 2] 1) = 210 :=
  forced_value p1230 p0213 1 4 3 1 [0, 2] (by decide +kernel)
theorem p1230p0213p0213q1r3 : (dpRun 4 p1230 p0213 p0213 3).2 = 210 := by
  exact high_end p1230 p0213 p0213 3 (u := [0, 2]) (by decide) (by decide +kernel) p1230p0213q1n4d3m1u0_2
theorem p1230p0213q0n6d1m7u0_1 : value p1230 p0213 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u1_0_3 : value p1230 p0213 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u2_0_3 : value p1230 p0213 0 6 1 (.live [2, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u3_0 : value p1230 p0213 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u4_0 : value p1230 p0213 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n6d1m7u5_0 : value p1230 p0213 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0213q0n5d2m3u0_2 : value p1230 p0213 0 5 2 (.live [0, 2] 3) = 40 := by
  refine node p1230 p0213 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0213q0n6d1m7u0_1 (join4 p1230p0213q0n6d1m7u1_0_3 (join4 p1230p0213q0n6d1m7u2_0_3 (join4 p1230p0213q0n6d1m7u3_0 (join4 p1230p0213q0n6d1m7u4_0 (join4 p1230p0213q0n6d1m7u5_0 doneSum4))))))
theorem p1230p0213q0n6d1m7u0_2 : value p1230 p0213 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
end Races.Cert
