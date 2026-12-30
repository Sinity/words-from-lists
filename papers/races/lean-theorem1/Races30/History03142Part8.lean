import Races30.History03142Part7
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p03142p01324q1n10d2m16u7_5_8 : value p03142 p01324 1 10 2 (.live [7, 5, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u5_7 : value p03142 p01324 1 9 3 (.live [5, 7] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5, 8] 16), (.live [7, 5, 8] 16), (.live [8, 5] 16), (.live [9, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_6 (join5 p03142p01324q1n10d2m16u1_6 (join5 p03142p01324q1n10d2m16u2_6 (join5 p03142p01324q1n10d2m16u3_6 (join5 p03142p01324q1n10d2m16u4_6 (join5 p03142p01324q1n10d2m16u5_6 (join5 p03142p01324q1n10d2m16u6_5_8 (join5 p03142p01324q1n10d2m16u7_5_8 (join5 p03142p01324q1n10d2m16u8_5 (join5 p03142p01324q1n10d2m16u9_5 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u0_7 : value p03142 p01324 1 10 2 (.live [0, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_6_8 : value p03142 p01324 1 10 2 (.live [7, 6, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u6_7 : value p03142 p01324 1 9 3 (.live [6, 7] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6, 8] 16), (.live [8, 6] 16), (.live [9, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_7 (join5 p03142p01324q1n10d2m16u1_7 (join5 p03142p01324q1n10d2m16u2_7 (join5 p03142p01324q1n10d2m16u3_7 (join5 p03142p01324q1n10d2m16u4_7 (join5 p03142p01324q1n10d2m16u5_7 (join5 p03142p01324q1n10d2m16u6_7 (join5 p03142p01324q1n10d2m16u7_6_8 (join5 p03142p01324q1n10d2m16u8_6 (join5 p03142p01324q1n10d2m16u9_6 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u0_8_7 : value p03142 p01324 1 10 2 (.live [0, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u1_8_7 : value p03142 p01324 1 10 2 (.live [1, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u2_8_7 : value p03142 p01324 1 10 2 (.live [2, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u3_8_7 : value p03142 p01324 1 10 2 (.live [3, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u4_8_7 : value p03142 p01324 1 10 2 (.live [4, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_8_7 : value p03142 p01324 1 10 2 (.live [5, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_8_7 : value p03142 p01324 1 10 2 (.live [6, 8, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u7_6 : value p03142 p01324 1 9 3 (.live [7, 6] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 7] 16), (.live [1, 8, 7] 16), (.live [2, 8, 7] 16), (.live [3, 8, 7] 16), (.live [4, 8, 7] 16), (.live [5, 8, 7] 16), (.live [6, 8, 7] 16), (.live [7, 8] 16), (.live [8, 7] 16), (.live [9, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_8_7 (join5 p03142p01324q1n10d2m16u1_8_7 (join5 p03142p01324q1n10d2m16u2_8_7 (join5 p03142p01324q1n10d2m16u3_8_7 (join5 p03142p01324q1n10d2m16u4_8_7 (join5 p03142p01324q1n10d2m16u5_8_7 (join5 p03142p01324q1n10d2m16u6_8_7 (join5 p03142p01324q1n10d2m16u7_8 (join5 p03142p01324q1n10d2m16u8_7 (join5 p03142p01324q1n10d2m16u9_7 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u0_9_7 : value p03142 p01324 1 10 2 (.live [0, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u1_9_7 : value p03142 p01324 1 10 2 (.live [1, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u2_9_7 : value p03142 p01324 1 10 2 (.live [2, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u3_9_7 : value p03142 p01324 1 10 2 (.live [3, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u4_9_7 : value p03142 p01324 1 10 2 (.live [4, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_9_7 : value p03142 p01324 1 10 2 (.live [5, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_9_7 : value p03142 p01324 1 10 2 (.live [6, 9, 7] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u8_6 : value p03142 p01324 1 9 3 (.live [8, 6] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 9, 7] 16), (.live [1, 9, 7] 16), (.live [2, 9, 7] 16), (.live [3, 9, 7] 16), (.live [4, 9, 7] 16), (.live [5, 9, 7] 16), (.live [6, 9, 7] 16), (.live [7, 9] 16), (.live [8, 9] 16), (.live [9, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_9_7 (join5 p03142p01324q1n10d2m16u1_9_7 (join5 p03142p01324q1n10d2m16u2_9_7 (join5 p03142p01324q1n10d2m16u3_9_7 (join5 p03142p01324q1n10d2m16u4_9_7 (join5 p03142p01324q1n10d2m16u5_9_7 (join5 p03142p01324q1n10d2m16u6_9_7 (join5 p03142p01324q1n10d2m16u7_9 (join5 p03142p01324q1n10d2m16u8_9 (join5 p03142p01324q1n10d2m16u9_8 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u6_0 : value p03142 p01324 1 8 4 (.live [6, 0] 12) = 72 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 1] 24), (.live [1, 7] 24), (.live [2, 7] 24), (.live [3, 7] 24), (.live [4, 7] 24), (.live [5, 7] 24), (.live [6, 7] 24), (.live [7, 6] 24), (.live [8, 6] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_7_1 (join5 p03142p01324q1n9d3m24u1_7 (join5 p03142p01324q1n9d3m24u2_7 (join5 p03142p01324q1n9d3m24u3_7 (join5 p03142p01324q1n9d3m24u4_7 (join5 p03142p01324q1n9d3m24u5_7 (join5 p03142p01324q1n9d3m24u6_7 (join5 p03142p01324q1n9d3m24u7_6 (join5 p03142p01324q1n9d3m24u8_6 doneSum5)))))))))
theorem p03142p01324q1n10d2m16u1_0_9 : value p03142 p01324 1 10 2 (.live [1, 0, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_3_1_10 : value p03142 p01324 1 11 1 (.live [0, 3, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 3, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u2_0_9_1 : value p03142 p01324 1 10 2 (.live [2, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_3_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_4_1_10 : value p03142 p01324 1 11 1 (.live [0, 4, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 4, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u3_0_9_1 : value p03142 p01324 1 10 2 (.live [3, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_4_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_5_1_10 : value p03142 p01324 1 11 1 (.live [0, 5, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 5, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u4_0_9_1 : value p03142 p01324 1 10 2 (.live [4, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_5_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_6_1_10 : value p03142 p01324 1 11 1 (.live [0, 6, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 6, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u5_0_9_1 : value p03142 p01324 1 10 2 (.live [5, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_6_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_7_1_10 : value p03142 p01324 1 11 1 (.live [0, 7, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 7, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u6_0_9_1 : value p03142 p01324 1 10 2 (.live [6, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_7_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_8_1_10 : value p03142 p01324 1 11 1 (.live [0, 8, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 8, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u7_0_9_1 : value p03142 p01324 1 10 2 (.live [7, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_8_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n11d1m1u0_9_1_10 : value p03142 p01324 1 11 1 (.live [0, 9, 1, 10] 1) = 12 :=
  forced_value p03142 p01324 1 11 1 1 [0, 9, 1, 10] (by decide +kernel)
theorem p03142p01324q1n10d2m16u8_0_9_1 : value p03142 p01324 1 10 2 (.live [8, 0, 9, 1] 16) = 12 := by
  refine node p03142 p01324 (states := [(.live [0, 9, 1, 10] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n11d1m1u0_9_1_10 (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u0_8_1 : value p03142 p01324 1 9 3 (.live [0, 8, 1] 24) = 84 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 16), (.live [1, 0, 9] 16), (.live [2, 0, 9, 1] 16), (.live [3, 0, 9, 1] 16), (.live [4, 0, 9, 1] 16), (.live [5, 0, 9, 1] 16), (.live [6, 0, 9, 1] 16), (.live [7, 0, 9, 1] 16), (.live [8, 0, 9, 1] 16), (.live [9, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_1 (join5 p03142p01324q1n10d2m16u1_0_9 (join5 p03142p01324q1n10d2m16u2_0_9_1 (join5 p03142p01324q1n10d2m16u3_0_9_1 (join5 p03142p01324q1n10d2m16u4_0_9_1 (join5 p03142p01324q1n10d2m16u5_0_9_1 (join5 p03142p01324q1n10d2m16u6_0_9_1 (join5 p03142p01324q1n10d2m16u7_0_9_1 (join5 p03142p01324q1n10d2m16u8_0_9_1 (join5 p03142p01324q1n10d2m16u9_0 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u2_1_9 : value p03142 p01324 1 10 2 (.live [2, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u3_1_9 : value p03142 p01324 1 10 2 (.live [3, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u4_1_9 : value p03142 p01324 1 10 2 (.live [4, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_1_9 : value p03142 p01324 1 10 2 (.live [5, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_1_9 : value p03142 p01324 1 10 2 (.live [6, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_1_9 : value p03142 p01324 1 10 2 (.live [7, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_1_9 : value p03142 p01324 1 10 2 (.live [8, 1, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u1_8 : value p03142 p01324 1 9 3 (.live [1, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 16), (.live [1, 2] 16), (.live [2, 1, 9] 16), (.live [3, 1, 9] 16), (.live [4, 1, 9] 16), (.live [5, 1, 9] 16), (.live [6, 1, 9] 16), (.live [7, 1, 9] 16), (.live [8, 1, 9] 16), (.live [9, 1] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_2 (join5 p03142p01324q1n10d2m16u1_2 (join5 p03142p01324q1n10d2m16u2_1_9 (join5 p03142p01324q1n10d2m16u3_1_9 (join5 p03142p01324q1n10d2m16u4_1_9 (join5 p03142p01324q1n10d2m16u5_1_9 (join5 p03142p01324q1n10d2m16u6_1_9 (join5 p03142p01324q1n10d2m16u7_1_9 (join5 p03142p01324q1n10d2m16u8_1_9 (join5 p03142p01324q1n10d2m16u9_1 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u3_2_9 : value p03142 p01324 1 10 2 (.live [3, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u4_2_9 : value p03142 p01324 1 10 2 (.live [4, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_2_9 : value p03142 p01324 1 10 2 (.live [5, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_2_9 : value p03142 p01324 1 10 2 (.live [6, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_2_9 : value p03142 p01324 1 10 2 (.live [7, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_2_9 : value p03142 p01324 1 10 2 (.live [8, 2, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u2_8 : value p03142 p01324 1 9 3 (.live [2, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 16), (.live [1, 3] 16), (.live [2, 3] 16), (.live [3, 2, 9] 16), (.live [4, 2, 9] 16), (.live [5, 2, 9] 16), (.live [6, 2, 9] 16), (.live [7, 2, 9] 16), (.live [8, 2, 9] 16), (.live [9, 2] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_3 (join5 p03142p01324q1n10d2m16u1_3 (join5 p03142p01324q1n10d2m16u2_3 (join5 p03142p01324q1n10d2m16u3_2_9 (join5 p03142p01324q1n10d2m16u4_2_9 (join5 p03142p01324q1n10d2m16u5_2_9 (join5 p03142p01324q1n10d2m16u6_2_9 (join5 p03142p01324q1n10d2m16u7_2_9 (join5 p03142p01324q1n10d2m16u8_2_9 (join5 p03142p01324q1n10d2m16u9_2 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u4_3_9 : value p03142 p01324 1 10 2 (.live [4, 3, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_3_9 : value p03142 p01324 1 10 2 (.live [5, 3, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_3_9 : value p03142 p01324 1 10 2 (.live [6, 3, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_3_9 : value p03142 p01324 1 10 2 (.live [7, 3, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_3_9 : value p03142 p01324 1 10 2 (.live [8, 3, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u3_8 : value p03142 p01324 1 9 3 (.live [3, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 4] 16), (.live [1, 4] 16), (.live [2, 4] 16), (.live [3, 4] 16), (.live [4, 3, 9] 16), (.live [5, 3, 9] 16), (.live [6, 3, 9] 16), (.live [7, 3, 9] 16), (.live [8, 3, 9] 16), (.live [9, 3] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_4 (join5 p03142p01324q1n10d2m16u1_4 (join5 p03142p01324q1n10d2m16u2_4 (join5 p03142p01324q1n10d2m16u3_4 (join5 p03142p01324q1n10d2m16u4_3_9 (join5 p03142p01324q1n10d2m16u5_3_9 (join5 p03142p01324q1n10d2m16u6_3_9 (join5 p03142p01324q1n10d2m16u7_3_9 (join5 p03142p01324q1n10d2m16u8_3_9 (join5 p03142p01324q1n10d2m16u9_3 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u5_4_9 : value p03142 p01324 1 10 2 (.live [5, 4, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_4_9 : value p03142 p01324 1 10 2 (.live [6, 4, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_4_9 : value p03142 p01324 1 10 2 (.live [7, 4, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_4_9 : value p03142 p01324 1 10 2 (.live [8, 4, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u4_8 : value p03142 p01324 1 9 3 (.live [4, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 5] 16), (.live [1, 5] 16), (.live [2, 5] 16), (.live [3, 5] 16), (.live [4, 5] 16), (.live [5, 4, 9] 16), (.live [6, 4, 9] 16), (.live [7, 4, 9] 16), (.live [8, 4, 9] 16), (.live [9, 4] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_5 (join5 p03142p01324q1n10d2m16u1_5 (join5 p03142p01324q1n10d2m16u2_5 (join5 p03142p01324q1n10d2m16u3_5 (join5 p03142p01324q1n10d2m16u4_5 (join5 p03142p01324q1n10d2m16u5_4_9 (join5 p03142p01324q1n10d2m16u6_4_9 (join5 p03142p01324q1n10d2m16u7_4_9 (join5 p03142p01324q1n10d2m16u8_4_9 (join5 p03142p01324q1n10d2m16u9_4 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u6_5_9 : value p03142 p01324 1 10 2 (.live [6, 5, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_5_9 : value p03142 p01324 1 10 2 (.live [7, 5, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_5_9 : value p03142 p01324 1 10 2 (.live [8, 5, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u5_8 : value p03142 p01324 1 9 3 (.live [5, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 6] 16), (.live [1, 6] 16), (.live [2, 6] 16), (.live [3, 6] 16), (.live [4, 6] 16), (.live [5, 6] 16), (.live [6, 5, 9] 16), (.live [7, 5, 9] 16), (.live [8, 5, 9] 16), (.live [9, 5] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_6 (join5 p03142p01324q1n10d2m16u1_6 (join5 p03142p01324q1n10d2m16u2_6 (join5 p03142p01324q1n10d2m16u3_6 (join5 p03142p01324q1n10d2m16u4_6 (join5 p03142p01324q1n10d2m16u5_6 (join5 p03142p01324q1n10d2m16u6_5_9 (join5 p03142p01324q1n10d2m16u7_5_9 (join5 p03142p01324q1n10d2m16u8_5_9 (join5 p03142p01324q1n10d2m16u9_5 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u7_6_9 : value p03142 p01324 1 10 2 (.live [7, 6, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_6_9 : value p03142 p01324 1 10 2 (.live [8, 6, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u6_8 : value p03142 p01324 1 9 3 (.live [6, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 7] 16), (.live [1, 7] 16), (.live [2, 7] 16), (.live [3, 7] 16), (.live [4, 7] 16), (.live [5, 7] 16), (.live [6, 7] 16), (.live [7, 6, 9] 16), (.live [8, 6, 9] 16), (.live [9, 6] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_7 (join5 p03142p01324q1n10d2m16u1_7 (join5 p03142p01324q1n10d2m16u2_7 (join5 p03142p01324q1n10d2m16u3_7 (join5 p03142p01324q1n10d2m16u4_7 (join5 p03142p01324q1n10d2m16u5_7 (join5 p03142p01324q1n10d2m16u6_7 (join5 p03142p01324q1n10d2m16u7_6_9 (join5 p03142p01324q1n10d2m16u8_6_9 (join5 p03142p01324q1n10d2m16u9_6 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u0_8 : value p03142 p01324 1 10 2 (.live [0, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u8_7_9 : value p03142 p01324 1 10 2 (.live [8, 7, 9] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u7_8 : value p03142 p01324 1 9 3 (.live [7, 8] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 8] 16), (.live [1, 8] 16), (.live [2, 8] 16), (.live [3, 8] 16), (.live [4, 8] 16), (.live [5, 8] 16), (.live [6, 8] 16), (.live [7, 8] 16), (.live [8, 7, 9] 16), (.live [9, 7] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_8 (join5 p03142p01324q1n10d2m16u1_8 (join5 p03142p01324q1n10d2m16u2_8 (join5 p03142p01324q1n10d2m16u3_8 (join5 p03142p01324q1n10d2m16u4_8 (join5 p03142p01324q1n10d2m16u5_8 (join5 p03142p01324q1n10d2m16u6_8 (join5 p03142p01324q1n10d2m16u7_8 (join5 p03142p01324q1n10d2m16u8_7_9 (join5 p03142p01324q1n10d2m16u9_7 doneSum5))))))))))
theorem p03142p01324q1n10d2m16u0_9_8 : value p03142 p01324 1 10 2 (.live [0, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u1_9_8 : value p03142 p01324 1 10 2 (.live [1, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u2_9_8 : value p03142 p01324 1 10 2 (.live [2, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u3_9_8 : value p03142 p01324 1 10 2 (.live [3, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u4_9_8 : value p03142 p01324 1 10 2 (.live [4, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u5_9_8 : value p03142 p01324 1 10 2 (.live [5, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u6_9_8 : value p03142 p01324 1 10 2 (.live [6, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n10d2m16u7_9_8 : value p03142 p01324 1 10 2 (.live [7, 9, 8] 16) = 0 := by
  refine node p03142 p01324 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) (join5 (dead p03142 p01324 1 11 1) doneSum5)))))))))))
theorem p03142p01324q1n9d3m24u8_7 : value p03142 p01324 1 9 3 (.live [8, 7] 24) = 0 := by
  refine node p03142 p01324 (states := [(.live [0, 9, 8] 16), (.live [1, 9, 8] 16), (.live [2, 9, 8] 16), (.live [3, 9, 8] 16), (.live [4, 9, 8] 16), (.live [5, 9, 8] 16), (.live [6, 9, 8] 16), (.live [7, 9, 8] 16), (.live [8, 9] 16), (.live [9, 8] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m16u0_9_8 (join5 p03142p01324q1n10d2m16u1_9_8 (join5 p03142p01324q1n10d2m16u2_9_8 (join5 p03142p01324q1n10d2m16u3_9_8 (join5 p03142p01324q1n10d2m16u4_9_8 (join5 p03142p01324q1n10d2m16u5_9_8 (join5 p03142p01324q1n10d2m16u6_9_8 (join5 p03142p01324q1n10d2m16u7_9_8 (join5 p03142p01324q1n10d2m16u8_9 (join5 p03142p01324q1n10d2m16u9_8 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u7_0 : value p03142 p01324 1 8 4 (.live [7, 0] 12) = 84 := by
  refine node p03142 p01324 (states := [(.live [0, 8, 1] 24), (.live [1, 8] 24), (.live [2, 8] 24), (.live [3, 8] 24), (.live [4, 8] 24), (.live [5, 8] 24), (.live [6, 8] 24), (.live [7, 8] 24), (.live [8, 7] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_8_1 (join5 p03142p01324q1n9d3m24u1_8 (join5 p03142p01324q1n9d3m24u2_8 (join5 p03142p01324q1n9d3m24u3_8 (join5 p03142p01324q1n9d3m24u4_8 (join5 p03142p01324q1n9d3m24u5_8 (join5 p03142p01324q1n9d3m24u6_8 (join5 p03142p01324q1n9d3m24u7_8 (join5 p03142p01324q1n9d3m24u8_7 doneSum5)))))))))
theorem p03142p01324q1n7d5m6u0_3_1_5 : value p03142 p01324 1 7 5 (.live [0, 3, 1, 5] 6) = 744 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 12), (.live [1, 0, 4] 12), (.live [2, 0, 4, 1] 12), (.live [3, 0, 4, 1] 12), (.live [4, 0] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m12u0_1 (join5 p03142p01324q1n8d4m12u1_0_4 (join5 p03142p01324q1n8d4m12u2_0_4_1 (join5 p03142p01324q1n8d4m12u3_0_4_1 (join5 p03142p01324q1n8d4m12u4_0 (join5 p03142p01324q1n8d4m12u5_0 (join5 p03142p01324q1n8d4m12u6_0 (join5 p03142p01324q1n8d4m12u7_0 doneSum5))))))))
theorem p03142p01324q1n8d4m15u2_1_4 : value p03142 p01324 1 8 4 (.live [2, 1, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 1, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_1_4 : value p03142 p01324 1 8 4 (.live [3, 1, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 1, 4] (by decide +kernel)
theorem p03142p01324q1n7d5m7u1_3 : value p03142 p01324 1 7 5 (.live [1, 3] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 4] 15), (.live [3, 1, 4] 15), (.live [4, 1] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_2 (join5 p03142p01324q1n8d4m15u1_2 (join5 p03142p01324q1n8d4m15u2_1_4 (join5 p03142p01324q1n8d4m15u3_1_4 (join5 p03142p01324q1n8d4m15u4_1 (join5 p03142p01324q1n8d4m15u5_1 (join5 p03142p01324q1n8d4m15u6_1 (join5 p03142p01324q1n8d4m15u7_1 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_3 : value p03142 p01324 1 8 4 (.live [0, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_3 : value p03142 p01324 1 8 4 (.live [1, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_2_4 : value p03142 p01324 1 8 4 (.live [3, 2, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 2, 4] (by decide +kernel)
theorem p03142p01324q1n7d5m7u2_3 : value p03142 p01324 1 7 5 (.live [2, 3] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 4] 15), (.live [4, 2] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_3 (join5 p03142p01324q1n8d4m15u1_3 (join5 p03142p01324q1n8d4m15u2_3 (join5 p03142p01324q1n8d4m15u3_2_4 (join5 p03142p01324q1n8d4m15u4_2 (join5 p03142p01324q1n8d4m15u5_2 (join5 p03142p01324q1n8d4m15u6_2 (join5 p03142p01324q1n8d4m15u7_2 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_4_3 : value p03142 p01324 1 8 4 (.live [0, 4, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 4, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_4_3 : value p03142 p01324 1 8 4 (.live [1, 4, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 4, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_4_3 : value p03142 p01324 1 8 4 (.live [2, 4, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 4, 3] (by decide +kernel)
theorem p03142p01324q1n7d5m7u3_2 : value p03142 p01324 1 7 5 (.live [3, 2] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 3] 15), (.live [1, 4, 3] 15), (.live [2, 4, 3] 15), (.live [3, 4] 15), (.live [4, 3] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_4_3 (join5 p03142p01324q1n8d4m15u1_4_3 (join5 p03142p01324q1n8d4m15u2_4_3 (join5 p03142p01324q1n8d4m15u3_4 (join5 p03142p01324q1n8d4m15u4_3 (join5 p03142p01324q1n8d4m15u5_3 (join5 p03142p01324q1n8d4m15u6_3 (join5 p03142p01324q1n8d4m15u7_3 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_5_3 : value p03142 p01324 1 8 4 (.live [0, 5, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 5, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_5_3 : value p03142 p01324 1 8 4 (.live [1, 5, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 5, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_5_3 : value p03142 p01324 1 8 4 (.live [2, 5, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 5, 3] (by decide +kernel)
theorem p03142p01324q1n7d5m7u4_2 : value p03142 p01324 1 7 5 (.live [4, 2] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 3] 15), (.live [1, 5, 3] 15), (.live [2, 5, 3] 15), (.live [3, 5] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_5_3 (join5 p03142p01324q1n8d4m15u1_5_3 (join5 p03142p01324q1n8d4m15u2_5_3 (join5 p03142p01324q1n8d4m15u3_5 (join5 p03142p01324q1n8d4m15u4_5 (join5 p03142p01324q1n8d4m15u5_4 (join5 p03142p01324q1n8d4m15u6_4 (join5 p03142p01324q1n8d4m15u7_4 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_6_3 : value p03142 p01324 1 8 4 (.live [0, 6, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 6, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_6_3 : value p03142 p01324 1 8 4 (.live [1, 6, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 6, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_6_3 : value p03142 p01324 1 8 4 (.live [2, 6, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 6, 3] (by decide +kernel)
theorem p03142p01324q1n7d5m7u5_2 : value p03142 p01324 1 7 5 (.live [5, 2] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 3] 15), (.live [1, 6, 3] 15), (.live [2, 6, 3] 15), (.live [3, 6] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_6_3 (join5 p03142p01324q1n8d4m15u1_6_3 (join5 p03142p01324q1n8d4m15u2_6_3 (join5 p03142p01324q1n8d4m15u3_6 (join5 p03142p01324q1n8d4m15u4_6 (join5 p03142p01324q1n8d4m15u5_6 (join5 p03142p01324q1n8d4m15u6_5 (join5 p03142p01324q1n8d4m15u7_5 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_7_3 : value p03142 p01324 1 8 4 (.live [0, 7, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 7, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_7_3 : value p03142 p01324 1 8 4 (.live [1, 7, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 7, 3] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_7_3 : value p03142 p01324 1 8 4 (.live [2, 7, 3] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 7, 3] (by decide +kernel)
theorem p03142p01324q1n7d5m7u6_2 : value p03142 p01324 1 7 5 (.live [6, 2] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 3] 15), (.live [1, 7, 3] 15), (.live [2, 7, 3] 15), (.live [3, 7] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_7_3 (join5 p03142p01324q1n8d4m15u1_7_3 (join5 p03142p01324q1n8d4m15u2_7_3 (join5 p03142p01324q1n8d4m15u3_7 (join5 p03142p01324q1n8d4m15u4_7 (join5 p03142p01324q1n8d4m15u5_7 (join5 p03142p01324q1n8d4m15u6_7 (join5 p03142p01324q1n8d4m15u7_6 doneSum5))))))))
theorem p03142p01324q1n6d6m3u2_0_4_1 : value p03142 p01324 1 6 6 (.live [2, 0, 4, 1] 3) = 570984 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 1, 5] 6), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n7d5m6u0_3_1_5 (join5 p03142p01324q1n7d5m7u1_3 (join5 p03142p01324q1n7d5m7u2_3 (join5 p03142p01324q1n7d5m7u3_2 (join5 p03142p01324q1n7d5m7u4_2 (join5 p03142p01324q1n7d5m7u5_2 (join5 p03142p01324q1n7d5m7u6_2 doneSum5)))))))
theorem p03142p01324q1n9d3m24u0_2_1_6 : value p03142 p01324 1 9 3 (.live [0, 2, 1, 6] 24) = 144 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 17), (.live [1, 0, 3] 16), (.live [2, 0, 3, 1] 16), (.live [3, 0] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m17u0_1 (join5 p03142p01324q1n10d2m16u1_0_3 (join5 p03142p01324q1n10d2m16u2_0_3_1 (join5 p03142p01324q1n10d2m16u3_0 (join5 p03142p01324q1n10d2m16u4_0 (join5 p03142p01324q1n10d2m16u5_0 (join5 p03142p01324q1n10d2m16u6_0 (join5 p03142p01324q1n10d2m16u7_0 (join5 p03142p01324q1n10d2m16u8_0 (join5 p03142p01324q1n10d2m16u9_0 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u1_0_5 : value p03142 p01324 1 8 4 (.live [1, 0, 5] 12) = 144 := by
  refine node p03142 p01324 (states := [(.live [0, 2, 1, 6] 24), (.live [1, 2] 24), (.live [2, 1] 24), (.live [3, 1] 24), (.live [4, 1] 24), (.live [5, 1] 24), (.live [6, 1] 24), (.live [7, 1] 24), (.live [8, 1] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_2_1_6 (join5 p03142p01324q1n9d3m24u1_2 (join5 p03142p01324q1n9d3m24u2_1 (join5 p03142p01324q1n9d3m24u3_1 (join5 p03142p01324q1n9d3m24u4_1 (join5 p03142p01324q1n9d3m24u5_1 (join5 p03142p01324q1n9d3m24u6_1 (join5 p03142p01324q1n9d3m24u7_1 (join5 p03142p01324q1n9d3m24u8_1 doneSum5)))))))))
theorem p03142p01324q1n9d3m24u0_3_1_6 : value p03142 p01324 1 9 3 (.live [0, 3, 1, 6] 24) = 156 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 17), (.live [1, 0, 4] 16), (.live [2, 0, 4, 1] 16), (.live [3, 0, 4, 1] 16), (.live [4, 0] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m17u0_1 (join5 p03142p01324q1n10d2m16u1_0_4 (join5 p03142p01324q1n10d2m16u2_0_4_1 (join5 p03142p01324q1n10d2m16u3_0_4_1 (join5 p03142p01324q1n10d2m16u4_0 (join5 p03142p01324q1n10d2m16u5_0 (join5 p03142p01324q1n10d2m16u6_0 (join5 p03142p01324q1n10d2m16u7_0 (join5 p03142p01324q1n10d2m16u8_0 (join5 p03142p01324q1n10d2m16u9_0 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u2_0_5_1 : value p03142 p01324 1 8 4 (.live [2, 0, 5, 1] 12) = 156 := by
  refine node p03142 p01324 (states := [(.live [0, 3, 1, 6] 24), (.live [1, 3] 24), (.live [2, 3] 24), (.live [3, 2] 24), (.live [4, 2] 24), (.live [5, 2] 24), (.live [6, 2] 24), (.live [7, 2] 24), (.live [8, 2] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_3_1_6 (join5 p03142p01324q1n9d3m24u1_3 (join5 p03142p01324q1n9d3m24u2_3 (join5 p03142p01324q1n9d3m24u3_2 (join5 p03142p01324q1n9d3m24u4_2 (join5 p03142p01324q1n9d3m24u5_2 (join5 p03142p01324q1n9d3m24u6_2 (join5 p03142p01324q1n9d3m24u7_2 (join5 p03142p01324q1n9d3m24u8_2 doneSum5)))))))))
theorem p03142p01324q1n9d3m24u0_4_1_6 : value p03142 p01324 1 9 3 (.live [0, 4, 1, 6] 24) = 168 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 17), (.live [1, 0, 5] 16), (.live [2, 0, 5, 1] 16), (.live [3, 0, 5, 1] 16), (.live [4, 0, 5, 1] 16), (.live [5, 0] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m17u0_1 (join5 p03142p01324q1n10d2m16u1_0_5 (join5 p03142p01324q1n10d2m16u2_0_5_1 (join5 p03142p01324q1n10d2m16u3_0_5_1 (join5 p03142p01324q1n10d2m16u4_0_5_1 (join5 p03142p01324q1n10d2m16u5_0 (join5 p03142p01324q1n10d2m16u6_0 (join5 p03142p01324q1n10d2m16u7_0 (join5 p03142p01324q1n10d2m16u8_0 (join5 p03142p01324q1n10d2m16u9_0 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u3_0_5_1 : value p03142 p01324 1 8 4 (.live [3, 0, 5, 1] 12) = 168 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 1, 6] 24), (.live [1, 4] 24), (.live [2, 4] 24), (.live [3, 4] 24), (.live [4, 3] 24), (.live [5, 3] 24), (.live [6, 3] 24), (.live [7, 3] 24), (.live [8, 3] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_4_1_6 (join5 p03142p01324q1n9d3m24u1_4 (join5 p03142p01324q1n9d3m24u2_4 (join5 p03142p01324q1n9d3m24u3_4 (join5 p03142p01324q1n9d3m24u4_3 (join5 p03142p01324q1n9d3m24u5_3 (join5 p03142p01324q1n9d3m24u6_3 (join5 p03142p01324q1n9d3m24u7_3 (join5 p03142p01324q1n9d3m24u8_3 doneSum5)))))))))
theorem p03142p01324q1n9d3m24u0_5_1_6 : value p03142 p01324 1 9 3 (.live [0, 5, 1, 6] 24) = 180 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 17), (.live [1, 0, 6] 16), (.live [2, 0, 6, 1] 16), (.live [3, 0, 6, 1] 16), (.live [4, 0, 6, 1] 16), (.live [5, 0, 6, 1] 16), (.live [6, 0] 16), (.live [7, 0] 16), (.live [8, 0] 16), (.live [9, 0] 16)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n10d2m17u0_1 (join5 p03142p01324q1n10d2m16u1_0_6 (join5 p03142p01324q1n10d2m16u2_0_6_1 (join5 p03142p01324q1n10d2m16u3_0_6_1 (join5 p03142p01324q1n10d2m16u4_0_6_1 (join5 p03142p01324q1n10d2m16u5_0_6_1 (join5 p03142p01324q1n10d2m16u6_0 (join5 p03142p01324q1n10d2m16u7_0 (join5 p03142p01324q1n10d2m16u8_0 (join5 p03142p01324q1n10d2m16u9_0 doneSum5))))))))))
theorem p03142p01324q1n8d4m12u4_0_5_1 : value p03142 p01324 1 8 4 (.live [4, 0, 5, 1] 12) = 180 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 1, 6] 24), (.live [1, 5] 24), (.live [2, 5] 24), (.live [3, 5] 24), (.live [4, 5] 24), (.live [5, 4] 24), (.live [6, 4] 24), (.live [7, 4] 24), (.live [8, 4] 24)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n9d3m24u0_5_1_6 (join5 p03142p01324q1n9d3m24u1_5 (join5 p03142p01324q1n9d3m24u2_5 (join5 p03142p01324q1n9d3m24u3_5 (join5 p03142p01324q1n9d3m24u4_5 (join5 p03142p01324q1n9d3m24u5_4 (join5 p03142p01324q1n9d3m24u6_4 (join5 p03142p01324q1n9d3m24u7_4 (join5 p03142p01324q1n9d3m24u8_4 doneSum5)))))))))
theorem p03142p01324q1n7d5m6u0_4_1_5 : value p03142 p01324 1 7 5 (.live [0, 4, 1, 5] 6) = 876 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 12), (.live [1, 0, 5] 12), (.live [2, 0, 5, 1] 12), (.live [3, 0, 5, 1] 12), (.live [4, 0, 5, 1] 12), (.live [5, 0] 12), (.live [6, 0] 12), (.live [7, 0] 12)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m12u0_1 (join5 p03142p01324q1n8d4m12u1_0_5 (join5 p03142p01324q1n8d4m12u2_0_5_1 (join5 p03142p01324q1n8d4m12u3_0_5_1 (join5 p03142p01324q1n8d4m12u4_0_5_1 (join5 p03142p01324q1n8d4m12u5_0 (join5 p03142p01324q1n8d4m12u6_0 (join5 p03142p01324q1n8d4m12u7_0 doneSum5))))))))
theorem p03142p01324q1n8d4m15u2_1_5 : value p03142 p01324 1 8 4 (.live [2, 1, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 1, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_1_5 : value p03142 p01324 1 8 4 (.live [3, 1, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 1, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_1_5 : value p03142 p01324 1 8 4 (.live [4, 1, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 1, 5] (by decide +kernel)
theorem p03142p01324q1n7d5m7u1_4 : value p03142 p01324 1 7 5 (.live [1, 4] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 5] 15), (.live [3, 1, 5] 15), (.live [4, 1, 5] 15), (.live [5, 1] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_2 (join5 p03142p01324q1n8d4m15u1_2 (join5 p03142p01324q1n8d4m15u2_1_5 (join5 p03142p01324q1n8d4m15u3_1_5 (join5 p03142p01324q1n8d4m15u4_1_5 (join5 p03142p01324q1n8d4m15u5_1 (join5 p03142p01324q1n8d4m15u6_1 (join5 p03142p01324q1n8d4m15u7_1 doneSum5))))))))
theorem p03142p01324q1n8d4m15u3_2_5 : value p03142 p01324 1 8 4 (.live [3, 2, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 2, 5] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_2_5 : value p03142 p01324 1 8 4 (.live [4, 2, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 2, 5] (by decide +kernel)
theorem p03142p01324q1n7d5m7u2_4 : value p03142 p01324 1 7 5 (.live [2, 4] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 3] 15), (.live [1, 3] 15), (.live [2, 3] 15), (.live [3, 2, 5] 15), (.live [4, 2, 5] 15), (.live [5, 2] 15), (.live [6, 2] 15), (.live [7, 2] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_3 (join5 p03142p01324q1n8d4m15u1_3 (join5 p03142p01324q1n8d4m15u2_3 (join5 p03142p01324q1n8d4m15u3_2_5 (join5 p03142p01324q1n8d4m15u4_2_5 (join5 p03142p01324q1n8d4m15u5_2 (join5 p03142p01324q1n8d4m15u6_2 (join5 p03142p01324q1n8d4m15u7_2 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_4 : value p03142 p01324 1 8 4 (.live [0, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_4 : value p03142 p01324 1 8 4 (.live [1, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_3_5 : value p03142 p01324 1 8 4 (.live [4, 3, 5] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 3, 5] (by decide +kernel)
theorem p03142p01324q1n7d5m7u3_4 : value p03142 p01324 1 7 5 (.live [3, 4] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 4] 15), (.live [1, 4] 15), (.live [2, 4] 15), (.live [3, 4] 15), (.live [4, 3, 5] 15), (.live [5, 3] 15), (.live [6, 3] 15), (.live [7, 3] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_4 (join5 p03142p01324q1n8d4m15u1_4 (join5 p03142p01324q1n8d4m15u2_4 (join5 p03142p01324q1n8d4m15u3_4 (join5 p03142p01324q1n8d4m15u4_3_5 (join5 p03142p01324q1n8d4m15u5_3 (join5 p03142p01324q1n8d4m15u6_3 (join5 p03142p01324q1n8d4m15u7_3 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_5_4 : value p03142 p01324 1 8 4 (.live [0, 5, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 5, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_5_4 : value p03142 p01324 1 8 4 (.live [1, 5, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 5, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_5_4 : value p03142 p01324 1 8 4 (.live [2, 5, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 5, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_5_4 : value p03142 p01324 1 8 4 (.live [3, 5, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 5, 4] (by decide +kernel)
theorem p03142p01324q1n7d5m7u4_3 : value p03142 p01324 1 7 5 (.live [4, 3] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 5, 4] 15), (.live [1, 5, 4] 15), (.live [2, 5, 4] 15), (.live [3, 5, 4] 15), (.live [4, 5] 15), (.live [5, 4] 15), (.live [6, 4] 15), (.live [7, 4] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_5_4 (join5 p03142p01324q1n8d4m15u1_5_4 (join5 p03142p01324q1n8d4m15u2_5_4 (join5 p03142p01324q1n8d4m15u3_5_4 (join5 p03142p01324q1n8d4m15u4_5 (join5 p03142p01324q1n8d4m15u5_4 (join5 p03142p01324q1n8d4m15u6_4 (join5 p03142p01324q1n8d4m15u7_4 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_6_4 : value p03142 p01324 1 8 4 (.live [0, 6, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 6, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_6_4 : value p03142 p01324 1 8 4 (.live [1, 6, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 6, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_6_4 : value p03142 p01324 1 8 4 (.live [2, 6, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 6, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_6_4 : value p03142 p01324 1 8 4 (.live [3, 6, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 6, 4] (by decide +kernel)
theorem p03142p01324q1n7d5m7u5_3 : value p03142 p01324 1 7 5 (.live [5, 3] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 6, 4] 15), (.live [1, 6, 4] 15), (.live [2, 6, 4] 15), (.live [3, 6, 4] 15), (.live [4, 6] 15), (.live [5, 6] 15), (.live [6, 5] 15), (.live [7, 5] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_6_4 (join5 p03142p01324q1n8d4m15u1_6_4 (join5 p03142p01324q1n8d4m15u2_6_4 (join5 p03142p01324q1n8d4m15u3_6_4 (join5 p03142p01324q1n8d4m15u4_6 (join5 p03142p01324q1n8d4m15u5_6 (join5 p03142p01324q1n8d4m15u6_5 (join5 p03142p01324q1n8d4m15u7_5 doneSum5))))))))
theorem p03142p01324q1n8d4m15u0_7_4 : value p03142 p01324 1 8 4 (.live [0, 7, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 7, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_7_4 : value p03142 p01324 1 8 4 (.live [1, 7, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 7, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_7_4 : value p03142 p01324 1 8 4 (.live [2, 7, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 7, 4] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_7_4 : value p03142 p01324 1 8 4 (.live [3, 7, 4] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 7, 4] (by decide +kernel)
theorem p03142p01324q1n7d5m7u6_3 : value p03142 p01324 1 7 5 (.live [6, 3] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 7, 4] 15), (.live [1, 7, 4] 15), (.live [2, 7, 4] 15), (.live [3, 7, 4] 15), (.live [4, 7] 15), (.live [5, 7] 15), (.live [6, 7] 15), (.live [7, 6] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_7_4 (join5 p03142p01324q1n8d4m15u1_7_4 (join5 p03142p01324q1n8d4m15u2_7_4 (join5 p03142p01324q1n8d4m15u3_7_4 (join5 p03142p01324q1n8d4m15u4_7 (join5 p03142p01324q1n8d4m15u5_7 (join5 p03142p01324q1n8d4m15u6_7 (join5 p03142p01324q1n8d4m15u7_6 doneSum5))))))))
theorem p03142p01324q1n6d6m3u3_0_4_1 : value p03142 p01324 1 6 6 (.live [3, 0, 4, 1] 3) = 571116 := by
  refine node p03142 p01324 (states := [(.live [0, 4, 1, 5] 6), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n7d5m6u0_4_1_5 (join5 p03142p01324q1n7d5m7u1_4 (join5 p03142p01324q1n7d5m7u2_4 (join5 p03142p01324q1n7d5m7u3_4 (join5 p03142p01324q1n7d5m7u4_3 (join5 p03142p01324q1n7d5m7u5_3 (join5 p03142p01324q1n7d5m7u6_3 doneSum5)))))))
theorem p03142p01324q1n8d4m15u0_1 : value p03142 p01324 1 8 4 (.live [0, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [0, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u1_0_6 : value p03142 p01324 1 8 4 (.live [1, 0, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [1, 0, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u2_0_6_1 : value p03142 p01324 1 8 4 (.live [2, 0, 6, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 0, 6, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_0_6_1 : value p03142 p01324 1 8 4 (.live [3, 0, 6, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 0, 6, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_0_6_1 : value p03142 p01324 1 8 4 (.live [4, 0, 6, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 0, 6, 1] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_0_6_1 : value p03142 p01324 1 8 4 (.live [5, 0, 6, 1] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 0, 6, 1] (by decide +kernel)
theorem p03142p01324q1n7d5m7u0_5_1 : value p03142 p01324 1 7 5 (.live [0, 5, 1] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 1] 15), (.live [1, 0, 6] 15), (.live [2, 0, 6, 1] 15), (.live [3, 0, 6, 1] 15), (.live [4, 0, 6, 1] 15), (.live [5, 0, 6, 1] 15), (.live [6, 0] 15), (.live [7, 0] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_1 (join5 p03142p01324q1n8d4m15u1_0_6 (join5 p03142p01324q1n8d4m15u2_0_6_1 (join5 p03142p01324q1n8d4m15u3_0_6_1 (join5 p03142p01324q1n8d4m15u4_0_6_1 (join5 p03142p01324q1n8d4m15u5_0_6_1 (join5 p03142p01324q1n8d4m15u6_0 (join5 p03142p01324q1n8d4m15u7_0 doneSum5))))))))
theorem p03142p01324q1n8d4m15u2_1_6 : value p03142 p01324 1 8 4 (.live [2, 1, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [2, 1, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u3_1_6 : value p03142 p01324 1 8 4 (.live [3, 1, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 1, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_1_6 : value p03142 p01324 1 8 4 (.live [4, 1, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 1, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_1_6 : value p03142 p01324 1 8 4 (.live [5, 1, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 1, 6] (by decide +kernel)
theorem p03142p01324q1n7d5m7u1_5 : value p03142 p01324 1 7 5 (.live [1, 5] 7) = 95040 := by
  refine node p03142 p01324 (states := [(.live [0, 2] 15), (.live [1, 2] 15), (.live [2, 1, 6] 15), (.live [3, 1, 6] 15), (.live [4, 1, 6] 15), (.live [5, 1, 6] 15), (.live [6, 1] 15), (.live [7, 1] 15)]) (by decide +kernel) ?_
  exact (join5 p03142p01324q1n8d4m15u0_2 (join5 p03142p01324q1n8d4m15u1_2 (join5 p03142p01324q1n8d4m15u2_1_6 (join5 p03142p01324q1n8d4m15u3_1_6 (join5 p03142p01324q1n8d4m15u4_1_6 (join5 p03142p01324q1n8d4m15u5_1_6 (join5 p03142p01324q1n8d4m15u6_1 (join5 p03142p01324q1n8d4m15u7_1 doneSum5))))))))
theorem p03142p01324q1n8d4m15u3_2_6 : value p03142 p01324 1 8 4 (.live [3, 2, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [3, 2, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u4_2_6 : value p03142 p01324 1 8 4 (.live [4, 2, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [4, 2, 6] (by decide +kernel)
theorem p03142p01324q1n8d4m15u5_2_6 : value p03142 p01324 1 8 4 (.live [5, 2, 6] 15) = 11880 :=
  forced_value p03142 p01324 1 8 4 15 [5, 2, 6] (by decide +kernel)
end Races.Cert
