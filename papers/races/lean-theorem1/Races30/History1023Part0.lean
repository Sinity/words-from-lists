import Races30.FourBase
import Races30.History0321
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1023p3102q1n9d1m8u0_1_3 : value p1023 p3102 1 9 1 (.live [0, 1, 3] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_0_3 : value p1023 p3102 1 9 1 (.live [1, 0, 3] 8) = 6 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_0_3 : value p1023 p3102 1 9 1 (.live [2, 0, 3] 8) = 6 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3 : value p1023 p3102 1 9 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4 : value p1023 p3102 1 9 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5 : value p1023 p3102 1 9 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6 : value p1023 p3102 1 9 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u7 : value p1023 p3102 1 9 1 (.live [7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u8 : value p1023 p3102 1 9 1 (.live [8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u0_2 : value p1023 p3102 1 8 2 (.live [0, 2] 12) = 13 := by
  refine node p1023 p3102 (states := [(.live [0, 1, 3] 8), (.live [1, 0, 3] 8), (.live [2, 0, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_1_3 (join4 p1023p3102q1n9d1m8u1_0_3 (join4 p1023p3102q1n9d1m8u2_0_3 (join4 p1023p3102q1n9d1m8u3 (join4 p1023p3102q1n9d1m8u4 (join4 p1023p3102q1n9d1m8u5 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_2_3 : value p1023 p3102 1 9 1 (.live [0, 2, 3] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_2_3 : value p1023 p3102 1 9 1 (.live [1, 2, 3] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_1_3 : value p1023 p3102 1 9 1 (.live [2, 1, 3] 8) = 6 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u1_2 : value p1023 p3102 1 8 2 (.live [1, 2] 12) = 9 := by
  refine node p1023 p3102 (states := [(.live [0, 2, 3] 8), (.live [1, 2, 3] 8), (.live [2, 1, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_2_3 (join4 p1023p3102q1n9d1m8u1_2_3 (join4 p1023p3102q1n9d1m8u2_1_3 (join4 p1023p3102q1n9d1m8u3 (join4 p1023p3102q1n9d1m8u4 (join4 p1023p3102q1n9d1m8u5 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_3 : value p1023 p3102 1 9 1 (.live [0, 3] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_3 : value p1023 p3102 1 9 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_3 : value p1023 p3102 1 9 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u2 : value p1023 p3102 1 8 2 (.live [2] 12) = 0 := by
  refine node p1023 p3102 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_3 (join4 p1023p3102q1n9d1m8u1_3 (join4 p1023p3102q1n9d1m8u2_3 (join4 p1023p3102q1n9d1m8u3 (join4 p1023p3102q1n9d1m8u4 (join4 p1023p3102q1n9d1m8u5 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n8d2m13u3 : value p1023 p3102 1 8 2 (.live [3] 13) = 90 :=
  forced_value p1023 p3102 1 8 2 13 [3] (by decide +kernel)
theorem p1023p3102q1n8d2m13u4 : value p1023 p3102 1 8 2 (.live [4] 13) = 90 :=
  forced_value p1023 p3102 1 8 2 13 [4] (by decide +kernel)
theorem p1023p3102q1n8d2m13u5 : value p1023 p3102 1 8 2 (.live [5] 13) = 90 :=
  forced_value p1023 p3102 1 8 2 13 [5] (by decide +kernel)
theorem p1023p3102q1n8d2m13u6 : value p1023 p3102 1 8 2 (.live [6] 13) = 90 :=
  forced_value p1023 p3102 1 8 2 13 [6] (by decide +kernel)
theorem p1023p3102q1n8d2m13u7 : value p1023 p3102 1 8 2 (.live [7] 13) = 90 :=
  forced_value p1023 p3102 1 8 2 13 [7] (by decide +kernel)
theorem p1023p3102q1n7d3m14u1_0_2 : value p1023 p3102 1 7 3 (.live [1, 0, 2] 14) = 472 := by
  refine node p1023 p3102 (states := [(.live [0, 2] 12), (.live [1, 2] 12), (.live [2] 12), (.live [3] 13), (.live [4] 13), (.live [5] 13), (.live [6] 13), (.live [7] 13)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n8d2m12u0_2 (join4 p1023p3102q1n8d2m12u1_2 (join4 p1023p3102q1n8d2m12u2 (join4 p1023p3102q1n8d2m13u3 (join4 p1023p3102q1n8d2m13u4 (join4 p1023p3102q1n8d2m13u5 (join4 p1023p3102q1n8d2m13u6 (join4 p1023p3102q1n8d2m13u7 doneSum4))))))))
theorem p1023p3102q1n6d4m7u0_1_3 : value p1023 p3102 1 6 4 (.live [0, 1, 3] 7) = 4792 := by
  refine node p1023 p3102 (states := [.full, (.live [1, 0, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1023 p3102 1 7 3) (join4 p1023p3102q1n7d3m14u1_0_2 (join4 (full p1023 p3102 1 7 3) (join4 (full p1023 p3102 1 7 3) (join4 (full p1023 p3102 1 7 3) (join4 (full p1023 p3102 1 7 3) (join4 (full p1023 p3102 1 7 3) doneSum4)))))))
theorem p1023p3102q1n9d1m8u0_1_6 : value p1023 p3102 1 9 1 (.live [0, 1, 6] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_0_6 : value p1023 p3102 1 9 1 (.live [1, 0, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_0_6 : value p1023 p3102 1 9 1 (.live [2, 0, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_0_6 : value p1023 p3102 1 9 1 (.live [3, 0, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_0_6 : value p1023 p3102 1 9 1 (.live [4, 0, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_0_6 : value p1023 p3102 1 9 1 (.live [5, 0, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u0_5 : value p1023 p3102 1 8 2 (.live [0, 5] 12) = 16 := by
  refine node p1023 p3102 (states := [(.live [0, 1, 6] 8), (.live [1, 0, 6] 8), (.live [2, 0, 6] 8), (.live [3, 0, 6] 8), (.live [4, 0, 6] 8), (.live [5, 0, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_1_6 (join4 p1023p3102q1n9d1m8u1_0_6 (join4 p1023p3102q1n9d1m8u2_0_6 (join4 p1023p3102q1n9d1m8u3_0_6 (join4 p1023p3102q1n9d1m8u4_0_6 (join4 p1023p3102q1n9d1m8u5_0_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_2_6 : value p1023 p3102 1 9 1 (.live [0, 2, 6] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_2_6 : value p1023 p3102 1 9 1 (.live [1, 2, 6] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_1_6 : value p1023 p3102 1 9 1 (.live [2, 1, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_1_6 : value p1023 p3102 1 9 1 (.live [3, 1, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_1_6 : value p1023 p3102 1 9 1 (.live [4, 1, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_1_6 : value p1023 p3102 1 9 1 (.live [5, 1, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u1_5 : value p1023 p3102 1 8 2 (.live [1, 5] 12) = 15 := by
  refine node p1023 p3102 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2, 1, 6] 8), (.live [3, 1, 6] 8), (.live [4, 1, 6] 8), (.live [5, 1, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_2_6 (join4 p1023p3102q1n9d1m8u1_2_6 (join4 p1023p3102q1n9d1m8u2_1_6 (join4 p1023p3102q1n9d1m8u3_1_6 (join4 p1023p3102q1n9d1m8u4_1_6 (join4 p1023p3102q1n9d1m8u5_1_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_3_6 : value p1023 p3102 1 9 1 (.live [0, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_3_6 : value p1023 p3102 1 9 1 (.live [1, 3, 6] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_3_6 : value p1023 p3102 1 9 1 (.live [2, 3, 6] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_2_6 : value p1023 p3102 1 9 1 (.live [3, 2, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_2_6 : value p1023 p3102 1 9 1 (.live [4, 2, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_2_6 : value p1023 p3102 1 9 1 (.live [5, 2, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u2_5 : value p1023 p3102 1 8 2 (.live [2, 5] 12) = 15 := by
  refine node p1023 p3102 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3, 2, 6] 8), (.live [4, 2, 6] 8), (.live [5, 2, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_3_6 (join4 p1023p3102q1n9d1m8u1_3_6 (join4 p1023p3102q1n9d1m8u2_3_6 (join4 p1023p3102q1n9d1m8u3_2_6 (join4 p1023p3102q1n9d1m8u4_2_6 (join4 p1023p3102q1n9d1m8u5_2_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_4_6 : value p1023 p3102 1 9 1 (.live [0, 4, 6] 8) = 4 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_4_6 : value p1023 p3102 1 9 1 (.live [1, 4, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_4_6 : value p1023 p3102 1 9 1 (.live [2, 4, 6] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_4_6 : value p1023 p3102 1 9 1 (.live [3, 4, 6] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_3_6 : value p1023 p3102 1 9 1 (.live [4, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_3_6 : value p1023 p3102 1 9 1 (.live [5, 3, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u3_5 : value p1023 p3102 1 8 2 (.live [3, 5] 12) = 16 := by
  refine node p1023 p3102 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4, 3, 6] 8), (.live [5, 3, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_4_6 (join4 p1023p3102q1n9d1m8u1_4_6 (join4 p1023p3102q1n9d1m8u2_4_6 (join4 p1023p3102q1n9d1m8u3_4_6 (join4 p1023p3102q1n9d1m8u4_3_6 (join4 p1023p3102q1n9d1m8u5_3_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_5_6 : value p1023 p3102 1 9 1 (.live [0, 5, 6] 8) = 5 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_5_6 : value p1023 p3102 1 9 1 (.live [1, 5, 6] 8) = 4 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_5_6 : value p1023 p3102 1 9 1 (.live [2, 5, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_5_6 : value p1023 p3102 1 9 1 (.live [3, 5, 6] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_5_6 : value p1023 p3102 1 9 1 (.live [4, 5, 6] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_4_6 : value p1023 p3102 1 9 1 (.live [5, 4, 6] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u4_5 : value p1023 p3102 1 8 2 (.live [4, 5] 12) = 18 := by
  refine node p1023 p3102 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5, 4, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_5_6 (join4 p1023p3102q1n9d1m8u1_5_6 (join4 p1023p3102q1n9d1m8u2_5_6 (join4 p1023p3102q1n9d1m8u3_5_6 (join4 p1023p3102q1n9d1m8u4_5_6 (join4 p1023p3102q1n9d1m8u5_4_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_6 : value p1023 p3102 1 9 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_6 : value p1023 p3102 1 9 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_6 : value p1023 p3102 1 9 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_6 : value p1023 p3102 1 9 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_6 : value p1023 p3102 1 9 1 (.live [4, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_6 : value p1023 p3102 1 9 1 (.live [5, 6] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u5 : value p1023 p3102 1 8 2 (.live [5] 12) = 0 := by
  refine node p1023 p3102 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_6 (join4 p1023p3102q1n9d1m8u1_6 (join4 p1023p3102q1n9d1m8u2_6 (join4 p1023p3102q1n9d1m8u3_6 (join4 p1023p3102q1n9d1m8u4_6 (join4 p1023p3102q1n9d1m8u5_6 (join4 p1023p3102q1n9d1m8u6 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_7 : value p1023 p3102 1 9 1 (.live [0, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_7 : value p1023 p3102 1 9 1 (.live [1, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_7 : value p1023 p3102 1 9 1 (.live [2, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_7 : value p1023 p3102 1 9 1 (.live [3, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_7 : value p1023 p3102 1 9 1 (.live [4, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_7 : value p1023 p3102 1 9 1 (.live [5, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_7 : value p1023 p3102 1 9 1 (.live [6, 7] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u6 : value p1023 p3102 1 8 2 (.live [6] 12) = 0 := by
  refine node p1023 p3102 (states := [(.live [0, 7] 8), (.live [1, 7] 8), (.live [2, 7] 8), (.live [3, 7] 8), (.live [4, 7] 8), (.live [5, 7] 8), (.live [6, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_7 (join4 p1023p3102q1n9d1m8u1_7 (join4 p1023p3102q1n9d1m8u2_7 (join4 p1023p3102q1n9d1m8u3_7 (join4 p1023p3102q1n9d1m8u4_7 (join4 p1023p3102q1n9d1m8u5_7 (join4 p1023p3102q1n9d1m8u6_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_8 : value p1023 p3102 1 9 1 (.live [0, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_8 : value p1023 p3102 1 9 1 (.live [1, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_8 : value p1023 p3102 1 9 1 (.live [2, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_8 : value p1023 p3102 1 9 1 (.live [3, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_8 : value p1023 p3102 1 9 1 (.live [4, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_8 : value p1023 p3102 1 9 1 (.live [5, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_8 : value p1023 p3102 1 9 1 (.live [6, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u7_8 : value p1023 p3102 1 9 1 (.live [7, 8] 8) = 0 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u7 : value p1023 p3102 1 8 2 (.live [7] 12) = 0 := by
  refine node p1023 p3102 (states := [(.live [0, 8] 8), (.live [1, 8] 8), (.live [2, 8] 8), (.live [3, 8] 8), (.live [4, 8] 8), (.live [5, 8] 8), (.live [6, 8] 8), (.live [7, 8] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_8 (join4 p1023p3102q1n9d1m8u1_8 (join4 p1023p3102q1n9d1m8u2_8 (join4 p1023p3102q1n9d1m8u3_8 (join4 p1023p3102q1n9d1m8u4_8 (join4 p1023p3102q1n9d1m8u5_8 (join4 p1023p3102q1n9d1m8u6_8 (join4 p1023p3102q1n9d1m8u7_8 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n7d3m14u4 : value p1023 p3102 1 7 3 (.live [4] 14) = 80 := by
  refine node p1023 p3102 (states := [(.live [0, 5] 12), (.live [1, 5] 12), (.live [2, 5] 12), (.live [3, 5] 12), (.live [4, 5] 12), (.live [5] 12), (.live [6] 12), (.live [7] 12)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n8d2m12u0_5 (join4 p1023p3102q1n8d2m12u1_5 (join4 p1023p3102q1n8d2m12u2_5 (join4 p1023p3102q1n8d2m12u3_5 (join4 p1023p3102q1n8d2m12u4_5 (join4 p1023p3102q1n8d2m12u5 (join4 p1023p3102q1n8d2m12u6 (join4 p1023p3102q1n8d2m12u7 doneSum4))))))))
theorem p1023p3102q1n9d1m8u0_1_7 : value p1023 p3102 1 9 1 (.live [0, 1, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_0_7 : value p1023 p3102 1 9 1 (.live [1, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_0_7 : value p1023 p3102 1 9 1 (.live [2, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_0_7 : value p1023 p3102 1 9 1 (.live [3, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_0_7 : value p1023 p3102 1 9 1 (.live [4, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_0_7 : value p1023 p3102 1 9 1 (.live [5, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_0_7 : value p1023 p3102 1 9 1 (.live [6, 0, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u0_6 : value p1023 p3102 1 8 2 (.live [0, 6] 12) = 13 := by
  refine node p1023 p3102 (states := [(.live [0, 1, 7] 8), (.live [1, 0, 7] 8), (.live [2, 0, 7] 8), (.live [3, 0, 7] 8), (.live [4, 0, 7] 8), (.live [5, 0, 7] 8), (.live [6, 0, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_1_7 (join4 p1023p3102q1n9d1m8u1_0_7 (join4 p1023p3102q1n9d1m8u2_0_7 (join4 p1023p3102q1n9d1m8u3_0_7 (join4 p1023p3102q1n9d1m8u4_0_7 (join4 p1023p3102q1n9d1m8u5_0_7 (join4 p1023p3102q1n9d1m8u6_0_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_2_7 : value p1023 p3102 1 9 1 (.live [0, 2, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_2_7 : value p1023 p3102 1 9 1 (.live [1, 2, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_1_7 : value p1023 p3102 1 9 1 (.live [2, 1, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_1_7 : value p1023 p3102 1 9 1 (.live [3, 1, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_1_7 : value p1023 p3102 1 9 1 (.live [4, 1, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_1_7 : value p1023 p3102 1 9 1 (.live [5, 1, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_1_7 : value p1023 p3102 1 9 1 (.live [6, 1, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u1_6 : value p1023 p3102 1 8 2 (.live [1, 6] 12) = 13 := by
  refine node p1023 p3102 (states := [(.live [0, 2, 7] 8), (.live [1, 2, 7] 8), (.live [2, 1, 7] 8), (.live [3, 1, 7] 8), (.live [4, 1, 7] 8), (.live [5, 1, 7] 8), (.live [6, 1, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_2_7 (join4 p1023p3102q1n9d1m8u1_2_7 (join4 p1023p3102q1n9d1m8u2_1_7 (join4 p1023p3102q1n9d1m8u3_1_7 (join4 p1023p3102q1n9d1m8u4_1_7 (join4 p1023p3102q1n9d1m8u5_1_7 (join4 p1023p3102q1n9d1m8u6_1_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_3_7 : value p1023 p3102 1 9 1 (.live [0, 3, 7] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_3_7 : value p1023 p3102 1 9 1 (.live [1, 3, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_3_7 : value p1023 p3102 1 9 1 (.live [2, 3, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_2_7 : value p1023 p3102 1 9 1 (.live [3, 2, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_2_7 : value p1023 p3102 1 9 1 (.live [4, 2, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_2_7 : value p1023 p3102 1 9 1 (.live [5, 2, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_2_7 : value p1023 p3102 1 9 1 (.live [6, 2, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u2_6 : value p1023 p3102 1 8 2 (.live [2, 6] 12) = 14 := by
  refine node p1023 p3102 (states := [(.live [0, 3, 7] 8), (.live [1, 3, 7] 8), (.live [2, 3, 7] 8), (.live [3, 2, 7] 8), (.live [4, 2, 7] 8), (.live [5, 2, 7] 8), (.live [6, 2, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_3_7 (join4 p1023p3102q1n9d1m8u1_3_7 (join4 p1023p3102q1n9d1m8u2_3_7 (join4 p1023p3102q1n9d1m8u3_2_7 (join4 p1023p3102q1n9d1m8u4_2_7 (join4 p1023p3102q1n9d1m8u5_2_7 (join4 p1023p3102q1n9d1m8u6_2_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_4_7 : value p1023 p3102 1 9 1 (.live [0, 4, 7] 8) = 4 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_4_7 : value p1023 p3102 1 9 1 (.live [1, 4, 7] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_4_7 : value p1023 p3102 1 9 1 (.live [2, 4, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_4_7 : value p1023 p3102 1 9 1 (.live [3, 4, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_3_7 : value p1023 p3102 1 9 1 (.live [4, 3, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_3_7 : value p1023 p3102 1 9 1 (.live [5, 3, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_3_7 : value p1023 p3102 1 9 1 (.live [6, 3, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u3_6 : value p1023 p3102 1 8 2 (.live [3, 6] 12) = 16 := by
  refine node p1023 p3102 (states := [(.live [0, 4, 7] 8), (.live [1, 4, 7] 8), (.live [2, 4, 7] 8), (.live [3, 4, 7] 8), (.live [4, 3, 7] 8), (.live [5, 3, 7] 8), (.live [6, 3, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_4_7 (join4 p1023p3102q1n9d1m8u1_4_7 (join4 p1023p3102q1n9d1m8u2_4_7 (join4 p1023p3102q1n9d1m8u3_4_7 (join4 p1023p3102q1n9d1m8u4_3_7 (join4 p1023p3102q1n9d1m8u5_3_7 (join4 p1023p3102q1n9d1m8u6_3_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_5_7 : value p1023 p3102 1 9 1 (.live [0, 5, 7] 8) = 5 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_5_7 : value p1023 p3102 1 9 1 (.live [1, 5, 7] 8) = 4 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_5_7 : value p1023 p3102 1 9 1 (.live [2, 5, 7] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_5_7 : value p1023 p3102 1 9 1 (.live [3, 5, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_5_7 : value p1023 p3102 1 9 1 (.live [4, 5, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_4_7 : value p1023 p3102 1 9 1 (.live [5, 4, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_4_7 : value p1023 p3102 1 9 1 (.live [6, 4, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u4_6 : value p1023 p3102 1 8 2 (.live [4, 6] 12) = 19 := by
  refine node p1023 p3102 (states := [(.live [0, 5, 7] 8), (.live [1, 5, 7] 8), (.live [2, 5, 7] 8), (.live [3, 5, 7] 8), (.live [4, 5, 7] 8), (.live [5, 4, 7] 8), (.live [6, 4, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_5_7 (join4 p1023p3102q1n9d1m8u1_5_7 (join4 p1023p3102q1n9d1m8u2_5_7 (join4 p1023p3102q1n9d1m8u3_5_7 (join4 p1023p3102q1n9d1m8u4_5_7 (join4 p1023p3102q1n9d1m8u5_4_7 (join4 p1023p3102q1n9d1m8u6_4_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_6_7 : value p1023 p3102 1 9 1 (.live [0, 6, 7] 8) = 6 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_6_7 : value p1023 p3102 1 9 1 (.live [1, 6, 7] 8) = 5 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_6_7 : value p1023 p3102 1 9 1 (.live [2, 6, 7] 8) = 4 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_6_7 : value p1023 p3102 1 9 1 (.live [3, 6, 7] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_6_7 : value p1023 p3102 1 9 1 (.live [4, 6, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_6_7 : value p1023 p3102 1 9 1 (.live [5, 6, 7] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_5_7 : value p1023 p3102 1 9 1 (.live [6, 5, 7] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u5_6 : value p1023 p3102 1 8 2 (.live [5, 6] 12) = 23 := by
  refine node p1023 p3102 (states := [(.live [0, 6, 7] 8), (.live [1, 6, 7] 8), (.live [2, 6, 7] 8), (.live [3, 6, 7] 8), (.live [4, 6, 7] 8), (.live [5, 6, 7] 8), (.live [6, 5, 7] 8), (.live [7] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_6_7 (join4 p1023p3102q1n9d1m8u1_6_7 (join4 p1023p3102q1n9d1m8u2_6_7 (join4 p1023p3102q1n9d1m8u3_6_7 (join4 p1023p3102q1n9d1m8u4_6_7 (join4 p1023p3102q1n9d1m8u5_6_7 (join4 p1023p3102q1n9d1m8u6_5_7 (join4 p1023p3102q1n9d1m8u7 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n7d3m14u5 : value p1023 p3102 1 7 3 (.live [5] 14) = 98 := by
  refine node p1023 p3102 (states := [(.live [0, 6] 12), (.live [1, 6] 12), (.live [2, 6] 12), (.live [3, 6] 12), (.live [4, 6] 12), (.live [5, 6] 12), (.live [6] 12), (.live [7] 12)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n8d2m12u0_6 (join4 p1023p3102q1n8d2m12u1_6 (join4 p1023p3102q1n8d2m12u2_6 (join4 p1023p3102q1n8d2m12u3_6 (join4 p1023p3102q1n8d2m12u4_6 (join4 p1023p3102q1n8d2m12u5_6 (join4 p1023p3102q1n8d2m12u6 (join4 p1023p3102q1n8d2m12u7 doneSum4))))))))
theorem p1023p3102q1n9d1m8u0_1_8 : value p1023 p3102 1 9 1 (.live [0, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_0_8 : value p1023 p3102 1 9 1 (.live [1, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_0_8 : value p1023 p3102 1 9 1 (.live [2, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_0_8 : value p1023 p3102 1 9 1 (.live [3, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_0_8 : value p1023 p3102 1 9 1 (.live [4, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_0_8 : value p1023 p3102 1 9 1 (.live [5, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_0_8 : value p1023 p3102 1 9 1 (.live [6, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u7_0_8 : value p1023 p3102 1 9 1 (.live [7, 0, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u0_7 : value p1023 p3102 1 8 2 (.live [0, 7] 12) = 8 := by
  refine node p1023 p3102 (states := [(.live [0, 1, 8] 8), (.live [1, 0, 8] 8), (.live [2, 0, 8] 8), (.live [3, 0, 8] 8), (.live [4, 0, 8] 8), (.live [5, 0, 8] 8), (.live [6, 0, 8] 8), (.live [7, 0, 8] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_1_8 (join4 p1023p3102q1n9d1m8u1_0_8 (join4 p1023p3102q1n9d1m8u2_0_8 (join4 p1023p3102q1n9d1m8u3_0_8 (join4 p1023p3102q1n9d1m8u4_0_8 (join4 p1023p3102q1n9d1m8u5_0_8 (join4 p1023p3102q1n9d1m8u6_0_8 (join4 p1023p3102q1n9d1m8u7_0_8 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_2_8 : value p1023 p3102 1 9 1 (.live [0, 2, 8] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_2_8 : value p1023 p3102 1 9 1 (.live [1, 2, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_1_8 : value p1023 p3102 1 9 1 (.live [2, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_1_8 : value p1023 p3102 1 9 1 (.live [3, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_1_8 : value p1023 p3102 1 9 1 (.live [4, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_1_8 : value p1023 p3102 1 9 1 (.live [5, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_1_8 : value p1023 p3102 1 9 1 (.live [6, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u7_1_8 : value p1023 p3102 1 9 1 (.live [7, 1, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n8d2m12u1_7 : value p1023 p3102 1 8 2 (.live [1, 7] 12) = 9 := by
  refine node p1023 p3102 (states := [(.live [0, 2, 8] 8), (.live [1, 2, 8] 8), (.live [2, 1, 8] 8), (.live [3, 1, 8] 8), (.live [4, 1, 8] 8), (.live [5, 1, 8] 8), (.live [6, 1, 8] 8), (.live [7, 1, 8] 8), (.live [8] 8)]) (by decide +kernel) ?_
  exact (join4 p1023p3102q1n9d1m8u0_2_8 (join4 p1023p3102q1n9d1m8u1_2_8 (join4 p1023p3102q1n9d1m8u2_1_8 (join4 p1023p3102q1n9d1m8u3_1_8 (join4 p1023p3102q1n9d1m8u4_1_8 (join4 p1023p3102q1n9d1m8u5_1_8 (join4 p1023p3102q1n9d1m8u6_1_8 (join4 p1023p3102q1n9d1m8u7_1_8 (join4 p1023p3102q1n9d1m8u8 doneSum4)))))))))
theorem p1023p3102q1n9d1m8u0_3_8 : value p1023 p3102 1 9 1 (.live [0, 3, 8] 8) = 3 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u1_3_8 : value p1023 p3102 1 9 1 (.live [1, 3, 8] 8) = 2 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u2_3_8 : value p1023 p3102 1 9 1 (.live [2, 3, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u3_2_8 : value p1023 p3102 1 9 1 (.live [3, 2, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u4_2_8 : value p1023 p3102 1 9 1 (.live [4, 2, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u5_2_8 : value p1023 p3102 1 9 1 (.live [5, 2, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u6_2_8 : value p1023 p3102 1 9 1 (.live [6, 2, 8] 8) = 1 := by
  decide +kernel
theorem p1023p3102q1n9d1m8u7_2_8 : value p1023 p3102 1 9 1 (.live [7, 2, 8] 8) = 1 := by
  decide +kernel
end Races.Cert
