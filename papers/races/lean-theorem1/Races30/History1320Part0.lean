import Races30.FourBase
import Races30.History1302
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1320p0132q1n7d1m8u0 : value p1320 p0132 1 7 1 (.live [0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1_0 : value p1320 p0132 1 7 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u2_0 : value p1320 p0132 1 7 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3_0 : value p1320 p0132 1 7 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_0 : value p1320 p0132 1 7 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_0 : value p1320 p0132 1 7 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_0 : value p1320 p0132 1 7 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u0 : value p1320 p0132 1 6 2 (.live [0] 4) = 0 := by
  refine node p1320 p0132 (states := [(.live [0] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0 (join4 p1320p0132q1n7d1m8u1_0 (join4 p1320p0132q1n7d1m8u2_0 (join4 p1320p0132q1n7d1m8u3_0 (join4 p1320p0132q1n7d1m8u4_0 (join4 p1320p0132q1n7d1m8u5_0 (join4 p1320p0132q1n7d1m8u6_0 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_2_1 : value p1320 p0132 1 7 1 (.live [0, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1 : value p1320 p0132 1 7 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u2_1_0 : value p1320 p0132 1 7 1 (.live [2, 1, 0] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3_1_0 : value p1320 p0132 1 7 1 (.live [3, 1, 0] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_1_0 : value p1320 p0132 1 7 1 (.live [4, 1, 0] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_1_0 : value p1320 p0132 1 7 1 (.live [5, 1, 0] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_1_0 : value p1320 p0132 1 7 1 (.live [6, 1, 0] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u1_0 : value p1320 p0132 1 6 2 (.live [1, 0] 4) = 6 := by
  refine node p1320 p0132 (states := [(.live [0, 2, 1] 8), (.live [1] 8), (.live [2, 1, 0] 8), (.live [3, 1, 0] 8), (.live [4, 1, 0] 8), (.live [5, 1, 0] 8), (.live [6, 1, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_2_1 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2_1_0 (join4 p1320p0132q1n7d1m8u3_1_0 (join4 p1320p0132q1n7d1m8u4_1_0 (join4 p1320p0132q1n7d1m8u5_1_0 (join4 p1320p0132q1n7d1m8u6_1_0 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_3_1 : value p1320 p0132 1 7 1 (.live [0, 3, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u2 : value p1320 p0132 1 7 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3_2_0 : value p1320 p0132 1 7 1 (.live [3, 2, 0] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_2_0 : value p1320 p0132 1 7 1 (.live [4, 2, 0] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_2_0 : value p1320 p0132 1 7 1 (.live [5, 2, 0] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_2_0 : value p1320 p0132 1 7 1 (.live [6, 2, 0] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u2_0 : value p1320 p0132 1 6 2 (.live [2, 0] 4) = 9 := by
  refine node p1320 p0132 (states := [(.live [0, 3, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3, 2, 0] 8), (.live [4, 2, 0] 8), (.live [5, 2, 0] 8), (.live [6, 2, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_3_1 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3_2_0 (join4 p1320p0132q1n7d1m8u4_2_0 (join4 p1320p0132q1n7d1m8u5_2_0 (join4 p1320p0132q1n7d1m8u6_2_0 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_4_1 : value p1320 p0132 1 7 1 (.live [0, 4, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3 : value p1320 p0132 1 7 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_3_0 : value p1320 p0132 1 7 1 (.live [4, 3, 0] 8) = 3 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_3_0 : value p1320 p0132 1 7 1 (.live [5, 3, 0] 8) = 3 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_3_0 : value p1320 p0132 1 7 1 (.live [6, 3, 0] 8) = 3 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u3_0 : value p1320 p0132 1 6 2 (.live [3, 0] 4) = 10 := by
  refine node p1320 p0132 (states := [(.live [0, 4, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 0] 8), (.live [5, 3, 0] 8), (.live [6, 3, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_4_1 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4_3_0 (join4 p1320p0132q1n7d1m8u5_3_0 (join4 p1320p0132q1n7d1m8u6_3_0 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_5_1 : value p1320 p0132 1 7 1 (.live [0, 5, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4 : value p1320 p0132 1 7 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_4_0 : value p1320 p0132 1 7 1 (.live [5, 4, 0] 8) = 4 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_4_0 : value p1320 p0132 1 7 1 (.live [6, 4, 0] 8) = 4 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u4_0 : value p1320 p0132 1 6 2 (.live [4, 0] 4) = 9 := by
  refine node p1320 p0132 (states := [(.live [0, 5, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 0] 8), (.live [6, 4, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_5_1 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4 (join4 p1320p0132q1n7d1m8u5_4_0 (join4 p1320p0132q1n7d1m8u6_4_0 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_6_1 : value p1320 p0132 1 7 1 (.live [0, 6, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5 : value p1320 p0132 1 7 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_5_0 : value p1320 p0132 1 7 1 (.live [6, 5, 0] 8) = 5 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u5_0 : value p1320 p0132 1 6 2 (.live [5, 0] 4) = 6 := by
  refine node p1320 p0132 (states := [(.live [0, 6, 1] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_6_1 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4 (join4 p1320p0132q1n7d1m8u5 (join4 p1320p0132q1n7d1m8u6_5_0 doneSum4)))))))
theorem p1320p0132q1n5d3m2u0 : value p1320 p0132 1 5 3 (.live [0] 2) = 40 := by
  refine node p1320 p0132 (states := [(.live [0] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4), (.live [5, 0] 4)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n6d2m4u0 (join4 p1320p0132q1n6d2m4u1_0 (join4 p1320p0132q1n6d2m4u2_0 (join4 p1320p0132q1n6d2m4u3_0 (join4 p1320p0132q1n6d2m4u4_0 (join4 p1320p0132q1n6d2m4u5_0 doneSum4))))))
theorem p1320p0132q1n7d1m8u2_1 : value p1320 p0132 1 7 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3_1 : value p1320 p0132 1 7 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_1 : value p1320 p0132 1 7 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_1 : value p1320 p0132 1 7 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_1 : value p1320 p0132 1 7 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u1 : value p1320 p0132 1 6 2 (.live [1] 4) = 0 := by
  refine node p1320 p0132 (states := [(.live [0] 8), (.live [1] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0 (join4 p1320p0132q1n7d1m8u1 (join4 p1320p0132q1n7d1m8u2_1 (join4 p1320p0132q1n7d1m8u3_1 (join4 p1320p0132q1n7d1m8u4_1 (join4 p1320p0132q1n7d1m8u5_1 (join4 p1320p0132q1n7d1m8u6_1 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_3_2 : value p1320 p0132 1 7 1 (.live [0, 3, 2] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1_3_2 : value p1320 p0132 1 7 1 (.live [1, 3, 2] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u3_2_1 : value p1320 p0132 1 7 1 (.live [3, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_2_1 : value p1320 p0132 1 7 1 (.live [4, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_2_1 : value p1320 p0132 1 7 1 (.live [5, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_2_1 : value p1320 p0132 1 7 1 (.live [6, 2, 1] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u2_1 : value p1320 p0132 1 6 2 (.live [2, 1] 4) = 7 := by
  refine node p1320 p0132 (states := [(.live [0, 3, 2] 8), (.live [1, 3, 2] 8), (.live [2] 8), (.live [3, 2, 1] 8), (.live [4, 2, 1] 8), (.live [5, 2, 1] 8), (.live [6, 2, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_3_2 (join4 p1320p0132q1n7d1m8u1_3_2 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3_2_1 (join4 p1320p0132q1n7d1m8u4_2_1 (join4 p1320p0132q1n7d1m8u5_2_1 (join4 p1320p0132q1n7d1m8u6_2_1 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_4_2 : value p1320 p0132 1 7 1 (.live [0, 4, 2] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1_4_2 : value p1320 p0132 1 7 1 (.live [1, 4, 2] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u4_3_1 : value p1320 p0132 1 7 1 (.live [4, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_3_1 : value p1320 p0132 1 7 1 (.live [5, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_3_1 : value p1320 p0132 1 7 1 (.live [6, 3, 1] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u3_1 : value p1320 p0132 1 6 2 (.live [3, 1] 4) = 9 := by
  refine node p1320 p0132 (states := [(.live [0, 4, 2] 8), (.live [1, 4, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4, 3, 1] 8), (.live [5, 3, 1] 8), (.live [6, 3, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_4_2 (join4 p1320p0132q1n7d1m8u1_4_2 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4_3_1 (join4 p1320p0132q1n7d1m8u5_3_1 (join4 p1320p0132q1n7d1m8u6_3_1 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_5_2 : value p1320 p0132 1 7 1 (.live [0, 5, 2] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1_5_2 : value p1320 p0132 1 7 1 (.live [1, 5, 2] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u5_4_1 : value p1320 p0132 1 7 1 (.live [5, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_4_1 : value p1320 p0132 1 7 1 (.live [6, 4, 1] 8) = 3 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u4_1 : value p1320 p0132 1 6 2 (.live [4, 1] 4) = 9 := by
  refine node p1320 p0132 (states := [(.live [0, 5, 2] 8), (.live [1, 5, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5, 4, 1] 8), (.live [6, 4, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_5_2 (join4 p1320p0132q1n7d1m8u1_5_2 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4 (join4 p1320p0132q1n7d1m8u5_4_1 (join4 p1320p0132q1n7d1m8u6_4_1 doneSum4)))))))
theorem p1320p0132q1n7d1m8u0_6_2 : value p1320 p0132 1 7 1 (.live [0, 6, 2] 8) = 1 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u1_6_2 : value p1320 p0132 1 7 1 (.live [1, 6, 2] 8) = 2 := by
  decide +kernel
theorem p1320p0132q1n7d1m8u6_5_1 : value p1320 p0132 1 7 1 (.live [6, 5, 1] 8) = 4 := by
  decide +kernel
theorem p1320p0132q1n6d2m4u5_1 : value p1320 p0132 1 6 2 (.live [5, 1] 4) = 7 := by
  refine node p1320 p0132 (states := [(.live [0, 6, 2] 8), (.live [1, 6, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6, 5, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n7d1m8u0_6_2 (join4 p1320p0132q1n7d1m8u1_6_2 (join4 p1320p0132q1n7d1m8u2 (join4 p1320p0132q1n7d1m8u3 (join4 p1320p0132q1n7d1m8u4 (join4 p1320p0132q1n7d1m8u5 (join4 p1320p0132q1n7d1m8u6_5_1 doneSum4)))))))
theorem p1320p0132q1n5d3m2u1 : value p1320 p0132 1 5 3 (.live [1] 2) = 32 := by
  refine node p1320 p0132 (states := [(.live [0] 4), (.live [1] 4), (.live [2, 1] 4), (.live [3, 1] 4), (.live [4, 1] 4), (.live [5, 1] 4)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n6d2m4u0 (join4 p1320p0132q1n6d2m4u1 (join4 p1320p0132q1n6d2m4u2_1 (join4 p1320p0132q1n6d2m4u3_1 (join4 p1320p0132q1n6d2m4u4_1 (join4 p1320p0132q1n6d2m4u5_1 doneSum4))))))
theorem p1320p0132q1n5d3m3u2_1 : value p1320 p0132 1 5 3 (.live [2, 1] 3) = 336 :=
  forced_value p1320 p0132 1 5 3 3 [2, 1] (by decide +kernel)
theorem p1320p0132q1n5d3m3u3_1 : value p1320 p0132 1 5 3 (.live [3, 1] 3) = 336 :=
  forced_value p1320 p0132 1 5 3 3 [3, 1] (by decide +kernel)
theorem p1320p0132q1n5d3m3u4_1 : value p1320 p0132 1 5 3 (.live [4, 1] 3) = 336 :=
  forced_value p1320 p0132 1 5 3 3 [4, 1] (by decide +kernel)
theorem p1320p0132q1n4d4m1u1_3_2 : value p1320 p0132 1 4 4 (.live [1, 3, 2] 1) = 1080 := by
  refine node p1320 p0132 (states := [(.live [0] 2), (.live [1] 2), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q1n5d3m2u0 (join4 p1320p0132q1n5d3m2u1 (join4 p1320p0132q1n5d3m3u2_1 (join4 p1320p0132q1n5d3m3u3_1 (join4 p1320p0132q1n5d3m3u4_1 doneSum4)))))
theorem p1320p0132p1320q1r4 : (dpRun 4 p1320 p0132 p1320 4).2 = 1080 := by
  exact high_end p1320 p0132 p1320 4 (u := [1, 3, 2]) (by decide) (by decide +kernel) p1320p0132q1n4d4m1u1_3_2
theorem p1320p1032q1n4d3m1u1_0 : value p1320 p1032 1 4 3 (.live [1, 0] 1) = 210 :=
  forced_value p1320 p1032 1 4 3 1 [1, 0] (by decide +kernel)
theorem p1320p1032p1032q1r3 : (dpRun 4 p1320 p1032 p1032 3).2 = 210 := by
  exact high_end p1320 p1032 p1032 3 (u := [1, 0]) (by decide) (by decide +kernel) p1320p1032q1n4d3m1u1_0
theorem p1320p0132q0n6d2m7u0 : value p1320 p0132 0 6 2 (.live [0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u1_0 : value p1320 p0132 0 6 2 (.live [1, 0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u2_0 : value p1320 p0132 0 6 2 (.live [2, 0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u3_0 : value p1320 p0132 0 6 2 (.live [3, 0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u4_0 : value p1320 p0132 0 6 2 (.live [4, 0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u5_0 : value p1320 p0132 0 6 2 (.live [5, 0] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n5d3m3u0 : value p1320 p0132 0 5 3 (.live [0] 3) = 336 := by
  refine node p1320 p0132 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n6d2m7u0 (join4 p1320p0132q0n6d2m7u1_0 (join4 p1320p0132q0n6d2m7u2_0 (join4 p1320p0132q0n6d2m7u3_0 (join4 p1320p0132q0n6d2m7u4_0 (join4 p1320p0132q0n6d2m7u5_0 doneSum4))))))
theorem p1320p0132q0n7d1m14u0 : value p1320 p0132 0 7 1 (.live [0] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [0] (by decide +kernel)
theorem p1320p0132q0n6d2m7u0_2_1 : value p1320 p0132 0 6 2 (.live [0, 2, 1] 7) = 48 := by
  refine node p1320 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n7d1m14u0 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u1 : value p1320 p0132 0 6 2 (.live [1] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_3_2 : value p1320 p0132 0 7 1 (.live [1, 3, 2] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 3, 2] (by decide +kernel)
theorem p1320p0132q0n6d2m7u2_1_0 : value p1320 p0132 0 6 2 (.live [2, 1, 0] 7) = 48 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 3, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_3_2 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_4_2 : value p1320 p0132 0 7 1 (.live [1, 4, 2] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 4, 2] (by decide +kernel)
theorem p1320p0132q0n6d2m7u3_1_0 : value p1320 p0132 0 6 2 (.live [3, 1, 0] 7) = 48 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 4, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_4_2 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_5_2 : value p1320 p0132 0 7 1 (.live [1, 5, 2] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 5, 2] (by decide +kernel)
theorem p1320p0132q0n6d2m7u4_1_0 : value p1320 p0132 0 6 2 (.live [4, 1, 0] 7) = 48 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 5, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_5_2 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_6_2 : value p1320 p0132 0 7 1 (.live [1, 6, 2] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 6, 2] (by decide +kernel)
theorem p1320p0132q0n6d2m7u5_1_0 : value p1320 p0132 0 6 2 (.live [5, 1, 0] 7) = 48 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 6, 2] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_6_2 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n5d3m3u1_0 : value p1320 p0132 0 5 3 (.live [1, 0] 3) = 296 := by
  refine node p1320 p0132 (states := [(.live [0, 2, 1] 7), (.live [1] 7), (.live [2, 1, 0] 7), (.live [3, 1, 0] 7), (.live [4, 1, 0] 7), (.live [5, 1, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n6d2m7u0_2_1 (join4 p1320p0132q0n6d2m7u1 (join4 p1320p0132q0n6d2m7u2_1_0 (join4 p1320p0132q0n6d2m7u3_1_0 (join4 p1320p0132q0n6d2m7u4_1_0 (join4 p1320p0132q0n6d2m7u5_1_0 doneSum4))))))
theorem p1320p0132q0n6d2m7u0_3_1 : value p1320 p0132 0 6 2 (.live [0, 3, 1] 7) = 48 := by
  refine node p1320 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n7d1m14u0 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u2 : value p1320 p0132 0 6 2 (.live [2] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_4_3 : value p1320 p0132 0 7 1 (.live [1, 4, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 4, 3] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_4_3 : value p1320 p0132 0 7 1 (.live [2, 4, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 4, 3] (by decide +kernel)
theorem p1320p0132q0n6d2m7u3_2_0 : value p1320 p0132 0 6 2 (.live [3, 2, 0] 7) = 40 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 4, 3] 14), (.live [2, 4, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_4_3 (join4 p1320p0132q0n7d1m14u2_4_3 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_5_3 : value p1320 p0132 0 7 1 (.live [1, 5, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 5, 3] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_5_3 : value p1320 p0132 0 7 1 (.live [2, 5, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 5, 3] (by decide +kernel)
theorem p1320p0132q0n6d2m7u4_2_0 : value p1320 p0132 0 6 2 (.live [4, 2, 0] 7) = 40 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 5, 3] 14), (.live [2, 5, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_5_3 (join4 p1320p0132q0n7d1m14u2_5_3 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_6_3 : value p1320 p0132 0 7 1 (.live [1, 6, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 6, 3] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_6_3 : value p1320 p0132 0 7 1 (.live [2, 6, 3] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 6, 3] (by decide +kernel)
theorem p1320p0132q0n6d2m7u5_2_0 : value p1320 p0132 0 6 2 (.live [5, 2, 0] 7) = 40 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 6, 3] 14), (.live [2, 6, 3] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_6_3 (join4 p1320p0132q0n7d1m14u2_6_3 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n5d3m3u2_0 : value p1320 p0132 0 5 3 (.live [2, 0] 3) = 280 := by
  refine node p1320 p0132 (states := [(.live [0, 3, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3, 2, 0] 7), (.live [4, 2, 0] 7), (.live [5, 2, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n6d2m7u0_3_1 (join4 p1320p0132q0n6d2m7u1 (join4 p1320p0132q0n6d2m7u2 (join4 p1320p0132q0n6d2m7u3_2_0 (join4 p1320p0132q0n6d2m7u4_2_0 (join4 p1320p0132q0n6d2m7u5_2_0 doneSum4))))))
theorem p1320p0132q0n6d2m7u0_4_1 : value p1320 p0132 0 6 2 (.live [0, 4, 1] 7) = 48 := by
  refine node p1320 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n7d1m14u0 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u3 : value p1320 p0132 0 6 2 (.live [3] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_5_4 : value p1320 p0132 0 7 1 (.live [1, 5, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 5, 4] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_5_4 : value p1320 p0132 0 7 1 (.live [2, 5, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 5, 4] (by decide +kernel)
theorem p1320p0132q0n7d1m14u3_5_4 : value p1320 p0132 0 7 1 (.live [3, 5, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [3, 5, 4] (by decide +kernel)
theorem p1320p0132q0n6d2m7u4_3_0 : value p1320 p0132 0 6 2 (.live [4, 3, 0] 7) = 32 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 5, 4] 14), (.live [2, 5, 4] 14), (.live [3, 5, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_5_4 (join4 p1320p0132q0n7d1m14u2_5_4 (join4 p1320p0132q0n7d1m14u3_5_4 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_6_4 : value p1320 p0132 0 7 1 (.live [1, 6, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 6, 4] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_6_4 : value p1320 p0132 0 7 1 (.live [2, 6, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 6, 4] (by decide +kernel)
theorem p1320p0132q0n7d1m14u3_6_4 : value p1320 p0132 0 7 1 (.live [3, 6, 4] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [3, 6, 4] (by decide +kernel)
theorem p1320p0132q0n6d2m7u5_3_0 : value p1320 p0132 0 6 2 (.live [5, 3, 0] 7) = 32 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 6, 4] 14), (.live [2, 6, 4] 14), (.live [3, 6, 4] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_6_4 (join4 p1320p0132q0n7d1m14u2_6_4 (join4 p1320p0132q0n7d1m14u3_6_4 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n5d3m3u3_0 : value p1320 p0132 0 5 3 (.live [3, 0] 3) = 280 := by
  refine node p1320 p0132 (states := [(.live [0, 4, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 0] 7), (.live [5, 3, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n6d2m7u0_4_1 (join4 p1320p0132q0n6d2m7u1 (join4 p1320p0132q0n6d2m7u2 (join4 p1320p0132q0n6d2m7u3 (join4 p1320p0132q0n6d2m7u4_3_0 (join4 p1320p0132q0n6d2m7u5_3_0 doneSum4))))))
theorem p1320p0132q0n6d2m7u0_5_1 : value p1320 p0132 0 6 2 (.live [0, 5, 1] 7) = 48 := by
  refine node p1320 p0132 (states := [(.live [0] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n7d1m14u0 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n6d2m7u4 : value p1320 p0132 0 6 2 (.live [4] 7) = 56 := by
  refine node p1320 p0132 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n7d1m14u1_6_5 : value p1320 p0132 0 7 1 (.live [1, 6, 5] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [1, 6, 5] (by decide +kernel)
theorem p1320p0132q0n7d1m14u2_6_5 : value p1320 p0132 0 7 1 (.live [2, 6, 5] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [2, 6, 5] (by decide +kernel)
theorem p1320p0132q0n7d1m14u3_6_5 : value p1320 p0132 0 7 1 (.live [3, 6, 5] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [3, 6, 5] (by decide +kernel)
theorem p1320p0132q0n7d1m14u4_6_5 : value p1320 p0132 0 7 1 (.live [4, 6, 5] 14) = 0 :=
  forced_value p1320 p0132 0 7 1 14 [4, 6, 5] (by decide +kernel)
theorem p1320p0132q0n6d2m7u5_4_0 : value p1320 p0132 0 6 2 (.live [5, 4, 0] 7) = 24 := by
  refine node p1320 p0132 (states := [.full, (.live [1, 6, 5] 14), (.live [2, 6, 5] 14), (.live [3, 6, 5] 14), (.live [4, 6, 5] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1320 p0132 0 7 1) (join4 p1320p0132q0n7d1m14u1_6_5 (join4 p1320p0132q0n7d1m14u2_6_5 (join4 p1320p0132q0n7d1m14u3_6_5 (join4 p1320p0132q0n7d1m14u4_6_5 (join4 (full p1320 p0132 0 7 1) (join4 (full p1320 p0132 0 7 1) doneSum4)))))))
theorem p1320p0132q0n5d3m3u4_0 : value p1320 p0132 0 5 3 (.live [4, 0] 3) = 296 := by
  refine node p1320 p0132 (states := [(.live [0, 5, 1] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n6d2m7u0_5_1 (join4 p1320p0132q0n6d2m7u1 (join4 p1320p0132q0n6d2m7u2 (join4 p1320p0132q0n6d2m7u3 (join4 p1320p0132q0n6d2m7u4 (join4 p1320p0132q0n6d2m7u5_4_0 doneSum4))))))
theorem p1320p0132q0n4d4m1u0 : value p1320 p0132 0 4 4 (.live [0] 1) = 1488 := by
  refine node p1320 p0132 (states := [(.live [0] 3), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1320p0132q0n5d3m3u0 (join4 p1320p0132q0n5d3m3u1_0 (join4 p1320p0132q0n5d3m3u2_0 (join4 p1320p0132q0n5d3m3u3_0 (join4 p1320p0132q0n5d3m3u4_0 doneSum4)))))
theorem p1320p0132p0132q0r4 : (dpRun 4 p1320 p0132 p0132 4).1 = 1488 := by
  exact low_end p1320 p0132 p0132 4 (u := [0]) (by decide) (by decide +kernel) p1320p0132q0n4d4m1u0
theorem p1320p1032q0n6d1m7u0 : value p1320 p1032 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u1_0 : value p1320 p1032 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u2_0 : value p1320 p1032 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u3_0 : value p1320 p1032 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u4_0 : value p1320 p1032 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u5_0 : value p1320 p1032 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n5d2m3u0 : value p1320 p1032 0 5 2 (.live [0] 3) = 42 := by
  refine node p1320 p1032 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p1032q0n6d1m7u0 (join4 p1320p1032q0n6d1m7u1_0 (join4 p1320p1032q0n6d1m7u2_0 (join4 p1320p1032q0n6d1m7u3_0 (join4 p1320p1032q0n6d1m7u4_0 (join4 p1320p1032q0n6d1m7u5_0 doneSum4))))))
theorem p1320p1032q0n6d1m7u1 : value p1320 p1032 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u2_1 : value p1320 p1032 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u3_1 : value p1320 p1032 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u4_1 : value p1320 p1032 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u5_1 : value p1320 p1032 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n5d2m3u1 : value p1320 p1032 0 5 2 (.live [1] 3) = 42 := by
  refine node p1320 p1032 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p1032q0n6d1m7u0 (join4 p1320p1032q0n6d1m7u1 (join4 p1320p1032q0n6d1m7u2_1 (join4 p1320p1032q0n6d1m7u3_1 (join4 p1320p1032q0n6d1m7u4_1 (join4 p1320p1032q0n6d1m7u5_1 doneSum4))))))
theorem p1320p1032q0n5d2m2u2_1 : value p1320 p1032 0 5 2 (.live [2, 1] 2) = 0 :=
  forced_value p1320 p1032 0 5 2 2 [2, 1] (by decide +kernel)
theorem p1320p1032q0n6d1m7u0_4_2 : value p1320 p1032 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u1_4_2 : value p1320 p1032 0 6 1 (.live [1, 4, 2] 7) = 6 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u2 : value p1320 p1032 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u3 : value p1320 p1032 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u4_3_1 : value p1320 p1032 0 6 1 (.live [4, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u5_3_1 : value p1320 p1032 0 6 1 (.live [5, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1320p1032q0n5d2m3u3_1 : value p1320 p1032 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1320 p1032 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4, 3, 1] 7), (.live [5, 3, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p1032q0n6d1m7u0_4_2 (join4 p1320p1032q0n6d1m7u1_4_2 (join4 p1320p1032q0n6d1m7u2 (join4 p1320p1032q0n6d1m7u3 (join4 p1320p1032q0n6d1m7u4_3_1 (join4 p1320p1032q0n6d1m7u5_3_1 doneSum4))))))
theorem p1320p1032q0n6d1m7u0_5_2 : value p1320 p1032 0 6 1 (.live [0, 5, 2] 7) = 5 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u1_5_2 : value p1320 p1032 0 6 1 (.live [1, 5, 2] 7) = 6 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u4 : value p1320 p1032 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1320p1032q0n6d1m7u5_4_1 : value p1320 p1032 0 6 1 (.live [5, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1320p1032q0n5d2m3u4_1 : value p1320 p1032 0 5 2 (.live [4, 1] 3) = 36 := by
  refine node p1320 p1032 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5, 4, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1320p1032q0n6d1m7u0_5_2 (join4 p1320p1032q0n6d1m7u1_5_2 (join4 p1320p1032q0n6d1m7u2 (join4 p1320p1032q0n6d1m7u3 (join4 p1320p1032q0n6d1m7u4 (join4 p1320p1032q0n6d1m7u5_4_1 doneSum4))))))
theorem p1320p1032q0n4d3m1u1_3_2 : value p1320 p1032 0 4 3 (.live [1, 3, 2] 1) = 155 := by
  refine node p1320 p1032 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 2), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1320p1032q0n5d2m3u0 (join4 p1320p1032q0n5d2m3u1 (join4 p1320p1032q0n5d2m2u2_1 (join4 p1320p1032q0n5d2m3u3_1 (join4 p1320p1032q0n5d2m3u4_1 doneSum4)))))
theorem p1320p1032p1320q0r3 : (dpRun 4 p1320 p1032 p1320 3).1 = 155 := by
  exact low_end p1320 p1032 p1320 3 (u := [1, 3, 2]) (by decide) (by decide +kernel) p1320p1032q0n4d3m1u1_3_2
theorem beatp1320p1032 :
    (dpRun 4 p1320 p0132 p1320 4).2 * (dpRun 4 p1320 p1032 p1032 3).2 <
    (dpRun 4 p1320 p0132 p0132 4).1 * (dpRun 4 p1320 p1032 p1320 3).1 := by
  exact strict p1320p0132p1320q1r4 p1320p1032p1032q1r3 p1320p0132p0132q0r4 p1320p1032p1320q0r3 (by decide)
theorem p1320p2031q1n4d3m1u2_0 : value p1320 p2031 1 4 3 (.live [2, 0] 1) = 210 :=
  forced_value p1320 p2031 1 4 3 1 [2, 0] (by decide +kernel)
theorem p1320p2031p2031q1r3 : (dpRun 4 p1320 p2031 p2031 3).2 = 210 := by
  exact high_end p1320 p2031 p2031 3 (u := [2, 0]) (by decide) (by decide +kernel) p1320p2031q1n4d3m1u2_0
theorem p1320p2031q0n6d1m7u0 : value p1320 p2031 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1320p2031q0n6d1m7u1_0 : value p1320 p2031 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
end Races.Cert
