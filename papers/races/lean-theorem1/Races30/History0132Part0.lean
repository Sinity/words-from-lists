import Races30.FourBase
import Races30.History0123
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0132p2013q1n5d3m3u0_1_2 : value p0132 p2013 1 5 3 (.live [0, 1, 2] 3) = 336 :=
  forced_value p0132 p2013 1 5 3 3 [0, 1, 2] (by decide +kernel)
theorem p0132p2013q1n5d3m3u1_0 : value p0132 p2013 1 5 3 (.live [1, 0] 3) = 336 :=
  forced_value p0132 p2013 1 5 3 3 [1, 0] (by decide +kernel)
theorem p0132p2013q1n7d1m8u0_1_4 : value p0132 p2013 1 7 1 (.live [0, 1, 4] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_0 : value p0132 p2013 1 7 1 (.live [1, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_0 : value p0132 p2013 1 7 1 (.live [2, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_0 : value p0132 p2013 1 7 1 (.live [3, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_0 : value p0132 p2013 1 7 1 (.live [4, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_0 : value p0132 p2013 1 7 1 (.live [5, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_0 : value p0132 p2013 1 7 1 (.live [6, 0] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u0_3_1 : value p0132 p2013 1 6 2 (.live [0, 3, 1] 4) = 3 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 4] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_1_4 (join4 p0132p2013q1n7d1m8u1_0 (join4 p0132p2013q1n7d1m8u2_0 (join4 p0132p2013q1n7d1m8u3_0 (join4 p0132p2013q1n7d1m8u4_0 (join4 p0132p2013q1n7d1m8u5_0 (join4 p0132p2013q1n7d1m8u6_0 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_2_4 : value p0132 p2013 1 7 1 (.live [0, 2, 4] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_2_4 : value p0132 p2013 1 7 1 (.live [1, 2, 4] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_1 : value p0132 p2013 1 7 1 (.live [2, 1] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_1 : value p0132 p2013 1 7 1 (.live [3, 1] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_1 : value p0132 p2013 1 7 1 (.live [4, 1] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_1 : value p0132 p2013 1 7 1 (.live [5, 1] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_1 : value p0132 p2013 1 7 1 (.live [6, 1] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u1_3 : value p0132 p2013 1 6 2 (.live [1, 3] 4) = 4 := by
  refine node p0132 p2013 (states := [(.live [0, 2, 4] 8), (.live [1, 2, 4] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_2_4 (join4 p0132p2013q1n7d1m8u1_2_4 (join4 p0132p2013q1n7d1m8u2_1 (join4 p0132p2013q1n7d1m8u3_1 (join4 p0132p2013q1n7d1m8u4_1 (join4 p0132p2013q1n7d1m8u5_1 (join4 p0132p2013q1n7d1m8u6_1 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_3_4 : value p0132 p2013 1 7 1 (.live [0, 3, 4] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_3_4 : value p0132 p2013 1 7 1 (.live [1, 3, 4] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_3_4 : value p0132 p2013 1 7 1 (.live [2, 3, 4] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_2 : value p0132 p2013 1 7 1 (.live [3, 2] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_2 : value p0132 p2013 1 7 1 (.live [4, 2] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_2 : value p0132 p2013 1 7 1 (.live [5, 2] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_2 : value p0132 p2013 1 7 1 (.live [6, 2] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u2_3 : value p0132 p2013 1 6 2 (.live [2, 3] 4) = 3 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 4] 8), (.live [1, 3, 4] 8), (.live [2, 3, 4] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_3_4 (join4 p0132p2013q1n7d1m8u1_3_4 (join4 p0132p2013q1n7d1m8u2_3_4 (join4 p0132p2013q1n7d1m8u3_2 (join4 p0132p2013q1n7d1m8u4_2 (join4 p0132p2013q1n7d1m8u5_2 (join4 p0132p2013q1n7d1m8u6_2 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_4_3 : value p0132 p2013 1 7 1 (.live [0, 4, 3] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_4_3 : value p0132 p2013 1 7 1 (.live [1, 4, 3] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_4_3 : value p0132 p2013 1 7 1 (.live [2, 4, 3] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_4 : value p0132 p2013 1 7 1 (.live [3, 4] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_3 : value p0132 p2013 1 7 1 (.live [4, 3] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_3 : value p0132 p2013 1 7 1 (.live [5, 3] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_3 : value p0132 p2013 1 7 1 (.live [6, 3] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u3_2 : value p0132 p2013 1 6 2 (.live [3, 2] 4) = 6 := by
  refine node p0132 p2013 (states := [(.live [0, 4, 3] 8), (.live [1, 4, 3] 8), (.live [2, 4, 3] 8), (.live [3, 4] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_4_3 (join4 p0132p2013q1n7d1m8u1_4_3 (join4 p0132p2013q1n7d1m8u2_4_3 (join4 p0132p2013q1n7d1m8u3_4 (join4 p0132p2013q1n7d1m8u4_3 (join4 p0132p2013q1n7d1m8u5_3 (join4 p0132p2013q1n7d1m8u6_3 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_5_3 : value p0132 p2013 1 7 1 (.live [0, 5, 3] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_5_3 : value p0132 p2013 1 7 1 (.live [1, 5, 3] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_5_3 : value p0132 p2013 1 7 1 (.live [2, 5, 3] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_5 : value p0132 p2013 1 7 1 (.live [3, 5] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_5 : value p0132 p2013 1 7 1 (.live [4, 5] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_4 : value p0132 p2013 1 7 1 (.live [5, 4] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_4 : value p0132 p2013 1 7 1 (.live [6, 4] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u4_2 : value p0132 p2013 1 6 2 (.live [4, 2] 4) = 6 := by
  refine node p0132 p2013 (states := [(.live [0, 5, 3] 8), (.live [1, 5, 3] 8), (.live [2, 5, 3] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_5_3 (join4 p0132p2013q1n7d1m8u1_5_3 (join4 p0132p2013q1n7d1m8u2_5_3 (join4 p0132p2013q1n7d1m8u3_5 (join4 p0132p2013q1n7d1m8u4_5 (join4 p0132p2013q1n7d1m8u5_4 (join4 p0132p2013q1n7d1m8u6_4 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_6_3 : value p0132 p2013 1 7 1 (.live [0, 6, 3] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_6_3 : value p0132 p2013 1 7 1 (.live [1, 6, 3] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_6_3 : value p0132 p2013 1 7 1 (.live [2, 6, 3] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_6 : value p0132 p2013 1 7 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u4_6 : value p0132 p2013 1 7 1 (.live [4, 6] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u5_6 : value p0132 p2013 1 7 1 (.live [5, 6] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u6_5 : value p0132 p2013 1 7 1 (.live [6, 5] 8) = 0 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u5_2 : value p0132 p2013 1 6 2 (.live [5, 2] 4) = 6 := by
  refine node p0132 p2013 (states := [(.live [0, 6, 3] 8), (.live [1, 6, 3] 8), (.live [2, 6, 3] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_6_3 (join4 p0132p2013q1n7d1m8u1_6_3 (join4 p0132p2013q1n7d1m8u2_6_3 (join4 p0132p2013q1n7d1m8u3_6 (join4 p0132p2013q1n7d1m8u4_6 (join4 p0132p2013q1n7d1m8u5_6 (join4 p0132p2013q1n7d1m8u6_5 doneSum4)))))))
theorem p0132p2013q1n5d3m2u2_0 : value p0132 p2013 1 5 3 (.live [2, 0] 2) = 28 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 1] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3, 2] 4), (.live [4, 2] 4), (.live [5, 2] 4)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n6d2m4u0_3_1 (join4 p0132p2013q1n6d2m4u1_3 (join4 p0132p2013q1n6d2m4u2_3 (join4 p0132p2013q1n6d2m4u3_2 (join4 p0132p2013q1n6d2m4u4_2 (join4 p0132p2013q1n6d2m4u5_2 doneSum4))))))
theorem p0132p2013q1n7d1m8u0_1_5 : value p0132 p2013 1 7 1 (.live [0, 1, 5] 8) = 4 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u0_4_1 : value p0132 p2013 1 6 2 (.live [0, 4, 1] 4) = 4 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 5] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_1_5 (join4 p0132p2013q1n7d1m8u1_0 (join4 p0132p2013q1n7d1m8u2_0 (join4 p0132p2013q1n7d1m8u3_0 (join4 p0132p2013q1n7d1m8u4_0 (join4 p0132p2013q1n7d1m8u5_0 (join4 p0132p2013q1n7d1m8u6_0 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_2_5 : value p0132 p2013 1 7 1 (.live [0, 2, 5] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_2_5 : value p0132 p2013 1 7 1 (.live [1, 2, 5] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u1_4 : value p0132 p2013 1 6 2 (.live [1, 4] 4) = 6 := by
  refine node p0132 p2013 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_2_5 (join4 p0132p2013q1n7d1m8u1_2_5 (join4 p0132p2013q1n7d1m8u2_1 (join4 p0132p2013q1n7d1m8u3_1 (join4 p0132p2013q1n7d1m8u4_1 (join4 p0132p2013q1n7d1m8u5_1 (join4 p0132p2013q1n7d1m8u6_1 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_3_5 : value p0132 p2013 1 7 1 (.live [0, 3, 5] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_3_5 : value p0132 p2013 1 7 1 (.live [1, 3, 5] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_3_5 : value p0132 p2013 1 7 1 (.live [2, 3, 5] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u2_4 : value p0132 p2013 1 6 2 (.live [2, 4] 4) = 6 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_3_5 (join4 p0132p2013q1n7d1m8u1_3_5 (join4 p0132p2013q1n7d1m8u2_3_5 (join4 p0132p2013q1n7d1m8u3_2 (join4 p0132p2013q1n7d1m8u4_2 (join4 p0132p2013q1n7d1m8u5_2 (join4 p0132p2013q1n7d1m8u6_2 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_4_5 : value p0132 p2013 1 7 1 (.live [0, 4, 5] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_4_5 : value p0132 p2013 1 7 1 (.live [1, 4, 5] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_4_5 : value p0132 p2013 1 7 1 (.live [2, 4, 5] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_4_5 : value p0132 p2013 1 7 1 (.live [3, 4, 5] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u3_4 : value p0132 p2013 1 6 2 (.live [3, 4] 4) = 4 := by
  refine node p0132 p2013 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4, 3] 8), (.live [5, 3] 8), (.live [6, 3] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_4_5 (join4 p0132p2013q1n7d1m8u1_4_5 (join4 p0132p2013q1n7d1m8u2_4_5 (join4 p0132p2013q1n7d1m8u3_4_5 (join4 p0132p2013q1n7d1m8u4_3 (join4 p0132p2013q1n7d1m8u5_3 (join4 p0132p2013q1n7d1m8u6_3 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_5_4 : value p0132 p2013 1 7 1 (.live [0, 5, 4] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_5_4 : value p0132 p2013 1 7 1 (.live [1, 5, 4] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_5_4 : value p0132 p2013 1 7 1 (.live [2, 5, 4] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_5_4 : value p0132 p2013 1 7 1 (.live [3, 5, 4] 8) = 4 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u4_3 : value p0132 p2013 1 6 2 (.live [4, 3] 4) = 10 := by
  refine node p0132 p2013 (states := [(.live [0, 5, 4] 8), (.live [1, 5, 4] 8), (.live [2, 5, 4] 8), (.live [3, 5, 4] 8), (.live [4, 5] 8), (.live [5, 4] 8), (.live [6, 4] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_5_4 (join4 p0132p2013q1n7d1m8u1_5_4 (join4 p0132p2013q1n7d1m8u2_5_4 (join4 p0132p2013q1n7d1m8u3_5_4 (join4 p0132p2013q1n7d1m8u4_5 (join4 p0132p2013q1n7d1m8u5_4 (join4 p0132p2013q1n7d1m8u6_4 doneSum4)))))))
theorem p0132p2013q1n7d1m8u0_6_4 : value p0132 p2013 1 7 1 (.live [0, 6, 4] 8) = 1 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u1_6_4 : value p0132 p2013 1 7 1 (.live [1, 6, 4] 8) = 2 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u2_6_4 : value p0132 p2013 1 7 1 (.live [2, 6, 4] 8) = 3 := by
  decide +kernel
theorem p0132p2013q1n7d1m8u3_6_4 : value p0132 p2013 1 7 1 (.live [3, 6, 4] 8) = 4 := by
  decide +kernel
theorem p0132p2013q1n6d2m4u5_3 : value p0132 p2013 1 6 2 (.live [5, 3] 4) = 10 := by
  refine node p0132 p2013 (states := [(.live [0, 6, 4] 8), (.live [1, 6, 4] 8), (.live [2, 6, 4] 8), (.live [3, 6, 4] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6, 5] 8)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n7d1m8u0_6_4 (join4 p0132p2013q1n7d1m8u1_6_4 (join4 p0132p2013q1n7d1m8u2_6_4 (join4 p0132p2013q1n7d1m8u3_6_4 (join4 p0132p2013q1n7d1m8u4_6 (join4 p0132p2013q1n7d1m8u5_6 (join4 p0132p2013q1n7d1m8u6_5 doneSum4)))))))
theorem p0132p2013q1n5d3m2u3_0 : value p0132 p2013 1 5 3 (.live [3, 0] 2) = 40 := by
  refine node p0132 p2013 (states := [(.live [0, 4, 1] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4, 3] 4), (.live [5, 3] 4)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n6d2m4u0_4_1 (join4 p0132p2013q1n6d2m4u1_4 (join4 p0132p2013q1n6d2m4u2_4 (join4 p0132p2013q1n6d2m4u3_4 (join4 p0132p2013q1n6d2m4u4_3 (join4 p0132p2013q1n6d2m4u5_3 doneSum4))))))
theorem p0132p2013q1n5d3m3u4_0 : value p0132 p2013 1 5 3 (.live [4, 0] 3) = 336 :=
  forced_value p0132 p2013 1 5 3 3 [4, 0] (by decide +kernel)
theorem p0132p2013q1n4d4m1u0_1_3 : value p0132 p2013 1 4 4 (.live [0, 1, 3] 1) = 1076 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 2] 3), (.live [1, 0] 3), (.live [2, 0] 2), (.live [3, 0] 2), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q1n5d3m3u0_1_2 (join4 p0132p2013q1n5d3m3u1_0 (join4 p0132p2013q1n5d3m2u2_0 (join4 p0132p2013q1n5d3m2u3_0 (join4 p0132p2013q1n5d3m3u4_0 doneSum4)))))
theorem p0132p2013p0132q1r4 : (dpRun 4 p0132 p2013 p0132 4).2 = 1076 := by
  exact high_end p0132 p2013 p0132 4 (u := [0, 1, 3]) (by decide) (by decide +kernel) p0132p2013q1n4d4m1u0_1_3
theorem p0132p1023q1n4d3m1u1_0 : value p0132 p1023 1 4 3 (.live [1, 0] 1) = 210 :=
  forced_value p0132 p1023 1 4 3 1 [1, 0] (by decide +kernel)
theorem p0132p1023p1023q1r3 : (dpRun 4 p0132 p1023 p1023 3).2 = 210 := by
  exact high_end p0132 p1023 p1023 3 (u := [1, 0]) (by decide) (by decide +kernel) p0132p1023q1n4d3m1u1_0
theorem p0132p2013q0n6d2m6u0_1_4 : value p0132 p2013 0 6 2 (.live [0, 1, 4] 6) = 0 :=
  forced_value p0132 p2013 0 6 2 6 [0, 1, 4] (by decide +kernel)
theorem p0132p2013q0n6d2m7u1_0 : value p0132 p2013 0 6 2 (.live [1, 0] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u2_0 : value p0132 p2013 0 6 2 (.live [2, 0] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u3_0 : value p0132 p2013 0 6 2 (.live [3, 0] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u4_0 : value p0132 p2013 0 6 2 (.live [4, 0] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u5_0 : value p0132 p2013 0 6 2 (.live [5, 0] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n5d3m3u0_3_1 : value p0132 p2013 0 5 3 (.live [0, 3, 1] 3) = 280 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 4] 6), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n6d2m6u0_1_4 (join4 p0132p2013q0n6d2m7u1_0 (join4 p0132p2013q0n6d2m7u2_0 (join4 p0132p2013q0n6d2m7u3_0 (join4 p0132p2013q0n6d2m7u4_0 (join4 p0132p2013q0n6d2m7u5_0 doneSum4))))))
theorem p0132p2013q0n7d1m14u3_0 : value p0132 p2013 0 7 1 (.live [3, 0] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [3, 0] (by decide +kernel)
theorem p0132p2013q0n7d1m14u4_0 : value p0132 p2013 0 7 1 (.live [4, 0] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [4, 0] (by decide +kernel)
theorem p0132p2013q0n6d2m7u0_2_4 : value p0132 p2013 0 6 2 (.live [0, 2, 4] 7) = 40 := by
  refine node p0132 p2013 (states := [.full, .full, .full, (.live [3, 0] 14), (.live [4, 0] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 p0132p2013q0n7d1m14u3_0 (join4 p0132p2013q0n7d1m14u4_0 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u3_1 : value p0132 p2013 0 7 1 (.live [3, 1] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [3, 1] (by decide +kernel)
theorem p0132p2013q0n7d1m14u4_1 : value p0132 p2013 0 7 1 (.live [4, 1] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [4, 1] (by decide +kernel)
theorem p0132p2013q0n6d2m7u1_2_4 : value p0132 p2013 0 6 2 (.live [1, 2, 4] 7) = 40 := by
  refine node p0132 p2013 (states := [.full, .full, .full, (.live [3, 1] 14), (.live [4, 1] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 p0132p2013q0n7d1m14u3_1 (join4 p0132p2013q0n7d1m14u4_1 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u2_1 : value p0132 p2013 0 6 2 (.live [2, 1] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u3_1 : value p0132 p2013 0 6 2 (.live [3, 1] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u4_1 : value p0132 p2013 0 6 2 (.live [4, 1] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u5_1 : value p0132 p2013 0 6 2 (.live [5, 1] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n5d3m3u1_3 : value p0132 p2013 0 5 3 (.live [1, 3] 3) = 304 := by
  refine node p0132 p2013 (states := [(.live [0, 2, 4] 7), (.live [1, 2, 4] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n6d2m7u0_2_4 (join4 p0132p2013q0n6d2m7u1_2_4 (join4 p0132p2013q0n6d2m7u2_1 (join4 p0132p2013q0n6d2m7u3_1 (join4 p0132p2013q0n6d2m7u4_1 (join4 p0132p2013q0n6d2m7u5_1 doneSum4))))))
theorem p0132p2013q0n6d2m7u0_3_4 : value p0132 p2013 0 6 2 (.live [0, 3, 4] 7) = 48 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, (.live [4, 0] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 p0132p2013q0n7d1m14u4_0 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u1_3_4 : value p0132 p2013 0 6 2 (.live [1, 3, 4] 7) = 48 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, (.live [4, 1] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 p0132p2013q0n7d1m14u4_1 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u4_2 : value p0132 p2013 0 7 1 (.live [4, 2] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [4, 2] (by decide +kernel)
theorem p0132p2013q0n6d2m7u2_3_4 : value p0132 p2013 0 6 2 (.live [2, 3, 4] 7) = 48 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, (.live [4, 2] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 p0132p2013q0n7d1m14u4_2 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u3_2 : value p0132 p2013 0 6 2 (.live [3, 2] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u4_2 : value p0132 p2013 0 6 2 (.live [4, 2] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u5_2 : value p0132 p2013 0 6 2 (.live [5, 2] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n5d3m3u2_3 : value p0132 p2013 0 5 3 (.live [2, 3] 3) = 312 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 4] 7), (.live [1, 3, 4] 7), (.live [2, 3, 4] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n6d2m7u0_3_4 (join4 p0132p2013q0n6d2m7u1_3_4 (join4 p0132p2013q0n6d2m7u2_3_4 (join4 p0132p2013q0n6d2m7u3_2 (join4 p0132p2013q0n6d2m7u4_2 (join4 p0132p2013q0n6d2m7u5_2 doneSum4))))))
theorem p0132p2013q0n7d1m14u0_1_5 : value p0132 p2013 0 7 1 (.live [0, 1, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 1, 5] (by decide +kernel)
theorem p0132p2013q0n6d2m7u0_4_3 : value p0132 p2013 0 6 2 (.live [0, 4, 3] 7) = 48 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 5] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_1_5 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u0_2_5 : value p0132 p2013 0 7 1 (.live [0, 2, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 2, 5] (by decide +kernel)
theorem p0132p2013q0n7d1m14u1_2_5 : value p0132 p2013 0 7 1 (.live [1, 2, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [1, 2, 5] (by decide +kernel)
theorem p0132p2013q0n6d2m7u1_4_3 : value p0132 p2013 0 6 2 (.live [1, 4, 3] 7) = 40 := by
  refine node p0132 p2013 (states := [(.live [0, 2, 5] 14), (.live [1, 2, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_2_5 (join4 p0132p2013q0n7d1m14u1_2_5 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u0_3_5 : value p0132 p2013 0 7 1 (.live [0, 3, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 3, 5] (by decide +kernel)
theorem p0132p2013q0n7d1m14u1_3_5 : value p0132 p2013 0 7 1 (.live [1, 3, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [1, 3, 5] (by decide +kernel)
theorem p0132p2013q0n7d1m14u2_3_5 : value p0132 p2013 0 7 1 (.live [2, 3, 5] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [2, 3, 5] (by decide +kernel)
theorem p0132p2013q0n6d2m7u2_4_3 : value p0132 p2013 0 6 2 (.live [2, 4, 3] 7) = 32 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 5] 14), (.live [1, 3, 5] 14), (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_3_5 (join4 p0132p2013q0n7d1m14u1_3_5 (join4 p0132p2013q0n7d1m14u2_3_5 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u3_4 : value p0132 p2013 0 6 2 (.live [3, 4] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u4_3 : value p0132 p2013 0 6 2 (.live [4, 3] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u5_3 : value p0132 p2013 0 6 2 (.live [5, 3] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n5d3m3u3_2 : value p0132 p2013 0 5 3 (.live [3, 2] 3) = 288 := by
  refine node p0132 p2013 (states := [(.live [0, 4, 3] 7), (.live [1, 4, 3] 7), (.live [2, 4, 3] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n6d2m7u0_4_3 (join4 p0132p2013q0n6d2m7u1_4_3 (join4 p0132p2013q0n6d2m7u2_4_3 (join4 p0132p2013q0n6d2m7u3_4 (join4 p0132p2013q0n6d2m7u4_3 (join4 p0132p2013q0n6d2m7u5_3 doneSum4))))))
theorem p0132p2013q0n7d1m14u0_1_6 : value p0132 p2013 0 7 1 (.live [0, 1, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 1, 6] (by decide +kernel)
theorem p0132p2013q0n6d2m7u0_5_3 : value p0132 p2013 0 6 2 (.live [0, 5, 3] 7) = 48 := by
  refine node p0132 p2013 (states := [(.live [0, 1, 6] 14), .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_1_6 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u0_2_6 : value p0132 p2013 0 7 1 (.live [0, 2, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 2, 6] (by decide +kernel)
theorem p0132p2013q0n7d1m14u1_2_6 : value p0132 p2013 0 7 1 (.live [1, 2, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [1, 2, 6] (by decide +kernel)
theorem p0132p2013q0n6d2m7u1_5_3 : value p0132 p2013 0 6 2 (.live [1, 5, 3] 7) = 40 := by
  refine node p0132 p2013 (states := [(.live [0, 2, 6] 14), (.live [1, 2, 6] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_2_6 (join4 p0132p2013q0n7d1m14u1_2_6 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n7d1m14u0_3_6 : value p0132 p2013 0 7 1 (.live [0, 3, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [0, 3, 6] (by decide +kernel)
theorem p0132p2013q0n7d1m14u1_3_6 : value p0132 p2013 0 7 1 (.live [1, 3, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [1, 3, 6] (by decide +kernel)
theorem p0132p2013q0n7d1m14u2_3_6 : value p0132 p2013 0 7 1 (.live [2, 3, 6] 14) = 0 :=
  forced_value p0132 p2013 0 7 1 14 [2, 3, 6] (by decide +kernel)
theorem p0132p2013q0n6d2m7u2_5_3 : value p0132 p2013 0 6 2 (.live [2, 5, 3] 7) = 32 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 6] 14), (.live [1, 3, 6] 14), (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n7d1m14u0_3_6 (join4 p0132p2013q0n7d1m14u1_3_6 (join4 p0132p2013q0n7d1m14u2_3_6 (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u3_5 : value p0132 p2013 0 6 2 (.live [3, 5] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u4_5 : value p0132 p2013 0 6 2 (.live [4, 5] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n6d2m7u5_4 : value p0132 p2013 0 6 2 (.live [5, 4] 7) = 56 := by
  refine node p0132 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) (join4 (full p0132 p2013 0 7 1) doneSum4)))))))
theorem p0132p2013q0n5d3m3u4_2 : value p0132 p2013 0 5 3 (.live [4, 2] 3) = 288 := by
  refine node p0132 p2013 (states := [(.live [0, 5, 3] 7), (.live [1, 5, 3] 7), (.live [2, 5, 3] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n6d2m7u0_5_3 (join4 p0132p2013q0n6d2m7u1_5_3 (join4 p0132p2013q0n6d2m7u2_5_3 (join4 p0132p2013q0n6d2m7u3_5 (join4 p0132p2013q0n6d2m7u4_5 (join4 p0132p2013q0n6d2m7u5_4 doneSum4))))))
theorem p0132p2013q0n4d4m1u2_0 : value p0132 p2013 0 4 4 (.live [2, 0] 1) = 1472 := by
  refine node p0132 p2013 (states := [(.live [0, 3, 1] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3, 2] 3), (.live [4, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p0132p2013q0n5d3m3u0_3_1 (join4 p0132p2013q0n5d3m3u1_3 (join4 p0132p2013q0n5d3m3u2_3 (join4 p0132p2013q0n5d3m3u3_2 (join4 p0132p2013q0n5d3m3u4_2 doneSum4)))))
theorem p0132p2013p2013q0r4 : (dpRun 4 p0132 p2013 p2013 4).1 = 1472 := by
  exact low_end p0132 p2013 p2013 4 (u := [2, 0]) (by decide) (by decide +kernel) p0132p2013q0n4d4m1u2_0
theorem p0132p1023q0n6d1m7u0_1_2 : value p0132 p1023 0 6 1 (.live [0, 1, 2] 7) = 6 := by
  decide +kernel
theorem p0132p1023q0n6d1m6u1_0 : value p0132 p1023 0 6 1 (.live [1, 0] 6) = 0 :=
  forced_value p0132 p1023 0 6 1 6 [1, 0] (by decide +kernel)
theorem p0132p1023q0n6d1m7u2_0 : value p0132 p1023 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u3_0 : value p0132 p1023 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u4_0 : value p0132 p1023 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u5_0 : value p0132 p1023 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n5d2m3u0_1_2 : value p0132 p1023 0 5 2 (.live [0, 1, 2] 3) = 34 := by
  refine node p0132 p1023 (states := [(.live [0, 1, 2] 7), (.live [1, 0] 6), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p1023q0n6d1m7u0_1_2 (join4 p0132p1023q0n6d1m6u1_0 (join4 p0132p1023q0n6d1m7u2_0 (join4 p0132p1023q0n6d1m7u3_0 (join4 p0132p1023q0n6d1m7u4_0 (join4 p0132p1023q0n6d1m7u5_0 doneSum4))))))
theorem p0132p1023q0n5d2m2u1_0 : value p0132 p1023 0 5 2 (.live [1, 0] 2) = 0 :=
  forced_value p0132 p1023 0 5 2 2 [1, 0] (by decide +kernel)
theorem p0132p1023q0n6d1m7u0_3_1 : value p0132 p1023 0 6 1 (.live [0, 3, 1] 7) = 6 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u1_3 : value p0132 p1023 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u2_3 : value p0132 p1023 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u3_2 : value p0132 p1023 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u4_2 : value p0132 p1023 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u5_2 : value p0132 p1023 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n5d2m3u2_0 : value p0132 p1023 0 5 2 (.live [2, 0] 3) = 41 := by
  refine node p0132 p1023 (states := [(.live [0, 3, 1] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p1023q0n6d1m7u0_3_1 (join4 p0132p1023q0n6d1m7u1_3 (join4 p0132p1023q0n6d1m7u2_3 (join4 p0132p1023q0n6d1m7u3_2 (join4 p0132p1023q0n6d1m7u4_2 (join4 p0132p1023q0n6d1m7u5_2 doneSum4))))))
theorem p0132p1023q0n6d1m7u0_4_1 : value p0132 p1023 0 6 1 (.live [0, 4, 1] 7) = 6 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u1_4 : value p0132 p1023 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u2_4 : value p0132 p1023 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u3_4 : value p0132 p1023 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u4_3 : value p0132 p1023 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u5_3 : value p0132 p1023 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n5d2m3u3_0 : value p0132 p1023 0 5 2 (.live [3, 0] 3) = 41 := by
  refine node p0132 p1023 (states := [(.live [0, 4, 1] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p0132p1023q0n6d1m7u0_4_1 (join4 p0132p1023q0n6d1m7u1_4 (join4 p0132p1023q0n6d1m7u2_4 (join4 p0132p1023q0n6d1m7u3_4 (join4 p0132p1023q0n6d1m7u4_3 (join4 p0132p1023q0n6d1m7u5_3 doneSum4))))))
theorem p0132p1023q0n6d1m7u0_5_1 : value p0132 p1023 0 6 1 (.live [0, 5, 1] 7) = 6 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u1_5 : value p0132 p1023 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0132p1023q0n6d1m7u2_5 : value p0132 p1023 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
end Races.Cert
