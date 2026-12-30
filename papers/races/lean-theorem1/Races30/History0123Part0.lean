import Races30.FourBase
import Races30.Forced
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p0123p3012q1n7d1m8u0_1_2 : value p0123 p3012 1 7 1 (.live [0, 1, 2] 8) = 6 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1 : value p0123 p3012 1 7 1 (.live [1] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2 : value p0123 p3012 1 7 1 (.live [2] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3 : value p0123 p3012 1 7 1 (.live [3] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u4 : value p0123 p3012 1 7 1 (.live [4] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u5 : value p0123 p3012 1 7 1 (.live [5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u6 : value p0123 p3012 1 7 1 (.live [6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u0_1_2 : value p0123 p3012 1 6 2 (.live [0, 1, 2] 4) = 6 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 2] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_1_2 (join4 p0123p3012q1n7d1m8u1 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_2 : value p0123 p3012 1 7 1 (.live [0, 2] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_2 : value p0123 p3012 1 7 1 (.live [1, 2] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u1 : value p0123 p3012 1 6 2 (.live [1] 4) = 0 := by
  refine node p0123 p3012 (states := [(.live [0, 2] 8), (.live [1, 2] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_2 (join4 p0123p3012q1n7d1m8u1_2 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_3 : value p0123 p3012 1 7 1 (.live [0, 3] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_3 : value p0123 p3012 1 7 1 (.live [1, 3] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_3 : value p0123 p3012 1 7 1 (.live [2, 3] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u2 : value p0123 p3012 1 6 2 (.live [2] 4) = 0 := by
  refine node p0123 p3012 (states := [(.live [0, 3] 8), (.live [1, 3] 8), (.live [2, 3] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_3 (join4 p0123p3012q1n7d1m8u1_3 (join4 p0123p3012q1n7d1m8u2_3 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_4 : value p0123 p3012 1 7 1 (.live [0, 4] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_4 : value p0123 p3012 1 7 1 (.live [1, 4] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_4 : value p0123 p3012 1 7 1 (.live [2, 4] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_4 : value p0123 p3012 1 7 1 (.live [3, 4] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u3 : value p0123 p3012 1 6 2 (.live [3] 4) = 0 := by
  refine node p0123 p3012 (states := [(.live [0, 4] 8), (.live [1, 4] 8), (.live [2, 4] 8), (.live [3, 4] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_4 (join4 p0123p3012q1n7d1m8u1_4 (join4 p0123p3012q1n7d1m8u2_4 (join4 p0123p3012q1n7d1m8u3_4 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_5 : value p0123 p3012 1 7 1 (.live [0, 5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_5 : value p0123 p3012 1 7 1 (.live [1, 5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_5 : value p0123 p3012 1 7 1 (.live [2, 5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_5 : value p0123 p3012 1 7 1 (.live [3, 5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u4_5 : value p0123 p3012 1 7 1 (.live [4, 5] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u4 : value p0123 p3012 1 6 2 (.live [4] 4) = 0 := by
  refine node p0123 p3012 (states := [(.live [0, 5] 8), (.live [1, 5] 8), (.live [2, 5] 8), (.live [3, 5] 8), (.live [4, 5] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_5 (join4 p0123p3012q1n7d1m8u1_5 (join4 p0123p3012q1n7d1m8u2_5 (join4 p0123p3012q1n7d1m8u3_5 (join4 p0123p3012q1n7d1m8u4_5 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_6 : value p0123 p3012 1 7 1 (.live [0, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_6 : value p0123 p3012 1 7 1 (.live [1, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_6 : value p0123 p3012 1 7 1 (.live [2, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_6 : value p0123 p3012 1 7 1 (.live [3, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u4_6 : value p0123 p3012 1 7 1 (.live [4, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u5_6 : value p0123 p3012 1 7 1 (.live [5, 6] 8) = 0 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u5 : value p0123 p3012 1 6 2 (.live [5] 4) = 0 := by
  refine node p0123 p3012 (states := [(.live [0, 6] 8), (.live [1, 6] 8), (.live [2, 6] 8), (.live [3, 6] 8), (.live [4, 6] 8), (.live [5, 6] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_6 (join4 p0123p3012q1n7d1m8u1_6 (join4 p0123p3012q1n7d1m8u2_6 (join4 p0123p3012q1n7d1m8u3_6 (join4 p0123p3012q1n7d1m8u4_6 (join4 p0123p3012q1n7d1m8u5_6 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n5d3m2u0_1_2 : value p0123 p3012 1 5 3 (.live [0, 1, 2] 2) = 6 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 2] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n6d2m4u0_1_2 (join4 p0123p3012q1n6d2m4u1 (join4 p0123p3012q1n6d2m4u2 (join4 p0123p3012q1n6d2m4u3 (join4 p0123p3012q1n6d2m4u4 (join4 p0123p3012q1n6d2m4u5 doneSum4))))))
theorem p0123p3012q1n5d3m3u1 : value p0123 p3012 1 5 3 (.live [1] 3) = 336 :=
  forced_value p0123 p3012 1 5 3 3 [1] (by decide +kernel)
theorem p0123p3012q1n5d3m3u2 : value p0123 p3012 1 5 3 (.live [2] 3) = 336 :=
  forced_value p0123 p3012 1 5 3 3 [2] (by decide +kernel)
theorem p0123p3012q1n7d1m8u0_1_5 : value p0123 p3012 1 7 1 (.live [0, 1, 5] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u0_4 : value p0123 p3012 1 6 2 (.live [0, 4] 4) = 3 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 5] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_1_5 (join4 p0123p3012q1n7d1m8u1 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_2_5 : value p0123 p3012 1 7 1 (.live [0, 2, 5] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_2_5 : value p0123 p3012 1 7 1 (.live [1, 2, 5] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u1_4 : value p0123 p3012 1 6 2 (.live [1, 4] 4) = 7 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 5] 8), (.live [1, 2, 5] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_2_5 (join4 p0123p3012q1n7d1m8u1_2_5 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_3_5 : value p0123 p3012 1 7 1 (.live [0, 3, 5] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_3_5 : value p0123 p3012 1 7 1 (.live [1, 3, 5] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_3_5 : value p0123 p3012 1 7 1 (.live [2, 3, 5] 8) = 5 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u2_4 : value p0123 p3012 1 6 2 (.live [2, 4] 4) = 12 := by
  refine node p0123 p3012 (states := [(.live [0, 3, 5] 8), (.live [1, 3, 5] 8), (.live [2, 3, 5] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_3_5 (join4 p0123p3012q1n7d1m8u1_3_5 (join4 p0123p3012q1n7d1m8u2_3_5 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_4_5 : value p0123 p3012 1 7 1 (.live [0, 4, 5] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_4_5 : value p0123 p3012 1 7 1 (.live [1, 4, 5] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_4_5 : value p0123 p3012 1 7 1 (.live [2, 4, 5] 8) = 5 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_4_5 : value p0123 p3012 1 7 1 (.live [3, 4, 5] 8) = 6 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u3_4 : value p0123 p3012 1 6 2 (.live [3, 4] 4) = 18 := by
  refine node p0123 p3012 (states := [(.live [0, 4, 5] 8), (.live [1, 4, 5] 8), (.live [2, 4, 5] 8), (.live [3, 4, 5] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_4_5 (join4 p0123p3012q1n7d1m8u1_4_5 (join4 p0123p3012q1n7d1m8u2_4_5 (join4 p0123p3012q1n7d1m8u3_4_5 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n5d3m2u3 : value p0123 p3012 1 5 3 (.live [3] 2) = 40 := by
  refine node p0123 p3012 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n6d2m4u0_4 (join4 p0123p3012q1n6d2m4u1_4 (join4 p0123p3012q1n6d2m4u2_4 (join4 p0123p3012q1n6d2m4u3_4 (join4 p0123p3012q1n6d2m4u4 (join4 p0123p3012q1n6d2m4u5 doneSum4))))))
theorem p0123p3012q1n7d1m8u0_1_6 : value p0123 p3012 1 7 1 (.live [0, 1, 6] 8) = 2 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u0_5 : value p0123 p3012 1 6 2 (.live [0, 5] 4) = 2 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 6] 8), (.live [1] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_1_6 (join4 p0123p3012q1n7d1m8u1 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_2_6 : value p0123 p3012 1 7 1 (.live [0, 2, 6] 8) = 2 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_2_6 : value p0123 p3012 1 7 1 (.live [1, 2, 6] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u1_5 : value p0123 p3012 1 6 2 (.live [1, 5] 4) = 5 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 6] 8), (.live [1, 2, 6] 8), (.live [2] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_2_6 (join4 p0123p3012q1n7d1m8u1_2_6 (join4 p0123p3012q1n7d1m8u2 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_3_6 : value p0123 p3012 1 7 1 (.live [0, 3, 6] 8) = 2 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_3_6 : value p0123 p3012 1 7 1 (.live [1, 3, 6] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_3_6 : value p0123 p3012 1 7 1 (.live [2, 3, 6] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u2_5 : value p0123 p3012 1 6 2 (.live [2, 5] 4) = 9 := by
  refine node p0123 p3012 (states := [(.live [0, 3, 6] 8), (.live [1, 3, 6] 8), (.live [2, 3, 6] 8), (.live [3] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_3_6 (join4 p0123p3012q1n7d1m8u1_3_6 (join4 p0123p3012q1n7d1m8u2_3_6 (join4 p0123p3012q1n7d1m8u3 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_4_6 : value p0123 p3012 1 7 1 (.live [0, 4, 6] 8) = 2 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_4_6 : value p0123 p3012 1 7 1 (.live [1, 4, 6] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_4_6 : value p0123 p3012 1 7 1 (.live [2, 4, 6] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_4_6 : value p0123 p3012 1 7 1 (.live [3, 4, 6] 8) = 5 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u3_5 : value p0123 p3012 1 6 2 (.live [3, 5] 4) = 14 := by
  refine node p0123 p3012 (states := [(.live [0, 4, 6] 8), (.live [1, 4, 6] 8), (.live [2, 4, 6] 8), (.live [3, 4, 6] 8), (.live [4] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_4_6 (join4 p0123p3012q1n7d1m8u1_4_6 (join4 p0123p3012q1n7d1m8u2_4_6 (join4 p0123p3012q1n7d1m8u3_4_6 (join4 p0123p3012q1n7d1m8u4 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n7d1m8u0_5_6 : value p0123 p3012 1 7 1 (.live [0, 5, 6] 8) = 2 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u1_5_6 : value p0123 p3012 1 7 1 (.live [1, 5, 6] 8) = 3 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u2_5_6 : value p0123 p3012 1 7 1 (.live [2, 5, 6] 8) = 4 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u3_5_6 : value p0123 p3012 1 7 1 (.live [3, 5, 6] 8) = 5 := by
  decide +kernel
theorem p0123p3012q1n7d1m8u4_5_6 : value p0123 p3012 1 7 1 (.live [4, 5, 6] 8) = 6 := by
  decide +kernel
theorem p0123p3012q1n6d2m4u4_5 : value p0123 p3012 1 6 2 (.live [4, 5] 4) = 20 := by
  refine node p0123 p3012 (states := [(.live [0, 5, 6] 8), (.live [1, 5, 6] 8), (.live [2, 5, 6] 8), (.live [3, 5, 6] 8), (.live [4, 5, 6] 8), (.live [5] 8), (.live [6] 8)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n7d1m8u0_5_6 (join4 p0123p3012q1n7d1m8u1_5_6 (join4 p0123p3012q1n7d1m8u2_5_6 (join4 p0123p3012q1n7d1m8u3_5_6 (join4 p0123p3012q1n7d1m8u4_5_6 (join4 p0123p3012q1n7d1m8u5 (join4 p0123p3012q1n7d1m8u6 doneSum4)))))))
theorem p0123p3012q1n5d3m2u4 : value p0123 p3012 1 5 3 (.live [4] 2) = 50 := by
  refine node p0123 p3012 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n6d2m4u0_5 (join4 p0123p3012q1n6d2m4u1_5 (join4 p0123p3012q1n6d2m4u2_5 (join4 p0123p3012q1n6d2m4u3_5 (join4 p0123p3012q1n6d2m4u4_5 (join4 p0123p3012q1n6d2m4u5 doneSum4))))))
theorem p0123p3012q1n4d4m1u0_1_2 : value p0123 p3012 1 4 4 (.live [0, 1, 2] 1) = 768 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 2] 2), (.live [1] 3), (.live [2] 3), (.live [3] 2), (.live [4] 2)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q1n5d3m2u0_1_2 (join4 p0123p3012q1n5d3m3u1 (join4 p0123p3012q1n5d3m3u2 (join4 p0123p3012q1n5d3m2u3 (join4 p0123p3012q1n5d3m2u4 doneSum4)))))
theorem p0123p3012p0123q1r4 : (dpRun 4 p0123 p3012 p0123 4).2 = 768 := by
  exact high_end p0123 p3012 p0123 4 (u := [0, 1, 2]) (by decide) (by decide +kernel) p0123p3012q1n4d4m1u0_1_2
theorem p0123p1023q1n4d3m1u1 : value p0123 p1023 1 4 3 (.live [1] 1) = 210 :=
  forced_value p0123 p1023 1 4 3 1 [1] (by decide +kernel)
theorem p0123p1023p1023q1r3 : (dpRun 4 p0123 p1023 p1023 3).2 = 210 := by
  exact high_end p0123 p1023 p1023 3 (u := [1]) (by decide) (by decide +kernel) p0123p1023q1n4d3m1u1
theorem p0123p3012q0n7d1m14u0_1_2 : value p0123 p3012 0 7 1 (.live [0, 1, 2] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 1, 2] (by decide +kernel)
theorem p0123p3012q0n7d1m14u6 : value p0123 p3012 0 7 1 (.live [6] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [6] (by decide +kernel)
theorem p0123p3012q0n6d2m7u0_1_5 : value p0123 p3012 0 6 2 (.live [0, 1, 5] 7) = 40 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 2] 14), .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_1_2 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n6d2m7u1 : value p0123 p3012 0 6 2 (.live [1] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u2 : value p0123 p3012 0 6 2 (.live [2] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u3 : value p0123 p3012 0 6 2 (.live [3] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u4 : value p0123 p3012 0 6 2 (.live [4] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u5 : value p0123 p3012 0 6 2 (.live [5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n5d3m3u0_4 : value p0123 p3012 0 5 3 (.live [0, 4] 3) = 320 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 5] 7), (.live [1] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n6d2m7u0_1_5 (join4 p0123p3012q0n6d2m7u1 (join4 p0123p3012q0n6d2m7u2 (join4 p0123p3012q0n6d2m7u3 (join4 p0123p3012q0n6d2m7u4 (join4 p0123p3012q0n6d2m7u5 doneSum4))))))
theorem p0123p3012q0n7d1m14u0_1_3 : value p0123 p3012 0 7 1 (.live [0, 1, 3] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 1, 3] (by decide +kernel)
theorem p0123p3012q0n6d2m7u0_2_5 : value p0123 p3012 0 6 2 (.live [0, 2, 5] 7) = 40 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 3] 14), .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_1_3 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_2_3 : value p0123 p3012 0 7 1 (.live [0, 2, 3] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 2, 3] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_2_3 : value p0123 p3012 0 7 1 (.live [1, 2, 3] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 2, 3] (by decide +kernel)
theorem p0123p3012q0n6d2m7u1_2_5 : value p0123 p3012 0 6 2 (.live [1, 2, 5] 7) = 32 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 3] 14), (.live [1, 2, 3] 14), .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_2_3 (join4 p0123p3012q0n7d1m14u1_2_3 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n5d3m3u1_4 : value p0123 p3012 0 5 3 (.live [1, 4] 3) = 296 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 5] 7), (.live [1, 2, 5] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n6d2m7u0_2_5 (join4 p0123p3012q0n6d2m7u1_2_5 (join4 p0123p3012q0n6d2m7u2 (join4 p0123p3012q0n6d2m7u3 (join4 p0123p3012q0n6d2m7u4 (join4 p0123p3012q0n6d2m7u5 doneSum4))))))
theorem p0123p3012q0n7d1m14u0_1_4 : value p0123 p3012 0 7 1 (.live [0, 1, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 1, 4] (by decide +kernel)
theorem p0123p3012q0n6d2m7u0_3_5 : value p0123 p3012 0 6 2 (.live [0, 3, 5] 7) = 40 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 4] 14), .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_1_4 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_2_4 : value p0123 p3012 0 7 1 (.live [0, 2, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 2, 4] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_2_4 : value p0123 p3012 0 7 1 (.live [1, 2, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 2, 4] (by decide +kernel)
theorem p0123p3012q0n6d2m7u1_3_5 : value p0123 p3012 0 6 2 (.live [1, 3, 5] 7) = 32 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 4] 14), (.live [1, 2, 4] 14), .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_2_4 (join4 p0123p3012q0n7d1m14u1_2_4 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_3_4 : value p0123 p3012 0 7 1 (.live [0, 3, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 3, 4] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_3_4 : value p0123 p3012 0 7 1 (.live [1, 3, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 3, 4] (by decide +kernel)
theorem p0123p3012q0n7d1m14u2_3_4 : value p0123 p3012 0 7 1 (.live [2, 3, 4] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [2, 3, 4] (by decide +kernel)
theorem p0123p3012q0n6d2m7u2_3_5 : value p0123 p3012 0 6 2 (.live [2, 3, 5] 7) = 24 := by
  refine node p0123 p3012 (states := [(.live [0, 3, 4] 14), (.live [1, 3, 4] 14), (.live [2, 3, 4] 14), .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_3_4 (join4 p0123p3012q0n7d1m14u1_3_4 (join4 p0123p3012q0n7d1m14u2_3_4 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n5d3m3u2_4 : value p0123 p3012 0 5 3 (.live [2, 4] 3) = 264 := by
  refine node p0123 p3012 (states := [(.live [0, 3, 5] 7), (.live [1, 3, 5] 7), (.live [2, 3, 5] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n6d2m7u0_3_5 (join4 p0123p3012q0n6d2m7u1_3_5 (join4 p0123p3012q0n6d2m7u2_3_5 (join4 p0123p3012q0n6d2m7u3 (join4 p0123p3012q0n6d2m7u4 (join4 p0123p3012q0n6d2m7u5 doneSum4))))))
theorem p0123p3012q0n7d1m14u0_1_5 : value p0123 p3012 0 7 1 (.live [0, 1, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 1, 5] (by decide +kernel)
theorem p0123p3012q0n6d2m7u0_4_5 : value p0123 p3012 0 6 2 (.live [0, 4, 5] 7) = 40 := by
  refine node p0123 p3012 (states := [(.live [0, 1, 5] 14), .full, .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_1_5 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_2_5 : value p0123 p3012 0 7 1 (.live [0, 2, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 2, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_2_5 : value p0123 p3012 0 7 1 (.live [1, 2, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 2, 5] (by decide +kernel)
theorem p0123p3012q0n6d2m7u1_4_5 : value p0123 p3012 0 6 2 (.live [1, 4, 5] 7) = 32 := by
  refine node p0123 p3012 (states := [(.live [0, 2, 5] 14), (.live [1, 2, 5] 14), .full, .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_2_5 (join4 p0123p3012q0n7d1m14u1_2_5 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_3_5 : value p0123 p3012 0 7 1 (.live [0, 3, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 3, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_3_5 : value p0123 p3012 0 7 1 (.live [1, 3, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 3, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u2_3_5 : value p0123 p3012 0 7 1 (.live [2, 3, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [2, 3, 5] (by decide +kernel)
theorem p0123p3012q0n6d2m7u2_4_5 : value p0123 p3012 0 6 2 (.live [2, 4, 5] 7) = 24 := by
  refine node p0123 p3012 (states := [(.live [0, 3, 5] 14), (.live [1, 3, 5] 14), (.live [2, 3, 5] 14), .full, .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_3_5 (join4 p0123p3012q0n7d1m14u1_3_5 (join4 p0123p3012q0n7d1m14u2_3_5 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n7d1m14u0_4_5 : value p0123 p3012 0 7 1 (.live [0, 4, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [0, 4, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u1_4_5 : value p0123 p3012 0 7 1 (.live [1, 4, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [1, 4, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u2_4_5 : value p0123 p3012 0 7 1 (.live [2, 4, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [2, 4, 5] (by decide +kernel)
theorem p0123p3012q0n7d1m14u3_4_5 : value p0123 p3012 0 7 1 (.live [3, 4, 5] 14) = 0 :=
  forced_value p0123 p3012 0 7 1 14 [3, 4, 5] (by decide +kernel)
theorem p0123p3012q0n6d2m7u3_4_5 : value p0123 p3012 0 6 2 (.live [3, 4, 5] 7) = 16 := by
  refine node p0123 p3012 (states := [(.live [0, 4, 5] 14), (.live [1, 4, 5] 14), (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, (.live [6] 14)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n7d1m14u0_4_5 (join4 p0123p3012q0n7d1m14u1_4_5 (join4 p0123p3012q0n7d1m14u2_4_5 (join4 p0123p3012q0n7d1m14u3_4_5 (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 p0123p3012q0n7d1m14u6 doneSum4)))))))
theorem p0123p3012q0n5d3m3u3_4 : value p0123 p3012 0 5 3 (.live [3, 4] 3) = 224 := by
  refine node p0123 p3012 (states := [(.live [0, 4, 5] 7), (.live [1, 4, 5] 7), (.live [2, 4, 5] 7), (.live [3, 4, 5] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n6d2m7u0_4_5 (join4 p0123p3012q0n6d2m7u1_4_5 (join4 p0123p3012q0n6d2m7u2_4_5 (join4 p0123p3012q0n6d2m7u3_4_5 (join4 p0123p3012q0n6d2m7u4 (join4 p0123p3012q0n6d2m7u5 doneSum4))))))
theorem p0123p3012q0n6d2m7u0_5 : value p0123 p3012 0 6 2 (.live [0, 5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u1_5 : value p0123 p3012 0 6 2 (.live [1, 5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u2_5 : value p0123 p3012 0 6 2 (.live [2, 5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u3_5 : value p0123 p3012 0 6 2 (.live [3, 5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n6d2m7u4_5 : value p0123 p3012 0 6 2 (.live [4, 5] 7) = 56 := by
  refine node p0123 p3012 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) (join4 (full p0123 p3012 0 7 1) doneSum4)))))))
theorem p0123p3012q0n5d3m3u4 : value p0123 p3012 0 5 3 (.live [4] 3) = 336 := by
  refine node p0123 p3012 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n6d2m7u0_5 (join4 p0123p3012q0n6d2m7u1_5 (join4 p0123p3012q0n6d2m7u2_5 (join4 p0123p3012q0n6d2m7u3_5 (join4 p0123p3012q0n6d2m7u4_5 (join4 p0123p3012q0n6d2m7u5 doneSum4))))))
theorem p0123p3012q0n4d4m1u3 : value p0123 p3012 0 4 4 (.live [3] 1) = 1440 := by
  refine node p0123 p3012 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p0123p3012q0n5d3m3u0_4 (join4 p0123p3012q0n5d3m3u1_4 (join4 p0123p3012q0n5d3m3u2_4 (join4 p0123p3012q0n5d3m3u3_4 (join4 p0123p3012q0n5d3m3u4 doneSum4)))))
theorem p0123p3012p3012q0r4 : (dpRun 4 p0123 p3012 p3012 4).1 = 1440 := by
  exact low_end p0123 p3012 p3012 4 (u := [3]) (by decide) (by decide +kernel) p0123p3012q0n4d4m1u3
theorem p0123p1023q0n5d2m2u0_1_2 : value p0123 p1023 0 5 2 (.live [0, 1, 2] 2) = 0 :=
  forced_value p0123 p1023 0 5 2 2 [0, 1, 2] (by decide +kernel)
theorem p0123p1023q0n5d2m2u1 : value p0123 p1023 0 5 2 (.live [1] 2) = 0 :=
  forced_value p0123 p1023 0 5 2 2 [1] (by decide +kernel)
theorem p0123p1023q0n6d1m7u0_3 : value p0123 p1023 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u1_3 : value p0123 p1023 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u2_3 : value p0123 p1023 0 6 1 (.live [2, 3] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u3 : value p0123 p1023 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u4 : value p0123 p1023 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u5 : value p0123 p1023 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n5d2m3u2 : value p0123 p1023 0 5 2 (.live [2] 3) = 42 := by
  refine node p0123 p1023 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p1023q0n6d1m7u0_3 (join4 p0123p1023q0n6d1m7u1_3 (join4 p0123p1023q0n6d1m7u2_3 (join4 p0123p1023q0n6d1m7u3 (join4 p0123p1023q0n6d1m7u4 (join4 p0123p1023q0n6d1m7u5 doneSum4))))))
theorem p0123p1023q0n6d1m7u0_4 : value p0123 p1023 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u1_4 : value p0123 p1023 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u2_4 : value p0123 p1023 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u3_4 : value p0123 p1023 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n5d2m3u3 : value p0123 p1023 0 5 2 (.live [3] 3) = 42 := by
  refine node p0123 p1023 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p1023q0n6d1m7u0_4 (join4 p0123p1023q0n6d1m7u1_4 (join4 p0123p1023q0n6d1m7u2_4 (join4 p0123p1023q0n6d1m7u3_4 (join4 p0123p1023q0n6d1m7u4 (join4 p0123p1023q0n6d1m7u5 doneSum4))))))
theorem p0123p1023q0n6d1m7u0_5 : value p0123 p1023 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u1_5 : value p0123 p1023 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u2_5 : value p0123 p1023 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u3_5 : value p0123 p1023 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n6d1m7u4_5 : value p0123 p1023 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p0123p1023q0n5d2m3u4 : value p0123 p1023 0 5 2 (.live [4] 3) = 42 := by
  refine node p0123 p1023 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p1023q0n6d1m7u0_5 (join4 p0123p1023q0n6d1m7u1_5 (join4 p0123p1023q0n6d1m7u2_5 (join4 p0123p1023q0n6d1m7u3_5 (join4 p0123p1023q0n6d1m7u4_5 (join4 p0123p1023q0n6d1m7u5 doneSum4))))))
theorem p0123p1023q0n4d3m1u0_1_2 : value p0123 p1023 0 4 3 (.live [0, 1, 2] 1) = 126 := by
  refine node p0123 p1023 (states := [(.live [0, 1, 2] 2), (.live [1] 2), (.live [2] 3), (.live [3] 3), (.live [4] 3)]) (by decide +kernel) ?_
  exact (join4 p0123p1023q0n5d2m2u0_1_2 (join4 p0123p1023q0n5d2m2u1 (join4 p0123p1023q0n5d2m3u2 (join4 p0123p1023q0n5d2m3u3 (join4 p0123p1023q0n5d2m3u4 doneSum4)))))
theorem p0123p1023p0123q0r3 : (dpRun 4 p0123 p1023 p0123 3).1 = 126 := by
  exact low_end p0123 p1023 p0123 3 (u := [0, 1, 2]) (by decide) (by decide +kernel) p0123p1023q0n4d3m1u0_1_2
theorem beatp0123p1023 :
    (dpRun 4 p0123 p3012 p0123 4).2 * (dpRun 4 p0123 p1023 p1023 3).2 <
    (dpRun 4 p0123 p3012 p3012 4).1 * (dpRun 4 p0123 p1023 p0123 3).1 := by
  exact strict p0123p3012p0123q1r4 p0123p1023p1023q1r3 p0123p3012p3012q0r4 p0123p1023p0123q0r3 (by decide)
theorem p0123p2013q1n4d3m1u2 : value p0123 p2013 1 4 3 (.live [2] 1) = 210 :=
  forced_value p0123 p2013 1 4 3 1 [2] (by decide +kernel)
theorem p0123p2013p2013q1r3 : (dpRun 4 p0123 p2013 p2013 3).2 = 210 := by
  exact high_end p0123 p2013 p2013 3 (u := [2]) (by decide) (by decide +kernel) p0123p2013q1n4d3m1u2
theorem p0123p2013q0n5d2m2u0_1_2 : value p0123 p2013 0 5 2 (.live [0, 1, 2] 2) = 0 :=
  forced_value p0123 p2013 0 5 2 2 [0, 1, 2] (by decide +kernel)
theorem p0123p2013q0n6d1m7u0_2 : value p0123 p2013 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u1_2 : value p0123 p2013 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u2 : value p0123 p2013 0 6 1 (.live [2] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u3 : value p0123 p2013 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u4 : value p0123 p2013 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u5 : value p0123 p2013 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n5d2m3u1 : value p0123 p2013 0 5 2 (.live [1] 3) = 42 := by
  refine node p0123 p2013 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2] 7), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p0123p2013q0n6d1m7u0_2 (join4 p0123p2013q0n6d1m7u1_2 (join4 p0123p2013q0n6d1m7u2 (join4 p0123p2013q0n6d1m7u3 (join4 p0123p2013q0n6d1m7u4 (join4 p0123p2013q0n6d1m7u5 doneSum4))))))
theorem p0123p2013q0n5d2m2u2 : value p0123 p2013 0 5 2 (.live [2] 2) = 0 :=
  forced_value p0123 p2013 0 5 2 2 [2] (by decide +kernel)
theorem p0123p2013q0n6d1m7u0_4 : value p0123 p2013 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p0123p2013q0n6d1m7u1_4 : value p0123 p2013 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
end Races.Cert
