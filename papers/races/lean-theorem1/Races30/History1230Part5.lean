import Races30.History1230Part4
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p1023q0n6d4m7u3_1 : value p1230 p1023 0 6 4 (.live [3, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u4_1 : value p1230 p1023 0 6 4 (.live [4, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u5_1 : value p1230 p1023 0 6 4 (.live [5, 1] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n5d5m3u1_2_0 : value p1230 p1023 0 5 5 (.live [1, 2, 0] 3) = 23760 := by
  refine node p1230 p1023 (states := [(.live [0, 2, 3] 7), (.live [1, 2, 3] 6), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n6d4m7u0_2_3 (join4 p1230p1023q0n6d4m6u1_2_3 (join4 p1230p1023q0n6d4m7u2_1 (join4 p1230p1023q0n6d4m7u3_1 (join4 p1230p1023q0n6d4m7u4_1 (join4 p1230p1023q0n6d4m7u5_1 doneSum4))))))
theorem p1230p1023q0n6d4m7u0_3 : value p1230 p1023 0 6 4 (.live [0, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u1_3 : value p1230 p1023 0 6 4 (.live [1, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_3_4 : value p1230 p1023 0 7 3 (.live [2, 3, 4] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 3, 4] (by decide +kernel)
theorem p1230p1023q0n6d4m7u2_3_1 : value p1230 p1023 0 6 4 (.live [2, 3, 1] 7) = 4320 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 3, 4] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_3_4 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u3_2 : value p1230 p1023 0 6 4 (.live [3, 2] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u4_2 : value p1230 p1023 0 6 4 (.live [4, 2] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u5_2 : value p1230 p1023 0 6 4 (.live [5, 2] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n5d5m3u2_1 : value p1230 p1023 0 5 5 (.live [2, 1] 3) = 29520 := by
  refine node p1230 p1023 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n6d4m7u0_3 (join4 p1230p1023q0n6d4m7u1_3 (join4 p1230p1023q0n6d4m7u2_3_1 (join4 p1230p1023q0n6d4m7u3_2 (join4 p1230p1023q0n6d4m7u4_2 (join4 p1230p1023q0n6d4m7u5_2 doneSum4))))))
theorem p1230p1023q0n6d4m7u0_4 : value p1230 p1023 0 6 4 (.live [0, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u1_4 : value p1230 p1023 0 6 4 (.live [1, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_3_5 : value p1230 p1023 0 7 3 (.live [2, 3, 5] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 3, 5] (by decide +kernel)
theorem p1230p1023q0n6d4m7u2_4_1 : value p1230 p1023 0 6 4 (.live [2, 4, 1] 7) = 4320 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 3, 5] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_3_5 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_4_5 : value p1230 p1023 0 7 3 (.live [2, 4, 5] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 4, 5] (by decide +kernel)
theorem p1230p1023q0n7d3m14u3_4_5 : value p1230 p1023 0 7 3 (.live [3, 4, 5] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [3, 4, 5] (by decide +kernel)
theorem p1230p1023q0n6d4m7u3_4_1 : value p1230 p1023 0 6 4 (.live [3, 4, 1] 7) = 3600 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 4, 5] 14), (.live [3, 4, 5] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_4_5 (join4 p1230p1023q0n7d3m14u3_4_5 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u4_3 : value p1230 p1023 0 6 4 (.live [4, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u5_3 : value p1230 p1023 0 6 4 (.live [5, 3] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n5d5m3u3_1 : value p1230 p1023 0 5 5 (.live [3, 1] 3) = 28080 := by
  refine node p1230 p1023 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n6d4m7u0_4 (join4 p1230p1023q0n6d4m7u1_4 (join4 p1230p1023q0n6d4m7u2_4_1 (join4 p1230p1023q0n6d4m7u3_4_1 (join4 p1230p1023q0n6d4m7u4_3 (join4 p1230p1023q0n6d4m7u5_3 doneSum4))))))
theorem p1230p1023q0n6d4m7u0_5 : value p1230 p1023 0 6 4 (.live [0, 5] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u1_5 : value p1230 p1023 0 6 4 (.live [1, 5] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_3_6 : value p1230 p1023 0 7 3 (.live [2, 3, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 3, 6] (by decide +kernel)
theorem p1230p1023q0n6d4m7u2_5_1 : value p1230 p1023 0 6 4 (.live [2, 5, 1] 7) = 4320 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_3_6 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_4_6 : value p1230 p1023 0 7 3 (.live [2, 4, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 4, 6] (by decide +kernel)
theorem p1230p1023q0n7d3m14u3_4_6 : value p1230 p1023 0 7 3 (.live [3, 4, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [3, 4, 6] (by decide +kernel)
theorem p1230p1023q0n6d4m7u3_5_1 : value p1230 p1023 0 6 4 (.live [3, 5, 1] 7) = 3600 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_4_6 (join4 p1230p1023q0n7d3m14u3_4_6 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n7d3m14u2_5_6 : value p1230 p1023 0 7 3 (.live [2, 5, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [2, 5, 6] (by decide +kernel)
theorem p1230p1023q0n7d3m14u3_5_6 : value p1230 p1023 0 7 3 (.live [3, 5, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [3, 5, 6] (by decide +kernel)
theorem p1230p1023q0n7d3m14u4_5_6 : value p1230 p1023 0 7 3 (.live [4, 5, 6] 14) = 0 :=
  forced_value p1230 p1023 0 7 3 14 [4, 5, 6] (by decide +kernel)
theorem p1230p1023q0n6d4m7u4_5_1 : value p1230 p1023 0 6 4 (.live [4, 5, 1] 7) = 2880 := by
  refine node p1230 p1023 (states := [.full, .full, (.live [2, 5, 6] 14), (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 p1230p1023q0n7d3m14u2_5_6 (join4 p1230p1023q0n7d3m14u3_5_6 (join4 p1230p1023q0n7d3m14u4_5_6 (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n6d4m7u5_4 : value p1230 p1023 0 6 4 (.live [5, 4] 7) = 5040 := by
  refine node p1230 p1023 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) (join4 (full p1230 p1023 0 7 3) doneSum4)))))))
theorem p1230p1023q0n5d5m3u4_1 : value p1230 p1023 0 5 5 (.live [4, 1] 3) = 25920 := by
  refine node p1230 p1023 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n6d4m7u0_5 (join4 p1230p1023q0n6d4m7u1_5 (join4 p1230p1023q0n6d4m7u2_5_1 (join4 p1230p1023q0n6d4m7u3_5_1 (join4 p1230p1023q0n6d4m7u4_5_1 (join4 p1230p1023q0n6d4m7u5_4 doneSum4))))))
theorem p1230p1023q0n4d6m1u1_0 : value p1230 p1023 0 4 6 (.live [1, 0] 1) = 136800 := by
  refine node p1230 p1023 (states := [(.live [0, 2] 3), (.live [1, 2, 0] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p1023q0n5d5m3u0_2 (join4 p1230p1023q0n5d5m3u1_2_0 (join4 p1230p1023q0n5d5m3u2_1 (join4 p1230p1023q0n5d5m3u3_1 (join4 p1230p1023q0n5d5m3u4_1 doneSum4)))))
theorem p1230p1023p1023q0r6 : (dpRun 4 p1230 p1023 p1023 6).1 = 136800 := by
  exact low_end p1230 p1023 p1023 6 (u := [1, 0]) (by decide) (by decide +kernel) p1230p1023q0n4d6m1u1_0
theorem p1230p0123q0n9d2m2u0_1_2 : value p1230 p0123 0 9 2 (.live [0, 1, 2] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 1, 2] (by decide +kernel)
theorem p1230p0123q0n10d1m7u0_2 : value p1230 p0123 0 10 1 (.live [0, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_2_0 : value p1230 p0123 0 10 1 (.live [1, 2, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_1 : value p1230 p0123 0 10 1 (.live [2, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_1 : value p1230 p0123 0 10 1 (.live [3, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_1 : value p1230 p0123 0 10 1 (.live [4, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_1 : value p1230 p0123 0 10 1 (.live [5, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_1 : value p1230 p0123 0 10 1 (.live [6, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_1 : value p1230 p0123 0 10 1 (.live [7, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_1 : value p1230 p0123 0 10 1 (.live [8, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_1 : value p1230 p0123 0 10 1 (.live [9, 1] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u1_0 : value p1230 p0123 0 9 2 (.live [1, 0] 3) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 2] 7), (.live [1, 2, 0] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7), (.live [6, 1] 7), (.live [7, 1] 7), (.live [8, 1] 7), (.live [9, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_2 (join4 p1230p0123q0n10d1m7u1_2_0 (join4 p1230p0123q0n10d1m7u2_1 (join4 p1230p0123q0n10d1m7u3_1 (join4 p1230p0123q0n10d1m7u4_1 (join4 p1230p0123q0n10d1m7u5_1 (join4 p1230p0123q0n10d1m7u6_1 (join4 p1230p0123q0n10d1m7u7_1 (join4 p1230p0123q0n10d1m7u8_1 (join4 p1230p0123q0n10d1m7u9_1 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_3 : value p1230 p0123 0 10 1 (.live [0, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_3_0 : value p1230 p0123 0 10 1 (.live [1, 3, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_3_0 : value p1230 p0123 0 10 1 (.live [2, 3, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_2 : value p1230 p0123 0 10 1 (.live [3, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_2 : value p1230 p0123 0 10 1 (.live [4, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_2 : value p1230 p0123 0 10 1 (.live [5, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_2 : value p1230 p0123 0 10 1 (.live [6, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_2 : value p1230 p0123 0 10 1 (.live [7, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_2 : value p1230 p0123 0 10 1 (.live [8, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_2 : value p1230 p0123 0 10 1 (.live [9, 2] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u2_0 : value p1230 p0123 0 9 2 (.live [2, 0] 3) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3, 0] 7), (.live [2, 3, 0] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3 (join4 p1230p0123q0n10d1m7u1_3_0 (join4 p1230p0123q0n10d1m7u2_3_0 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_4 : value p1230 p0123 0 10 1 (.live [0, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_4_0 : value p1230 p0123 0 10 1 (.live [1, 4, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_4_0 : value p1230 p0123 0 10 1 (.live [2, 4, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_4_0 : value p1230 p0123 0 10 1 (.live [3, 4, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_3 : value p1230 p0123 0 10 1 (.live [4, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_3 : value p1230 p0123 0 10 1 (.live [5, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_3 : value p1230 p0123 0 10 1 (.live [6, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_3 : value p1230 p0123 0 10 1 (.live [7, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_3 : value p1230 p0123 0 10 1 (.live [8, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_3 : value p1230 p0123 0 10 1 (.live [9, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u3_0 : value p1230 p0123 0 9 2 (.live [3, 0] 3) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4 (join4 p1230p0123q0n10d1m7u1_4_0 (join4 p1230p0123q0n10d1m7u2_4_0 (join4 p1230p0123q0n10d1m7u3_4_0 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_5 : value p1230 p0123 0 10 1 (.live [0, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_5_0 : value p1230 p0123 0 10 1 (.live [1, 5, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_5_0 : value p1230 p0123 0 10 1 (.live [2, 5, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_5_0 : value p1230 p0123 0 10 1 (.live [3, 5, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_5_0 : value p1230 p0123 0 10 1 (.live [4, 5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_4 : value p1230 p0123 0 10 1 (.live [5, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_4 : value p1230 p0123 0 10 1 (.live [6, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_4 : value p1230 p0123 0 10 1 (.live [7, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_4 : value p1230 p0123 0 10 1 (.live [8, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_4 : value p1230 p0123 0 10 1 (.live [9, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u4_0 : value p1230 p0123 0 9 2 (.live [4, 0] 3) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5_0 (join4 p1230p0123q0n10d1m7u2_5_0 (join4 p1230p0123q0n10d1m7u3_5_0 (join4 p1230p0123q0n10d1m7u4_5_0 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_6 : value p1230 p0123 0 10 1 (.live [0, 6] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_6_0 : value p1230 p0123 0 10 1 (.live [1, 6, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_6_0 : value p1230 p0123 0 10 1 (.live [2, 6, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_6_0 : value p1230 p0123 0 10 1 (.live [3, 6, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_6_0 : value p1230 p0123 0 10 1 (.live [4, 6, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_6_0 : value p1230 p0123 0 10 1 (.live [5, 6, 0] 7) = 6 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_5 : value p1230 p0123 0 10 1 (.live [6, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_5 : value p1230 p0123 0 10 1 (.live [7, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_5 : value p1230 p0123 0 10 1 (.live [8, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_5 : value p1230 p0123 0 10 1 (.live [9, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u5_0 : value p1230 p0123 0 9 2 (.live [5, 0] 3) = 95 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6, 0] 7), (.live [2, 6, 0] 7), (.live [3, 6, 0] 7), (.live [4, 6, 0] 7), (.live [5, 6, 0] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6_0 (join4 p1230p0123q0n10d1m7u2_6_0 (join4 p1230p0123q0n10d1m7u3_6_0 (join4 p1230p0123q0n10d1m7u4_6_0 (join4 p1230p0123q0n10d1m7u5_6_0 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_7 : value p1230 p0123 0 10 1 (.live [0, 7] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_7_0 : value p1230 p0123 0 10 1 (.live [1, 7, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_7_0 : value p1230 p0123 0 10 1 (.live [2, 7, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_7_0 : value p1230 p0123 0 10 1 (.live [3, 7, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_7_0 : value p1230 p0123 0 10 1 (.live [4, 7, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_7_0 : value p1230 p0123 0 10 1 (.live [5, 7, 0] 7) = 6 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_7_0 : value p1230 p0123 0 10 1 (.live [6, 7, 0] 7) = 5 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_6 : value p1230 p0123 0 10 1 (.live [7, 6] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_6 : value p1230 p0123 0 10 1 (.live [8, 6] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_6 : value p1230 p0123 0 10 1 (.live [9, 6] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u6_0 : value p1230 p0123 0 9 2 (.live [6, 0] 3) = 89 := by
  refine node p1230 p0123 (states := [(.live [0, 7] 7), (.live [1, 7, 0] 7), (.live [2, 7, 0] 7), (.live [3, 7, 0] 7), (.live [4, 7, 0] 7), (.live [5, 7, 0] 7), (.live [6, 7, 0] 7), (.live [7, 6] 7), (.live [8, 6] 7), (.live [9, 6] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_7 (join4 p1230p0123q0n10d1m7u1_7_0 (join4 p1230p0123q0n10d1m7u2_7_0 (join4 p1230p0123q0n10d1m7u3_7_0 (join4 p1230p0123q0n10d1m7u4_7_0 (join4 p1230p0123q0n10d1m7u5_7_0 (join4 p1230p0123q0n10d1m7u6_7_0 (join4 p1230p0123q0n10d1m7u7_6 (join4 p1230p0123q0n10d1m7u8_6 (join4 p1230p0123q0n10d1m7u9_6 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_8 : value p1230 p0123 0 10 1 (.live [0, 8] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_8_0 : value p1230 p0123 0 10 1 (.live [1, 8, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_8_0 : value p1230 p0123 0 10 1 (.live [2, 8, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_8_0 : value p1230 p0123 0 10 1 (.live [3, 8, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_8_0 : value p1230 p0123 0 10 1 (.live [4, 8, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_8_0 : value p1230 p0123 0 10 1 (.live [5, 8, 0] 7) = 6 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_8_0 : value p1230 p0123 0 10 1 (.live [6, 8, 0] 7) = 5 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_8_0 : value p1230 p0123 0 10 1 (.live [7, 8, 0] 7) = 4 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_7 : value p1230 p0123 0 10 1 (.live [8, 7] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_7 : value p1230 p0123 0 10 1 (.live [9, 7] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u7_0 : value p1230 p0123 0 9 2 (.live [7, 0] 3) = 82 := by
  refine node p1230 p0123 (states := [(.live [0, 8] 7), (.live [1, 8, 0] 7), (.live [2, 8, 0] 7), (.live [3, 8, 0] 7), (.live [4, 8, 0] 7), (.live [5, 8, 0] 7), (.live [6, 8, 0] 7), (.live [7, 8, 0] 7), (.live [8, 7] 7), (.live [9, 7] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_8 (join4 p1230p0123q0n10d1m7u1_8_0 (join4 p1230p0123q0n10d1m7u2_8_0 (join4 p1230p0123q0n10d1m7u3_8_0 (join4 p1230p0123q0n10d1m7u4_8_0 (join4 p1230p0123q0n10d1m7u5_8_0 (join4 p1230p0123q0n10d1m7u6_8_0 (join4 p1230p0123q0n10d1m7u7_8_0 (join4 p1230p0123q0n10d1m7u8_7 (join4 p1230p0123q0n10d1m7u9_7 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u0_9 : value p1230 p0123 0 10 1 (.live [0, 9] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u1_9_0 : value p1230 p0123 0 10 1 (.live [1, 9, 0] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_9_0 : value p1230 p0123 0 10 1 (.live [2, 9, 0] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_9_0 : value p1230 p0123 0 10 1 (.live [3, 9, 0] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_9_0 : value p1230 p0123 0 10 1 (.live [4, 9, 0] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_9_0 : value p1230 p0123 0 10 1 (.live [5, 9, 0] 7) = 6 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u6_9_0 : value p1230 p0123 0 10 1 (.live [6, 9, 0] 7) = 5 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u7_9_0 : value p1230 p0123 0 10 1 (.live [7, 9, 0] 7) = 4 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u8_9_0 : value p1230 p0123 0 10 1 (.live [8, 9, 0] 7) = 3 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u9_8 : value p1230 p0123 0 10 1 (.live [9, 8] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u8_0 : value p1230 p0123 0 9 2 (.live [8, 0] 3) = 74 := by
  refine node p1230 p0123 (states := [(.live [0, 9] 7), (.live [1, 9, 0] 7), (.live [2, 9, 0] 7), (.live [3, 9, 0] 7), (.live [4, 9, 0] 7), (.live [5, 9, 0] 7), (.live [6, 9, 0] 7), (.live [7, 9, 0] 7), (.live [8, 9, 0] 7), (.live [9, 8] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_9 (join4 p1230p0123q0n10d1m7u1_9_0 (join4 p1230p0123q0n10d1m7u2_9_0 (join4 p1230p0123q0n10d1m7u3_9_0 (join4 p1230p0123q0n10d1m7u4_9_0 (join4 p1230p0123q0n10d1m7u5_9_0 (join4 p1230p0123q0n10d1m7u6_9_0 (join4 p1230p0123q0n10d1m7u7_9_0 (join4 p1230p0123q0n10d1m7u8_9_0 (join4 p1230p0123q0n10d1m7u9_8 doneSum4))))))))))
theorem p1230p0123q0n8d3m1u0_1_2 : value p1230 p0123 0 8 3 (.live [0, 1, 2] 1) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3), (.live [4, 0] 3), (.live [5, 0] 3), (.live [6, 0] 3), (.live [7, 0] 3), (.live [8, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n9d2m2u0_1_2 (join4 p1230p0123q0n9d2m3u1_0 (join4 p1230p0123q0n9d2m3u2_0 (join4 p1230p0123q0n9d2m3u3_0 (join4 p1230p0123q0n9d2m3u4_0 (join4 p1230p0123q0n9d2m3u5_0 (join4 p1230p0123q0n9d2m3u6_0 (join4 p1230p0123q0n9d2m3u7_0 (join4 p1230p0123q0n9d2m3u8_0 doneSum4)))))))))
theorem p1230p0123q0n7d4m8u0_1_2 : value p1230 p0123 0 7 4 (.live [0, 1, 2] 8) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 1), .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n8d3m1u0_1_2 (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u1_0 : value p1230 p0123 0 7 4 (.live [1, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u2_0 : value p1230 p0123 0 7 4 (.live [2, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u3_0 : value p1230 p0123 0 7 4 (.live [3, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u4_0 : value p1230 p0123 0 7 4 (.live [4, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u5_0 : value p1230 p0123 0 7 4 (.live [5, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n7d4m8u6_0 : value p1230 p0123 0 7 4 (.live [6, 0] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n6d5m4u0_1_3 : value p1230 p0123 0 6 5 (.live [0, 1, 3] 4) = 760 := by
  refine node p1230 p0123 (states := [(.live [0, 1, 2] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n7d4m8u0_1_2 (join4 p1230p0123q0n7d4m8u1_0 (join4 p1230p0123q0n7d4m8u2_0 (join4 p1230p0123q0n7d4m8u3_0 (join4 p1230p0123q0n7d4m8u4_0 (join4 p1230p0123q0n7d4m8u5_0 (join4 p1230p0123q0n7d4m8u6_0 doneSum4)))))))
theorem p1230p0123q0n7d4m8u0_2 : value p1230 p0123 0 7 4 (.live [0, 2] 8) = 0 := by
  refine node p1230 p0123 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) (join4 (dead p1230 p0123 0 8 3) doneSum4))))))))
theorem p1230p0123q0n9d2m2u0_2_3 : value p1230 p0123 0 9 2 (.live [0, 2, 3] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [0, 2, 3] (by decide +kernel)
theorem p1230p0123q0n9d2m2u1_2_3 : value p1230 p0123 0 9 2 (.live [1, 2, 3] 2) = 0 :=
  forced_value p1230 p0123 0 9 2 2 [1, 2, 3] (by decide +kernel)
theorem p1230p0123q0n10d1m7u1_3 : value p1230 p0123 0 10 1 (.live [1, 3] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_3_1 : value p1230 p0123 0 10 1 (.live [2, 3, 1] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u2_1 : value p1230 p0123 0 9 2 (.live [2, 1] 3) = 109 := by
  refine node p1230 p0123 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7), (.live [6, 2] 7), (.live [7, 2] 7), (.live [8, 2] 7), (.live [9, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_3 (join4 p1230p0123q0n10d1m7u1_3 (join4 p1230p0123q0n10d1m7u2_3_1 (join4 p1230p0123q0n10d1m7u3_2 (join4 p1230p0123q0n10d1m7u4_2 (join4 p1230p0123q0n10d1m7u5_2 (join4 p1230p0123q0n10d1m7u6_2 (join4 p1230p0123q0n10d1m7u7_2 (join4 p1230p0123q0n10d1m7u8_2 (join4 p1230p0123q0n10d1m7u9_2 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u1_4 : value p1230 p0123 0 10 1 (.live [1, 4] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_4_1 : value p1230 p0123 0 10 1 (.live [2, 4, 1] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_4_1 : value p1230 p0123 0 10 1 (.live [3, 4, 1] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u3_1 : value p1230 p0123 0 9 2 (.live [3, 1] 3) = 107 := by
  refine node p1230 p0123 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7), (.live [6, 3] 7), (.live [7, 3] 7), (.live [8, 3] 7), (.live [9, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_4 (join4 p1230p0123q0n10d1m7u1_4 (join4 p1230p0123q0n10d1m7u2_4_1 (join4 p1230p0123q0n10d1m7u3_4_1 (join4 p1230p0123q0n10d1m7u4_3 (join4 p1230p0123q0n10d1m7u5_3 (join4 p1230p0123q0n10d1m7u6_3 (join4 p1230p0123q0n10d1m7u7_3 (join4 p1230p0123q0n10d1m7u8_3 (join4 p1230p0123q0n10d1m7u9_3 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u1_5 : value p1230 p0123 0 10 1 (.live [1, 5] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_5_1 : value p1230 p0123 0 10 1 (.live [2, 5, 1] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_5_1 : value p1230 p0123 0 10 1 (.live [3, 5, 1] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_5_1 : value p1230 p0123 0 10 1 (.live [4, 5, 1] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u4_1 : value p1230 p0123 0 9 2 (.live [4, 1] 3) = 104 := by
  refine node p1230 p0123 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7), (.live [6, 4] 7), (.live [7, 4] 7), (.live [8, 4] 7), (.live [9, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_5 (join4 p1230p0123q0n10d1m7u1_5 (join4 p1230p0123q0n10d1m7u2_5_1 (join4 p1230p0123q0n10d1m7u3_5_1 (join4 p1230p0123q0n10d1m7u4_5_1 (join4 p1230p0123q0n10d1m7u5_4 (join4 p1230p0123q0n10d1m7u6_4 (join4 p1230p0123q0n10d1m7u7_4 (join4 p1230p0123q0n10d1m7u8_4 (join4 p1230p0123q0n10d1m7u9_4 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u1_6 : value p1230 p0123 0 10 1 (.live [1, 6] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_6_1 : value p1230 p0123 0 10 1 (.live [2, 6, 1] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_6_1 : value p1230 p0123 0 10 1 (.live [3, 6, 1] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_6_1 : value p1230 p0123 0 10 1 (.live [4, 6, 1] 7) = 8 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u5_6_1 : value p1230 p0123 0 10 1 (.live [5, 6, 1] 7) = 7 := by
  decide +kernel
theorem p1230p0123q0n9d2m3u5_1 : value p1230 p0123 0 9 2 (.live [5, 1] 3) = 100 := by
  refine node p1230 p0123 (states := [(.live [0, 6] 7), (.live [1, 6] 7), (.live [2, 6, 1] 7), (.live [3, 6, 1] 7), (.live [4, 6, 1] 7), (.live [5, 6, 1] 7), (.live [6, 5] 7), (.live [7, 5] 7), (.live [8, 5] 7), (.live [9, 5] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p0123q0n10d1m7u0_6 (join4 p1230p0123q0n10d1m7u1_6 (join4 p1230p0123q0n10d1m7u2_6_1 (join4 p1230p0123q0n10d1m7u3_6_1 (join4 p1230p0123q0n10d1m7u4_6_1 (join4 p1230p0123q0n10d1m7u5_6_1 (join4 p1230p0123q0n10d1m7u6_5 (join4 p1230p0123q0n10d1m7u7_5 (join4 p1230p0123q0n10d1m7u8_5 (join4 p1230p0123q0n10d1m7u9_5 doneSum4))))))))))
theorem p1230p0123q0n10d1m7u1_7 : value p1230 p0123 0 10 1 (.live [1, 7] 7) = 11 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u2_7_1 : value p1230 p0123 0 10 1 (.live [2, 7, 1] 7) = 10 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u3_7_1 : value p1230 p0123 0 10 1 (.live [3, 7, 1] 7) = 9 := by
  decide +kernel
theorem p1230p0123q0n10d1m7u4_7_1 : value p1230 p0123 0 10 1 (.live [4, 7, 1] 7) = 8 := by
  decide +kernel
end Races.Cert
