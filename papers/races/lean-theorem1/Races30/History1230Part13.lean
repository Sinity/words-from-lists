import Races30.History1230Part12
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1230p2013q0n5d5m2u3_1 : value p1230 p2013 0 5 5 (.live [3, 1] 2) = 0 :=
  forced_value p1230 p2013 0 5 5 2 [3, 1] (by decide +kernel)
theorem p1230p2013q0n6d4m7u0_5 : value p1230 p2013 0 6 4 (.live [0, 5] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u1_5 : value p1230 p2013 0 6 4 (.live [1, 5] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n7d3m14u2_3_6 : value p1230 p2013 0 7 3 (.live [2, 3, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [2, 3, 6] (by decide +kernel)
theorem p1230p2013q0n6d4m7u2_5_1 : value p1230 p2013 0 6 4 (.live [2, 5, 1] 7) = 4320 := by
  refine node p1230 p2013 (states := [.full, .full, (.live [2, 3, 6] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u2_3_6 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n7d3m14u2_4_6 : value p1230 p2013 0 7 3 (.live [2, 4, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [2, 4, 6] (by decide +kernel)
theorem p1230p2013q0n7d3m14u3_4_6 : value p1230 p2013 0 7 3 (.live [3, 4, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [3, 4, 6] (by decide +kernel)
theorem p1230p2013q0n6d4m7u3_5_1 : value p1230 p2013 0 6 4 (.live [3, 5, 1] 7) = 3600 := by
  refine node p1230 p2013 (states := [.full, .full, (.live [2, 4, 6] 14), (.live [3, 4, 6] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u2_4_6 (join4 p1230p2013q0n7d3m14u3_4_6 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n7d3m14u2_5_6 : value p1230 p2013 0 7 3 (.live [2, 5, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [2, 5, 6] (by decide +kernel)
theorem p1230p2013q0n7d3m14u3_5_6 : value p1230 p2013 0 7 3 (.live [3, 5, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [3, 5, 6] (by decide +kernel)
theorem p1230p2013q0n7d3m14u4_5_6 : value p1230 p2013 0 7 3 (.live [4, 5, 6] 14) = 0 :=
  forced_value p1230 p2013 0 7 3 14 [4, 5, 6] (by decide +kernel)
theorem p1230p2013q0n6d4m7u4_5_1 : value p1230 p2013 0 6 4 (.live [4, 5, 1] 7) = 2880 := by
  refine node p1230 p2013 (states := [.full, .full, (.live [2, 5, 6] 14), (.live [3, 5, 6] 14), (.live [4, 5, 6] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 p1230p2013q0n7d3m14u2_5_6 (join4 p1230p2013q0n7d3m14u3_5_6 (join4 p1230p2013q0n7d3m14u4_5_6 (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n6d4m7u5_4 : value p1230 p2013 0 6 4 (.live [5, 4] 7) = 5040 := by
  refine node p1230 p2013 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) (join4 (full p1230 p2013 0 7 3) doneSum4)))))))
theorem p1230p2013q0n5d5m3u4_1 : value p1230 p2013 0 5 5 (.live [4, 1] 3) = 25920 := by
  refine node p1230 p2013 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q0n6d4m7u0_5 (join4 p1230p2013q0n6d4m7u1_5 (join4 p1230p2013q0n6d4m7u2_5_1 (join4 p1230p2013q0n6d4m7u3_5_1 (join4 p1230p2013q0n6d4m7u4_5_1 (join4 p1230p2013q0n6d4m7u5_4 doneSum4))))))
theorem p1230p2013q0n4d6m1u1_2_3 : value p1230 p2013 0 4 6 (.live [1, 2, 3] 1) = 102960 := by
  refine node p1230 p2013 (states := [(.live [0, 2, 3] 3), (.live [1, 2, 3] 3), (.live [2, 1] 3), (.live [3, 1] 2), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p2013q0n5d5m3u0_2_3 (join4 p1230p2013q0n5d5m3u1_2_3 (join4 p1230p2013q0n5d5m3u2_1 (join4 p1230p2013q0n5d5m2u3_1 (join4 p1230p2013q0n5d5m3u4_1 doneSum4)))))
theorem p1230p2013p1230q0r6 : (dpRun 4 p1230 p2013 p1230 6).1 = 102960 := by
  exact low_end p1230 p2013 p1230 6 (u := [1, 2, 3]) (by decide) (by decide +kernel) p1230p2013q0n4d6m1u1_2_3
theorem beatp1230p2013 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p2013 p2013 6).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p2013 p1230 6).1 := by
  exact strict p1230p1023p1230q1r6 p1230p2013p2013q1r6 p1230p1023p1023q0r6 p1230p2013p1230q0r6 (by decide)
theorem p1230p2031q1n4d3m1u2_0 : value p1230 p2031 1 4 3 (.live [2, 0] 1) = 210 :=
  forced_value p1230 p2031 1 4 3 1 [2, 0] (by decide +kernel)
theorem p1230p2031p2031q1r3 : (dpRun 4 p1230 p2031 p2031 3).2 = 210 := by
  exact high_end p1230 p2031 p2031 3 (u := [2, 0]) (by decide) (by decide +kernel) p1230p2031q1n4d3m1u2_0
theorem p1230p2031q0n6d1m7u0 : value p1230 p2031 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u1_0 : value p1230 p2031 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u2_0 : value p1230 p2031 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u3_0 : value p1230 p2031 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u4_0 : value p1230 p2031 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u5_0 : value p1230 p2031 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n5d2m3u0 : value p1230 p2031 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p2031 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n6d1m7u0 (join4 p1230p2031q0n6d1m7u1_0 (join4 p1230p2031q0n6d1m7u2_0 (join4 p1230p2031q0n6d1m7u3_0 (join4 p1230p2031q0n6d1m7u4_0 (join4 p1230p2031q0n6d1m7u5_0 doneSum4))))))
theorem p1230p2031q0n6d1m7u1 : value p1230 p2031 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u2_1 : value p1230 p2031 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u3_1 : value p1230 p2031 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u4_1 : value p1230 p2031 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u5_1 : value p1230 p2031 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n5d2m3u1 : value p1230 p2031 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p2031 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n6d1m7u0 (join4 p1230p2031q0n6d1m7u1 (join4 p1230p2031q0n6d1m7u2_1 (join4 p1230p2031q0n6d1m7u3_1 (join4 p1230p2031q0n6d1m7u4_1 (join4 p1230p2031q0n6d1m7u5_1 doneSum4))))))
theorem p1230p2031q0n6d1m7u0_3_2 : value p1230 p2031 0 6 1 (.live [0, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u1_3_2 : value p1230 p2031 0 6 1 (.live [1, 3, 2] 7) = 6 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u2_3_1 : value p1230 p2031 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u3_2 : value p1230 p2031 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u4_2 : value p1230 p2031 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u5_2 : value p1230 p2031 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n5d2m3u2_1 : value p1230 p2031 0 5 2 (.live [2, 1] 3) = 39 := by
  refine node p1230 p2031 (states := [(.live [0, 3, 2] 7), (.live [1, 3, 2] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n6d1m7u0_3_2 (join4 p1230p2031q0n6d1m7u1_3_2 (join4 p1230p2031q0n6d1m7u2_3_1 (join4 p1230p2031q0n6d1m7u3_2 (join4 p1230p2031q0n6d1m7u4_2 (join4 p1230p2031q0n6d1m7u5_2 doneSum4))))))
theorem p1230p2031q0n6d1m7u0_4_2 : value p1230 p2031 0 6 1 (.live [0, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u1_4_2 : value p1230 p2031 0 6 1 (.live [1, 4, 2] 7) = 5 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u2_4_1 : value p1230 p2031 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u3_4_1 : value p1230 p2031 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u4_3 : value p1230 p2031 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u5_3 : value p1230 p2031 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n5d2m3u3_1 : value p1230 p2031 0 5 2 (.live [3, 1] 3) = 35 := by
  refine node p1230 p2031 (states := [(.live [0, 4, 2] 7), (.live [1, 4, 2] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n6d1m7u0_4_2 (join4 p1230p2031q0n6d1m7u1_4_2 (join4 p1230p2031q0n6d1m7u2_4_1 (join4 p1230p2031q0n6d1m7u3_4_1 (join4 p1230p2031q0n6d1m7u4_3 (join4 p1230p2031q0n6d1m7u5_3 doneSum4))))))
theorem p1230p2031q0n6d1m7u0_5_2 : value p1230 p2031 0 6 1 (.live [0, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u1_5_2 : value p1230 p2031 0 6 1 (.live [1, 5, 2] 7) = 4 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u2_5_1 : value p1230 p2031 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u3_5_1 : value p1230 p2031 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u4_5_1 : value p1230 p2031 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p2031q0n6d1m7u5_4 : value p1230 p2031 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p2031q0n5d2m3u4_1 : value p1230 p2031 0 5 2 (.live [4, 1] 3) = 30 := by
  refine node p1230 p2031 (states := [(.live [0, 5, 2] 7), (.live [1, 5, 2] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n6d1m7u0_5_2 (join4 p1230p2031q0n6d1m7u1_5_2 (join4 p1230p2031q0n6d1m7u2_5_1 (join4 p1230p2031q0n6d1m7u3_5_1 (join4 p1230p2031q0n6d1m7u4_5_1 (join4 p1230p2031q0n6d1m7u5_4 doneSum4))))))
theorem p1230p2031q0n4d3m1u1 : value p1230 p2031 0 4 3 (.live [1] 1) = 188 := by
  refine node p1230 p2031 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p2031q0n5d2m3u0 (join4 p1230p2031q0n5d2m3u1 (join4 p1230p2031q0n5d2m3u2_1 (join4 p1230p2031q0n5d2m3u3_1 (join4 p1230p2031q0n5d2m3u4_1 doneSum4)))))
theorem p1230p2031p1230q0r3 : (dpRun 4 p1230 p2031 p1230 3).1 = 188 := by
  exact low_end p1230 p2031 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p2031q0n4d3m1u1
theorem beatp1230p2031 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p2031 p2031 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p2031 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p2031p2031q1r3 p1230p1023p1023q0r6 p1230p2031p1230q0r3 (by decide)
theorem p1230p2103q1n4d3m1u2_1 : value p1230 p2103 1 4 3 (.live [2, 1] 1) = 210 :=
  forced_value p1230 p2103 1 4 3 1 [2, 1] (by decide +kernel)
theorem p1230p2103p2103q1r3 : (dpRun 4 p1230 p2103 p2103 3).2 = 210 := by
  exact high_end p1230 p2103 p2103 3 (u := [2, 1]) (by decide) (by decide +kernel) p1230p2103q1n4d3m1u2_1
theorem p1230p2103q0n6d1m7u0_1 : value p1230 p2103 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u1_0_3 : value p1230 p2103 0 6 1 (.live [1, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u2_0_3 : value p1230 p2103 0 6 1 (.live [2, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u3_0 : value p1230 p2103 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u4_0 : value p1230 p2103 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u5_0 : value p1230 p2103 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n5d2m3u0_2 : value p1230 p2103 0 5 2 (.live [0, 2] 3) = 39 := by
  refine node p1230 p2103 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n6d1m7u0_1 (join4 p1230p2103q0n6d1m7u1_0_3 (join4 p1230p2103q0n6d1m7u2_0_3 (join4 p1230p2103q0n6d1m7u3_0 (join4 p1230p2103q0n6d1m7u4_0 (join4 p1230p2103q0n6d1m7u5_0 doneSum4))))))
theorem p1230p2103q0n6d1m7u0_2 : value p1230 p2103 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u1_2 : value p1230 p2103 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u2_1_3 : value p1230 p2103 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u3_1 : value p1230 p2103 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u4_1 : value p1230 p2103 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u5_1 : value p1230 p2103 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n5d2m3u1_2 : value p1230 p2103 0 5 2 (.live [1, 2] 3) = 41 := by
  refine node p1230 p2103 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n6d1m7u0_2 (join4 p1230p2103q0n6d1m7u1_2 (join4 p1230p2103q0n6d1m7u2_1_3 (join4 p1230p2103q0n6d1m7u3_1 (join4 p1230p2103q0n6d1m7u4_1 (join4 p1230p2103q0n6d1m7u5_1 doneSum4))))))
theorem p1230p2103q0n6d1m7u0_3 : value p1230 p2103 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u1_3 : value p1230 p2103 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u2_3_1 : value p1230 p2103 0 6 1 (.live [2, 3, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2103q0n6d1m6u3_2 : value p1230 p2103 0 6 1 (.live [3, 2] 6) = 0 :=
  forced_value p1230 p2103 0 6 1 6 [3, 2] (by decide +kernel)
theorem p1230p2103q0n6d1m7u4_2 : value p1230 p2103 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u5_2 : value p1230 p2103 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n5d2m3u2_1_3 : value p1230 p2103 0 5 2 (.live [2, 1, 3] 3) = 34 := by
  refine node p1230 p2103 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 7), (.live [3, 2] 6), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n6d1m7u0_3 (join4 p1230p2103q0n6d1m7u1_3 (join4 p1230p2103q0n6d1m7u2_3_1 (join4 p1230p2103q0n6d1m6u3_2 (join4 p1230p2103q0n6d1m7u4_2 (join4 p1230p2103q0n6d1m7u5_2 doneSum4))))))
theorem p1230p2103q0n6d1m7u0_4 : value p1230 p2103 0 6 1 (.live [0, 4] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u1_4 : value p1230 p2103 0 6 1 (.live [1, 4] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u2_4_1 : value p1230 p2103 0 6 1 (.live [2, 4, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u3_4_1 : value p1230 p2103 0 6 1 (.live [3, 4, 1] 7) = 5 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u4_3 : value p1230 p2103 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u5_3 : value p1230 p2103 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n5d2m3u3_1 : value p1230 p2103 0 5 2 (.live [3, 1] 3) = 39 := by
  refine node p1230 p2103 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n6d1m7u0_4 (join4 p1230p2103q0n6d1m7u1_4 (join4 p1230p2103q0n6d1m7u2_4_1 (join4 p1230p2103q0n6d1m7u3_4_1 (join4 p1230p2103q0n6d1m7u4_3 (join4 p1230p2103q0n6d1m7u5_3 doneSum4))))))
theorem p1230p2103q0n6d1m7u0_5 : value p1230 p2103 0 6 1 (.live [0, 5] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u1_5 : value p1230 p2103 0 6 1 (.live [1, 5] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u2_5_1 : value p1230 p2103 0 6 1 (.live [2, 5, 1] 7) = 6 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u3_5_1 : value p1230 p2103 0 6 1 (.live [3, 5, 1] 7) = 5 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u4_5_1 : value p1230 p2103 0 6 1 (.live [4, 5, 1] 7) = 4 := by
  decide +kernel
theorem p1230p2103q0n6d1m7u5_4 : value p1230 p2103 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p2103q0n5d2m3u4_1 : value p1230 p2103 0 5 2 (.live [4, 1] 3) = 36 := by
  refine node p1230 p2103 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n6d1m7u0_5 (join4 p1230p2103q0n6d1m7u1_5 (join4 p1230p2103q0n6d1m7u2_5_1 (join4 p1230p2103q0n6d1m7u3_5_1 (join4 p1230p2103q0n6d1m7u4_5_1 (join4 p1230p2103q0n6d1m7u5_4 doneSum4))))))
theorem p1230p2103q0n4d3m1u1_2 : value p1230 p2103 0 4 3 (.live [1, 2] 1) = 189 := by
  refine node p1230 p2103 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p2103q0n5d2m3u0_2 (join4 p1230p2103q0n5d2m3u1_2 (join4 p1230p2103q0n5d2m3u2_1_3 (join4 p1230p2103q0n5d2m3u3_1 (join4 p1230p2103q0n5d2m3u4_1 doneSum4)))))
theorem p1230p2103p1230q0r3 : (dpRun 4 p1230 p2103 p1230 3).1 = 189 := by
  exact low_end p1230 p2103 p1230 3 (u := [1, 2]) (by decide) (by decide +kernel) p1230p2103q0n4d3m1u1_2
theorem beatp1230p2103 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p2103 p2103 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p2103 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p2103p2103q1r3 p1230p1023p1023q0r6 p1230p2103p1230q0r3 (by decide)
theorem p1230p2130q1n4d3m1u2_1 : value p1230 p2130 1 4 3 (.live [2, 1] 1) = 210 :=
  forced_value p1230 p2130 1 4 3 1 [2, 1] (by decide +kernel)
theorem p1230p2130p2130q1r3 : (dpRun 4 p1230 p2130 p2130 3).2 = 210 := by
  exact high_end p1230 p2130 p2130 3 (u := [2, 1]) (by decide) (by decide +kernel) p1230p2130q1n4d3m1u2_1
theorem p1230p2130q0n6d1m7u0 : value p1230 p2130 0 6 1 (.live [0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u1_0 : value p1230 p2130 0 6 1 (.live [1, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u2_0 : value p1230 p2130 0 6 1 (.live [2, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u3_0 : value p1230 p2130 0 6 1 (.live [3, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u4_0 : value p1230 p2130 0 6 1 (.live [4, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u5_0 : value p1230 p2130 0 6 1 (.live [5, 0] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n5d2m3u0 : value p1230 p2130 0 5 2 (.live [0] 3) = 42 := by
  refine node p1230 p2130 (states := [(.live [0] 7), (.live [1, 0] 7), (.live [2, 0] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n6d1m7u0 (join4 p1230p2130q0n6d1m7u1_0 (join4 p1230p2130q0n6d1m7u2_0 (join4 p1230p2130q0n6d1m7u3_0 (join4 p1230p2130q0n6d1m7u4_0 (join4 p1230p2130q0n6d1m7u5_0 doneSum4))))))
theorem p1230p2130q0n6d1m7u1 : value p1230 p2130 0 6 1 (.live [1] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u2_1 : value p1230 p2130 0 6 1 (.live [2, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u3_1 : value p1230 p2130 0 6 1 (.live [3, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u4_1 : value p1230 p2130 0 6 1 (.live [4, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u5_1 : value p1230 p2130 0 6 1 (.live [5, 1] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n5d2m3u1 : value p1230 p2130 0 5 2 (.live [1] 3) = 42 := by
  refine node p1230 p2130 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 1] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n6d1m7u0 (join4 p1230p2130q0n6d1m7u1 (join4 p1230p2130q0n6d1m7u2_1 (join4 p1230p2130q0n6d1m7u3_1 (join4 p1230p2130q0n6d1m7u4_1 (join4 p1230p2130q0n6d1m7u5_1 doneSum4))))))
theorem p1230p2130q0n6d1m7u2_3_1 : value p1230 p2130 0 6 1 (.live [2, 3, 1] 7) = 5 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u3_2 : value p1230 p2130 0 6 1 (.live [3, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u4_2 : value p1230 p2130 0 6 1 (.live [4, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u5_2 : value p1230 p2130 0 6 1 (.live [5, 2] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n5d2m3u2_1 : value p1230 p2130 0 5 2 (.live [2, 1] 3) = 40 := by
  refine node p1230 p2130 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 3, 1] 7), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n6d1m7u0 (join4 p1230p2130q0n6d1m7u1 (join4 p1230p2130q0n6d1m7u2_3_1 (join4 p1230p2130q0n6d1m7u3_2 (join4 p1230p2130q0n6d1m7u4_2 (join4 p1230p2130q0n6d1m7u5_2 doneSum4))))))
theorem p1230p2130q0n6d1m7u2_4_1 : value p1230 p2130 0 6 1 (.live [2, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u3_4_1 : value p1230 p2130 0 6 1 (.live [3, 4, 1] 7) = 4 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u4_3 : value p1230 p2130 0 6 1 (.live [4, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u5_3 : value p1230 p2130 0 6 1 (.live [5, 3] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n5d2m3u3_1 : value p1230 p2130 0 5 2 (.live [3, 1] 3) = 36 := by
  refine node p1230 p2130 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n6d1m7u0 (join4 p1230p2130q0n6d1m7u1 (join4 p1230p2130q0n6d1m7u2_4_1 (join4 p1230p2130q0n6d1m7u3_4_1 (join4 p1230p2130q0n6d1m7u4_3 (join4 p1230p2130q0n6d1m7u5_3 doneSum4))))))
theorem p1230p2130q0n6d1m7u2_5_1 : value p1230 p2130 0 6 1 (.live [2, 5, 1] 7) = 3 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u3_5_1 : value p1230 p2130 0 6 1 (.live [3, 5, 1] 7) = 3 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u4_5_1 : value p1230 p2130 0 6 1 (.live [4, 5, 1] 7) = 3 := by
  decide +kernel
theorem p1230p2130q0n6d1m7u5_4 : value p1230 p2130 0 6 1 (.live [5, 4] 7) = 7 := by
  decide +kernel
theorem p1230p2130q0n5d2m3u4_1 : value p1230 p2130 0 5 2 (.live [4, 1] 3) = 30 := by
  refine node p1230 p2130 (states := [(.live [0] 7), (.live [1] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n6d1m7u0 (join4 p1230p2130q0n6d1m7u1 (join4 p1230p2130q0n6d1m7u2_5_1 (join4 p1230p2130q0n6d1m7u3_5_1 (join4 p1230p2130q0n6d1m7u4_5_1 (join4 p1230p2130q0n6d1m7u5_4 doneSum4))))))
theorem p1230p2130q0n4d3m1u1 : value p1230 p2130 0 4 3 (.live [1] 1) = 190 := by
  refine node p1230 p2130 (states := [(.live [0] 3), (.live [1] 3), (.live [2, 1] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1230p2130q0n5d2m3u0 (join4 p1230p2130q0n5d2m3u1 (join4 p1230p2130q0n5d2m3u2_1 (join4 p1230p2130q0n5d2m3u3_1 (join4 p1230p2130q0n5d2m3u4_1 doneSum4)))))
theorem p1230p2130p1230q0r3 : (dpRun 4 p1230 p2130 p1230 3).1 = 190 := by
  exact low_end p1230 p2130 p1230 3 (u := [1]) (by decide) (by decide +kernel) p1230p2130q0n4d3m1u1
theorem beatp1230p2130 :
    (dpRun 4 p1230 p1023 p1230 6).2 * (dpRun 4 p1230 p2130 p2130 3).2 <
    (dpRun 4 p1230 p1023 p1023 6).1 * (dpRun 4 p1230 p2130 p1230 3).1 := by
  exact strict p1230p1023p1230q1r6 p1230p2130p2130q1r3 p1230p1023p1023q0r6 p1230p2130p1230q0r3 (by decide)
theorem p1230p3012q1n10d1m1u9_0 : value p1230 p3012 1 10 1 (.live [9, 0] 1) = 11 :=
  forced_value p1230 p3012 1 10 1 1 [9, 0] (by decide +kernel)
theorem p1230p3012q1n9d2m8u0_1_8 : value p1230 p3012 1 9 2 (.live [0, 1, 8] 8) = 11 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m8u1_0 : value p1230 p3012 1 9 2 (.live [1, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u2_0 : value p1230 p3012 1 9 2 (.live [2, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u3_0 : value p1230 p3012 1 9 2 (.live [3, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u4_0 : value p1230 p3012 1 9 2 (.live [4, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u5_0 : value p1230 p3012 1 9 2 (.live [5, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u6_0 : value p1230 p3012 1 9 2 (.live [6, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u7_0 : value p1230 p3012 1 9 2 (.live [7, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u8_0 : value p1230 p3012 1 9 2 (.live [8, 0] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n8d3m12u0_7 : value p1230 p3012 1 8 3 (.live [0, 7] 12) = 11 := by
  refine node p1230 p3012 (states := [(.live [0, 1, 8] 8), (.live [1, 0] 8), (.live [2, 0] 8), (.live [3, 0] 8), (.live [4, 0] 8), (.live [5, 0] 8), (.live [6, 0] 8), (.live [7, 0] 8), (.live [8, 0] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_1_8 (join4 p1230p3012q1n9d2m8u1_0 (join4 p1230p3012q1n9d2m8u2_0 (join4 p1230p3012q1n9d2m8u3_0 (join4 p1230p3012q1n9d2m8u4_0 (join4 p1230p3012q1n9d2m8u5_0 (join4 p1230p3012q1n9d2m8u6_0 (join4 p1230p3012q1n9d2m8u7_0 (join4 p1230p3012q1n9d2m8u8_0 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_2_8 : value p1230 p3012 1 9 2 (.live [0, 2, 8] 8) = 11 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u1_2_8 : value p1230 p3012 1 9 2 (.live [1, 2, 8] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [1, 2, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m8u2_1 : value p1230 p3012 1 9 2 (.live [2, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u3_1 : value p1230 p3012 1 9 2 (.live [3, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u4_1 : value p1230 p3012 1 9 2 (.live [4, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u5_1 : value p1230 p3012 1 9 2 (.live [5, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u6_1 : value p1230 p3012 1 9 2 (.live [6, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u7_1 : value p1230 p3012 1 9 2 (.live [7, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u8_1 : value p1230 p3012 1 9 2 (.live [8, 1] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n8d3m12u1_7_0 : value p1230 p3012 1 8 3 (.live [1, 7, 0] 12) = 121 := by
  refine node p1230 p3012 (states := [(.live [0, 2, 8] 8), (.live [1, 2, 8] 9), (.live [2, 1] 8), (.live [3, 1] 8), (.live [4, 1] 8), (.live [5, 1] 8), (.live [6, 1] 8), (.live [7, 1] 8), (.live [8, 1] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_2_8 (join4 p1230p3012q1n9d2m9u1_2_8 (join4 p1230p3012q1n9d2m8u2_1 (join4 p1230p3012q1n9d2m8u3_1 (join4 p1230p3012q1n9d2m8u4_1 (join4 p1230p3012q1n9d2m8u5_1 (join4 p1230p3012q1n9d2m8u6_1 (join4 p1230p3012q1n9d2m8u7_1 (join4 p1230p3012q1n9d2m8u8_1 doneSum4)))))))))
theorem p1230p3012q1n9d2m8u0_3_8 : value p1230 p3012 1 9 2 (.live [0, 3, 8] 8) = 11 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, (.live [9, 0] 1)]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 p1230p3012q1n10d1m1u9_0 doneSum4))))))))))
theorem p1230p3012q1n9d2m9u1_3_8 : value p1230 p3012 1 9 2 (.live [1, 3, 8] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [1, 3, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m9u2_3_8 : value p1230 p3012 1 9 2 (.live [2, 3, 8] 9) = 110 :=
  forced_value p1230 p3012 1 9 2 9 [2, 3, 8] (by decide +kernel)
theorem p1230p3012q1n9d2m8u3_2 : value p1230 p3012 1 9 2 (.live [3, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u4_2 : value p1230 p3012 1 9 2 (.live [4, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u5_2 : value p1230 p3012 1 9 2 (.live [5, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u6_2 : value p1230 p3012 1 9 2 (.live [6, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u7_2 : value p1230 p3012 1 9 2 (.live [7, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n9d2m8u8_2 : value p1230 p3012 1 9 2 (.live [8, 2] 8) = 0 := by
  refine node p1230 p3012 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) (join4 (dead p1230 p3012 1 10 1) doneSum4))))))))))
theorem p1230p3012q1n8d3m12u2_7_0 : value p1230 p3012 1 8 3 (.live [2, 7, 0] 12) = 231 := by
  refine node p1230 p3012 (states := [(.live [0, 3, 8] 8), (.live [1, 3, 8] 9), (.live [2, 3, 8] 9), (.live [3, 2] 8), (.live [4, 2] 8), (.live [5, 2] 8), (.live [6, 2] 8), (.live [7, 2] 8), (.live [8, 2] 8)]) (by decide +kernel) ?_
  exact (join4 p1230p3012q1n9d2m8u0_3_8 (join4 p1230p3012q1n9d2m9u1_3_8 (join4 p1230p3012q1n9d2m9u2_3_8 (join4 p1230p3012q1n9d2m8u3_2 (join4 p1230p3012q1n9d2m8u4_2 (join4 p1230p3012q1n9d2m8u5_2 (join4 p1230p3012q1n9d2m8u6_2 (join4 p1230p3012q1n9d2m8u7_2 (join4 p1230p3012q1n9d2m8u8_2 doneSum4)))))))))
end Races.Cert
