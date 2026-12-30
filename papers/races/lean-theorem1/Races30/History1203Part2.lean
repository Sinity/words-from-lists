import Races30.History1203Part1
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem p1203p0231q1n5d4m3u3_0 : value p1203 p0231 1 5 4 (.live [3, 0] 3) = 3024 := by
  refine node p1203 p0231 (states := [(.live [0, 4] 7), (.live [1, 4, 0] 7), (.live [2, 4, 0] 7), (.live [3, 4, 0] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q1n6d3m7u0_4 (join4 p1203p0231q1n6d3m7u1_4_0 (join4 p1203p0231q1n6d3m7u2_4_0 (join4 p1203p0231q1n6d3m7u3_4_0 (join4 p1203p0231q1n6d3m7u4_3 (join4 p1203p0231q1n6d3m7u5_3 doneSum4))))))
theorem p1203p0231q1n6d3m7u0_5 : value p1203 p0231 1 6 3 (.live [0, 5] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [0, 5] (by decide +kernel)
theorem p1203p0231q1n6d3m7u1_5_0 : value p1203 p0231 1 6 3 (.live [1, 5, 0] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [1, 5, 0] (by decide +kernel)
theorem p1203p0231q1n6d3m7u2_5_0 : value p1203 p0231 1 6 3 (.live [2, 5, 0] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [2, 5, 0] (by decide +kernel)
theorem p1203p0231q1n6d3m7u3_5_0 : value p1203 p0231 1 6 3 (.live [3, 5, 0] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [3, 5, 0] (by decide +kernel)
theorem p1203p0231q1n6d3m7u4_5_0 : value p1203 p0231 1 6 3 (.live [4, 5, 0] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [4, 5, 0] (by decide +kernel)
theorem p1203p0231q1n6d3m7u5_4 : value p1203 p0231 1 6 3 (.live [5, 4] 7) = 504 :=
  forced_value p1203 p0231 1 6 3 7 [5, 4] (by decide +kernel)
theorem p1203p0231q1n5d4m3u4_0 : value p1203 p0231 1 5 4 (.live [4, 0] 3) = 3024 := by
  refine node p1203 p0231 (states := [(.live [0, 5] 7), (.live [1, 5, 0] 7), (.live [2, 5, 0] 7), (.live [3, 5, 0] 7), (.live [4, 5, 0] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q1n6d3m7u0_5 (join4 p1203p0231q1n6d3m7u1_5_0 (join4 p1203p0231q1n6d3m7u2_5_0 (join4 p1203p0231q1n6d3m7u3_5_0 (join4 p1203p0231q1n6d3m7u4_5_0 (join4 p1203p0231q1n6d3m7u5_4 doneSum4))))))
theorem p1203p0231q1n4d5m1u0_2 : value p1203 p0231 1 4 5 (.live [0, 2] 1) = 13750 := by
  refine node p1203 p0231 (states := [(.live [0, 1] 3), (.live [1, 0, 3] 3), (.live [2, 0, 3] 3), (.live [3, 0] 3), (.live [4, 0] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q1n5d4m3u0_1 (join4 p1203p0231q1n5d4m3u1_0_3 (join4 p1203p0231q1n5d4m3u2_0_3 (join4 p1203p0231q1n5d4m3u3_0 (join4 p1203p0231q1n5d4m3u4_0 doneSum4)))))
theorem p1203p0231p0231q1r5 : (dpRun 4 p1203 p0231 p0231 5).2 = 13750 := by
  exact high_end p1203 p0231 p0231 5 (u := [0, 2]) (by decide) (by decide +kernel) p1203p0231q1n4d5m1u0_2
theorem p1203p3120q0n6d3m7u0_1 : value p1203 p3120 0 6 3 (.live [0, 1] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u1_2_0 : value p1203 p3120 0 7 2 (.live [1, 2, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [1, 2, 0] (by decide +kernel)
theorem p1203p3120q0n6d3m7u1_0_5 : value p1203 p3120 0 6 3 (.live [1, 0, 5] 7) = 432 := by
  refine node p1203 p3120 (states := [.full, (.live [1, 2, 0] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u1_2_0 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u1_3_0 : value p1203 p3120 0 7 2 (.live [1, 3, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [1, 3, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u2_3_0 : value p1203 p3120 0 7 2 (.live [2, 3, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 3, 0] (by decide +kernel)
theorem p1203p3120q0n6d3m7u2_0_5 : value p1203 p3120 0 6 3 (.live [2, 0, 5] 7) = 360 := by
  refine node p1203 p3120 (states := [.full, (.live [1, 3, 0] 14), (.live [2, 3, 0] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u1_3_0 (join4 p1203p3120q0n7d2m14u2_3_0 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u1_4_0 : value p1203 p3120 0 7 2 (.live [1, 4, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [1, 4, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u2_4_0 : value p1203 p3120 0 7 2 (.live [2, 4, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 4, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u3_4_0 : value p1203 p3120 0 7 2 (.live [3, 4, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 4, 0] (by decide +kernel)
theorem p1203p3120q0n6d3m7u3_0_5 : value p1203 p3120 0 6 3 (.live [3, 0, 5] 7) = 288 := by
  refine node p1203 p3120 (states := [.full, (.live [1, 4, 0] 14), (.live [2, 4, 0] 14), (.live [3, 4, 0] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u1_4_0 (join4 p1203p3120q0n7d2m14u2_4_0 (join4 p1203p3120q0n7d2m14u3_4_0 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u1_5_0 : value p1203 p3120 0 7 2 (.live [1, 5, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [1, 5, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u2_5_0 : value p1203 p3120 0 7 2 (.live [2, 5, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 5, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u3_5_0 : value p1203 p3120 0 7 2 (.live [3, 5, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 5, 0] (by decide +kernel)
theorem p1203p3120q0n7d2m14u4_5_0 : value p1203 p3120 0 7 2 (.live [4, 5, 0] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [4, 5, 0] (by decide +kernel)
theorem p1203p3120q0n6d3m7u4_0_5 : value p1203 p3120 0 6 3 (.live [4, 0, 5] 7) = 216 := by
  refine node p1203 p3120 (states := [.full, (.live [1, 5, 0] 14), (.live [2, 5, 0] 14), (.live [3, 5, 0] 14), (.live [4, 5, 0] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u1_5_0 (join4 p1203p3120q0n7d2m14u2_5_0 (join4 p1203p3120q0n7d2m14u3_5_0 (join4 p1203p3120q0n7d2m14u4_5_0 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u5_0 : value p1203 p3120 0 6 3 (.live [5, 0] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n5d4m3u0_4 : value p1203 p3120 0 5 4 (.live [0, 4] 3) = 2304 := by
  refine node p1203 p3120 (states := [(.live [0, 1] 7), (.live [1, 0, 5] 7), (.live [2, 0, 5] 7), (.live [3, 0, 5] 7), (.live [4, 0, 5] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n6d3m7u0_1 (join4 p1203p3120q0n6d3m7u1_0_5 (join4 p1203p3120q0n6d3m7u2_0_5 (join4 p1203p3120q0n6d3m7u3_0_5 (join4 p1203p3120q0n6d3m7u4_0_5 (join4 p1203p3120q0n6d3m7u5_0 doneSum4))))))
theorem p1203p3120q0n6d3m7u0_2 : value p1203 p3120 0 6 3 (.live [0, 2] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u1_2 : value p1203 p3120 0 6 3 (.live [1, 2] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u2_3_1 : value p1203 p3120 0 7 2 (.live [2, 3, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 3, 1] (by decide +kernel)
theorem p1203p3120q0n6d3m7u2_1_5 : value p1203 p3120 0 6 3 (.live [2, 1, 5] 7) = 432 := by
  refine node p1203 p3120 (states := [.full, .full, (.live [2, 3, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u2_3_1 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u2_4_1 : value p1203 p3120 0 7 2 (.live [2, 4, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 4, 1] (by decide +kernel)
theorem p1203p3120q0n7d2m14u3_4_1 : value p1203 p3120 0 7 2 (.live [3, 4, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 4, 1] (by decide +kernel)
theorem p1203p3120q0n6d3m7u3_1_5 : value p1203 p3120 0 6 3 (.live [3, 1, 5] 7) = 360 := by
  refine node p1203 p3120 (states := [.full, .full, (.live [2, 4, 1] 14), (.live [3, 4, 1] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u2_4_1 (join4 p1203p3120q0n7d2m14u3_4_1 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u2_5_1 : value p1203 p3120 0 7 2 (.live [2, 5, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [2, 5, 1] (by decide +kernel)
theorem p1203p3120q0n7d2m14u3_5_1 : value p1203 p3120 0 7 2 (.live [3, 5, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 5, 1] (by decide +kernel)
theorem p1203p3120q0n7d2m14u4_5_1 : value p1203 p3120 0 7 2 (.live [4, 5, 1] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [4, 5, 1] (by decide +kernel)
theorem p1203p3120q0n6d3m7u4_1_5 : value p1203 p3120 0 6 3 (.live [4, 1, 5] 7) = 288 := by
  refine node p1203 p3120 (states := [.full, .full, (.live [2, 5, 1] 14), (.live [3, 5, 1] 14), (.live [4, 5, 1] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u2_5_1 (join4 p1203p3120q0n7d2m14u3_5_1 (join4 p1203p3120q0n7d2m14u4_5_1 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u5_1 : value p1203 p3120 0 6 3 (.live [5, 1] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n5d4m3u1_4 : value p1203 p3120 0 5 4 (.live [1, 4] 3) = 2592 := by
  refine node p1203 p3120 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 5] 7), (.live [3, 1, 5] 7), (.live [4, 1, 5] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n6d3m7u0_2 (join4 p1203p3120q0n6d3m7u1_2 (join4 p1203p3120q0n6d3m7u2_1_5 (join4 p1203p3120q0n6d3m7u3_1_5 (join4 p1203p3120q0n6d3m7u4_1_5 (join4 p1203p3120q0n6d3m7u5_1 doneSum4))))))
theorem p1203p3120q0n6d3m7u0_3 : value p1203 p3120 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u1_3 : value p1203 p3120 0 6 3 (.live [1, 3] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u2_3 : value p1203 p3120 0 6 3 (.live [2, 3] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u3_4_2 : value p1203 p3120 0 7 2 (.live [3, 4, 2] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 4, 2] (by decide +kernel)
theorem p1203p3120q0n6d3m7u3_2_5 : value p1203 p3120 0 6 3 (.live [3, 2, 5] 7) = 432 := by
  refine node p1203 p3120 (states := [.full, .full, .full, (.live [3, 4, 2] 14), .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u3_4_2 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u3_5_2 : value p1203 p3120 0 7 2 (.live [3, 5, 2] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [3, 5, 2] (by decide +kernel)
theorem p1203p3120q0n7d2m14u4_5_2 : value p1203 p3120 0 7 2 (.live [4, 5, 2] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [4, 5, 2] (by decide +kernel)
theorem p1203p3120q0n6d3m7u4_2_5 : value p1203 p3120 0 6 3 (.live [4, 2, 5] 7) = 360 := by
  refine node p1203 p3120 (states := [.full, .full, .full, (.live [3, 5, 2] 14), (.live [4, 5, 2] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u3_5_2 (join4 p1203p3120q0n7d2m14u4_5_2 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m6u5_2 : value p1203 p3120 0 6 3 (.live [5, 2] 6) = 0 :=
  forced_value p1203 p3120 0 6 3 6 [5, 2] (by decide +kernel)
theorem p1203p3120q0n5d4m3u2_4_1 : value p1203 p3120 0 5 4 (.live [2, 4, 1] 3) = 2304 := by
  refine node p1203 p3120 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 7), (.live [3, 2, 5] 7), (.live [4, 2, 5] 7), (.live [5, 2] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n6d3m7u0_3 (join4 p1203p3120q0n6d3m7u1_3 (join4 p1203p3120q0n6d3m7u2_3 (join4 p1203p3120q0n6d3m7u3_2_5 (join4 p1203p3120q0n6d3m7u4_2_5 (join4 p1203p3120q0n6d3m6u5_2 doneSum4))))))
theorem p1203p3120q0n6d3m7u0_4 : value p1203 p3120 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u1_4 : value p1203 p3120 0 6 3 (.live [1, 4] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u2_4 : value p1203 p3120 0 6 3 (.live [2, 4] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u3_4 : value p1203 p3120 0 6 3 (.live [3, 4] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u4_5_3 : value p1203 p3120 0 7 2 (.live [4, 5, 3] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [4, 5, 3] (by decide +kernel)
theorem p1203p3120q0n6d3m7u4_3_5 : value p1203 p3120 0 6 3 (.live [4, 3, 5] 7) = 432 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, (.live [4, 5, 3] 14), .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u4_5_3 (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m6u5_3 : value p1203 p3120 0 6 3 (.live [5, 3] 6) = 0 :=
  forced_value p1203 p3120 0 6 3 6 [5, 3] (by decide +kernel)
theorem p1203p3120q0n5d4m3u3_4_1 : value p1203 p3120 0 5 4 (.live [3, 4, 1] 3) = 2448 := by
  refine node p1203 p3120 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4, 3, 5] 7), (.live [5, 3] 6)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n6d3m7u0_4 (join4 p1203p3120q0n6d3m7u1_4 (join4 p1203p3120q0n6d3m7u2_4 (join4 p1203p3120q0n6d3m7u3_4 (join4 p1203p3120q0n6d3m7u4_3_5 (join4 p1203p3120q0n6d3m6u5_3 doneSum4))))))
theorem p1203p3120q0n6d3m7u0_5 : value p1203 p3120 0 6 3 (.live [0, 5] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u1_5 : value p1203 p3120 0 6 3 (.live [1, 5] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u2_5 : value p1203 p3120 0 6 3 (.live [2, 5] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n6d3m7u3_5 : value p1203 p3120 0 6 3 (.live [3, 5] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n7d2m14u6_4 : value p1203 p3120 0 7 2 (.live [6, 4] 14) = 0 :=
  forced_value p1203 p3120 0 7 2 14 [6, 4] (by decide +kernel)
theorem p1203p3120q0n6d3m7u4_5_3 : value p1203 p3120 0 6 3 (.live [4, 5, 3] 7) = 432 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, (.live [6, 4] 14)]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 p1203p3120q0n7d2m14u6_4 doneSum4)))))))
theorem p1203p3120q0n6d3m7u5_4 : value p1203 p3120 0 6 3 (.live [5, 4] 7) = 504 := by
  refine node p1203 p3120 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) (join4 (full p1203 p3120 0 7 2) doneSum4)))))))
theorem p1203p3120q0n5d4m3u4_3 : value p1203 p3120 0 5 4 (.live [4, 3] 3) = 2952 := by
  refine node p1203 p3120 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5, 3] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n6d3m7u0_5 (join4 p1203p3120q0n6d3m7u1_5 (join4 p1203p3120q0n6d3m7u2_5 (join4 p1203p3120q0n6d3m7u3_5 (join4 p1203p3120q0n6d3m7u4_5_3 (join4 p1203p3120q0n6d3m7u5_4 doneSum4))))))
theorem p1203p3120q0n4d5m1u3_1 : value p1203 p3120 0 4 5 (.live [3, 1] 1) = 12600 := by
  refine node p1203 p3120 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4, 1] 3), (.live [3, 4, 1] 3), (.live [4, 3] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p3120q0n5d4m3u0_4 (join4 p1203p3120q0n5d4m3u1_4 (join4 p1203p3120q0n5d4m3u2_4_1 (join4 p1203p3120q0n5d4m3u3_4_1 (join4 p1203p3120q0n5d4m3u4_3 doneSum4)))))
theorem p1203p3120p3120q0r5 : (dpRun 4 p1203 p3120 p3120 5).1 = 12600 := by
  exact low_end p1203 p3120 p3120 5 (u := [3, 1]) (by decide) (by decide +kernel) p1203p3120q0n4d5m1u3_1
theorem p1203p0231q0n5d4m2u0_2 : value p1203 p0231 0 5 4 (.live [0, 2] 2) = 0 :=
  forced_value p1203 p0231 0 5 4 2 [0, 2] (by decide +kernel)
theorem p1203p0231q0n6d3m7u0_2 : value p1203 p0231 0 6 3 (.live [0, 2] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u1_2 : value p1203 p0231 0 6 3 (.live [1, 2] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n7d2m14u2_3_1 : value p1203 p0231 0 7 2 (.live [2, 3, 1] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [2, 3, 1] (by decide +kernel)
theorem p1203p0231q0n6d3m7u2_1_3 : value p1203 p0231 0 6 3 (.live [2, 1, 3] 7) = 432 := by
  refine node p1203 p0231 (states := [.full, .full, (.live [2, 3, 1] 14), .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 p1203p0231q0n7d2m14u2_3_1 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u3_1 : value p1203 p0231 0 6 3 (.live [3, 1] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u4_1 : value p1203 p0231 0 6 3 (.live [4, 1] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u5_1 : value p1203 p0231 0 6 3 (.live [5, 1] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n5d4m3u1_2 : value p1203 p0231 0 5 4 (.live [1, 2] 3) = 2952 := by
  refine node p1203 p0231 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n6d3m7u0_2 (join4 p1203p0231q0n6d3m7u1_2 (join4 p1203p0231q0n6d3m7u2_1_3 (join4 p1203p0231q0n6d3m7u3_1 (join4 p1203p0231q0n6d3m7u4_1 (join4 p1203p0231q0n6d3m7u5_1 doneSum4))))))
theorem p1203p0231q0n6d3m7u0_3 : value p1203 p0231 0 6 3 (.live [0, 3] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u1_3 : value p1203 p0231 0 6 3 (.live [1, 3] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m6u2_3_1 : value p1203 p0231 0 6 3 (.live [2, 3, 1] 6) = 0 :=
  forced_value p1203 p0231 0 6 3 6 [2, 3, 1] (by decide +kernel)
theorem p1203p0231q0n6d3m7u3_2 : value p1203 p0231 0 6 3 (.live [3, 2] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u4_2 : value p1203 p0231 0 6 3 (.live [4, 2] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u5_2 : value p1203 p0231 0 6 3 (.live [5, 2] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n5d4m3u2_1_3 : value p1203 p0231 0 5 4 (.live [2, 1, 3] 3) = 2520 := by
  refine node p1203 p0231 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3, 1] 6), (.live [3, 2] 7), (.live [4, 2] 7), (.live [5, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n6d3m7u0_3 (join4 p1203p0231q0n6d3m7u1_3 (join4 p1203p0231q0n6d3m6u2_3_1 (join4 p1203p0231q0n6d3m7u3_2 (join4 p1203p0231q0n6d3m7u4_2 (join4 p1203p0231q0n6d3m7u5_2 doneSum4))))))
theorem p1203p0231q0n6d3m7u0_4 : value p1203 p0231 0 6 3 (.live [0, 4] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u1_4 : value p1203 p0231 0 6 3 (.live [1, 4] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n7d2m14u0_3 : value p1203 p0231 0 7 2 (.live [0, 3] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [0, 3] (by decide +kernel)
theorem p1203p0231q0n7d2m14u1_3 : value p1203 p0231 0 7 2 (.live [1, 3] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [1, 3] (by decide +kernel)
theorem p1203p0231q0n6d3m7u2_4_1 : value p1203 p0231 0 6 3 (.live [2, 4, 1] 7) = 360 := by
  refine node p1203 p0231 (states := [(.live [0, 3] 14), (.live [1, 3] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n7d2m14u0_3 (join4 p1203p0231q0n7d2m14u1_3 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n7d2m14u0_4 : value p1203 p0231 0 7 2 (.live [0, 4] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [0, 4] (by decide +kernel)
theorem p1203p0231q0n7d2m14u1_4 : value p1203 p0231 0 7 2 (.live [1, 4] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [1, 4] (by decide +kernel)
theorem p1203p0231q0n6d3m7u3_4_1 : value p1203 p0231 0 6 3 (.live [3, 4, 1] 7) = 360 := by
  refine node p1203 p0231 (states := [(.live [0, 4] 14), (.live [1, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n7d2m14u0_4 (join4 p1203p0231q0n7d2m14u1_4 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u4_3 : value p1203 p0231 0 6 3 (.live [4, 3] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u5_3 : value p1203 p0231 0 6 3 (.live [5, 3] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n5d4m3u3_1 : value p1203 p0231 0 5 4 (.live [3, 1] 3) = 2736 := by
  refine node p1203 p0231 (states := [(.live [0, 4] 7), (.live [1, 4] 7), (.live [2, 4, 1] 7), (.live [3, 4, 1] 7), (.live [4, 3] 7), (.live [5, 3] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n6d3m7u0_4 (join4 p1203p0231q0n6d3m7u1_4 (join4 p1203p0231q0n6d3m7u2_4_1 (join4 p1203p0231q0n6d3m7u3_4_1 (join4 p1203p0231q0n6d3m7u4_3 (join4 p1203p0231q0n6d3m7u5_3 doneSum4))))))
theorem p1203p0231q0n6d3m7u0_5 : value p1203 p0231 0 6 3 (.live [0, 5] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u1_5 : value p1203 p0231 0 6 3 (.live [1, 5] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u2_5_1 : value p1203 p0231 0 6 3 (.live [2, 5, 1] 7) = 360 := by
  refine node p1203 p0231 (states := [(.live [0, 3] 14), (.live [1, 3] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n7d2m14u0_3 (join4 p1203p0231q0n7d2m14u1_3 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u3_5_1 : value p1203 p0231 0 6 3 (.live [3, 5, 1] 7) = 360 := by
  refine node p1203 p0231 (states := [(.live [0, 4] 14), (.live [1, 4] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n7d2m14u0_4 (join4 p1203p0231q0n7d2m14u1_4 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n7d2m14u0_5 : value p1203 p0231 0 7 2 (.live [0, 5] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [0, 5] (by decide +kernel)
theorem p1203p0231q0n7d2m14u1_5 : value p1203 p0231 0 7 2 (.live [1, 5] 14) = 0 :=
  forced_value p1203 p0231 0 7 2 14 [1, 5] (by decide +kernel)
theorem p1203p0231q0n6d3m7u4_5_1 : value p1203 p0231 0 6 3 (.live [4, 5, 1] 7) = 360 := by
  refine node p1203 p0231 (states := [(.live [0, 5] 14), (.live [1, 5] 14), .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n7d2m14u0_5 (join4 p1203p0231q0n7d2m14u1_5 (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n6d3m7u5_4 : value p1203 p0231 0 6 3 (.live [5, 4] 7) = 504 := by
  refine node p1203 p0231 (states := [.full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) (join4 (full p1203 p0231 0 7 2) doneSum4)))))))
theorem p1203p0231q0n5d4m3u4_1 : value p1203 p0231 0 5 4 (.live [4, 1] 3) = 2592 := by
  refine node p1203 p0231 (states := [(.live [0, 5] 7), (.live [1, 5] 7), (.live [2, 5, 1] 7), (.live [3, 5, 1] 7), (.live [4, 5, 1] 7), (.live [5, 4] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n6d3m7u0_5 (join4 p1203p0231q0n6d3m7u1_5 (join4 p1203p0231q0n6d3m7u2_5_1 (join4 p1203p0231q0n6d3m7u3_5_1 (join4 p1203p0231q0n6d3m7u4_5_1 (join4 p1203p0231q0n6d3m7u5_4 doneSum4))))))
theorem p1203p0231q0n4d5m1u1_2_0 : value p1203 p0231 0 4 5 (.live [1, 2, 0] 1) = 10800 := by
  refine node p1203 p0231 (states := [(.live [0, 2] 2), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1] 3), (.live [4, 1] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p0231q0n5d4m2u0_2 (join4 p1203p0231q0n5d4m3u1_2 (join4 p1203p0231q0n5d4m3u2_1_3 (join4 p1203p0231q0n5d4m3u3_1 (join4 p1203p0231q0n5d4m3u4_1 doneSum4)))))
theorem p1203p0231p1203q0r5 : (dpRun 4 p1203 p0231 p1203 5).1 = 10800 := by
  exact low_end p1203 p0231 p1203 5 (u := [1, 2, 0]) (by decide) (by decide +kernel) p1203p0231q0n4d5m1u1_2_0
theorem beatp1203p0231 :
    (dpRun 4 p1203 p3120 p1203 5).2 * (dpRun 4 p1203 p0231 p0231 5).2 <
    (dpRun 4 p1203 p3120 p3120 5).1 * (dpRun 4 p1203 p0231 p1203 5).1 := by
  exact strict p1203p3120p1203q1r5 p1203p0231p0231q1r5 p1203p3120p3120q0r5 p1203p0231p1203q0r5 (by decide)
theorem p1203p0312q1n4d3m1u0_3 : value p1203 p0312 1 4 3 (.live [0, 3] 1) = 210 :=
  forced_value p1203 p0312 1 4 3 1 [0, 3] (by decide +kernel)
theorem p1203p0312p0312q1r3 : (dpRun 4 p1203 p0312 p0312 3).2 = 210 := by
  exact high_end p1203 p0312 p0312 3 (u := [0, 3]) (by decide) (by decide +kernel) p1203p0312q1n4d3m1u0_3
theorem p1203p0312q0n6d1m7u0_1 : value p1203 p0312 0 6 1 (.live [0, 1] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u1_0_3 : value p1203 p0312 0 6 1 (.live [1, 0, 3] 7) = 6 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u2_0_3 : value p1203 p0312 0 6 1 (.live [2, 0, 3] 7) = 5 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u3_0_2 : value p1203 p0312 0 6 1 (.live [3, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u4_0_2 : value p1203 p0312 0 6 1 (.live [4, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u5_0_2 : value p1203 p0312 0 6 1 (.live [5, 0, 2] 7) = 6 := by
  decide +kernel
theorem p1203p0312q0n5d2m3u0_2 : value p1203 p0312 0 5 2 (.live [0, 2] 3) = 36 := by
  refine node p1203 p0312 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0, 2] 7), (.live [4, 0, 2] 7), (.live [5, 0, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n6d1m7u0_1 (join4 p1203p0312q0n6d1m7u1_0_3 (join4 p1203p0312q0n6d1m7u2_0_3 (join4 p1203p0312q0n6d1m7u3_0_2 (join4 p1203p0312q0n6d1m7u4_0_2 (join4 p1203p0312q0n6d1m7u5_0_2 doneSum4))))))
theorem p1203p0312q0n6d1m7u0_2 : value p1203 p0312 0 6 1 (.live [0, 2] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u1_2 : value p1203 p0312 0 6 1 (.live [1, 2] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u2_1_3 : value p1203 p0312 0 6 1 (.live [2, 1, 3] 7) = 6 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u3_1_2 : value p1203 p0312 0 6 1 (.live [3, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u4_1_2 : value p1203 p0312 0 6 1 (.live [4, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u5_1_2 : value p1203 p0312 0 6 1 (.live [5, 1, 2] 7) = 5 := by
  decide +kernel
theorem p1203p0312q0n5d2m3u1_2 : value p1203 p0312 0 5 2 (.live [1, 2] 3) = 35 := by
  refine node p1203 p0312 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1, 2] 7), (.live [4, 1, 2] 7), (.live [5, 1, 2] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n6d1m7u0_2 (join4 p1203p0312q0n6d1m7u1_2 (join4 p1203p0312q0n6d1m7u2_1_3 (join4 p1203p0312q0n6d1m7u3_1_2 (join4 p1203p0312q0n6d1m7u4_1_2 (join4 p1203p0312q0n6d1m7u5_1_2 doneSum4))))))
theorem p1203p0312q0n6d1m7u0_3 : value p1203 p0312 0 6 1 (.live [0, 3] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u1_3 : value p1203 p0312 0 6 1 (.live [1, 3] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m6u2_3 : value p1203 p0312 0 6 1 (.live [2, 3] 6) = 0 :=
  forced_value p1203 p0312 0 6 1 6 [2, 3] (by decide +kernel)
theorem p1203p0312q0n6d1m7u3 : value p1203 p0312 0 6 1 (.live [3] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u4 : value p1203 p0312 0 6 1 (.live [4] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u5 : value p1203 p0312 0 6 1 (.live [5] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n5d2m3u2_1_3 : value p1203 p0312 0 5 2 (.live [2, 1, 3] 3) = 35 := by
  refine node p1203 p0312 (states := [(.live [0, 3] 7), (.live [1, 3] 7), (.live [2, 3] 6), (.live [3] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n6d1m7u0_3 (join4 p1203p0312q0n6d1m7u1_3 (join4 p1203p0312q0n6d1m6u2_3 (join4 p1203p0312q0n6d1m7u3 (join4 p1203p0312q0n6d1m7u4 (join4 p1203p0312q0n6d1m7u5 doneSum4))))))
theorem p1203p0312q0n6d1m6u0_4 : value p1203 p0312 0 6 1 (.live [0, 4] 6) = 0 :=
  forced_value p1203 p0312 0 6 1 6 [0, 4] (by decide +kernel)
theorem p1203p0312q0n6d1m6u1_4 : value p1203 p0312 0 6 1 (.live [1, 4] 6) = 0 :=
  forced_value p1203 p0312 0 6 1 6 [1, 4] (by decide +kernel)
theorem p1203p0312q0n6d1m7u2_4 : value p1203 p0312 0 6 1 (.live [2, 4] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u3_4 : value p1203 p0312 0 6 1 (.live [3, 4] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n5d2m3u3_1_2 : value p1203 p0312 0 5 2 (.live [3, 1, 2] 3) = 28 := by
  refine node p1203 p0312 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 7), (.live [3, 4] 7), (.live [4] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n6d1m6u0_4 (join4 p1203p0312q0n6d1m6u1_4 (join4 p1203p0312q0n6d1m7u2_4 (join4 p1203p0312q0n6d1m7u3_4 (join4 p1203p0312q0n6d1m7u4 (join4 p1203p0312q0n6d1m7u5 doneSum4))))))
theorem p1203p0312q0n6d1m6u0_5 : value p1203 p0312 0 6 1 (.live [0, 5] 6) = 0 :=
  forced_value p1203 p0312 0 6 1 6 [0, 5] (by decide +kernel)
theorem p1203p0312q0n6d1m6u1_5 : value p1203 p0312 0 6 1 (.live [1, 5] 6) = 0 :=
  forced_value p1203 p0312 0 6 1 6 [1, 5] (by decide +kernel)
theorem p1203p0312q0n6d1m7u2_5 : value p1203 p0312 0 6 1 (.live [2, 5] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u3_5 : value p1203 p0312 0 6 1 (.live [3, 5] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n6d1m7u4_5 : value p1203 p0312 0 6 1 (.live [4, 5] 7) = 7 := by
  decide +kernel
theorem p1203p0312q0n5d2m3u4_1_2 : value p1203 p0312 0 5 2 (.live [4, 1, 2] 3) = 28 := by
  refine node p1203 p0312 (states := [(.live [0, 5] 6), (.live [1, 5] 6), (.live [2, 5] 7), (.live [3, 5] 7), (.live [4, 5] 7), (.live [5] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n6d1m6u0_5 (join4 p1203p0312q0n6d1m6u1_5 (join4 p1203p0312q0n6d1m7u2_5 (join4 p1203p0312q0n6d1m7u3_5 (join4 p1203p0312q0n6d1m7u4_5 (join4 p1203p0312q0n6d1m7u5 doneSum4))))))
theorem p1203p0312q0n4d3m1u1_2 : value p1203 p0312 0 4 3 (.live [1, 2] 1) = 162 := by
  refine node p1203 p0312 (states := [(.live [0, 2] 3), (.live [1, 2] 3), (.live [2, 1, 3] 3), (.live [3, 1, 2] 3), (.live [4, 1, 2] 3)]) (by decide +kernel) ?_
  exact (join4 p1203p0312q0n5d2m3u0_2 (join4 p1203p0312q0n5d2m3u1_2 (join4 p1203p0312q0n5d2m3u2_1_3 (join4 p1203p0312q0n5d2m3u3_1_2 (join4 p1203p0312q0n5d2m3u4_1_2 doneSum4)))))
theorem p1203p0312p1203q0r3 : (dpRun 4 p1203 p0312 p1203 3).1 = 162 := by
  exact low_end p1203 p0312 p1203 3 (u := [1, 2]) (by decide) (by decide +kernel) p1203p0312q0n4d3m1u1_2
theorem beatp1203p0312 :
    (dpRun 4 p1203 p3120 p1203 5).2 * (dpRun 4 p1203 p0312 p0312 3).2 <
    (dpRun 4 p1203 p3120 p3120 5).1 * (dpRun 4 p1203 p0312 p1203 3).1 := by
  exact strict p1203p3120p1203q1r5 p1203p0312p0312q1r3 p1203p3120p3120q0r5 p1203p0312p1203q0r3 (by decide)
theorem p1203p1230q1n6d3m7u0_1 : value p1203 p1230 1 6 3 (.live [0, 1] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [0, 1] (by decide +kernel)
theorem p1203p1230q1n6d3m7u1_0_3 : value p1203 p1230 1 6 3 (.live [1, 0, 3] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [1, 0, 3] (by decide +kernel)
theorem p1203p1230q1n6d3m7u2_0_3 : value p1203 p1230 1 6 3 (.live [2, 0, 3] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [2, 0, 3] (by decide +kernel)
theorem p1203p1230q1n6d3m7u3_0 : value p1203 p1230 1 6 3 (.live [3, 0] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [3, 0] (by decide +kernel)
theorem p1203p1230q1n6d3m7u4_0 : value p1203 p1230 1 6 3 (.live [4, 0] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [4, 0] (by decide +kernel)
theorem p1203p1230q1n6d3m7u5_0 : value p1203 p1230 1 6 3 (.live [5, 0] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [5, 0] (by decide +kernel)
theorem p1203p1230q1n5d4m3u0_2 : value p1203 p1230 1 5 4 (.live [0, 2] 3) = 3024 := by
  refine node p1203 p1230 (states := [(.live [0, 1] 7), (.live [1, 0, 3] 7), (.live [2, 0, 3] 7), (.live [3, 0] 7), (.live [4, 0] 7), (.live [5, 0] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p1230q1n6d3m7u0_1 (join4 p1203p1230q1n6d3m7u1_0_3 (join4 p1203p1230q1n6d3m7u2_0_3 (join4 p1203p1230q1n6d3m7u3_0 (join4 p1203p1230q1n6d3m7u4_0 (join4 p1203p1230q1n6d3m7u5_0 doneSum4))))))
theorem p1203p1230q1n6d3m7u0_2 : value p1203 p1230 1 6 3 (.live [0, 2] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [0, 2] (by decide +kernel)
theorem p1203p1230q1n6d3m7u1_2 : value p1203 p1230 1 6 3 (.live [1, 2] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [1, 2] (by decide +kernel)
theorem p1203p1230q1n6d3m7u2_1_3 : value p1203 p1230 1 6 3 (.live [2, 1, 3] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [2, 1, 3] (by decide +kernel)
theorem p1203p1230q1n6d3m7u3_1 : value p1203 p1230 1 6 3 (.live [3, 1] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [3, 1] (by decide +kernel)
theorem p1203p1230q1n6d3m7u4_1 : value p1203 p1230 1 6 3 (.live [4, 1] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [4, 1] (by decide +kernel)
theorem p1203p1230q1n6d3m7u5_1 : value p1203 p1230 1 6 3 (.live [5, 1] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [5, 1] (by decide +kernel)
theorem p1203p1230q1n5d4m3u1_2 : value p1203 p1230 1 5 4 (.live [1, 2] 3) = 3024 := by
  refine node p1203 p1230 (states := [(.live [0, 2] 7), (.live [1, 2] 7), (.live [2, 1, 3] 7), (.live [3, 1] 7), (.live [4, 1] 7), (.live [5, 1] 7)]) (by decide +kernel) ?_
  exact (join4 p1203p1230q1n6d3m7u0_2 (join4 p1203p1230q1n6d3m7u1_2 (join4 p1203p1230q1n6d3m7u2_1_3 (join4 p1203p1230q1n6d3m7u3_1 (join4 p1203p1230q1n6d3m7u4_1 (join4 p1203p1230q1n6d3m7u5_1 doneSum4))))))
theorem p1203p1230q1n6d3m7u0_3 : value p1203 p1230 1 6 3 (.live [0, 3] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [0, 3] (by decide +kernel)
theorem p1203p1230q1n6d3m7u1_3 : value p1203 p1230 1 6 3 (.live [1, 3] 7) = 504 :=
  forced_value p1203 p1230 1 6 3 7 [1, 3] (by decide +kernel)
end Races.Cert
