import Races30.Endpoints
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
lemma join {f : DPState → ℕ} {x : DPState} {xs : List DPState} {z t : ℕ}
    (h : f x = z) (g : (xs.map f).sum = t) : ((x :: xs).map f).sum = z + t := by
  rw [List.map_cons,List.sum_cons,h,g]
lemma doneSum {f : DPState → ℕ} : (([] : List DPState).map f).sum = 0 := rfl

def p012 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
def p021 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
def p102 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
def p120 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
def p201 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 2 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
def p210 : Equiv.Perm (Fin 3) := (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
theorem p012p201q1n8d1m4u0_1 : value p012 p201 1 8 1 (.live [0, 1] 4) = 8 := by
  decide +kernel
theorem p012p201q1n8d1m4u1 : value p012 p201 1 8 1 (.live [1] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u2 : value p012 p201 1 8 1 (.live [2] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u3 : value p012 p201 1 8 1 (.live [3] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u4 : value p012 p201 1 8 1 (.live [4] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u5 : value p012 p201 1 8 1 (.live [5] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u6 : value p012 p201 1 8 1 (.live [6] 4) = 0 := by
  decide +kernel
theorem p012p201q1n8d1m4u7 : value p012 p201 1 8 1 (.live [7] 4) = 0 := by
  decide +kernel
theorem p012p201q1n7d2m2u0_1 : value p012 p201 1 7 2 (.live [0, 1] 2) = 8 := by
  refine node p012 p201 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_1 (join p012p201q1n8d1m4u1 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m3u1 : value p012 p201 1 7 2 (.live [1] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [1] (by decide +kernel)
theorem p012p201q1n8d1m4u0_3 : value p012 p201 1 8 1 (.live [0, 3] 4) = 6 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_3 : value p012 p201 1 8 1 (.live [1, 3] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u2_3 : value p012 p201 1 8 1 (.live [2, 3] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u2 : value p012 p201 1 7 2 (.live [2] 2) = 21 := by
  refine node p012 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_3 (join p012p201q1n8d1m4u1_3 (join p012p201q1n8d1m4u2_3 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n8d1m4u0_4 : value p012 p201 1 8 1 (.live [0, 4] 4) = 5 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_4 : value p012 p201 1 8 1 (.live [1, 4] 4) = 6 := by
  decide +kernel
theorem p012p201q1n8d1m4u2_4 : value p012 p201 1 8 1 (.live [2, 4] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u3_4 : value p012 p201 1 8 1 (.live [3, 4] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u3 : value p012 p201 1 7 2 (.live [3] 2) = 26 := by
  refine node p012 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_4 (join p012p201q1n8d1m4u1_4 (join p012p201q1n8d1m4u2_4 (join p012p201q1n8d1m4u3_4 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n8d1m4u0_5 : value p012 p201 1 8 1 (.live [0, 5] 4) = 4 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_5 : value p012 p201 1 8 1 (.live [1, 5] 4) = 5 := by
  decide +kernel
theorem p012p201q1n8d1m4u2_5 : value p012 p201 1 8 1 (.live [2, 5] 4) = 6 := by
  decide +kernel
theorem p012p201q1n8d1m4u3_5 : value p012 p201 1 8 1 (.live [3, 5] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u4_5 : value p012 p201 1 8 1 (.live [4, 5] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u4 : value p012 p201 1 7 2 (.live [4] 2) = 30 := by
  refine node p012 p201 (states := [(.live [0, 5] 4), (.live [1, 5] 4), (.live [2, 5] 4), (.live [3, 5] 4), (.live [4, 5] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_5 (join p012p201q1n8d1m4u1_5 (join p012p201q1n8d1m4u2_5 (join p012p201q1n8d1m4u3_5 (join p012p201q1n8d1m4u4_5 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n8d1m4u0_6 : value p012 p201 1 8 1 (.live [0, 6] 4) = 3 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_6 : value p012 p201 1 8 1 (.live [1, 6] 4) = 4 := by
  decide +kernel
theorem p012p201q1n8d1m4u2_6 : value p012 p201 1 8 1 (.live [2, 6] 4) = 5 := by
  decide +kernel
theorem p012p201q1n8d1m4u3_6 : value p012 p201 1 8 1 (.live [3, 6] 4) = 6 := by
  decide +kernel
theorem p012p201q1n8d1m4u4_6 : value p012 p201 1 8 1 (.live [4, 6] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u5_6 : value p012 p201 1 8 1 (.live [5, 6] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u5 : value p012 p201 1 7 2 (.live [5] 2) = 33 := by
  refine node p012 p201 (states := [(.live [0, 6] 4), (.live [1, 6] 4), (.live [2, 6] 4), (.live [3, 6] 4), (.live [4, 6] 4), (.live [5, 6] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_6 (join p012p201q1n8d1m4u1_6 (join p012p201q1n8d1m4u2_6 (join p012p201q1n8d1m4u3_6 (join p012p201q1n8d1m4u4_6 (join p012p201q1n8d1m4u5_6 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n8d1m4u0_7 : value p012 p201 1 8 1 (.live [0, 7] 4) = 2 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_7 : value p012 p201 1 8 1 (.live [1, 7] 4) = 3 := by
  decide +kernel
theorem p012p201q1n8d1m4u2_7 : value p012 p201 1 8 1 (.live [2, 7] 4) = 4 := by
  decide +kernel
theorem p012p201q1n8d1m4u3_7 : value p012 p201 1 8 1 (.live [3, 7] 4) = 5 := by
  decide +kernel
theorem p012p201q1n8d1m4u4_7 : value p012 p201 1 8 1 (.live [4, 7] 4) = 6 := by
  decide +kernel
theorem p012p201q1n8d1m4u5_7 : value p012 p201 1 8 1 (.live [5, 7] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u6_7 : value p012 p201 1 8 1 (.live [6, 7] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u6 : value p012 p201 1 7 2 (.live [6] 2) = 35 := by
  refine node p012 p201 (states := [(.live [0, 7] 4), (.live [1, 7] 4), (.live [2, 7] 4), (.live [3, 7] 4), (.live [4, 7] 4), (.live [5, 7] 4), (.live [6, 7] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_7 (join p012p201q1n8d1m4u1_7 (join p012p201q1n8d1m4u2_7 (join p012p201q1n8d1m4u3_7 (join p012p201q1n8d1m4u4_7 (join p012p201q1n8d1m4u5_7 (join p012p201q1n8d1m4u6_7 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n6d3m1u0_1 : value p012 p201 1 6 3 (.live [0, 1] 1) = 225 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 2), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_1 (join p012p201q1n7d2m3u1 (join p012p201q1n7d2m2u2 (join p012p201q1n7d2m2u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n7d2m3u0_3 : value p012 p201 1 7 2 (.live [0, 3] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [0, 3] (by decide +kernel)
theorem p012p201q1n7d2m3u1_3 : value p012 p201 1 7 2 (.live [1, 3] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [1, 3] (by decide +kernel)
theorem p012p201q1n7d2m3u2_3 : value p012 p201 1 7 2 (.live [2, 3] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [2, 3] (by decide +kernel)
theorem p012p201q1n7d2m3u3 : value p012 p201 1 7 2 (.live [3] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [3] (by decide +kernel)
theorem p012p201q1n7d2m3u4 : value p012 p201 1 7 2 (.live [4] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [4] (by decide +kernel)
theorem p012p201q1n7d2m3u5 : value p012 p201 1 7 2 (.live [5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [5] (by decide +kernel)
theorem p012p201q1n7d2m3u6 : value p012 p201 1 7 2 (.live [6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [6] (by decide +kernel)
theorem p012p201q1n6d3m1u2 : value p012 p201 1 6 3 (.live [2] 1) = 504 := by
  refine node p012 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m3u0_3 (join p012p201q1n7d2m3u1_3 (join p012p201q1n7d2m3u2_3 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m3u5 (join p012p201q1n7d2m3u6 doneSum)))))))
theorem p012p201q1n7d2m3u0_4 : value p012 p201 1 7 2 (.live [0, 4] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [0, 4] (by decide +kernel)
theorem p012p201q1n7d2m3u1_4 : value p012 p201 1 7 2 (.live [1, 4] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [1, 4] (by decide +kernel)
theorem p012p201q1n7d2m3u2_4 : value p012 p201 1 7 2 (.live [2, 4] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [2, 4] (by decide +kernel)
theorem p012p201q1n7d2m3u3_4 : value p012 p201 1 7 2 (.live [3, 4] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [3, 4] (by decide +kernel)
theorem p012p201q1n6d3m1u3 : value p012 p201 1 6 3 (.live [3] 1) = 504 := by
  refine node p012 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m3u0_4 (join p012p201q1n7d2m3u1_4 (join p012p201q1n7d2m3u2_4 (join p012p201q1n7d2m3u3_4 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m3u5 (join p012p201q1n7d2m3u6 doneSum)))))))
theorem p012p201q1n7d2m3u0_5 : value p012 p201 1 7 2 (.live [0, 5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [0, 5] (by decide +kernel)
theorem p012p201q1n7d2m3u1_5 : value p012 p201 1 7 2 (.live [1, 5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [1, 5] (by decide +kernel)
theorem p012p201q1n7d2m3u2_5 : value p012 p201 1 7 2 (.live [2, 5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [2, 5] (by decide +kernel)
theorem p012p201q1n7d2m3u3_5 : value p012 p201 1 7 2 (.live [3, 5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [3, 5] (by decide +kernel)
theorem p012p201q1n7d2m3u4_5 : value p012 p201 1 7 2 (.live [4, 5] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [4, 5] (by decide +kernel)
theorem p012p201q1n6d3m1u4 : value p012 p201 1 6 3 (.live [4] 1) = 504 := by
  refine node p012 p201 (states := [(.live [0, 5] 3), (.live [1, 5] 3), (.live [2, 5] 3), (.live [3, 5] 3), (.live [4, 5] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m3u0_5 (join p012p201q1n7d2m3u1_5 (join p012p201q1n7d2m3u2_5 (join p012p201q1n7d2m3u3_5 (join p012p201q1n7d2m3u4_5 (join p012p201q1n7d2m3u5 (join p012p201q1n7d2m3u6 doneSum)))))))
theorem p012p201q1n7d2m3u0_6 : value p012 p201 1 7 2 (.live [0, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [0, 6] (by decide +kernel)
theorem p012p201q1n7d2m3u1_6 : value p012 p201 1 7 2 (.live [1, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [1, 6] (by decide +kernel)
theorem p012p201q1n7d2m3u2_6 : value p012 p201 1 7 2 (.live [2, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [2, 6] (by decide +kernel)
theorem p012p201q1n7d2m3u3_6 : value p012 p201 1 7 2 (.live [3, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [3, 6] (by decide +kernel)
theorem p012p201q1n7d2m3u4_6 : value p012 p201 1 7 2 (.live [4, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [4, 6] (by decide +kernel)
theorem p012p201q1n7d2m3u5_6 : value p012 p201 1 7 2 (.live [5, 6] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [5, 6] (by decide +kernel)
theorem p012p201q1n6d3m1u5 : value p012 p201 1 6 3 (.live [5] 1) = 504 := by
  refine node p012 p201 (states := [(.live [0, 6] 3), (.live [1, 6] 3), (.live [2, 6] 3), (.live [3, 6] 3), (.live [4, 6] 3), (.live [5, 6] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m3u0_6 (join p012p201q1n7d2m3u1_6 (join p012p201q1n7d2m3u2_6 (join p012p201q1n7d2m3u3_6 (join p012p201q1n7d2m3u4_6 (join p012p201q1n7d2m3u5_6 (join p012p201q1n7d2m3u6 doneSum)))))))
theorem p012p201q1n5d4m4u0_1 : value p012 p201 1 5 4 (.live [0, 1] 4) = 2241 := by
  refine node p012 p201 (states := [(.live [0, 1] 1), .dead, (.live [2] 1), (.live [3] 1), (.live [4] 1), (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_1 (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u2 (join p012p201q1n6d3m1u3 (join p012p201q1n6d3m1u4 (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n5d4m4u1 : value p012 p201 1 5 4 (.live [1] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) doneSum))))))
theorem p012p201q1n5d4m4u2 : value p012 p201 1 5 4 (.live [2] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) doneSum))))))
theorem p012p201q1n5d4m4u3 : value p012 p201 1 5 4 (.live [3] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) doneSum))))))
theorem p012p201q1n5d4m4u4 : value p012 p201 1 5 4 (.live [4] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) doneSum))))))
theorem p012p201q1n4d5m2u0_1 : value p012 p201 1 4 5 (.live [0, 1] 2) = 2241 := by
  refine node p012 p201 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n5d4m4u0_1 (join p012p201q1n5d4m4u1 (join p012p201q1n5d4m4u2 (join p012p201q1n5d4m4u3 (join p012p201q1n5d4m4u4 doneSum)))))
theorem p012p201q1n4d5m3u1 : value p012 p201 1 4 5 (.live [1] 3) = 15120 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 1 5 4) (join (full p012 p201 1 5 4) (join (full p012 p201 1 5 4) (join (full p012 p201 1 5 4) (join (full p012 p201 1 5 4) doneSum)))))
theorem p012p201q1n5d4m4u0_3 : value p012 p201 1 5 4 (.live [0, 3] 4) = 1233 := by
  refine node p012 p201 (states := [(.live [0, 1] 1), .dead, .dead, .dead, (.live [4] 1), (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_1 (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u4 (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n7d2m3u2 : value p012 p201 1 7 2 (.live [2] 3) = 72 :=
  forced_value p012 p201 1 7 2 3 [2] (by decide +kernel)
theorem p012p201q1n6d3m1u0_2 : value p012 p201 1 6 3 (.live [0, 2] 1) = 276 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_1 (join p012p201q1n7d2m3u1 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m2u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n7d2m2u0_2 : value p012 p201 1 7 2 (.live [0, 2] 2) = 8 := by
  refine node p012 p201 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_1 (join p012p201q1n8d1m4u1 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n8d1m4u0_2 : value p012 p201 1 8 1 (.live [0, 2] 4) = 7 := by
  decide +kernel
theorem p012p201q1n8d1m4u1_2 : value p012 p201 1 8 1 (.live [1, 2] 4) = 8 := by
  decide +kernel
theorem p012p201q1n7d2m2u1_2 : value p012 p201 1 7 2 (.live [1, 2] 2) = 15 := by
  refine node p012 p201 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_2 (join p012p201q1n8d1m4u1_2 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n6d3m1u1_2 : value p012 p201 1 6 3 (.live [1, 2] 1) = 219 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 2), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_2 (join p012p201q1n7d2m2u1_2 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m2u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n5d4m4u1_3 : value p012 p201 1 5 4 (.live [1, 3] 4) = 1503 := by
  refine node p012 p201 (states := [(.live [0, 2] 1), (.live [1, 2] 1), .dead, .dead, (.live [4] 1), (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_2 (join p012p201q1n6d3m1u1_2 (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u4 (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n6d3m1u0_3 : value p012 p201 1 6 3 (.live [0, 3] 1) = 322 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_1 (join p012p201q1n7d2m3u1 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n6d3m1u1_3 : value p012 p201 1 6 3 (.live [1, 3] 1) = 265 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_2 (join p012p201q1n7d2m2u1_2 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n7d2m2u0_3 : value p012 p201 1 7 2 (.live [0, 3] 2) = 8 := by
  refine node p012 p201 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_1 (join p012p201q1n8d1m4u1 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m2u1_3 : value p012 p201 1 7 2 (.live [1, 3] 2) = 15 := by
  refine node p012 p201 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_2 (join p012p201q1n8d1m4u1_2 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m2u2_3 : value p012 p201 1 7 2 (.live [2, 3] 2) = 21 := by
  refine node p012 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_3 (join p012p201q1n8d1m4u1_3 (join p012p201q1n8d1m4u2_3 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n6d3m1u2_3 : value p012 p201 1 6 3 (.live [2, 3] 1) = 214 := by
  refine node p012 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3] 3), (.live [4] 2), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_3 (join p012p201q1n7d2m2u1_3 (join p012p201q1n7d2m2u2_3 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m2u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n5d4m4u2_3 : value p012 p201 1 5 4 (.live [2, 3] 4) = 1809 := by
  refine node p012 p201 (states := [(.live [0, 3] 1), (.live [1, 3] 1), (.live [2, 3] 1), .dead, (.live [4] 1), (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_3 (join p012p201q1n6d3m1u1_3 (join p012p201q1n6d3m1u2_3 (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u4 (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n4d5m2u2 : value p012 p201 1 4 5 (.live [2] 2) = 4545 := by
  refine node p012 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n5d4m4u0_3 (join p012p201q1n5d4m4u1_3 (join p012p201q1n5d4m4u2_3 (join p012p201q1n5d4m4u3 (join p012p201q1n5d4m4u4 doneSum)))))
theorem p012p201q1n5d4m4u0_4 : value p012 p201 1 5 4 (.live [0, 4] 4) = 729 := by
  refine node p012 p201 (states := [(.live [0, 1] 1), .dead, .dead, .dead, .dead, (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_1 (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n5d4m4u1_4 : value p012 p201 1 5 4 (.live [1, 4] 4) = 999 := by
  refine node p012 p201 (states := [(.live [0, 2] 1), (.live [1, 2] 1), .dead, .dead, .dead, (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_2 (join p012p201q1n6d3m1u1_2 (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n5d4m4u2_4 : value p012 p201 1 5 4 (.live [2, 4] 4) = 1305 := by
  refine node p012 p201 (states := [(.live [0, 3] 1), (.live [1, 3] 1), (.live [2, 3] 1), .dead, .dead, (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_3 (join p012p201q1n6d3m1u1_3 (join p012p201q1n6d3m1u2_3 (join (dead p012 p201 1 6 3) (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n6d3m1u0_4 : value p012 p201 1 6 3 (.live [0, 4] 1) = 364 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_1 (join p012p201q1n7d2m3u1 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n6d3m1u1_4 : value p012 p201 1 6 3 (.live [1, 4] 1) = 307 := by
  refine node p012 p201 (states := [(.live [0, 2] 2), (.live [1, 2] 2), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_2 (join p012p201q1n7d2m2u1_2 (join p012p201q1n7d2m3u2 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n6d3m1u2_4 : value p012 p201 1 6 3 (.live [2, 4] 1) = 256 := by
  refine node p012 p201 (states := [(.live [0, 3] 2), (.live [1, 3] 2), (.live [2, 3] 2), (.live [3] 3), (.live [4] 3), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_3 (join p012p201q1n7d2m2u1_3 (join p012p201q1n7d2m2u2_3 (join p012p201q1n7d2m3u3 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n7d2m2u0_4 : value p012 p201 1 7 2 (.live [0, 4] 2) = 8 := by
  refine node p012 p201 (states := [(.live [0, 1] 4), (.live [1] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_1 (join p012p201q1n8d1m4u1 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m2u1_4 : value p012 p201 1 7 2 (.live [1, 4] 2) = 15 := by
  refine node p012 p201 (states := [(.live [0, 2] 4), (.live [1, 2] 4), (.live [2] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_2 (join p012p201q1n8d1m4u1_2 (join p012p201q1n8d1m4u2 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m2u2_4 : value p012 p201 1 7 2 (.live [2, 4] 2) = 21 := by
  refine node p012 p201 (states := [(.live [0, 3] 4), (.live [1, 3] 4), (.live [2, 3] 4), (.live [3] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_3 (join p012p201q1n8d1m4u1_3 (join p012p201q1n8d1m4u2_3 (join p012p201q1n8d1m4u3 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n7d2m2u3_4 : value p012 p201 1 7 2 (.live [3, 4] 2) = 26 := by
  refine node p012 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4), (.live [5] 4), (.live [6] 4), (.live [7] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n8d1m4u0_4 (join p012p201q1n8d1m4u1_4 (join p012p201q1n8d1m4u2_4 (join p012p201q1n8d1m4u3_4 (join p012p201q1n8d1m4u4 (join p012p201q1n8d1m4u5 (join p012p201q1n8d1m4u6 (join p012p201q1n8d1m4u7 doneSum))))))))
theorem p012p201q1n6d3m1u3_4 : value p012 p201 1 6 3 (.live [3, 4] 1) = 210 := by
  refine node p012 p201 (states := [(.live [0, 4] 2), (.live [1, 4] 2), (.live [2, 4] 2), (.live [3, 4] 2), (.live [4] 3), (.live [5] 2), (.live [6] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n7d2m2u0_4 (join p012p201q1n7d2m2u1_4 (join p012p201q1n7d2m2u2_4 (join p012p201q1n7d2m2u3_4 (join p012p201q1n7d2m3u4 (join p012p201q1n7d2m2u5 (join p012p201q1n7d2m2u6 doneSum)))))))
theorem p012p201q1n5d4m4u3_4 : value p012 p201 1 5 4 (.live [3, 4] 4) = 1641 := by
  refine node p012 p201 (states := [(.live [0, 4] 1), (.live [1, 4] 1), (.live [2, 4] 1), (.live [3, 4] 1), .dead, (.live [5] 1)]) (by decide +kernel) ?_
  exact (join p012p201q1n6d3m1u0_4 (join p012p201q1n6d3m1u1_4 (join p012p201q1n6d3m1u2_4 (join p012p201q1n6d3m1u3_4 (join (dead p012 p201 1 6 3) (join p012p201q1n6d3m1u5 doneSum))))))
theorem p012p201q1n4d5m2u3 : value p012 p201 1 4 5 (.live [3] 2) = 4674 := by
  refine node p012 p201 (states := [(.live [0, 4] 4), (.live [1, 4] 4), (.live [2, 4] 4), (.live [3, 4] 4), (.live [4] 4)]) (by decide +kernel) ?_
  exact (join p012p201q1n5d4m4u0_4 (join p012p201q1n5d4m4u1_4 (join p012p201q1n5d4m4u2_4 (join p012p201q1n5d4m4u3_4 (join p012p201q1n5d4m4u4 doneSum)))))
theorem p012p201q1n3d6m1u0_1 : value p012 p201 1 3 6 (.live [0, 1] 1) = 26580 := by
  refine node p012 p201 (states := [(.live [0, 1] 2), (.live [1] 3), (.live [2] 2), (.live [3] 2)]) (by decide +kernel) ?_
  exact (join p012p201q1n4d5m2u0_1 (join p012p201q1n4d5m3u1 (join p012p201q1n4d5m2u2 (join p012p201q1n4d5m2u3 doneSum))))
theorem p012p201p012q1r6 : (dpRun 3 p012 p201 p012 6).2 = 26580 := by
  exact high_end p012 p201 p012 6 (u := [0, 1]) (by decide) (by decide +kernel) p012p201q1n3d6m1u0_1
theorem p012p021q1n5d1m4u0_1 : value p012 p021 1 5 1 (.live [0, 1] 4) = 1 := by
  decide +kernel
theorem p012p021q1n5d1m4u1_0 : value p012 p021 1 5 1 (.live [1, 0] 4) = 1 := by
  decide +kernel
theorem p012p021q1n5d1m4u2_0 : value p012 p021 1 5 1 (.live [2, 0] 4) = 1 := by
  decide +kernel
theorem p012p021q1n5d1m4u3_0 : value p012 p021 1 5 1 (.live [3, 0] 4) = 1 := by
  decide +kernel
theorem p012p021q1n5d1m4u4_0 : value p012 p021 1 5 1 (.live [4, 0] 4) = 1 := by
  decide +kernel
theorem p012p021q1n4d2m2u0_1 : value p012 p021 1 4 2 (.live [0, 1] 2) = 5 := by
  refine node p012 p021 (states := [(.live [0, 1] 4), (.live [1, 0] 4), (.live [2, 0] 4), (.live [3, 0] 4), (.live [4, 0] 4)]) (by decide +kernel) ?_
  exact (join p012p021q1n5d1m4u0_1 (join p012p021q1n5d1m4u1_0 (join p012p021q1n5d1m4u2_0 (join p012p021q1n5d1m4u3_0 (join p012p021q1n5d1m4u4_0 doneSum)))))
theorem p012p021q1n4d2m3u1_0 : value p012 p021 1 4 2 (.live [1, 0] 3) = 30 :=
  forced_value p012 p021 1 4 2 3 [1, 0] (by decide +kernel)
theorem p012p021q1n4d2m3u2_0 : value p012 p021 1 4 2 (.live [2, 0] 3) = 30 :=
  forced_value p012 p021 1 4 2 3 [2, 0] (by decide +kernel)
theorem p012p021q1n4d2m3u3_0 : value p012 p021 1 4 2 (.live [3, 0] 3) = 30 :=
  forced_value p012 p021 1 4 2 3 [3, 0] (by decide +kernel)
theorem p012p021q1n3d3m1u0_2 : value p012 p021 1 3 3 (.live [0, 2] 1) = 95 := by
  refine node p012 p021 (states := [(.live [0, 1] 2), (.live [1, 0] 3), (.live [2, 0] 3), (.live [3, 0] 3)]) (by decide +kernel) ?_
  exact (join p012p021q1n4d2m2u0_1 (join p012p021q1n4d2m3u1_0 (join p012p021q1n4d2m3u2_0 (join p012p021q1n4d2m3u3_0 doneSum))))
theorem p012p021p021q1r3 : (dpRun 3 p012 p021 p021 3).2 = 95 := by
  exact high_end p012 p021 p021 3 (u := [0, 2]) (by decide) (by decide +kernel) p012p021q1n3d3m1u0_2
theorem p012p201q0n8d1m6u0_1 : value p012 p201 0 8 1 (.live [0, 1] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 1] (by decide +kernel)
theorem p012p201q0n8d1m6u2 : value p012 p201 0 8 1 (.live [2] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [2] (by decide +kernel)
theorem p012p201q0n8d1m6u3 : value p012 p201 0 8 1 (.live [3] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [3] (by decide +kernel)
theorem p012p201q0n8d1m6u4 : value p012 p201 0 8 1 (.live [4] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [4] (by decide +kernel)
theorem p012p201q0n8d1m6u5 : value p012 p201 0 8 1 (.live [5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [5] (by decide +kernel)
theorem p012p201q0n8d1m6u6 : value p012 p201 0 8 1 (.live [6] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [6] (by decide +kernel)
theorem p012p201q0n8d1m6u7 : value p012 p201 0 8 1 (.live [7] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [7] (by decide +kernel)
theorem p012p201q0n7d2m3u0_1 : value p012 p201 0 7 2 (.live [0, 1] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, (.live [2] 6), (.live [3] 6), (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u2 (join p012p201q0n8d1m6u3 (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u1 : value p012 p201 0 7 2 (.live [1] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n7d2m3u2 : value p012 p201 0 7 2 (.live [2] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n7d2m3u3 : value p012 p201 0 7 2 (.live [3] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n7d2m3u4 : value p012 p201 0 7 2 (.live [4] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n7d2m3u5 : value p012 p201 0 7 2 (.live [5] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n7d2m3u6 : value p012 p201 0 7 2 (.live [6] 3) = 72 := by
  refine node p012 p201 (states := [.full, .full, .full, .full, .full, .full, .full, .full]) (by decide +kernel) ?_
  exact (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) doneSum))))))))
theorem p012p201q0n6d3m5u0_1 : value p012 p201 0 6 3 (.live [0, 1] 5) = 441 := by
  refine node p012 p201 (states := [(.live [0, 1] 3), (.live [1] 3), (.live [2] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_1 (join p012p201q0n7d2m3u1 (join p012p201q0n7d2m3u2 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n6d3m4u1 : value p012 p201 0 6 3 (.live [1] 4) = 0 := by
  refine node p012 p201 (states := [.dead, .dead, .dead, .dead, .dead, .dead, .dead]) (by decide +kernel) ?_
  exact (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) (join (dead p012 p201 0 7 2) doneSum)))))))
theorem p012p201q0n7d2m3u0_3 : value p012 p201 0 7 2 (.live [0, 3] 3) = 27 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, .full, (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n8d1m6u0_2 : value p012 p201 0 8 1 (.live [0, 2] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 2] (by decide +kernel)
theorem p012p201q0n8d1m6u1_2 : value p012 p201 0 8 1 (.live [1, 2] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [1, 2] (by decide +kernel)
theorem p012p201q0n7d2m3u1_3 : value p012 p201 0 7 2 (.live [1, 3] 3) = 18 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_2 (join p012p201q0n8d1m6u1_2 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n8d1m6u0_3 : value p012 p201 0 8 1 (.live [0, 3] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 3] (by decide +kernel)
theorem p012p201q0n8d1m6u1_3 : value p012 p201 0 8 1 (.live [1, 3] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [1, 3] (by decide +kernel)
theorem p012p201q0n8d1m6u2_3 : value p012 p201 0 8 1 (.live [2, 3] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [2, 3] (by decide +kernel)
theorem p012p201q0n7d2m3u2_3 : value p012 p201 0 7 2 (.live [2, 3] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, (.live [4] 6), (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_3 (join p012p201q0n8d1m6u1_3 (join p012p201q0n8d1m6u2_3 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u4 (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n6d3m5u2 : value p012 p201 0 6 3 (.live [2] 5) = 342 := by
  refine node p012 p201 (states := [(.live [0, 3] 3), (.live [1, 3] 3), (.live [2, 3] 3), (.live [3] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_3 (join p012p201q0n7d2m3u1_3 (join p012p201q0n7d2m3u2_3 (join p012p201q0n7d2m3u3 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n7d2m3u0_4 : value p012 p201 0 7 2 (.live [0, 4] 3) = 36 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, .full, .full, (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u1_4 : value p012 p201 0 7 2 (.live [1, 4] 3) = 27 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, .full, (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_2 (join p012p201q0n8d1m6u1_2 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u2_4 : value p012 p201 0 7 2 (.live [2, 4] 3) = 18 := by
  refine node p012 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, .full, (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_3 (join p012p201q0n8d1m6u1_3 (join p012p201q0n8d1m6u2_3 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n8d1m6u0_4 : value p012 p201 0 8 1 (.live [0, 4] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 4] (by decide +kernel)
theorem p012p201q0n8d1m6u1_4 : value p012 p201 0 8 1 (.live [1, 4] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [1, 4] (by decide +kernel)
theorem p012p201q0n8d1m6u2_4 : value p012 p201 0 8 1 (.live [2, 4] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [2, 4] (by decide +kernel)
theorem p012p201q0n8d1m6u3_4 : value p012 p201 0 8 1 (.live [3, 4] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [3, 4] (by decide +kernel)
theorem p012p201q0n7d2m3u3_4 : value p012 p201 0 7 2 (.live [3, 4] 3) = 9 := by
  refine node p012 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), .full, (.live [5] 6), (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_4 (join p012p201q0n8d1m6u1_4 (join p012p201q0n8d1m6u2_4 (join p012p201q0n8d1m6u3_4 (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u5 (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n6d3m5u3 : value p012 p201 0 6 3 (.live [3] 5) = 306 := by
  refine node p012 p201 (states := [(.live [0, 4] 3), (.live [1, 4] 3), (.live [2, 4] 3), (.live [3, 4] 3), (.live [4] 3), (.live [5] 3), (.live [6] 3)]) (by decide +kernel) ?_
  exact (join p012p201q0n7d2m3u0_4 (join p012p201q0n7d2m3u1_4 (join p012p201q0n7d2m3u2_4 (join p012p201q0n7d2m3u3_4 (join p012p201q0n7d2m3u4 (join p012p201q0n7d2m3u5 (join p012p201q0n7d2m3u6 doneSum)))))))
theorem p012p201q0n7d2m3u0_5 : value p012 p201 0 7 2 (.live [0, 5] 3) = 45 := by
  refine node p012 p201 (states := [(.live [0, 1] 6), .full, .full, .full, .full, .full, (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_1 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u1_5 : value p012 p201 0 7 2 (.live [1, 5] 3) = 36 := by
  refine node p012 p201 (states := [(.live [0, 2] 6), (.live [1, 2] 6), .full, .full, .full, .full, (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_2 (join p012p201q0n8d1m6u1_2 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u2_5 : value p012 p201 0 7 2 (.live [2, 5] 3) = 27 := by
  refine node p012 p201 (states := [(.live [0, 3] 6), (.live [1, 3] 6), (.live [2, 3] 6), .full, .full, .full, (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_3 (join p012p201q0n8d1m6u1_3 (join p012p201q0n8d1m6u2_3 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n7d2m3u3_5 : value p012 p201 0 7 2 (.live [3, 5] 3) = 18 := by
  refine node p012 p201 (states := [(.live [0, 4] 6), (.live [1, 4] 6), (.live [2, 4] 6), (.live [3, 4] 6), .full, .full, (.live [6] 6), (.live [7] 6)]) (by decide +kernel) ?_
  exact (join p012p201q0n8d1m6u0_4 (join p012p201q0n8d1m6u1_4 (join p012p201q0n8d1m6u2_4 (join p012p201q0n8d1m6u3_4 (join (full p012 p201 0 8 1) (join (full p012 p201 0 8 1) (join p012p201q0n8d1m6u6 (join p012p201q0n8d1m6u7 doneSum))))))))
theorem p012p201q0n8d1m6u0_5 : value p012 p201 0 8 1 (.live [0, 5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [0, 5] (by decide +kernel)
theorem p012p201q0n8d1m6u1_5 : value p012 p201 0 8 1 (.live [1, 5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [1, 5] (by decide +kernel)
theorem p012p201q0n8d1m6u2_5 : value p012 p201 0 8 1 (.live [2, 5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [2, 5] (by decide +kernel)
theorem p012p201q0n8d1m6u3_5 : value p012 p201 0 8 1 (.live [3, 5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [3, 5] (by decide +kernel)
theorem p012p201q0n8d1m6u4_5 : value p012 p201 0 8 1 (.live [4, 5] 6) = 0 :=
  forced_value p012 p201 0 8 1 6 [4, 5] (by decide +kernel)
end Races.Cert
