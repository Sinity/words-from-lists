import Races30.Endpoints
namespace Races.Cert
open Backward
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
lemma join4 {f : DPState → ℕ} {x : DPState} {xs : List DPState} {z t : ℕ}
    (h : f x = z) (g : (xs.map f).sum = t) : ((x :: xs).map f).sum = z + t := by
  rw [List.map_cons,List.sum_cons,h,g]
lemma doneSum4 {f : DPState → ℕ} : (([] : List DPState).map f).sum = 0 := rfl

def p0123 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p0132 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p0213 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p0231 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p0312 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 2 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p0321 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 0 (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1023 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1032 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1203 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1230 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1302 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 2 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p1320 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 1 (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2013 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2031 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2103 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2130 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2301 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 2 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p2310 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 2 (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3012 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3021 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3102 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3120 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3201 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 2 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
def p3210 : Equiv.Perm (Fin 4) := (prependPerm (n := 3) 3 (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))

end Races.Cert
