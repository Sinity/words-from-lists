import Races30.Forced

namespace Races.Backward
variable {k : ℕ} (a b v : Equiv.Perm (Fin k)) (d : ℕ) {u : List ℕ} {z : ℕ}
    (h : (1 == dpFullMask k) = false) (e : trimProper a b (patList v) = u)

include h e in
lemma low_end (a0 : value a b 0 k d (.live u 1) = z) :
    (dpRun k a b v d).1 = z := by
  rw [counts a b v d h,e]
  exact a0

include h e in
lemma high_end (a1 : value a b 1 k d (.live u 1) = z) :
    (dpRun k a b v d).2 = z := by
  rw [counts a b v d h,e]
  exact a1

lemma strict {i j l r x y s t : ℕ} (hi : i = x) (hj : j = y) (hl : l = s)
    (hr : r = t) (h : x*y < s*t) : i*j < l*r := by
  rwa [hi,hj,hl,hr]

end Races.Backward
