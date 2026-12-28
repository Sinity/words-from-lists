import Std
open Lean.Grind Std
namespace Penney
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

/-- x,y are the normalized reply and opener acceptance rates.
    T is the mean duration, F the common pattern factorial. -/
structure Rates (F T w x y : K) : Prop where
  duration : 0 < T
  reply : x*T = F*w
  opener : y*T = F*(1-w)

theorem duration {F T S w v x y z d : K} (f : 0 < F)
    (b : Rates F T w x y) (c : Rates F S v z d) :
    z*y < x*d ↔ v < w := by
  have eq : (x*d-z*y)*(T*S) = (w-v)*(F*F) := by
    calc
      _ = (x*T)*(d*S)-(z*S)*(y*T) := by grind
      _ = _ := by rw [b.reply, b.opener, c.reply, c.opener]; grind
  have ts := OrderedRing.mul_pos b.duration c.duration
  have ff := OrderedRing.mul_pos f f
  constructor
  · intro h
    have := OrderedRing.mul_pos (show 0 < x*d-z*y by grind) ts
    apply Classical.byContradiction
    intro hv
    have := OrderedRing.mul_le_mul_of_nonneg_right (show w-v ≤ 0 by grind)
      (show 0 ≤ F*F by grind)
    grind
  · intro h
    have := OrderedRing.mul_pos (show 0 < w-v by grind) ff
    apply Classical.byContradiction
    intro hv
    have := OrderedRing.mul_le_mul_of_nonneg_right (show x*d-z*y ≤ 0 by grind)
      (show 0 ≤ T*S by grind)
    grind

/-- Covers (2), and the nonrotation contests of Section 5.
    r,s are the two main losses into A, e includes correction. -/
theorem margin {x y z d L J r s e : K}
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hd' : d ≤ 1) (hl : 0 ≤ L)
    (bx : 1-L ≤ x) (byy : y ≤ 1-r+e) (cz : z ≤ 1)
    (cd : 1-s-J ≤ d) (gap : L+J+e < r-s) : z*y < x*d := by
  have := OrderedRing.mul_le_mul_of_nonneg_right cz hy
  have := OrderedRing.mul_le_mul_of_nonneg_right bx hd
  have := OrderedRing.mul_le_mul_of_nonneg_left hd' hl
  grind

#print axioms duration
#print axioms margin

theorem againstRotation {x y z d L J u q e f : K}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (weight : q+u*q = u*u)
    (bx : 1-L ≤ x) (byy : y ≤ 1-u-2*q+e) (cz : z ≤ 1-u+f)
    (cd : 1-2*u-J ≤ d) (gap : L+J+e+f < (1-3*u)*q) : z*y < x*d := by
  have := OrderedRing.mul_le_mul_of_nonneg_right cz hy
  have := OrderedRing.mul_le_mul_of_nonneg_right bx hd
  have := OrderedRing.mul_le_mul_of_nonneg_left hd' hl
  have := OrderedRing.mul_le_mul_of_nonneg_left hy' hf
  have := OrderedRing.mul_le_mul_of_nonneg_left byy (show 0 ≤ 1-u by grind)
  have := OrderedRing.mul_nonneg hu he
  grind

/-- Sufficient budgets. u,q,r stand for weights 1,2,3 respectively.
    p is the common self loss at shift one. -/
inductive Budget (x y z d L J e f u q r p : K) : Prop
  | ordinary (c : K) (score : c = 0 ∨ c = u)
      (byy : y ≤ 1-(2*u+p)+e) (cd : 1-(p+c)-J ≤ d)
      (gap : L+J+e < 2*u-c)
  | outsider (byy : y ≤ 1-u+e) (cd : 1-J ≤ d) (gap : L+J+e < u)
  | mono (byy : y ≤ 1-u-4*q+e) (cd : 1-u-3*q-J ≤ d) (gap : L+J+e < q)
  | zig (byy : y ≤ 1-u-2*q-3*r+e) (cd : 1-u-2*q-2*r-J ≤ d) (gap : L+J+e < r)
  | rotate (byy : y ≤ 1-u-2*q+e) (cz : z ≤ 1-u+f) (cd : 1-2*u-J ≤ d)
      (gap : L+J+e+f < (1-3*u)*q)

theorem wins {F T S w v x y z d L J e f u q r p : K}
    (fac : 0 < F) (b : Rates F T w x y) (c : Rates F S v z d)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (hz : z ≤ 1)
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (weight : q+u*q = u*u) (bx : 1-L ≤ x)
    (budget : Budget x y z d L J e f u q r p) : v < w := by
  apply (duration fac b c).mp
  cases budget with
  | ordinary a _ h g _ => exact margin hy hd hd' hl bx h hz g (by grind)
  | outsider h g _ =>
    exact margin (J := J) (s := 0) hy hd hd' hl bx h hz (by grind) (by grind)
  | mono h g _ =>
    exact margin (r := u+4*q) (s := u+3*q) (J := J) (e := e) hy hd hd' hl bx
      (by grind) hz (by grind) (by grind)
  | zig h g _ =>
    exact margin (r := u+2*q+3*r) (s := u+2*q+2*r) (J := J) (e := e) hy hd hd' hl bx
      (by grind) hz (by grind) (by grind)
  | rotate h j g l =>
    exact againstRotation hy hy' hd hd' hl hu hu' he hf weight bx h j g l
#print axioms againstRotation
#print axioms wins
end Penney
