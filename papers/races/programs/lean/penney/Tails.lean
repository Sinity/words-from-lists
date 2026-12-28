import Std
namespace Penney
open Lean.Grind Std
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

/-- Sequence with first term at most a, subsequent ratios at most 4/D.
    Formulated without division. -/
def After (D a : K) : List K → Prop
  | [] => 0 ≤ a
  | b::bs => 0 ≤ b ∧ D*b ≤ 4*a ∧ After D b bs

def Tail (D a : K) : List K → Prop
  | [] => 0 ≤ a
  | b::bs => 0 ≤ b ∧ b ≤ a ∧ After D b bs

theorem afterSum {D a : K} {xs : List K} (h : After D a xs) :
    (D-4)*xs.sum ≤ 4*a := by
  induction xs generalizing a with
  | nil => rw [After] at h; simp; grind
  | cons b bs ih =>
    rw [After] at h
    have := ih h.2.2
    rw [List.sum_cons]
    grind

theorem geometric {D a : K} {xs : List K} (h : Tail D a xs)
    (d : 4 < D) : (D-4)*xs.sum ≤ D*a := by
  cases xs with
  | nil =>
    rw [Tail] at h
    have := OrderedRing.mul_nonneg (show 0 ≤ D by grind) h
    simp; grind
  | cons b bs =>
    rw [Tail] at h
    have := afterSum h.2.2
    have := OrderedRing.mul_le_mul_of_nonneg_left h.2.1 (show 0 ≤ D by grind)
    rw [List.sum_cons]
    grind

variable {xs : List K} {u q r e a b c : K}

theorem ordinaryBounds (tail : Tail 12 c xs) (cap : 990*c ≤ 210*u)
    (err : 5040*e ≤ 16*u) (pos : 0 < u) :
    (9*a ≤ 3*u → 90*b ≤ 30*u → a+b+xs.sum+e < u) ∧
    (9*a ≤ 9*u → 90*b ≤ 40*u → a+b+xs.sum+e < 2*u) := by
  have := geometric tail (by grind)
  grind

theorem outsiderBounds (tail : Tail 35 c xs) (cap : 34*c ≤ 24*u)
    (err : 100*e ≤ u) (pos : 0 < u) : xs.sum+e < u := by
  have := geometric tail (by grind)
  grind

theorem monoBounds (tail : Tail 37 c xs) (cap : 1260*c ≤ 245*q)
    (err : 100*e ≤ q) (pos : 0 < q) (third : 35*b ≤ 20*q)
    (small : 33*u ≤ 1) (nonneg : 0 ≤ u) :
    b+xs.sum+e < (1-3*u)*q ∧ b+xs.sum+e < q := by
  have := geometric tail (by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right small (show 0 ≤ q by grind)
  have := OrderedRing.mul_nonneg nonneg (show 0 ≤ q by grind)
  grind

theorem zigBounds (tail : Tail 38 c xs) (cap : 1332*c ≤ 882*r)
    (err : 100*e ≤ r) (pos : 0 < r) (fourth : 36*b ≤ 6*r) :
    b+xs.sum+e < r := by
  have := geometric tail (by grind)
  grind
#print axioms geometric
#print axioms ordinaryBounds
#print axioms outsiderBounds
#print axioms monoBounds
#print axioms zigBounds

def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

theorem ordinaryError (k : Nat) (n : 7 ≤ k) :
    5040*2*(k+1) ≤ 16*fac k := by
  induction n with
  | refl => decide
  | @step k h ih =>
    change 7 ≤ k at h
    rw [fac]
    have := Nat.mul_le_mul_left (k+1) ih
    have := Nat.mul_le_mul_left (k+1) (show 2 ≤ k+1 by omega)
    grind

theorem exceptionalError (k : Nat) (n : 32 ≤ k) :
    10^28*8*(k+1)*(k+2)*(k+3) < fac k := by
  induction n with
  | refl => decide
  | @step k h ih =>
    change 32 ≤ k at h
    rw [fac]
    have g := Nat.mul_lt_mul_of_pos_left ih (show 0 < k+1 by omega)
    have m := Nat.mul_le_mul_left (k+1) (show 2 ≤ k+1 by omega)
    have l := Nat.mul_le_mul_left (10^28*8*(k+2)*(k+3))
      (show k+4 ≤ (k+1)*(k+1) by omega)
    grind
#print axioms ordinaryError
#print axioms exceptionalError
end Penney
