import Races30.Direct

open MeasureTheory
open scoped Nat
namespace Races.Direct
variable {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
  (a b v : Pattern k)

noncomputable def points (j : ℕ) := (k ! : ℝ) * (law μ).real (event a b v j)
noncomputable def chance := score μ k (up (toWord a)) (up (toWord b)) (up (toWord v))

lemma score_down (hk : 2 ≤ k) :
    1 - ∑ j ∈ Finset.Ico 1 k, points μ a b v j ≤ chance μ a b v :=
  score_lower μ (k := k) (by omega) (ranks_toWord a).injOn (ranks_toWord v).injOn

lemma score_up (hab : a ≠ b) {t : ℕ} (ht : t < k) :
    chance μ a b v ≤ 1 - ∑ j ∈ Finset.Icc 1 t, points μ a b v j + 2 * t / k ! :=
  score_upper μ (k := k) (by omega) (ranks_toWord a).injOn (ranks_toWord v).injOn
    (ranks_toWord b).injOn (fun h => hab (same_toWord_eq.1 h)) ht

lemma unit (hab : a ≠ b) (hk : 0 < k) : chance μ a b v ≤ 1 := by
  simpa [show Finset.Icc 1 0 = ∅ from rfl] using score_up μ a b v hab hk

lemma coarse {j : ℕ} (hj : j ≤ k) (m : ℕ)
    (h : ovCount a v j + ovCount b v j = m) : points μ a b v j ≤ m * wt k j := by
  rw [← h,Nat.cast_add,add_mul]
  exact (near_le μ (k := k) (s := j) (a := toWord a) (b := toWord b) (v := toWord v)).trans
    (add_le_add (ov_le_ovCount μ hj a v) (ov_le_ovCount μ hj b v))

lemma discount {j : ℕ} (hj : j ≤ k) (m : ℕ) (L : List (Pattern (k+j)))
    (hn : L.Nodup) (hv : L.all (valid (j := j) a b v true) = true)
    (h : ovCount a v j + ovCount b v j = m + L.length) :
    points μ a b v j ≤ m * wt k j := by
  have H := upper a b v μ hj L hn hv
  rw [← add_mul,← Nat.cast_add,h,Nat.cast_add,add_mul] at H
  exact le_of_add_le_add_right H

lemma credit {j : ℕ} (L : List (Pattern (k+j)))
    (hn : L.Nodup) (hv : L.all (valid (j := j) a b v false) = true) :
    L.length * wt k j ≤ points μ a b v j :=
  lower a b v μ L hn hv

lemma compare {c : Pattern k} (hk : 2 ≤ k) (hba : b ≠ a) (hca : c ≠ a)
    {r s t u : ℝ} (h1 : chance μ a b a ≤ r) (h2 : s ≤ chance μ a b b)
    (h3 : t ≤ chance μ a c a) (h4 : chance μ a c c ≤ u)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r * u < s * t) : win μ c a < win μ b a := by
  have ha : 0 ≤ chance μ a b a := by unfold chance score; positivity
  have hc : 0 ≤ chance μ a c c := by unfold chance score; positivity
  refine win_lt_of_score μ (by omega) hba hca ?_
  exact (mul_le_mul h1 h4 hc (ha.trans h1)).trans_lt
    (h.trans_le (mul_le_mul h2 h3 ht (hs.trans h2)))

#print axioms compare
end Races.Direct
