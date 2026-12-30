import Races30.Cut
import Races30.Geometric

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
variable {r : ℝ} {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {H A R : Set (ℕ → ℝ)}

lemma stretch {a : ℕ → ℝ} {m : ℕ} (ha : ∀ i, 0 ≤ a i) (hr : 1 ≤ r)
    (h : ∀ i < m, a i ≤ r * a (i+1)) (j : ℕ) :
    a (m-j) ≤ r^j * a m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by linarith))
    by_cases hj : j < m
    · have e := h (m-(j+1)) (by omega)
      rwa [show m-(j+1)+1 = m-j by omega] at e
    · rw [show m-(j+1) = m-j by omega]
      exact le_mul_of_one_le_left (ha _) hr

lemma ratio (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k)
    (hr : 1 ≤ r) (cap : r^k * (law μ).real H ≤ r-1) (m : ℕ) :
    q μ k H m ≤ r * q μ k H (m+1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have v (i : ℕ) : 0 ≤ q μ k H i := measureReal_nonneg
    have e := stretch v hr ih (k-1)
    rw [show m-(k-1) = m+1-k by omega] at e
    have a := mul_le_mul_of_nonneg_right e (show 0 ≤ (law μ).real H from measureReal_nonneg)
    have b := mul_le_mul_of_nonneg_right cap (v m)
    rw [show r^k = r * r^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk]] at b
    have c := mul_le_mul_of_nonneg_left ((drop μ hH dep hk m).trans
      (add_le_add (le_refl _) a)) (show 0 ≤ r by linarith)
    linarith

lemma alive (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k)
    (hr : 1 ≤ r) (cap : r^k * (law μ).real H ≤ r-1) (m : ℕ) :
    0 < q μ k H m := by
  induction m with
  | zero => rw [short μ hk]; exact zero_lt_one
  | succ m ih => exact pos_of_mul_pos_right (ih.trans_le (ratio μ hH dep hk hr cap m)) (by linarith)

def score (k : ℕ) (H R : Set (ℕ → ℝ)) (r : ℝ) :=
  (∑ j ∈ Finset.Ico 1 k, r^(j-1) * overlap μ H R j) +
    r^(k-1) * (law μ).real H * (law μ).real R

/-- The arithmetic criterion removes all dependence on the stopping time. -/
theorem wins (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k)
    (hr : 1 ≤ r) (cap : r^k * (law μ).real H ≤ r-1)
    (ha : MeasurableSet A) (hb : MeasurableSet R) (tie : (law μ).real A = (law μ).real R)
    (adv : score μ k H R r < overlap μ H A 1) (m : ℕ) :
    p μ H A (m+1) < p μ H R (m+1) := by
  have v (i : ℕ) : 0 ≤ q μ k H i := measureReal_nonneg
  have s (j : ℕ) (hj : 1 ≤ j) : q μ k H (m+1-j) ≤ r^(j-1) * q μ k H m := by
    rw [show m+1-j = m-(j-1) by omega]
    exact stretch v hr (fun i _ => ratio μ hH dep hk hr cap i) _
  have u := cut μ hH dep hb (m+1)
  have f : q μ k H (m+1) * (law μ).real R ≤ p μ H R (m+1) +
      (∑ j ∈ Finset.Ico 1 k, r^(j-1) * overlap μ H R j) * q μ k H m := by
    apply u.trans
    rw [Finset.sum_mul]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => ?_)
    rw [mul_right_comm _ (overlap μ H R j)]
    exact mul_le_mul_of_nonneg_right (s j (Finset.mem_Ico.mp hj).1) measureReal_nonneg
  have b := (drop μ hH dep hk m).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (s k hk) measureReal_nonneg))
  have g := mul_le_mul_of_nonneg_right b (show 0 ≤ (law μ).real R from measureReal_nonneg)
  have c := previous μ hH dep hk ha m
  rw [tie] at c
  unfold score at adv
  linarith [mul_lt_mul_of_pos_right adv (alive μ hH dep hk hr cap m)]

#print axioms ratio
#print axioms wins
end Races.Stopping
