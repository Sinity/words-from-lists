import Races30.Stopping
import Races30.Ordinary

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k j : ℕ} {A : ℕ → ℤ}

lemma separate (hk : 3 ≤ k) (h : Ranks k A)
    (rr : Penney.overlap (rot k A) (rot k A) k 1) :
    ¬ Penney.overlap A (rot k A) k 1 := by
  intro ar
  have e := ar 0 (k-2) (by omega) (by omega)
  rw [show k-2+1 = k-1 by omega] at e
  have a : A 1 < A (k-1) ↔ rot k A 0 < rot k A (k-2) := e
  have b : rot k A 2 < rot k A 0 ↔ rot k A 0 < rot k A (k-2) := a
  rcases mono_of_self (h.rot (by omega)) rr with u|u
  · rw [Penney.mOrder u 2 0 (by omega) (by omega),
      Penney.mOrder u 0 (k-2) (by omega) (by omega)] at b
    omega
  · have l := (Penney.mOrder u 0 2 (by omega) (by omega)).mpr (by decide)
    have g := (Penney.mOrder u 0 (k-2) (by omega) (by omega)).mpr (by omega)
    simp only [Penney.neg] at l g
    omega

local notation "R" => rot k A
local notation "H" => hit k (up A) (up R)
local notation "V" => typ k (up R)

lemma spoiled (j : ℕ) :
    (k ! : ℝ) * overlap μ H V j ≤ ov μ k j A R + ov μ k j R R := by
  unfold ov overlap
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro x ⟨h,hv⟩
  exact h.imp (⟨·,hv⟩) (⟨·,hv⟩)

lemma one (hk : 3 ≤ k) (h : Ranks k A) :
    (k ! : ℝ) * overlap μ H V 1 ≤ wt k 1 := by
  apply (spoiled μ 1).trans
  have a := ar_half μ h (s := 1) (by omega) one_pos
  have b := self_half μ (h.rot (by omega)) (s := 1) (by omega) one_pos
  norm_num [Nat.choose] at a b
  by_cases rr : Penney.overlap R R k 1
  · rw [ov_zero μ (separate hk h rr)]; linarith
  · rw [ov_zero μ rr]; linarith

lemma rest (hk : 8 ≤ k) (h : Ranks k A) :
    (k ! : ℝ) * (∑ j ∈ Finset.Ico 1 k, r^(j-1)*overlap μ H V j) <
      wt k 1 + (99/100)*wt k 1 := by
  let f (j : ℕ) := (k ! : ℝ) * (r^(j-1)*overlap μ H V j)
  have e (j) : f j = r^(j-1) * ((k ! : ℝ) * overlap μ H V j) := by unfold f; ring
  have a : f 1 ≤ wt k 1 := by simpa [f] using one μ (by omega) h
  have b : (∑ j ∈ Finset.Ico 2 (k-1), f j) ≤ ∑ j ∈ Finset.Ico 2 (k-1), t k j := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    rw [e,t]
    apply mul_le_mul_of_nonneg_left _ (by unfold r; positivity)
    apply (spoiled μ j).trans
    unfold hw
    linarith [ar_half μ h (s := j) (by omega) (by omega),
      self_half μ (h.rot (by omega)) (s := j) (by omega) (by omega)]
  have c : f (k-1) ≤ 2*t k (k-1) := by
    rw [e,t,mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by unfold r; positivity)
    apply (spoiled μ _).trans
    rw [two_mul]
    exact add_le_add (ov_le μ (by omega)) (ov_le μ (by omega))
  rw [Finset.mul_sum]
  change (∑ j ∈ Finset.Ico 1 k, f j) < _
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
  have d : (∑ j ∈ Finset.Ico 2 k, f j) = (∑ j ∈ Finset.Ico 2 (k-1), f j) + f (k-1) := by
    rw [← Finset.sum_Ico_succ_top (by omega : 2 ≤ k-1),Nat.sub_add_cancel (by omega)]
  change f 1 + (∑ j ∈ Finset.Ico 2 k, f j) < _
  rw [d]
  linarith [tiny hk]

/-- At every observation count k+m+1, the rotation has the larger
first-hit probability, for every opening of length at least eight. -/
theorem large (hk : 8 ≤ k) (h : Ranks k A) (m : ℕ) :
    p μ H (typ k (up A)) (m+1) < p μ H V (m+1) := by
  have hR := h.rot (by omega)
  have ne : ¬ Same k (up A) (up R) := fun g => by
    have e := h.eq_of_same hR g 0 (by omega)
    rw [rot_zero] at e
    have := h.inj _ (by omega) _ (by omega) e
    omega
  have w : (law μ).real H = 2/(k ! : ℝ) := by
    rw [measureReal_def,law_hit μ h.injOn hR.injOn ne]
    simp [div_eq_mul_inv]
  have v : (law μ).real V = (k ! : ℝ)⁻¹ := by
    rw [measureReal_def,law_typ μ hR.injOn]; simp
  apply wins μ measurable_hit upto_hit (by omega) (by norm_num [r] : 1 ≤ r)
    (by rw [w]; exact (small hk).1) measurable_typ measurable_typ
  · rw [v,measureReal_def,law_typ μ h.injOn]; simp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (k ! : ℝ))
  have g : 2 * wt k 1 ≤ (k ! : ℝ) * overlap μ H (typ k (up A)) 1 := by
    apply (two_endings μ (by omega) h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact measureReal_mono fun x hx => ⟨hx.1,hx.2.2⟩
  have e : (k ! : ℝ) * (r^(k-1) * (law μ).real H * (law μ).real V) ≤ wt k 1/1000 := by
    rw [w,v,mul_comm (k ! : ℝ),mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
    exact (small hk).2
  rw [score,mul_add]
  linarith [rest μ hk h,wt_pos k 1]

#print axioms large
end Races.Stopping
