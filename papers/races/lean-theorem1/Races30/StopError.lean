import Races30.StopLarge

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat
variable {k : ℕ}

lemma tail (hk : 8 ≤ k) :
    2 * (∑ j ∈ Finset.Ico 2 (k+1), t k j) ≤ 20 * wt k 2 := by
  have h (j : ℕ) : 0 ≤ t k j :=
    mul_nonneg (by unfold r; positivity) (hw_nonneg k j)
  have a := geom_tail (t k) ρ 2 h (fun _ => step hk) (by norm_num [ρ]) (k+1)
  have e : t k 2 = 51/50 * (6 * wt k 2) := by norm_num [t,r,hw,Nat.choose]
  rw [e] at a
  unfold ρ at a
  linarith [wt_pos k 2]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {H V : Set (ℕ → ℝ)}

lemma price (hH : MeasurableSet H) (dep : Upto k H) (hk : 8 ≤ k)
    (cap : r^k * (law μ).real H ≤ r-1) (hv : MeasurableSet V) (m : ℕ) :
    q μ k H m * ((law μ).real V - ∑ j ∈ Finset.Ico 1 (k+1),
      r^(j-1) * overlap μ H V j) ≤ p μ H V (m+1) := by
  have hr : 1 ≤ r := by norm_num [r]
  have v (i : ℕ) : 0 ≤ q μ k H i := measureReal_nonneg
  have s (j : ℕ) (hj : 1 ≤ j) : q μ k H (m+1-j) ≤ r^(j-1) * q μ k H m := by
    rw [show m+1-j = m-(j-1) by omega]
    exact stretch v hr (fun i _ => ratio μ hH dep (by omega) hr cap i) _
  have f : q μ k H (m+1) * (law μ).real V ≤ p μ H V (m+1) +
      (∑ j ∈ Finset.Ico 1 k, r^(j-1) * overlap μ H V j) * q μ k H m := by
    apply (cut μ hH dep hv (m+1)).trans
    rw [Finset.sum_mul]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => ?_)
    rw [mul_right_comm _ (overlap μ H V j)]
    exact mul_le_mul_of_nonneg_right (s j (Finset.mem_Ico.mp hj).1) measureReal_nonneg
  have b := (drop μ hH dep (by omega) m).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (s k (by omega)) measureReal_nonneg))
  have g := mul_le_mul_of_nonneg_right b (show 0 ≤ (law μ).real V from measureReal_nonneg)
  have e : overlap μ H V k = (law μ).real H * (law μ).real V := by
    rw [overlap,measureReal_def,law_indep μ hH hv dep,ENNReal.toReal_mul]
    rfl
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k),e]
  linarith

variable [NullSingletonClass μ] {a b v : ℕ → ℤ}
local notation "G" => hit k (up a) (up b)
local notation "U" => typ k (up v)

lemma total_overlap {j : ℕ} (hj : j ≤ k) :
    (k ! : ℝ) * overlap μ G U j ≤ 2 * hw k j := by
  have e : (k ! : ℝ) * overlap μ G U j ≤ ov μ k j a v + ov μ k j b v := by
    unfold ov overlap
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro x ⟨h,hv⟩
    exact h.imp (⟨·,hv⟩) (⟨·,hv⟩)
  rw [two_mul]
  exact e.trans (add_le_add (ov_le μ hj) (ov_le μ hj))

lemma total_error (hk : 8 ≤ k) :
    (k ! : ℝ) * (∑ j ∈ Finset.Ico 1 (k+1), r^(j-1)*overlap μ G U j) ≤
      (k ! : ℝ) * overlap μ G U 1 + 20 * wt k 2 := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k+1),mul_add]
  simp only [Nat.sub_self,pow_zero,one_mul]
  apply add_le_add (le_refl _)
  apply le_trans _ (tail hk)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_left_comm,t,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (total_overlap μ (by have := Finset.mem_Ico.mp hj; omega))
    (by unfold r; positivity)

/-- The ratio to the independent reference q_m/k! differs from
1 − c/(k+1) by at most 20/((k+1)(k+2)), on the lower side only. -/
lemma sandwich (hk : 8 ≤ k) (hv : Ranks k v) (w : (law μ).real G = 2/(k ! : ℝ))
    {c : ℝ} (e : (k ! : ℝ) * overlap μ G U 1 = c * wt k 1) (m : ℕ) :
    let z := p μ G U (m+1) * (k ! : ℝ) / q μ k G m
    1 - c * wt k 1 - 20 * wt k 2 ≤ z ∧ z ≤ 1 - c * wt k 1 := by
  have cap : r^k * (law μ).real G ≤ r-1 := by rw [w]; exact (small hk).1
  have pos := alive μ (H := G) measurable_hit upto_hit (by omega : 0 < k) (by norm_num [r] : 1 ≤ r) cap m
  have f : (k ! : ℝ) * (law μ).real U = 1 := by
    rw [measureReal_def,law_typ μ hv.injOn,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    exact mul_inv_cancel₀ (by positivity)
  have l := mul_le_mul_of_nonneg_right (price μ (H := G) measurable_hit upto_hit hk cap
    (measurable_typ (k := k) (v := up v)) m) (show (0:ℝ) ≤ (k ! : ℝ) by positivity)
  have u := mul_le_mul_of_nonneg_right (previous μ (H := G) measurable_hit upto_hit
    (by omega : 0 < k) (measurable_typ (k := k) (v := up v)) m) (show (0:ℝ) ≤ (k ! : ℝ) by positivity)
  have b := total_error μ (a := a) (b := b) (v := v) hk
  dsimp only
  constructor
  · rw [le_div_iff₀ pos]
    linarith only [l,congrArg (fun x => q μ k G m * x) f,
      congrArg (fun x => q μ k G m * x) e,mul_le_mul_of_nonneg_left b pos.le]
  · rw [div_le_iff₀ pos]
    linarith only [u,congrArg (fun x => q μ k G m * x) f,
      congrArg (fun x => q μ k G m * x) e]

#print axioms sandwich
end Races.Stopping
