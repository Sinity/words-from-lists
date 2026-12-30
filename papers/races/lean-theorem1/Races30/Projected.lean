import Races30.DirectBounds

open MeasureTheory Set
open scoped ENNReal Nat
namespace Races
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} {H V : Set (ℕ → ℝ)}

/-- In the upper bound charge an earlier hit only for suffixes of actual
witnesses. At offset e its window ends e places before the final window.
The remaining suffix is independent of that earlier hit. -/
theorem front_projected (hH : MeasurableSet H) (dep : Upto k H) (hV : MeasurableSet V)
    {t : ℕ} (hk : t < k) (W T : ℕ → Set (ℕ → ℝ)) (mW : ∀ j, MeasurableSet (W j))
    (mE : ∀ e, MeasurableSet (T e)) (sub : ∀ j, W j ⊆ near H V j)
    (tail : ∀ j, j ≤ t → ∀ e, e < j → ∀ ⦃x⦄, x ∈ W j → shift (j-e) x ∈ T e) :
    front μ H V + mean μ k H * ∑ j ∈ Finset.Icc 1 t, law μ (W j) ≤
      mean μ k H * law μ V + ∑ e ∈ Finset.range t, mean μ k H * (law μ H * law μ (T e)) := by
  have two (e : ℕ) : law μ (H ∩ shift k ⁻¹' T e) = law μ H * law μ (T e) :=
    law_indep μ hH (mE e) dep
  have mT (e : ℕ) : MeasurableSet (H ∩ shift k ⁻¹' T e) :=
    hH.inter (measurable_shift _ (mE e))
  have far' : ∀ e ∈ Finset.range t, mean μ k H * law μ (H ∩ shift k ⁻¹' T e) =
      ∑' m, (if k + e ≤ m then law μ (quiet k H (m - (k + e)) ∩
        shift (m - (k + e)) ⁻¹' (H ∩ shift k ⁻¹' T e)) else 0) := by
    intro e _
    rw [mean_mul μ hH dep (mT e),
      tsum_delay (k + e) fun m => law μ (quiet k H m ∩ shift m ⁻¹' (H ∩ shift k ⁻¹' T e))]
  have far : (∑ e ∈ Finset.range t, mean μ k H * (law μ H * law μ (T e))) =
      ∑ e ∈ Finset.range t, mean μ k H * law μ (H ∩ shift k ⁻¹' T e) := by
    simp_rw [two]
  rw [far, Finset.sum_congr rfl far', Finset.mul_sum]
  have dl : ∀ j, mean μ k H * law μ (W j) = ∑' m, (if j ≤ m then
      law μ (quiet k H (m - j) ∩ shift (m - j) ⁻¹' W j) else 0) := fun j => by
    rw [mean_mul μ hH dep (mW j),
      tsum_delay j fun m => law μ (quiet k H m ∩ shift m ⁻¹' W j)]
  simp_rw [mean_mul μ hH dep hV, front_apply μ hV, dl]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add,
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  refine tsum_le_tsum fun m => ?_
  let D : ℕ → Set (ℕ → ℝ) := fun j =>
    if j ≤ m then quiet k H (m - j) ∩ shift (m - j) ⁻¹' W j else ∅
  let L : ℕ → Set (ℕ → ℝ) := fun e => if k + e ≤ m then quiet k H (m - (k + e)) ∩
        shift (m - (k + e)) ⁻¹' (H ∩ shift k ⁻¹' T e) else ∅
  have mD : ∀ j, MeasurableSet (D j) := by
    intro j; by_cases h : j ≤ m
    · simpa [D, h] using (measurable_quiet hH _).inter (measurable_shift _ (mW j))
    · simp [D, h]
  have hD : ∀ {j x}, x ∈ D j → j ≤ m ∧ x ∈ quiet k H (m - j) ∧ shift (m - j) x ∈ H ∧
      (∀ i, m - j < i → i < m → shift i x ∉ H) ∧ shift m x ∈ V := by
    intro j x h
    by_cases jm : j ≤ m
    · simp only [D, jm, ite_true, mem_inter_iff, mem_preimage] at h
      have h := And.intro h.1 (sub j h.2)
      simp only [near, mem_ofPred_eq, shift_shift, Nat.sub_add_cancel jm] at h
      refine ⟨jm, h.1, h.2.1, fun i a b => ?_, h.2.2.2⟩
      have := h.2.2.1 (i - (m - j)) (by omega) (by omega)
      rwa [show m - j + (i - (m - j)) = i by omega] at this
    · simp [D, jm] at h
  have key : law μ ((before H m ∩ shift m ⁻¹' V) ∪ ⋃ j ∈ Finset.Icc 1 t, D j) ≤
      law μ ((quiet k H m ∩ shift m ⁻¹' V) ∪ ⋃ e ∈ Finset.range t, L e) := by
    refine measure_mono ?_
    intro x hx
    simp only [mem_union, mem_iUnion, Finset.mem_Icc, Finset.mem_range, exists_prop] at hx ⊢
    rcases hx with ⟨b, hx⟩ | ⟨j, hj, h⟩
    · exact .inl ⟨fun i hi => b i (by omega), hx⟩
    obtain ⟨jm, q, hh, -, hv⟩ := hD h
    by_cases qm : x ∈ quiet k H m
    · exact .inl ⟨qm, hv⟩
    right
    have ex : ∃ i, i + k ≤ m ∧ shift i x ∈ H := by simpa [quiet] using qm
    obtain ⟨i, im, hi⟩ := ex
    have ij : m - j < i + k := by
      by_contra c; exact q i (by omega) hi
    refine ⟨m - k - i, by omega, ?_⟩
    have le : k + (m - k - i) ≤ m := by omega
    simp only [L, le, ite_true, mem_inter_iff, mem_preimage, shift_shift]
    refine ⟨fun l hl => q l (by omega), ?_, ?_⟩
    · rwa [show m - (k + (m - k - i)) = i by omega]
    · have hW : shift (m-j) x ∈ W j := by
        simp only [D, jm, ite_true, mem_inter_iff, mem_preimage] at h
        exact h.2
      have hT := tail j hj.2 (m-k-i) (by omega) hW
      rwa [shift_shift,show m-j+(j-(m-k-i)) = m-(k+(m-k-i))+k by omega] at hT
  rw [measure_union _ (Finset.measurableSet_biUnion _ fun j _ => mD j),
    measure_biUnion_finset _ fun j _ => mD j] at key
  · refine le_trans (le_of_eq ?_) (key.trans ((measure_union_le _ _).trans ?_))
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j ≤ m <;> simp [D, h]
    · gcongr
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      by_cases h : k + e ≤ m <;> simp [L, h]
  · intro i _ j _ ne
    refine Set.disjoint_left.mpr fun x a b => ?_
    obtain ⟨im, -, a1, a2, -⟩ := hD a
    obtain ⟨jm, -, b1, b2, -⟩ := hD b
    by_cases l : i < j
    · exact b2 (m - i) (by omega) (by simp only [Finset.coe_Icc, mem_Icc] at *; omega) a1
    · exact a2 (m - j) (by omega) (by simp only [Finset.coe_Icc, mem_Icc] at *; omega) b1
  · refine Set.disjoint_left.mpr fun x a b => ?_
    simp only [mem_iUnion, Finset.mem_Icc, exists_prop] at b
    obtain ⟨j, hj, h⟩ := b
    obtain ⟨jm, -, a1, -, -⟩ := hD h
    exact a.1 (m - j) (by omega) a1


#print axioms front_projected

variable [NullSingletonClass μ]

lemma score_projected {a b v : ℕ → ℝ} (ha : InjOn a (Iio k)) (hb : InjOn b (Iio k))
    (hv : InjOn v (Iio k)) (ne : ¬ Same k a b) {t : ℕ} (ht : t < k)
    (W T : ℕ → Set (ℕ → ℝ)) (mW : ∀ j, MeasurableSet (W j)) (mE : ∀ e, MeasurableSet (T e))
    (sub : ∀ j, W j ⊆ near (hit k a b) (typ k v) j)
    (tail : ∀ j, j ≤ t → ∀ e, e < j → ∀ ⦃x⦄, x ∈ W j → shift (j-e) x ∈ T e) :
    score μ k a b v ≤ 1 - (k ! : ℝ) * (∑ j ∈ Finset.Icc 1 t, (law μ).real (W j)) +
      2 * (∑ e ∈ Finset.range t, (law μ).real (T e)) := by
  have hk : 0 < k := by omega
  have fin := mean_finite μ (k := k) measurable_hit upto_hit (law_hit_pos μ (b := b) ha)
  have h := front_projected μ (measurable_hit (a := a) (b := b)) upto_hit
    (measurable_typ (k := k) (v := v)) ht W T mW mE sub tail
  have mp := mean_pos μ (b := b) hk ha
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have nt : ∀ {s : Set (ℕ → ℝ)}, law μ s ≠ ∞ := measure_ne_top _ _
  have ffin : front μ (hit k a b) (typ k v) ≠ ∞ := by
    have := front_split μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit hk (measurable_typ (k := k) (v := v))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top fin nt) (this ▸ le_self_add)
  have sfin : mean μ k (hit k a b) * ∑ j ∈ Finset.Icc 1 t, law μ (W j) ≠ ∞ :=
    ENNReal.mul_ne_top fin (ENNReal.sum_ne_top.mpr fun _ _ => nt)
  have r1 := ENNReal.mul_ne_top fin (nt (s := typ k v))
  simp only [← Finset.mul_sum] at h
  have r2 : mean μ k (hit k a b) * (law μ (hit k a b) * ∑ e ∈ Finset.range t, law μ (T e)) ≠ ∞ :=
    ENNReal.mul_ne_top fin (ENNReal.mul_ne_top nt (ENNReal.sum_ne_top.mpr fun _ _ => nt))
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨r1,r2⟩) h
  rw [ENNReal.toReal_add ffin sfin, ENNReal.toReal_add r1 r2] at h'
  simp only [ENNReal.toReal_mul, law_typ μ hv, law_hit μ ha hb ne, ENNReal.toReal_sum fun _ _ => nt,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h'
  rw [score,div_le_iff₀ mp]
  simp only [Measure.real]
  have := mul_le_mul_of_nonneg_right h' f0.le
  field_simp at this ⊢
  linarith

namespace Direct

lemma meas_words (j : ℕ) (L : List (Pattern (k+j))) :
    MeasurableSet (words (k := k) (j := j) L) := by
  have e : words (k := k) (j := j) L =
      ⋃ p ∈ L.toFinset, typ (k+j) (up (toWord p)) := by
    ext x; simp [words,typ]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurable_typ

lemma suffix_words {e j : ℕ} (he : e ≤ j) (L : List (Pattern (k+j)))
    (R : List (Pattern (k+e)))
    (hc : L.all (fun p => R.any fun r => formsAt (k+e) r (j-e) p (by omega)) = true)
    {x : ℕ → ℝ} (hx : x ∈ words (k := k) (j := j) L) :
    shift (j-e) x ∈ words (k := k) (j := e) R := by
  obtain ⟨p,hp,h⟩ := hx
  obtain ⟨r,hr,hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc p hp)
  refine ⟨r,hr,?_⟩
  have hs : Same (k+e) (shift (j-e) x) (shift (j-e) (up (toWord p))) :=
    fun s hs t ht => h (j-e+s) (by omega) (j-e+t) (by omega)
  exact hs.trans ((formsAt_eq_true_iff _ _ _ _ _).mp hf)

lemma projected_bound (a b v : Pattern k) (hab : a ≠ b) {t : ℕ} (ht : t < k)
    (L R : ∀ j : ℕ, List (Pattern (k+j)))
    (hL : ∀ j, (L j).Nodup) (hR : ∀ j, (R j).Nodup)
    (hv : ∀ j, (L j).all (valid (j := j) a b v false) = true)
    (hc : ∀ j, j ≤ t → ∀ e, ∀ (_he : e < j),
      (L j).all (fun p => (R e).any fun r => formsAt (k+e) r (j-e) p (by omega)) = true) :
    chance μ a b v ≤ 1 - (∑ j ∈ Finset.Icc 1 t, (L j).length * wt k j) +
      2 * (∑ e ∈ Finset.range t, (R e).length * wt k e) / k ! := by
  have H := score_projected μ (ranks_toWord a).injOn (ranks_toWord b).injOn
    (ranks_toWord v).injOn (fun h => hab (same_toWord_eq.1 h)) ht
    (fun j => words (k := k) (j := j) (L j)) (fun e => words (k := k) (j := e) (R e))
    (fun j => meas_words j (L j)) (fun e => meas_words e (R e))
    (fun j _ hx => (covers a b v (L j) (hv j) hx).2.mpr rfl)
    (fun j hj e he _ hx => suffix_words he.le (L j) (R e) (hc j hj e he) hx)
  have mass (j : ℕ) : (law μ).real (words (k := k) (j := j) (R j)) =
      (R j).length * wt k j / k ! := by
    rw [← word_mass (k := k) (j := j) μ (R j) (hR j)]
    field_simp
  rw [Finset.mul_sum] at H
  simp only [fun j => word_mass (k := k) (j := j) μ (L j) (hL j),mass,
    ← Finset.sum_div,← mul_div_assoc] at H
  exact H

#print axioms projected_bound
end Direct
end Races
