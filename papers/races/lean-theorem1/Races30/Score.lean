import Races30.Race
import Statement

/-! From the sums over all places to winning probabilities. `score` is the quantity `p_V` of the paper. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- The first window has the order of `v`. -/
def typ (k : ℕ) (v : ℕ → ℝ) : Set (ℕ → ℝ) := {x | Same k x v}
/-- The first window is a hit in the race of `a` and `b`. -/
def hit (k : ℕ) (a b : ℕ → ℝ) : Set (ℕ → ℝ) := typ k a ∪ typ k b

variable {k : ℕ} {a b v : ℕ → ℝ}

lemma measurable_typ : MeasurableSet (typ k v) := measurable_same k v
lemma measurable_hit : MeasurableSet (hit k a b) := measurable_typ.union measurable_typ

lemma upto_typ : Upto k (typ k v) := by
  intro x y e h i hi j hj
  rw [← e i hi, ← e j hj]; exact h i hi j hj

lemma upto_hit : Upto k (hit k a b) := fun x y e h => h.imp (upto_typ x y e) (upto_typ x y e)

lemma hit_comm : hit k a b = hit k b a := union_comm _ _

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

section finite
variable {H : Set (ℕ → ℝ)}

lemma mean_finite (hH : MeasurableSet H) (dep : Upto k H) (pos : law μ H ≠ 0) :
    mean μ k H ≠ ∞ := by
  let q : ℕ → ℝ≥0∞ := fun m => law μ (quiet k H m)
  have q1 : ∀ m, q m ≤ 1 := fun m => prob_le_one
  have step : ∀ m, q (m + k) ≤ q m * law μ Hᶜ := by
    intro m
    rw [← law_indep μ (measurable_quiet hH m) hH.compl (upto_quiet dep m)]
    exact measure_mono fun x hx => ⟨fun i hi => hx i (by omega), hx m le_rfl⟩
  have split : law μ H + law μ Hᶜ = 1 := prob_add_prob_compl hH
  have part : ∀ N, (∑ m ∈ Finset.range N, q m) * law μ H ≤ k := by
    intro N
    have fin : ∑ m ∈ Finset.range N, q m ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := (N : ℝ≥0∞)) (by simp) ?_
      simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.range N) => q1 m
    have up : ∑ m ∈ Finset.range N, q m ≤ k + (∑ m ∈ Finset.range N, q m) * law μ Hᶜ := by
      calc ∑ m ∈ Finset.range N, q m ≤ ∑ m ∈ Finset.range (k + N), q m :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = ∑ m ∈ Finset.range k, q m + ∑ m ∈ Finset.range N, q (k + m) := Finset.sum_range_add _ _ _
        _ ≤ k + _ := by
            gcongr
            · simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.range k) => q1 m
            · rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun m _ => by rw [add_comm]; exact step m
    have e : ∑ m ∈ Finset.range N, q m =
        (∑ m ∈ Finset.range N, q m) * law μ H + (∑ m ∈ Finset.range N, q m) * law μ Hᶜ := by
      rw [← mul_add, split, mul_one]
    rw [e] at up
    refine (ENNReal.add_le_add_iff_right ?_).mp (by rw [← e] at up ⊢; exact up)
    exact ENNReal.mul_ne_top fin (measure_ne_top _ _)
  have : mean μ k H * law μ H ≤ k := by
    rw [mean, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_mul]
    exact iSup_le part
  intro top
  rw [top, ENNReal.top_mul pos] at this
  simp at this

lemma one_le_mean (hk : 0 < k) : 1 ≤ mean μ k H := by
  have e : quiet k H 0 = univ := by
    ext x; simp only [quiet, mem_ofPred_eq, mem_univ, iff_true]; intro i hi; omega
  calc (1 : ℝ≥0∞) = law μ (quiet k H 0) := by rw [e, measure_univ]
    _ ≤ _ := le_tsum (f := fun m => law μ (quiet k H m)) 0

/-- Some hit occurs almost surely. -/
lemma front_total (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k) (pos : law μ H ≠ 0) :
    front μ H H = 1 := by
  rw [front_apply μ hH, ← measure_iUnion]
  · rw [← prob_compl_eq_zero_iff]
    · have lim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (mean_finite μ hH dep pos)
      have le : ∀ m, law μ (⋃ m, before H m ∩ shift m ⁻¹' H)ᶜ ≤ law μ (quiet k H m) := by
        intro m
        refine measure_mono fun x hx i _ h => hx ?_
        have ex : ∃ i, shift i x ∈ H := ⟨i, h⟩
        classical
        exact mem_iUnion.mpr ⟨Nat.find ex, fun j hj hh => Nat.find_min ex hj hh, Nat.find_spec ex⟩
      exact le_antisymm (ge_of_tendsto' lim le) bot_le
    · exact .iUnion fun m => (measurable_before hH m).inter (measurable_shift m hH)
  · intro i j ne
    refine Set.disjoint_left.mpr fun x a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact b.1 i l a.2
    · exact a.1 j l b.2
  · exact fun m => (measurable_before hH m).inter (measurable_shift m hH)

end finite

/-- The quantity `p_V` of the paper. -/
noncomputable def score (k : ℕ) (a b v : ℕ → ℝ) : ℝ :=
  (front μ (hit k a b) (typ k v)).toReal * k ! / (mean μ k (hit k a b)).toReal

variable [NullSingletonClass μ]

lemma law_typ (hv : InjOn v (Iio k)) : law μ (typ k v) = (k ! : ℝ≥0∞)⁻¹ := prob_same μ hv

lemma law_hit_pos (ha : InjOn a (Iio k)) : law μ (hit k a b) ≠ 0 := by
  intro z
  have : law μ (typ k a) = 0 := measure_mono_null subset_union_left z
  rw [law_typ μ ha] at this
  simp at this

lemma law_hit (ha : InjOn a (Iio k)) (hb : InjOn b (Iio k)) (ne : ¬ Same k a b) :
    law μ (hit k a b) = 2 * (k ! : ℝ≥0∞)⁻¹ := by
  rw [hit, measure_union _ measurable_typ, law_typ μ ha, law_typ μ hb, two_mul]
  exact Set.disjoint_left.mpr fun x p q => ne (p.symm.trans q)

section bounds
variable (hk : 0 < k) (ha : InjOn a (Iio k)) (hv : InjOn v (Iio k))
include hk ha

lemma mean_pos : 0 < (mean μ k (hit k a b)).toReal :=
  ENNReal.toReal_pos (one_pos.trans_le (one_le_mean μ hk)).ne'
    (mean_finite μ measurable_hit upto_hit (law_hit_pos μ ha))

include hv

/-- Lower bound of Lemma 6. -/
theorem score_lower :
    1 - ∑ j ∈ Finset.Ico 1 k, (k ! : ℝ) * (law μ).real (near (hit k a b) (typ k v) j) ≤ score μ k a b v := by
  have fin := mean_finite μ (k := k) measurable_hit upto_hit (law_hit_pos μ (b := b) ha)
  have h := front_lower μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit (measurable_typ (k := k) (v := v))
  have mp := mean_pos μ (b := b) hk ha
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have ffin : front μ (hit k a b) (typ k v) ≠ ∞ := by
    have := front_split μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit hk (measurable_typ (k := k) (v := v))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top fin (measure_ne_top _ _)) (this ▸ le_self_add)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ffin, ENNReal.mul_ne_top fin
    (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)⟩) h
  rw [ENNReal.toReal_add ffin (ENNReal.mul_ne_top fin (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, law_typ μ hv, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at h'
  rw [score, le_div_iff₀ mp, ← Finset.mul_sum]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h'
  simp only [Measure.real]
  have := mul_le_mul_of_nonneg_right h' f0.le
  field_simp at this ⊢
  linarith

/-- Upper bound of Lemma 6. -/
theorem score_upper (hb : InjOn b (Iio k)) (ne : ¬ Same k a b) {t : ℕ} (ht : t < k) :
    score μ k a b v ≤
      1 - ∑ j ∈ Finset.Icc 1 t, (k ! : ℝ) * (law μ).real (near (hit k a b) (typ k v) j) + 2 * t / k ! := by
  have fin := mean_finite μ (k := k) measurable_hit upto_hit (law_hit_pos μ (b := b) ha)
  have h := front_upper μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit (measurable_typ (k := k) (v := v)) ht
  have mp := mean_pos μ (b := b) hk ha
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have nt : ∀ {s : Set (ℕ → ℝ)}, law μ s ≠ ∞ := measure_ne_top _ _
  have ffin : front μ (hit k a b) (typ k v) ≠ ∞ := by
    have := front_split μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit hk (measurable_typ (k := k) (v := v))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top fin nt) (this ▸ le_self_add)
  have sfin : mean μ k (hit k a b) * ∑ j ∈ Finset.Icc 1 t, law μ (near (hit k a b) (typ k v) j) ≠ ∞ :=
    ENNReal.mul_ne_top fin (ENNReal.sum_ne_top.mpr fun _ _ => nt)
  have r1 : mean μ k (hit k a b) * law μ (typ k v) ≠ ∞ := ENNReal.mul_ne_top fin nt
  have r2 : (t : ℝ≥0∞) * (mean μ k (hit k a b) * (law μ (hit k a b) * law μ (typ k v))) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top fin (ENNReal.mul_ne_top nt nt))
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨r1, r2⟩) h
  rw [ENNReal.toReal_add ffin sfin, ENNReal.toReal_add r1 r2] at h'
  simp only [ENNReal.toReal_mul, law_typ μ hv, law_hit μ ha hb ne, ENNReal.toReal_sum fun _ _ => nt,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h'
  rw [score, div_le_iff₀ mp, ← Finset.mul_sum]
  simp only [Measure.real]
  have := mul_le_mul_of_nonneg_right h' f0.le
  field_simp at this ⊢
  linarith

end bounds

section compare
variable {c : ℕ → ℝ} (hk : 0 < k) (ha : InjOn a (Iio k)) (hb : InjOn b (Iio k)) (hc : InjOn c (Iio k))
  (ab : ¬ Same k a b) (ac : ¬ Same k a c)
include hk ha

lemma score_scale (v : ℕ → ℝ) : (front μ (hit k a b) (typ k v)).toReal =
    score μ k a b v * ((mean μ k (hit k a b)).toReal / k !) := by
  have mp := mean_pos μ (b := b) hk ha
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rw [score]; field_simp

include ab in
lemma front_add : (front μ (hit k a b) (typ k a)).toReal + (front μ (hit k a b) (typ k b)).toReal = 1 := by
  have t := front_total μ (k := k) (measurable_hit (a := a) (b := b)) upto_hit hk (law_hit_pos μ ha)
  have d : front μ (hit k a b) (hit k a b) =
      front μ (hit k a b) (typ k a) + front μ (hit k a b) (typ k b) := by
    conv_lhs => rw [show ∀ s, front μ (hit k a b) s = front μ (hit k a b) s from fun _ => rfl]
    exact measure_union (Set.disjoint_left.mpr fun x p q => ab (p.symm.trans q)) measurable_typ
  rw [t] at d
  have n1 : front μ (hit k a b) (typ k a) ≠ ∞ := fun h => by simp [h] at d
  have n2 : front μ (hit k a b) (typ k b) ≠ ∞ := fun h => by simp [h] at d
  rw [← ENNReal.toReal_add n1 n2, ← d, ENNReal.toReal_one]

include ab ac in
/-- Two replies `b` and `c` to `a` are compared by the ratios of their scores, each in its own race. -/
theorem compare (h : score μ k a b a * score μ k a c c < score μ k a b b * score μ k a c a) :
    (front μ (hit k a c) (typ k c)).toReal < (front μ (hit k a b) (typ k b)).toReal := by
  have s1 := front_add μ hk ha ab
  have s2 := front_add μ hk ha ac
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have e1 : 0 < (mean μ k (hit k a b)).toReal / k ! := div_pos (mean_pos μ (b := b) hk ha) f0
  have e2 : 0 < (mean μ k (hit k a c)).toReal / k ! := div_pos (mean_pos μ (b := c) hk ha) f0
  have p1 := score_scale μ (b := b) hk ha a
  have p2 := score_scale μ (b := b) hk ha b
  have p3 := score_scale μ (b := c) hk ha a
  have p4 := score_scale μ (b := c) hk ha c
  generalize (front μ (hit k a b) (typ k a)).toReal = A at *
  generalize (front μ (hit k a b) (typ k b)).toReal = B at *
  generalize (front μ (hit k a c) (typ k a)).toReal = A' at *
  generalize (front μ (hit k a c) (typ k c)).toReal = G at *
  have := mul_lt_mul_of_pos_right h (mul_pos e1 e2)
  have k1 : A * G < B * A' := by rw [p1, p2, p3, p4]; linarith
  clear p1 p2 p3 p4
  rw [show A = 1 - B by linarith, show A' = 1 - G by linarith] at k1
  linarith

end compare

/-- The stream on which `b` is formed, and `a` is not formed until then. -/
def beats (k : ℕ) (b a : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {x | ∃ t, shift t x ∈ typ k b ∧ ∀ s ≤ t, shift s x ∉ typ k a}

omit [NullSingletonClass μ] in
theorem law_beats (ab : ¬ Same k a b) : law μ (beats k b a) = front μ (hit k a b) (typ k b) := by
  rw [front_apply μ measurable_typ, ← measure_iUnion]
  · congr 1
    ext x
    simp only [beats, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, before]
    constructor
    · rintro ⟨t, h, q⟩
      classical
      have ex : ∃ t, shift t x ∈ typ k b := ⟨t, h⟩
      refine ⟨Nat.find ex, fun i hi hh => ?_, Nat.find_spec ex⟩
      have le : Nat.find ex ≤ t := Nat.find_min' ex h
      exact hh.elim (q i (by omega)) (Nat.find_min ex hi)
    · rintro ⟨t, h, q⟩
      refine ⟨t, q, fun s hs p => ?_⟩
      rcases hs.lt_or_eq with l | rfl
      · exact h s l (.inl p)
      · exact ab (p.symm.trans q)
  · intro i j ne
    refine Set.disjoint_left.mpr fun x a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact b.1 i l (.inr a.2)
    · exact a.1 j l (.inr b.2)
  · exact fun m => (measurable_before measurable_hit m).inter (measurable_shift m measurable_typ)

end Races
