import Races30.Score

/-!
# Finite-horizon renewal sandwich for `score` (Section 7, Step 2)

For any extension depth `d ≥ k - 1`:
- `allAcc H V k d`: streams where window `d` is `V` and the greedy scan accepts `d` from EVERY
  starting offset `r < k`.
- `anyAcc H V k d`: streams where window `d` is `V` and the greedy scan accepts `d` from AT LEAST
  ONE starting offset `r < k`.

Using only `front_split`, `front_apply`, `law_indep`, and `front_total`, we prove:
  `k! * (law μ).real (allAcc H V k d) ≤ score μ k a b v ≤ k! * (law μ).real (anyAcc H V k d)`.
-/

open MeasureTheory Set
open scoped ENNReal Nat Classical

namespace Races

/-- `acc H k hk d x`: starting a greedy scan of `H` (width `k`) at position `0` in `x` accepts
position `d`. -/
noncomputable def acc (H : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) : ℕ → (ℕ → ℝ) → Prop
  | 0, _ => True
  | d + 1, x =>
    if x ∈ H then k ≤ d + 1 ∧ acc H k hk (d + 1 - k) (shift k x)
    else acc H k hk d (shift 1 x)
termination_by d _ => d
decreasing_by all_goals omega

lemma acc_zero (H : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) (x : ℕ → ℝ) : acc H k hk 0 x ↔ True := by
  rw [acc]

lemma acc_succ (H : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) (d : ℕ) (x : ℕ → ℝ) :
    acc H k hk (d + 1) x ↔
      if x ∈ H then k ≤ d + 1 ∧ acc H k hk (d + 1 - k) (shift k x)
      else acc H k hk d (shift 1 x) := by
  rw [acc]

/-- Window `d` is `V` and greedy scan from `0` accepts `d`. -/
def accEvent (H V : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) (d : ℕ) : Set (ℕ → ℝ) :=
  {x | acc H k hk d x ∧ shift d x ∈ V}

/-- Window `d` is `V` and greedy scan accepts `d` from every starting offset `r < k`. -/
def allAcc (H V : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) (d : ℕ) : Set (ℕ → ℝ) :=
  {x | shift d x ∈ V ∧ ∀ r < k, acc H k hk (d - r) (shift r x)}

/-- Window `d` is `V` and greedy scan accepts `d` from at least one starting offset `r < k`. -/
def anyAcc (H V : Set (ℕ → ℝ)) (k : ℕ) (hk : 0 < k) (d : ℕ) : Set (ℕ → ℝ) :=
  {x | shift d x ∈ V ∧ ∃ r < k, acc H k hk (d - r) (shift r x)}

lemma measurable_acc {H : Set (ℕ → ℝ)} (hH : MeasurableSet H) {k : ℕ} (hk : 0 < k) :
    ∀ d, MeasurableSet {x | acc H k hk d x} := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    cases d with
    | zero =>
      have : {x | acc H k hk 0 x} = univ := by ext x; simp [acc_zero]
      rw [this]; exact MeasurableSet.univ
    | succ d =>
      have e : {x | acc H k hk (d + 1) x} =
          (H ∩ (if k ≤ d + 1 then shift k ⁻¹' {x | acc H k hk (d + 1 - k) x} else ∅)) ∪
          (Hᶜ ∩ shift 1 ⁻¹' {x | acc H k hk d x}) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, acc_succ]
        by_cases hx : x ∈ H
        · simp only [hx, ite_true, not_true_eq_false, false_and, or_false, true_and]
          by_cases hkd : k ≤ d + 1
          · simp [hkd]
          · simp [hkd]
        · simp [hx]
      rw [e]
      refine (hH.inter ?_).union (hH.compl.inter (measurable_shift 1 (ih d (by omega))))
      split_ifs with hkd
      · exact measurable_shift k (ih (d + 1 - k) (by omega))
      · exact MeasurableSet.empty

lemma measurable_accEvent {H V : Set (ℕ → ℝ)} (hH : MeasurableSet H) (hV : MeasurableSet V)
    {k : ℕ} (hk : 0 < k) (d : ℕ) : MeasurableSet (accEvent H V k hk d) :=
  (measurable_acc hH hk d).inter (measurable_shift d hV)

lemma measurable_allAcc {H V : Set (ℕ → ℝ)} (hH : MeasurableSet H) (hV : MeasurableSet V)
    {k : ℕ} (hk : 0 < k) (d : ℕ) : MeasurableSet (allAcc H V k hk d) := by
  have e : allAcc H V k hk d =
      (shift d ⁻¹' V) ∩ ⋂ r : ℕ, ⋂ (_ : r < k), shift r ⁻¹' {x | acc H k hk (d - r) x} := by
    ext x; simp [allAcc]
  rw [e]
  exact (measurable_shift d hV).inter (.iInter fun r => .iInter fun _ =>
    measurable_shift r (measurable_acc hH hk (d - r)))

lemma measurable_anyAcc {H V : Set (ℕ → ℝ)} (hH : MeasurableSet H) (hV : MeasurableSet V)
    {k : ℕ} (hk : 0 < k) (d : ℕ) : MeasurableSet (anyAcc H V k hk d) := by
  have e : anyAcc H V k hk d =
      (shift d ⁻¹' V) ∩ ⋃ r : ℕ, ⋃ (_ : r < k), shift r ⁻¹' {x | acc H k hk (d - r) x} := by
    ext x; simp [anyAcc]
  rw [e]
  exact (measurable_shift d hV).inter (.iUnion fun r => .iUnion fun _ =>
    measurable_shift r (measurable_acc hH hk (d - r)))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma shift_zero (x : ℕ → ℝ) : shift 0 x = x := by
  funext i; simp [shift]

lemma front_hc_shift {H K : Set (ℕ → ℝ)} (hH : MeasurableSet H) (hK : MeasurableSet K) :
    front μ H (Hᶜ ∩ shift 1 ⁻¹' K) + law μ K = front μ H K := by
  rw [front_apply μ (hH.compl.inter (measurable_shift 1 hK)), front_apply μ hK]
  conv_rhs => rw [← Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable]
  have h0 : ∑ i ∈ Finset.range 1, law μ (before H i ∩ shift i ⁻¹' K) = law μ K := by
    rw [Finset.sum_range_one]
    congr 1; ext x; simp [before, shift_zero]
  rw [h0, add_comm]
  congr 1
  refine tsum_congr fun m => ?_
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, before, shift_shift]
  constructor
  · rintro ⟨hb, hnc, hk⟩
    refine ⟨fun i hi => ?_, hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hb i h
    · exact hnc
  · rintro ⟨hb, hk⟩
    exact ⟨fun i hi => hb i (by omega), hb m (Nat.lt_succ_self m), hk⟩

lemma front_h_shift_k {k : ℕ} (hk : 0 < k) {H K : Set (ℕ → ℝ)}
    (hH : MeasurableSet H) (dep : Upto k H) (pos : law μ H ≠ 0) (hK : MeasurableSet K) :
    front μ H (H ∩ shift k ⁻¹' K) = law μ K := by
  rw [front_apply μ (hH.inter (measurable_shift k hK))]
  have term : ∀ m, law μ (before H m ∩ shift m ⁻¹' (H ∩ shift k ⁻¹' K)) =
      law μ (before H m ∩ shift m ⁻¹' H) * law μ K := fun m => by
    have e : before H m ∩ shift m ⁻¹' (H ∩ shift k ⁻¹' K) =
        (before H m ∩ shift m ⁻¹' H) ∩ shift (m + k) ⁻¹' K := by
      ext x; simp [shift_shift, and_assoc]
    rw [e]
    refine law_indep μ ((measurable_before hH m).inter (measurable_shift m hH)) hK ?_
    intro x y hxy ⟨hb, hh⟩
    refine ⟨fun i hi hm => hb i hi (dep _ _ (fun j hj => (hxy (i + j) (by omega)).symm) hm), ?_⟩
    exact dep _ _ (fun j hj => hxy (m + j) (by omega)) hh
  simp_rw [term, ENNReal.tsum_mul_right, ← front_apply μ hH, front_total μ hH dep hk pos, one_mul]

lemma front_accEvent_invariant {k : ℕ} (hk : 0 < k) {H V : Set (ℕ → ℝ)}
    (hH : MeasurableSet H) (dep : Upto k H) (pos : law μ H ≠ 0) (hV : MeasurableSet V) :
    ∀ d, front μ H (accEvent H V k hk d) +
        ∑ r ∈ Finset.Ico 1 (min (d + 1) k), law μ (accEvent H V k hk (d - r)) =
      front μ H V := by
  intro d
  induction d with
  | zero =>
    have h0 : accEvent H V k hk 0 = V := by ext x; simp [accEvent, acc_zero, shift_zero]
    have hmin : min 1 k = 1 := by omega
    rw [h0, hmin, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ d ih =>
    have mA := fun j => measurable_accEvent hH hV hk j
    have hsplit : accEvent H V k hk (d + 1) =
        (H ∩ (if k ≤ d + 1 then shift k ⁻¹' accEvent H V k hk (d + 1 - k) else ∅)) ∪
        (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) := by
      ext x
      simp only [accEvent, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage,
        acc_succ, shift_shift]
      by_cases hx : x ∈ H
      · simp only [hx, ite_true, not_true_eq_false, false_and, or_false, true_and]
        by_cases hkd : k ≤ d + 1
        · have hadd : k + (d + 1 - k) = d + 1 := by omega
          simp only [hkd, ite_true, true_and, mem_preimage, mem_ofPred_eq, shift_shift, hadd]
        · simp [hkd]
      · simp only [hx, ite_false, false_and, false_or, not_false_eq_true, true_and,
          show 1 + d = d + 1 by omega]
    have hdisj : Disjoint
        (H ∩ (if k ≤ d + 1 then shift k ⁻¹' accEvent H V k hk (d + 1 - k) else ∅))
        (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) :=
      Set.disjoint_left.2 fun x hx1 hx2 => hx2.1 hx1.1
    have hmeas2 : MeasurableSet (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) :=
      hH.compl.inter (measurable_shift 1 (mA d))
    have hfront_succ : front μ H (accEvent H V k hk (d + 1)) =
        (if k ≤ d + 1 then law μ (accEvent H V k hk (d + 1 - k)) else 0) +
        front μ H (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) := by
      rw [hsplit, measure_union hdisj hmeas2]
      congr 1
      split_ifs with hkd
      · exact front_h_shift_k μ hk hH dep pos (mA (d + 1 - k))
      · simp
    have hhc := front_hc_shift μ hH (mA d)
    by_cases hkd : k ≤ d + 1
    · have hm1 : min (d + 1 + 1) k = k := by omega
      have hm2 : min (d + 1) k = k := by omega
      rw [hm1]
      rw [hm2] at ih
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at ih ⊢
        rw [hfront_succ, ite_eq_left hkd, show d + 1 - 1 = d by omega, add_comm, hhc, ih]
      · have hsum1 : ∑ r ∈ Finset.Ico 1 k, law μ (accEvent H V k hk (d + 1 - r)) =
            law μ (accEvent H V k hk d) +
            ∑ r ∈ Finset.Ico 1 (k - 1), law μ (accEvent H V k hk (d - r)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k), show d + 1 - 1 = d by omega]
          congr 1
          refine Finset.sum_bij (fun r _ => r - 1) (fun r hr => ?_) (fun r1 hr1 r2 hr2 h => ?_)
            (fun r hr => ⟨r + 1, Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hr).1; omega,
              by have := (Finset.mem_Ico.1 hr).2; omega⟩, by omega⟩) (fun r hr => ?_)
          · have := Finset.mem_Ico.1 hr; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
          · have := Finset.mem_Ico.1 hr1; have := Finset.mem_Ico.1 hr2; omega
          · have := Finset.mem_Ico.1 hr; congr 2; omega
        have hsum2 : ∑ r ∈ Finset.Ico 1 k, law μ (accEvent H V k hk (d - r)) =
            (∑ r ∈ Finset.Ico 1 (k - 1), law μ (accEvent H V k hk (d - r))) +
            law μ (accEvent H V k hk (d + 1 - k)) := by
          have hIco : Finset.Ico 1 k = Finset.Ico 1 ((k - 1) + 1) := by congr 1; omega
          rw [hIco, Finset.sum_Ico_succ_top (by omega : 1 ≤ k - 1), show d - (k - 1) = d + 1 - k by omega]
        rw [hfront_succ, ite_eq_left hkd, hsum1]
        rw [hsum2] at ih
        calc law μ (accEvent H V k hk (d + 1 - k)) +
              front μ H (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) +
              (law μ (accEvent H V k hk d) +
                ∑ r ∈ Finset.Ico 1 (k - 1), law μ (accEvent H V k hk (d - r)))
            = (front μ H (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) + law μ (accEvent H V k hk d)) +
              ((∑ r ∈ Finset.Ico 1 (k - 1), law μ (accEvent H V k hk (d - r))) +
                law μ (accEvent H V k hk (d + 1 - k))) := by ac_rfl
          _ = front μ H (accEvent H V k hk d) +
              ((∑ r ∈ Finset.Ico 1 (k - 1), law μ (accEvent H V k hk (d - r))) +
                law μ (accEvent H V k hk (d + 1 - k))) := by rw [hhc]
          _ = front μ H V := ih
    · have hm1 : min (d + 1 + 1) k = d + 2 := by omega
      have hm2 : min (d + 1) k = d + 1 := by omega
      rw [hm1]
      rw [hm2] at ih
      have hsum1 : ∑ r ∈ Finset.Ico 1 (d + 2), law μ (accEvent H V k hk (d + 1 - r)) =
          law μ (accEvent H V k hk d) +
          ∑ r ∈ Finset.Ico 1 (d + 1), law μ (accEvent H V k hk (d - r)) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 2), show d + 1 - 1 = d by omega]
        congr 1
        refine Finset.sum_bij (fun r _ => r - 1) (fun r hr => ?_) (fun r1 hr1 r2 hr2 h => ?_)
          (fun r hr => ⟨r + 1, Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hr).1; omega,
            by have := (Finset.mem_Ico.1 hr).2; omega⟩, by omega⟩) (fun r hr => ?_)
        · have := Finset.mem_Ico.1 hr; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        · have := Finset.mem_Ico.1 hr1; have := Finset.mem_Ico.1 hr2; omega
        · have := Finset.mem_Ico.1 hr; congr 2; omega
      rw [hfront_succ, ite_eq_right hkd, zero_add, hsum1]
      calc front μ H (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) +
            (law μ (accEvent H V k hk d) +
              ∑ r ∈ Finset.Ico 1 (d + 1), law μ (accEvent H V k hk (d - r)))
          = (front μ H (Hᶜ ∩ shift 1 ⁻¹' accEvent H V k hk d) + law μ (accEvent H V k hk d)) +
            ∑ r ∈ Finset.Ico 1 (d + 1), law μ (accEvent H V k hk (d - r)) := by ac_rfl
        _ = front μ H (accEvent H V k hk d) +
            ∑ r ∈ Finset.Ico 1 (d + 1), law μ (accEvent H V k hk (d - r)) := by rw [hhc]
        _ = front μ H V := ih

/-- Renewal sandwich at the `front` level for any depth `d ≥ k - 1`. -/
theorem front_renewal_sandwich {k : ℕ} (hk : 0 < k) {H V : Set (ℕ → ℝ)}
    (hH : MeasurableSet H) (dep : Upto k H) (pos : law μ H ≠ 0) (hV : MeasurableSet V)
    {d : ℕ} (hd : k - 1 ≤ d) :
    mean μ k H * law μ (allAcc H V k hk d) ≤ front μ H V ∧
    front μ H V ≤ mean μ k H * law μ (anyAcc H V k hk d) := by
  have hinv := front_accEvent_invariant μ hk hH dep pos hV d
  rw [show min (d + 1) k = k by omega] at hinv
  have hreindex : ∑ r ∈ Finset.Ico 1 k, law μ (accEvent H V k hk (d - r)) =
      ∑ j ∈ Finset.Ico 1 k, front μ H (H ∩ shift k ⁻¹' accEvent H V k hk (d - (k - j))) := by
    refine Finset.sum_bij (fun r _ => k - r) (fun r hr => ?_) (fun r1 hr1 r2 hr2 h => ?_)
      (fun j hj => ⟨k - j, Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hj).2; omega,
        by have := (Finset.mem_Ico.1 hj).1; omega⟩, by have := (Finset.mem_Ico.1 hj).2; omega⟩)
      (fun r hr => ?_)
    · have := Finset.mem_Ico.1 hr; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · have := Finset.mem_Ico.1 hr1; have := Finset.mem_Ico.1 hr2; omega
    · have := Finset.mem_Ico.1 hr
      rw [show k - (k - r) = r by omega]
      exact (front_h_shift_k μ hk hH dep pos (measurable_accEvent hH hV hk (d - r))).symm
  rw [hreindex] at hinv
  constructor
  · rw [front_split μ hH dep hk (measurable_allAcc hH hV hk d), ← hinv]
    refine add_le_add (measure_mono ?_) (Finset.sum_le_sum fun j hj => measure_mono ?_)
    · rintro x ⟨hV', hall⟩
      have h0 := hall 0 hk
      simp only [Nat.sub_zero, shift_zero] at h0
      exact ⟨h0, hV'⟩
    · rintro x ⟨hxH, hV', hall⟩
      have hj' := Finset.mem_Ico.1 hj
      have hr := hall (k - j) (by omega)
      simp only [mem_inter_iff, mem_preimage, accEvent, mem_ofPred_eq, shift_shift] at hr hV' ⊢
      refine ⟨hxH, ?_, ?_⟩
      · rwa [show j + (k - j) = k by omega] at hr
      · rwa [show k + (d - (k - j)) = j + d by omega]
  · rw [front_split μ hH dep hk (measurable_anyAcc hH hV hk d), ← hinv]
    refine add_le_add (measure_mono ?_) (Finset.sum_le_sum fun j hj => measure_mono ?_)
    · rintro x ⟨hacc, hV'⟩
      refine ⟨hV', 0, hk, ?_⟩
      simpa [shift_zero] using hacc
    · rintro x ⟨hxH, hacc, hV'⟩
      have hj' := Finset.mem_Ico.1 hj
      simp only [mem_inter_iff, mem_preimage, anyAcc, mem_ofPred_eq, shift_shift] at hacc hV' ⊢
      refine ⟨hxH, ?_, k - j, by omega, ?_⟩
      · rwa [show j + d = k + (d - (k - j)) by omega]
      · rwa [show j + (k - j) = k by omega]

/-- Renewal sandwich at the `score` level for any depth `d ≥ k - 1`. -/
theorem score_renewal_sandwich [NullSingletonClass μ] {k : ℕ} (hk : 0 < k)
    {a b v : ℕ → ℝ} (ha : InjOn a (Iio k)) {d : ℕ} (hd : k - 1 ≤ d) :
    (k ! : ℝ) * (law μ).real (allAcc (hit k a b) (typ k v) k hk d) ≤ score μ k a b v ∧
    score μ k a b v ≤ (k ! : ℝ) * (law μ).real (anyAcc (hit k a b) (typ k v) k hk d) := by
  have hsand := front_renewal_sandwich μ hk (H := hit k a b) (V := typ k v)
    measurable_hit upto_hit (law_hit_pos μ ha) measurable_typ hd
  have hmp := mean_pos μ (b := b) hk ha
  have hmf : mean μ k (hit k a b) ≠ ∞ := mean_finite μ measurable_hit upto_hit (law_hit_pos μ ha)
  have hf_ne : front μ (hit k a b) (typ k v) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hmf (measure_ne_top _ _)) hsand.2
  have hlo : (mean μ k (hit k a b)).toReal * (law μ).real (allAcc (hit k a b) (typ k v) k hk d) ≤
      (front μ (hit k a b) (typ k v)).toReal := by
    rw [Measure.real, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hf_ne hsand.1
  have hhi : (front μ (hit k a b) (typ k v)).toReal ≤
      (mean μ k (hit k a b)).toReal * (law μ).real (anyAcc (hit k a b) (typ k v) k hk d) := by
    rw [Measure.real, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hmf (measure_ne_top _ _)) hsand.2
  have hf0 : (0 : ℝ) ≤ (k ! : ℝ) := by positivity
  unfold score
  constructor
  · rw [le_div_iff₀ hmp]
    nlinarith
  · rw [div_le_iff₀ hmp]
    nlinarith

end Races
