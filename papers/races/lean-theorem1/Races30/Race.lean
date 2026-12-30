import Races30.Stream

/-! Races of different length. `H` is the event that the first window is a hit. Summing over every place `m` the
probability that no window has been completed at `m` or before gives the mean length `mean`. `front` sums the law of the
stream seen from `m` when no hit starts before `m`. This replaces the long scan of Lemma 5, and the bounds of
Lemma 6 follow for it directly. -/

open MeasureTheory Set
open scoped ENNReal

namespace Races

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (H : Set (ℕ → ℝ))

/-- No hit is completed by the first `m` observations. -/
def quiet (m : ℕ) : Set (ℕ → ℝ) := {x | ∀ i, i + k ≤ m → shift i x ∉ H}
/-- No hit starts among the first `m` places. -/
def before (m : ℕ) : Set (ℕ → ℝ) := {x | ∀ i < m, shift i x ∉ H}

lemma shift_shift (a b : ℕ) (x : ℕ → ℝ) : shift a (shift b x) = shift (b + a) x := by
  funext i; simp [shift, add_assoc]

variable {k H}

lemma measurable_quiet (hH : MeasurableSet H) (m : ℕ) : MeasurableSet (quiet k H m) := by
  have : quiet k H m = ⋂ i, ⋂ (_ : i + k ≤ m), (shift i ⁻¹' H)ᶜ := by ext; simp [quiet]
  rw [this]
  exact .iInter fun i => .iInter fun _ => (measurable_shift i hH).compl

lemma measurable_before (hH : MeasurableSet H) (m : ℕ) : MeasurableSet (before H m) := by
  have : before H m = ⋂ i, ⋂ (_ : i < m), (shift i ⁻¹' H)ᶜ := by ext; simp [before]
  rw [this]
  exact .iInter fun i => .iInter fun _ => (measurable_shift i hH).compl

lemma upto_quiet (dep : Upto k H) (m : ℕ) : Upto m (quiet k H m) := by
  intro x y e hx i hi h
  refine hx i hi (dep _ _ (fun j hj => ?_) h)
  exact (e (i + j) (by omega)).symm

variable (k H)
/-- Mean number of observations of the race. -/
noncomputable def mean : ℝ≥0∞ := ∑' m, law μ (quiet k H m)
/-- The stream seen from a place that no hit precedes. -/
noncomputable def front : Measure (ℕ → ℝ) :=
  Measure.sum fun m => ((law μ).restrict (before H m)).map (shift m)
variable {k H}

omit [IsProbabilityMeasure μ] in
lemma front_apply {K : Set (ℕ → ℝ)} (hK : MeasurableSet K) :
    front μ H K = ∑' m, law μ (before H m ∩ shift m ⁻¹' K) := by
  rw [front, Measure.sum_apply _ hK]
  congr 1; funext m
  rw [Measure.map_apply (measurable_shift m) hK, Measure.restrict_apply (measurable_shift m hK), inter_comm]

lemma mean_mul (hH : MeasurableSet H) (dep : Upto k H) {K : Set (ℕ → ℝ)} (hK : MeasurableSet K) :
    mean μ k H * law μ K = ∑' m, law μ (quiet k H m ∩ shift m ⁻¹' K) := by
  rw [mean, ← ENNReal.tsum_mul_right]
  congr 1; funext m
  rw [law_indep μ (measurable_quiet hH m) hK (upto_quiet dep m)]

lemma tsum_delay (j : ℕ) (g : ℕ → ℝ≥0∞) : ∑' m, (if j ≤ m then g (m - j) else 0) = ∑' m, g m := by
  rw [← Summable.sum_add_tsum_nat_add' (k := j) CompleteLattice.summable, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i hi; simp [Finset.mem_range.mp hi]

/-- Split by the first hit that is not completed at `m`. -/
theorem front_split (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k) {K : Set (ℕ → ℝ)}
    (hK : MeasurableSet K) :
    mean μ k H * law μ K = front μ H K + ∑ j ∈ Finset.Ico 1 k, front μ H (H ∩ shift j ⁻¹' K) := by
  have mK : ∀ j, MeasurableSet (H ∩ shift j ⁻¹' K) := fun j => hH.inter (measurable_shift j hK)
  rw [mean_mul μ hH dep hK, front_apply μ hK]
  have dl : ∀ j, front μ H (H ∩ shift j ⁻¹' K) = ∑' m, (if j ≤ m then
      law μ (before H (m - j) ∩ shift (m - j) ⁻¹' (H ∩ shift j ⁻¹' K)) else 0) := fun j => by
    rw [front_apply μ (mK j), tsum_delay j fun m => law μ (before H m ∩ shift m ⁻¹' (H ∩ shift j ⁻¹' K))]
  simp_rw [dl]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  congr 1; funext m
  let D : ℕ → Set (ℕ → ℝ) := fun j =>
    if j ≤ m then before H (m - j) ∩ shift (m - j) ⁻¹' (H ∩ shift j ⁻¹' K) else ∅
  have mD : ∀ j, MeasurableSet (D j) := by
    intro j; by_cases h : j ≤ m
    · simpa [D, h] using (measurable_before hH _).inter (measurable_shift _ (mK j))
    · simp [D, h]
  have e : quiet k H m ∩ shift m ⁻¹' K =
      (before H m ∩ shift m ⁻¹' K) ∪ ⋃ j ∈ Finset.Ico 1 k, D j := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_iUnion, Finset.mem_Ico, mem_preimage, exists_prop]
    constructor
    · rintro ⟨q, hx⟩
      by_cases b : x ∈ before H m
      · exact .inl ⟨b, hx⟩
      right
      have ex : ∃ i, i < m ∧ shift i x ∈ H := by simpa [before] using b
      classical
      let i := Nat.find ex
      have hi := Nat.find_spec ex
      have lt : m < i + k := by
        by_contra c; exact q i (by omega) hi.2
      have im : i < m := hi.1
      refine ⟨m - i, by omega, ?_⟩
      have : m - (m - i) = i := by omega
      simp only [D, Nat.sub_le, ite_true, this, mem_inter_iff, mem_preimage, shift_shift,
        show i + (m - i) = m by omega]
      refine ⟨fun l hl h => ?_, hi.2, hx⟩
      exact Nat.find_min ex hl ⟨by omega, h⟩
    · rintro (⟨b, hx⟩ | ⟨j, hj, h⟩)
      · exact ⟨fun i hi => b i (by omega), hx⟩
      · by_cases jm : j ≤ m
        · simp only [D, jm, ite_true, mem_inter_iff, mem_preimage, shift_shift, Nat.sub_add_cancel jm] at h
          exact ⟨fun i hi => h.1 i (by omega), h.2.2⟩
        · simp [D, jm] at h
  have dis : ∀ i j x, i < j → x ∈ D i → x ∈ D j → False := by
    intro i j x lt a b
    by_cases jm : j ≤ m
    · have im : i ≤ m := by omega
      simp only [D, jm, im, ite_true, mem_inter_iff, mem_preimage] at a b
      exact a.1 (m - j) (by omega) b.2.1
    · simp [D, jm] at b
  rw [e, measure_union _ (Finset.measurableSet_biUnion _ fun j _ => mD j), measure_biUnion_finset _ fun j _ => mD j]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ≤ m <;> simp [D, h]
  · intro i _ j _ ne
    refine Set.disjoint_left.mpr fun x a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact dis i j x l a b
    · exact dis j i x l b a
  · refine Set.disjoint_left.mpr fun x a b => ?_
    simp only [mem_iUnion, Finset.mem_Ico, exists_prop] at b
    obtain ⟨j, hj, h⟩ := b
    by_cases jm : j ≤ m
    · simp only [D, jm, ite_true, mem_inter_iff, mem_preimage] at h
      exact a.1 (m - j) (by omega) h.2.1
    · simp [D, jm] at h

/-- The last hit before `V` is at distance `j`. -/
def near (H V : Set (ℕ → ℝ)) (j : ℕ) : Set (ℕ → ℝ) :=
  {x | x ∈ H ∧ (∀ i, 0 < i → i < j → shift i x ∉ H) ∧ shift j x ∈ V}

lemma measurable_near (hH : MeasurableSet H) {V : Set (ℕ → ℝ)} (hV : MeasurableSet V) (j : ℕ) :
    MeasurableSet (near H V j) := by
  have : near H V j = H ∩ ((⋂ i, ⋂ (_ : 0 < i), ⋂ (_ : i < j), (shift i ⁻¹' H)ᶜ) ∩ shift j ⁻¹' V) := by
    ext; simp only [near, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
  rw [this]
  exact hH.inter ((MeasurableSet.iInter fun i => .iInter fun _ => .iInter fun _ =>
    (measurable_shift i hH).compl).inter (measurable_shift j hV))

/-- Lower bound of Lemma 6. -/
theorem front_lower (hH : MeasurableSet H) (dep : Upto k H) {V : Set (ℕ → ℝ)}
    (hV : MeasurableSet V) :
    mean μ k H * law μ V ≤ front μ H V + mean μ k H * ∑ j ∈ Finset.Ico 1 k, law μ (near H V j) := by
  rw [Finset.mul_sum]
  have dl : ∀ j, mean μ k H * law μ (near H V j) = ∑' m, (if j ≤ m then
      law μ (quiet k H (m - j) ∩ shift (m - j) ⁻¹' near H V j) else 0) := fun j => by
    rw [mean_mul μ hH dep (measurable_near hH hV j),
      tsum_delay j fun m => law μ (quiet k H m ∩ shift m ⁻¹' near H V j)]
  simp_rw [mean_mul μ hH dep hV, front_apply μ hV, dl]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  refine tsum_le_tsum fun m => ?_
  let D : ℕ → Set (ℕ → ℝ) := fun j =>
    if j ≤ m then quiet k H (m - j) ∩ shift (m - j) ⁻¹' near H V j else ∅
  have sub : quiet k H m ∩ shift m ⁻¹' V ⊆ (before H m ∩ shift m ⁻¹' V) ∪ ⋃ j ∈ Finset.Ico 1 k, D j := by
    rintro x ⟨q, hx⟩
    simp only [mem_inter_iff, mem_union, mem_iUnion, Finset.mem_Ico, exists_prop]
    by_cases b : x ∈ before H m
    · exact .inl ⟨b, hx⟩
    right
    have ex : ∃ j, 0 < j ∧ j ≤ m ∧ shift (m - j) x ∈ H := by
      have : ∃ i, i < m ∧ shift i x ∈ H := by simpa [before] using b
      obtain ⟨i, hi, h⟩ := this
      exact ⟨m - i, by omega, by omega, by rwa [show m - (m - i) = i by omega]⟩
    classical
    let j := Nat.find ex
    have hj := Nat.find_spec ex
    have j0 : 0 < j := hj.1
    have jm : j ≤ m := hj.2.1
    have jk : j < k := by
      by_contra c; exact q (m - j) (by omega) hj.2.2
    refine ⟨j, ⟨j0, jk⟩, ?_⟩
    simp only [D, jm, ite_true, mem_inter_iff, mem_preimage, near, mem_ofPred_eq, shift_shift, Nat.sub_add_cancel jm]
    refine ⟨fun i hi => q i (by omega), hj.2.2, fun i i0 ij h => ?_, hx⟩
    refine Nat.find_min ex (m := j - i) (by omega) ⟨by omega, by omega, ?_⟩
    rwa [show m - (j - i) = m - j + i by omega]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : j ≤ m <;> simp [D, h]

/-- Upper bound of Lemma 6. Only a hit that is completed among the `t` places before `V` can spoil an earlier hit. -/
theorem front_upper (hH : MeasurableSet H) (dep : Upto k H) {V : Set (ℕ → ℝ)}
    (hV : MeasurableSet V) {t : ℕ} (hk : t < k) :
    front μ H V + mean μ k H * ∑ j ∈ Finset.Icc 1 t, law μ (near H V j) ≤
      mean μ k H * law μ V + t * (mean μ k H * (law μ H * law μ V)) := by
  have two (e : ℕ) : law μ (H ∩ shift (k + e) ⁻¹' V) = law μ H * law μ V :=
    law_indep μ hH hV fun x y h => dep x y fun i hi => h i (by omega)
  have mT (i : ℕ) : MeasurableSet (H ∩ shift i ⁻¹' V) := hH.inter (measurable_shift i hV)
  have far : (t : ℝ≥0∞) * (mean μ k H * (law μ H * law μ V)) =
      ∑ e ∈ Finset.range t, mean μ k H * law μ (H ∩ shift (k + e) ⁻¹' V) := by
    simp_rw [two]
    simp
  have far' : ∀ e ∈ Finset.range t, mean μ k H * law μ (H ∩ shift (k + e) ⁻¹' V) =
      ∑' m, (if k + e ≤ m then law μ (quiet k H (m - (k + e)) ∩
        shift (m - (k + e)) ⁻¹' (H ∩ shift (k + e) ⁻¹' V)) else 0) := by
    intro e _
    rw [mean_mul μ hH dep (mT (k + e)),
      tsum_delay (k + e) fun m => law μ (quiet k H m ∩ shift m ⁻¹' (H ∩ shift (k + e) ⁻¹' V))]
  rw [far, Finset.sum_congr rfl far', Finset.mul_sum]
  have dl : ∀ j, mean μ k H * law μ (near H V j) = ∑' m, (if j ≤ m then
      law μ (quiet k H (m - j) ∩ shift (m - j) ⁻¹' near H V j) else 0) := fun j => by
    rw [mean_mul μ hH dep (measurable_near hH hV j),
      tsum_delay j fun m => law μ (quiet k H m ∩ shift m ⁻¹' near H V j)]
  simp_rw [mean_mul μ hH dep hV, front_apply μ hV, dl]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add,
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  refine tsum_le_tsum fun m => ?_
  let D : ℕ → Set (ℕ → ℝ) := fun j =>
    if j ≤ m then quiet k H (m - j) ∩ shift (m - j) ⁻¹' near H V j else ∅
  let L : ℕ → Set (ℕ → ℝ) := fun e => if k + e ≤ m then quiet k H (m - (k + e)) ∩
        shift (m - (k + e)) ⁻¹' (H ∩ shift (k + e) ⁻¹' V) else ∅
  have mD : ∀ j, MeasurableSet (D j) := by
    intro j; by_cases h : j ≤ m
    · simpa [D, h] using (measurable_quiet hH _).inter (measurable_shift _ (measurable_near hH hV j))
    · simp [D, h]
  have hD : ∀ {j x}, x ∈ D j → j ≤ m ∧ x ∈ quiet k H (m - j) ∧ shift (m - j) x ∈ H ∧
      (∀ i, m - j < i → i < m → shift i x ∉ H) ∧ shift m x ∈ V := by
    intro j x h
    by_cases jm : j ≤ m
    · simp only [D, jm, ite_true, mem_inter_iff, mem_preimage, near, mem_ofPred_eq, shift_shift,
        Nat.sub_add_cancel jm] at h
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
    · rwa [show m - (k + (m - k - i)) + (k + (m - k - i)) = m by omega]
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

end Races
