import Mathlib

/-! Independent observations with a law without atoms: every injective choice of places gives the same law,
the past is independent of the future, there are no ties, and each order of `n` observations has probability `1/n!`. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Law of the stream. -/
noncomputable abbrev law : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => μ

/-- Drop the first `m` observations. -/
def shift (m : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (m + i)

lemma measurable_reindex (g : ℕ → ℕ) : Measurable (fun x : ℕ → ℝ => x ∘ g) :=
  Measurable.of_eval fun i => measurable_pi_apply (g i)

lemma measurable_shift (m : ℕ) : Measurable (shift m) := measurable_reindex (fun i => m + i)

theorem map_reindex {g : ℕ → ℕ} (hg : g.Injective) :
    (law μ).map (fun x => x ∘ g) = law μ := by
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_reindex g) (MeasurableSet.pi s.countable_toSet ht)]
  have e : (fun x : ℕ → ℝ => x ∘ g) ⁻¹' ((s : Set ℕ).pi t) =
      ((s.image g : Finset ℕ) : Set ℕ).pi (fun j => t (Function.invFun g j)) := by
    ext x
    have inv : ∀ a, Function.invFun g (g a) = a := Function.leftInverse_invFun hg
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Function.comp]
    exact forall₂_congr fun a _ => by rw [inv a]
  rw [e, Measure.infinitePi_pi]
  · rw [Finset.prod_image (fun a _ b _ h => hg h)]
    exact Finset.prod_congr rfl fun i _ => by rw [Function.leftInverse_invFun hg i]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Function.leftInverse_invFun hg i]
    exact ht i hi

theorem law_shift (m : ℕ) {K : Set (ℕ → ℝ)} (hK : MeasurableSet K) :
    law μ (shift m ⁻¹' K) = law μ K := by
  have h := map_reindex μ (g := fun i => m + i) (fun a b h => by simpa using h)
  conv_rhs => rw [← h, Measure.map_apply (measurable_reindex _) hK]
  rfl

/-- Put `m` observations of one stream in front of another stream. -/
def join (m : ℕ) (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → ℝ := fun i => if i < m then p.1 i else p.2 (i - m)

lemma measurable_join (m : ℕ) : Measurable (join m) := by
  refine Measurable.of_eval fun i => ?_
  unfold join
  by_cases h : i < m
  · simp only [h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [h, ite_false]; exact (measurable_pi_apply (i - m)).comp measurable_snd

theorem map_join (m : ℕ) : ((law μ).prod (law μ)).map (join m) = law μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_join m) (MeasurableSet.pi s.countable_toSet ht)]
  have e : join m ⁻¹' ((s : Set ℕ).pi t) =
      (((s.filter (· < m) : Finset ℕ) : Set ℕ).pi t) ×ˢ
      ((((s.filter (¬ · < m)).image (· - m) : Finset ℕ) : Set ℕ).pi (fun j => t (j + m))) := by
    ext ⟨y, z⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter,
      Finset.mem_image, join]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi.2] using h i hi.1, ?_⟩
      rintro _ ⟨i, ⟨hi, hm⟩, rfl⟩
      have := h i hi
      rw [Nat.sub_add_cancel (not_lt.mp hm)]
      simpa [hm] using this
    · rintro ⟨h1, h2⟩ i hi
      by_cases hm : i < m
      · simpa [hm] using h1 i ⟨hi, hm⟩
      · have := h2 (i - m) ⟨i, ⟨hi, hm⟩, rfl⟩
        rw [Nat.sub_add_cancel (not_lt.mp hm)] at this
        simpa [hm] using this
  rw [e, Measure.prod_prod, Measure.infinitePi_pi, Measure.infinitePi_pi, Finset.prod_image,
    ← Finset.prod_filter_mul_prod_filter_not s (· < m)]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2)]
  · intro a ha b hb h
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    simp only at h
    omega
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2)]
    exact ht i (Finset.mem_filter.mp hi).1
  · intro i hi
    exact ht i (Finset.mem_filter.mp hi).1

/-- `E` is decided by the first `m` observations. -/
def Upto (m : ℕ) (E : Set (ℕ → ℝ)) : Prop := ∀ x y, (∀ i < m, x i = y i) → x ∈ E → y ∈ E

/-- The past is independent of the future. -/
theorem law_indep {m : ℕ} {E K : Set (ℕ → ℝ)} (hE : MeasurableSet E) (hK : MeasurableSet K)
    (dep : Upto m E) : law μ (E ∩ shift m ⁻¹' K) = law μ E * law μ K := by
  conv_lhs => rw [← map_join μ m]
  rw [Measure.map_apply (measurable_join m) (hE.inter (measurable_shift m hK)), ← Measure.prod_prod]
  congr 1
  ext ⟨y, z⟩
  have a : ∀ i < m, join m (y, z) i = y i := fun i hi => by simp [join, hi]
  have b : shift m (join m (y, z)) = z := by funext i; simp [shift, join]
  simp only [mem_preimage, mem_inter_iff, mem_prod, b]
  exact and_congr_left fun _ => ⟨dep _ _ a, dep _ _ fun i hi => (a i hi).symm⟩

variable [NullSingletonClass μ]

lemma no_tie_zero_one : law μ {x | x 0 = x 1} = 0 := by
  have m : MeasurableSet {x : ℕ → ℝ | x 0 = x 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  rw [← map_join μ 1, Measure.map_apply (measurable_join 1) m,
    Measure.measure_prod_null (measurable_join 1 m)]
  refine Filter.Eventually.of_forall fun y => ?_
  change law μ (Prod.mk y ⁻¹' (join 1 ⁻¹' {x | x 0 = x 1})) = 0
  have e : Prod.mk y ⁻¹' (join 1 ⁻¹' {x | x 0 = x 1}) = (fun z : ℕ → ℝ => z 0) ⁻¹' {y 0} := by
    ext z; simp [join, eq_comm]
  rw [e, (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).measure_preimage
    (measurableSet_singleton _).nullMeasurableSet]
  exact measure_singleton _

theorem no_ties : ∀ᵐ x ∂ law μ, Function.Injective x := by
  have h : ∀ i j : ℕ, ∀ᵐ x ∂ law μ, i ≠ j → x i ≠ x j := by
    intro i j
    by_cases ne : i = j
    · simp [ne]
    let σ : Equiv.Perm ℕ := (Equiv.swap 0 i) * (Equiv.swap 1 (Equiv.swap 0 i j))
    have s0 : σ 0 = i := by
      have : Equiv.swap 0 i j ≠ 0 := by
        intro e
        have := (Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_right 0 i).symm)
        exact ne this.symm
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) this.symm, Equiv.swap_apply_left]
    have s1 : σ 1 = j := by simp [σ, Equiv.Perm.mul_apply]
    have m : MeasurableSet {x : ℕ → ℝ | x 0 = x 1} :=
      measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
    have z := no_tie_zero_one μ
    rw [← map_reindex μ σ.injective, Measure.map_apply (measurable_reindex _) m] at z
    refine measure_mono_null ?_ z
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
    simpa [s0, s1] using hx.2
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx a b e
  by_contra ne
  exact hx a b ne e

/-- The first `n` entries of `x` and `y` are in the same order. -/
def Same (n : ℕ) (x y : ℕ → ℝ) : Prop := ∀ i < n, ∀ j < n, (x i < x j ↔ y i < y j)

variable {n : ℕ} {x y z : ℕ → ℝ}
lemma Same.symm (h : Same n x y) : Same n y x := fun i hi j hj => (h i hi j hj).symm
lemma Same.trans (h : Same n x y) (g : Same n y z) : Same n x z :=
  fun i hi j hj => (h i hi j hj).trans (g i hi j hj)

lemma measurableSet_lt' (i j : ℕ) : MeasurableSet {x : ℕ → ℝ | x i < x j} :=
  measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma measurable_same (n : ℕ) (y : ℕ → ℝ) : MeasurableSet {x | Same n x y} := by
  have : {x | Same n x y} = ⋂ i, ⋂ (_ : i < n), ⋂ j, ⋂ (_ : j < n), {x | x i < x j ↔ y i < y j} := by
    ext; simp [Same]
  rw [this]
  refine .iInter fun i => .iInter fun _ => .iInter fun j => .iInter fun _ => ?_
  by_cases h : y i < y j
  · simpa [h] using measurableSet_lt' i j
  · simp only [h, iff_false]; exact (measurableSet_lt' i j).compl

/-- A permutation of the first `n` places. -/
def places (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then σ ⟨i, h⟩ else i

lemma places_lt (σ : Equiv.Perm (Fin n)) {i : ℕ} (h : i < n) : places σ i < n := by
  simp [places, h]

lemma places_symm (σ : Equiv.Perm (Fin n)) (i : ℕ) : places σ.symm (places σ i) = i := by
  by_cases h : i < n <;> simp [places, h]

lemma places_symm' (σ : Equiv.Perm (Fin n)) (i : ℕ) : places σ (places σ.symm i) = i := by
  by_cases h : i < n <;> simp [places, h]

lemma places_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (places σ) :=
  Function.LeftInverse.injective (places_symm σ)

omit [NullSingletonClass μ] in
lemma prob_places (σ : Equiv.Perm (Fin n)) (y : ℕ → ℝ) :
    law μ {x | Same n x (y ∘ places σ)} = law μ {x | Same n x y} := by
  conv_rhs => rw [← map_reindex μ (places_injective σ.symm),
    Measure.map_apply (measurable_reindex _) (measurable_same n y)]
  congr 1
  ext x
  simp only [Same, mem_ofPred_eq, mem_preimage, Function.comp]
  constructor
  · intro h i hi j hj
    simpa [places_symm'] using h _ (places_lt σ.symm hi) _ (places_lt σ.symm hj)
  · intro h i hi j hj
    simpa [places_symm] using h _ (places_lt σ hi) _ (places_lt σ hj)

lemma exists_places (hx : InjOn x (Iio n)) (hy : InjOn y (Iio n)) :
    ∃ σ : Equiv.Perm (Fin n), Same n x (y ∘ places σ) := by
  let X : Fin n → ℝ := fun i => x i
  let Y : Fin n → ℝ := fun i => y i
  have hX : X.Injective := fun a b h => Fin.ext (hx a.2 b.2 h)
  have hY : Y.Injective := fun a b h => Fin.ext (hy a.2 b.2 h)
  have sX := (Tuple.monotone_sort X).strictMono_of_injective (hX.comp (Tuple.sort X).injective)
  have sY := (Tuple.monotone_sort Y).strictMono_of_injective (hY.comp (Tuple.sort Y).injective)
  refine ⟨(Tuple.sort X).symm.trans (Tuple.sort Y), fun i hi j hj => ?_⟩
  have a := sX.lt_iff_lt (a := (Tuple.sort X).symm ⟨i, hi⟩) (b := (Tuple.sort X).symm ⟨j, hj⟩)
  have b := sY.lt_iff_lt (a := (Tuple.sort X).symm ⟨i, hi⟩) (b := (Tuple.sort X).symm ⟨j, hj⟩)
  simp only [Function.comp, Equiv.apply_symm_apply, X] at a
  simp only [Function.comp, Y] at b
  simp only [Function.comp, places, hi, hj, dite_eq_left, Equiv.trans_apply]
  exact a.trans b.symm

lemma places_unique (hy : InjOn y (Iio n)) {σ τ : Equiv.Perm (Fin n)}
    (h : Same n (y ∘ places σ) (y ∘ places τ)) : σ = τ := by
  let Y : Fin n → ℝ := fun i => y i
  have hY : Y.Injective := fun a b h => Fin.ext (hy a.2 b.2 h)
  have key : ∀ i j : Fin n, Y (σ i) < Y (σ j) ↔ Y (τ i) < Y (τ j) := by
    intro i j
    simpa [places, Y] using h i i.2 j j.2
  let r (l : Fin n) := (Finset.univ.filter fun j => Y j < Y l).card
  have rs (ρ : Equiv.Perm (Fin n)) (i) :
      r (ρ i) = (Finset.univ.filter fun j => Y (ρ j) < Y (ρ i)).card := by
    change (Finset.univ.filter fun j => Y j < Y (ρ i)).card = _
    rw [← Finset.card_map (s := Finset.univ.filter fun j => Y (ρ j) < Y (ρ i)) ρ.toEmbedding]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨ρ.symm l, by simpa using h, by simp⟩, by rintro ⟨j, h, rfl⟩; exact h⟩
  have mono : ∀ a b, Y a < Y b → r a < r b := by
    intro a b lt
    apply Finset.card_lt_card
    refine ⟨fun j hj => ?_, fun sub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans lt
    · have := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt⟩)
      simp at this
  refine Equiv.ext fun i => ?_
  have e : r (σ i) = r (τ i) := by rw [rs, rs]; simp only [key]
  apply hY
  rcases lt_trichotomy (Y (σ i)) (Y (τ i)) with l | l | l
  · exact absurd e (mono _ _ l).ne
  · exact l
  · exact absurd e (mono _ _ l).ne'

/-- Every order of `n` observations has the same probability. -/
theorem prob_same (hy : InjOn y (Iio n)) : law μ {x | Same n x y} = (n ! : ℝ≥0∞)⁻¹ := by
  have total : ∑ σ : Equiv.Perm (Fin n), law μ {x | Same n x (y ∘ places σ)} = 1 := by
    rw [← measure_biUnion_finset]
    · refine (prob_compl_eq_zero_iff₀ ?_).mp ?_
      · exact (Finset.measurableSet_biUnion _ fun σ _ => measurable_same n _).nullMeasurableSet
      refine measure_mono_null ?_ (no_ties μ)
      intro x hx inj
      obtain ⟨σ, h⟩ := exists_places (n := n) inj.injOn hy
      exact hx (by simpa using ⟨σ, h⟩)
    · intro σ _ τ _ ne
      refine Set.disjoint_left.mpr fun x a b => ne (places_unique hy (a.symm.trans b))
    · exact fun σ _ => measurable_same n _
  simp only [prob_places μ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at total
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at total)

end Races
