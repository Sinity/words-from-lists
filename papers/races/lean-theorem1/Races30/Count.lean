import Races30.Score

/-! Counting orders. An event that is decided by the first `n` observations has probability at most `c / n!` if a code
with `c` values determines the order, and at least `c / n!` if it contains `c` different orders. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}

theorem prob_le {γ : Type*} (E : Set (ℕ → ℝ)) (code : (ℕ → ℝ) → γ) (S : Finset γ)
    (mem : ∀ x ∈ E, InjOn x (Iio n) → code x ∈ S)
    (det : ∀ x ∈ E, ∀ y ∈ E, InjOn x (Iio n) → InjOn y (Iio n) → code x = code y → Same n x y) :
    (law μ).real E ≤ S.card / n ! := by
  classical
  let ok (c : γ) : Prop := ∃ x ∈ E, InjOn x (Iio n) ∧ code x = c
  let r : γ → (ℕ → ℝ) := fun c => if h : ok c then h.choose else 0
  have rs : ∀ c, ok c → r c ∈ E ∧ InjOn (r c) (Iio n) ∧ code (r c) = c := by
    intro c h
    simp only [r, h, dite_true]; exact h.choose_spec
  have sub : E ⊆ (⋃ c ∈ S.filter ok, {x | Same n x (r c)}) ∪ {x | ¬ Function.Injective x} := by
    intro x hx
    by_cases inj : Function.Injective x
    · left
      have o : ok (code x) := ⟨x, hx, inj.injOn, rfl⟩
      obtain ⟨h1, h2, h3⟩ := rs _ o
      simp only [mem_iUnion, exists_prop, Finset.mem_filter]
      exact ⟨code x, ⟨mem x hx inj.injOn, o⟩, det x hx _ h1 inj.injOn h2 h3.symm⟩
    · exact .inr inj
  have z : law μ {x | ¬ Function.Injective x} = 0 := no_ties μ
  have le : law μ E ≤ S.card * (n ! : ℝ≥0∞)⁻¹ := by
    calc law μ E ≤ law μ (⋃ c ∈ S.filter ok, {x | Same n x (r c)}) + 0 := by
          rw [← z]; exact (measure_mono sub).trans (measure_union_le _ _)
      _ ≤ ∑ c ∈ S.filter ok, law μ {x | Same n x (r c)} := by
          rw [add_zero]; exact measure_biUnion_finset_le _ _
      _ = ∑ c ∈ S.filter ok, (n ! : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun c hc => prob_same μ (rs c (Finset.mem_filter.mp hc).2).2.1
      _ ≤ S.card * (n ! : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset _ _
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp [Nat.factorial_ne_zero])) le
  simpa [div_eq_mul_inv, Measure.real] using this

theorem le_prob {c : ℕ} (E : Set (ℕ → ℝ)) (f : Fin c → ℕ → ℝ)
    (inj : ∀ i, InjOn (f i) (Iio n)) (sub : ∀ i x, Same n x (f i) → x ∈ E)
    (ne : ∀ i j, i < j → ¬ Same n (f i) (f j)) :
    (c : ℝ) / n ! ≤ (law μ).real E := by
  have le : (c : ℝ≥0∞) * (n ! : ℝ≥0∞)⁻¹ ≤ law μ E := by
    calc (c : ℝ≥0∞) * (n ! : ℝ≥0∞)⁻¹ = ∑ i : Fin c, law μ {x | Same n x (f i)} := by
          simp_rw [prob_same μ (inj _)]; simp
      _ = law μ (⋃ i ∈ (Finset.univ : Finset (Fin c)), {x | Same n x (f i)}) := by
          rw [measure_biUnion_finset]
          · intro i _ j _ h
            refine Set.disjoint_left.mpr fun x a b => ?_
            rcases lt_or_gt_of_ne h with l | l
            · exact ne i j l (a.symm.trans b)
            · exact ne j i l (b.symm.trans a)
          · exact fun i _ => measurable_same n _
      _ ≤ law μ E := measure_mono (by
          intro x hx
          simp only [mem_iUnion, exists_prop] at hx
          obtain ⟨i, _, h⟩ := hx
          exact sub i x h)
  have := ENNReal.toReal_mono (measure_ne_top _ _) le
  simpa [div_eq_mul_inv, Measure.real] using this

/-! ### Interleavings of two chains -/

/-- Rank of `a` among the places in `W`. -/
noncomputable def rk (W : Finset ℕ) (x : ℕ → ℝ) (a : ℕ) : ℕ := by
  classical exact (W.filter fun e => x e < x a).card

section interleave
variable {W X Y : Finset ℕ} {x y : ℕ → ℝ}

lemma rk_lt {a b : ℕ} (ha : a ∈ W) (h : x a < x b) : rk W x a < rk W x b := by
  classical
  apply Finset.card_lt_card
  refine ⟨fun e he => ?_, fun s => ?_⟩
  · simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.trans h⟩
  · have := s (Finset.mem_filter.mpr ⟨ha, h⟩); simp at this

lemma rk_le {a b : ℕ} (h : x a ≤ x b) : rk W x a ≤ rk W x b := by
  classical
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.trans_le h⟩

lemma rk_lt_iff {a b : ℕ} (ha : a ∈ W) : rk W x a < rk W x b ↔ x a < x b :=
  ⟨fun h => by by_contra c; exact absurd h (not_lt.mpr (rk_le (not_lt.mp c))), rk_lt ha⟩

lemma rk_card {a : ℕ} (ha : a ∈ W) : rk W x a < W.card := by
  classical
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun s => ?_⟩
  have := s ha; simp at this

lemma rk_injOn (hx : InjOn x W) : InjOn (rk W x) W := by
  intro a ha b hb h
  rcases lt_trichotomy (x a) (x b) with l | l | l
  · exact absurd h (rk_lt ha l).ne
  · exact hx ha hb l
  · exact absurd h (rk_lt hb l).ne'

/-- Ranks taken by the places of `X` among all places of `X ∪ Y`. -/
noncomputable def mask (X Y : Finset ℕ) (x : ℕ → ℝ) : Finset ℕ := X.image (rk (X ∪ Y) x)

lemma mask_mem (hd : Disjoint X Y) (hx : InjOn x (X ∪ Y : Finset ℕ)) :
    mask X Y x ∈ Finset.powersetCard X.card (Finset.range (X.card + Y.card)) := by
  rw [Finset.mem_powersetCard]
  constructor
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range, ← Finset.card_union_of_disjoint hd]
    exact rk_card (Finset.mem_union_left _ ha)
  · exact Finset.card_image_of_injOn ((rk_injOn hx).mono (by simp))

/-- Two functions with the same image that increase together are equal. -/
lemma eq_of_image {f g : ℕ → ℕ} (hf : InjOn f X) (hg : InjOn g X)
    (mono : ∀ a ∈ X, ∀ b ∈ X, (f a < f b ↔ g a < g b)) (im : X.image f = X.image g) :
    ∀ a ∈ X, f a = g a := by
  classical
  have c : ∀ h : ℕ → ℕ, InjOn h X → ∀ a ∈ X,
      ((X.image h).filter (· < h a)).card = (X.filter fun b => h b < h a).card := by
    intro h hh a _
    rw [Finset.filter_image, Finset.card_image_of_injOn (hh.mono (by intro; simp; tauto))]
  intro a ha
  have e : ((X.image f).filter (· < f a)).card = ((X.image f).filter (· < g a)).card := by
    rw [c f hf a ha]
    conv_rhs => rw [im]
    rw [c g hg a ha]
    congr 1
    exact Finset.filter_congr fun b hb => mono b hb a ha
  have fa := Finset.mem_image_of_mem f ha
  have ga : g a ∈ X.image f := im ▸ Finset.mem_image_of_mem g ha
  have less : ∀ p q, p ∈ X.image f → p < q →
      ((X.image f).filter (· < p)).card < ((X.image f).filter (· < q)).card := by
    intro p q hp pq
    apply Finset.card_lt_card
    refine ⟨fun e he => ?_, fun s => ?_⟩
    · simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.trans pq⟩
    · have := s (Finset.mem_filter.mpr ⟨hp, pq⟩); simp at this
  rcases lt_trichotomy (f a) (g a) with l | l | l
  · exact absurd e (less _ _ fa l).ne
  · exact l
  · exact absurd e (less _ _ ga l).ne'

/-- The order inside `X` and inside `Y` and the mask determine the order between `X` and `Y`. -/
theorem mask_det (hd : Disjoint X Y) (hx : InjOn x (X ∪ Y : Finset ℕ)) (hy : InjOn y (X ∪ Y : Finset ℕ))
    (oX : ∀ a ∈ X, ∀ b ∈ X, (x a < x b ↔ y a < y b)) (oY : ∀ a ∈ Y, ∀ b ∈ Y, (x a < x b ↔ y a < y b))
    (m : mask X Y x = mask X Y y) :
    ∀ a ∈ X, ∀ b ∈ Y, (x a < x b ↔ y a < y b) ∧ (x b < x a ↔ y b < y a) := by
  classical
  have sX : (X : Set ℕ) ⊆ (X ∪ Y : Finset ℕ) := by simp
  have r := eq_of_image (X := X) ((rk_injOn hx).mono sX) ((rk_injOn hy).mono sX)
    (fun a ha b hb => by
      rw [rk_lt_iff (Finset.mem_union_left _ ha), rk_lt_iff (Finset.mem_union_left _ ha)]
      exact oX a ha b hb) m
  have split : ∀ z : ℕ → ℝ, ∀ a, rk (X ∪ Y) z a =
      (X.filter fun e => z e < z a).card + (Y.filter fun e => z e < z a).card := by
    intro z a
    unfold rk
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hd
  have cY : ∀ a ∈ X, (Y.filter fun e => x e < x a).card = (Y.filter fun e => y e < y a).card := by
    intro a ha
    have h := r a ha
    rw [split, split, Finset.filter_congr fun b hb => oX b hb a ha] at h
    omega
  have ne : ∀ z : ℕ → ℝ, InjOn z (X ∪ Y : Finset ℕ) → ∀ a ∈ X, ∀ b ∈ Y, z a ≠ z b := by
    intro z hz a ha b hb e
    have := hz (Finset.mem_coe.mpr (Finset.mem_union_left _ ha)) (Finset.mem_coe.mpr (Finset.mem_union_right _ hb)) e
    exact Finset.disjoint_left.mp hd ha (this ▸ hb)
  -- both sets are down-sets of the chain Y with the same number of elements
  have key : ∀ x y : ℕ → ℝ, (∀ a ∈ Y, ∀ b ∈ Y, (x a < x b ↔ y a < y b)) → ∀ a,
      (Y.filter fun e => x e < x a).card = (Y.filter fun e => y e < y a).card →
      ∀ b ∈ Y, x b < x a → y b < y a := by
    intro x y o a c b hb h
    by_contra n
    have : (Y.filter fun e => y e < y a) ⊂ Y.filter fun e => x e < x a := by
      refine ⟨fun e he => ?_, fun s => ?_⟩
      · simp only [Finset.mem_filter] at he ⊢
        exact ⟨he.1, ((o e he.1 b hb).mpr (he.2.trans_le (not_lt.mp n))).trans h⟩
      · exact n (Finset.mem_filter.mp (s (Finset.mem_filter.mpr ⟨hb, h⟩))).2
    exact absurd c (Finset.card_lt_card this).ne'
  intro a ha b hb
  have l1 := key x y oY a (cY a ha) b hb
  have l2 := key y x (fun a ha b hb => (oY a ha b hb).symm) a (cY a ha).symm b hb
  have n1 := ne x hx a ha b hb
  have n2 := ne y hy a ha b hb
  have second : x b < x a ↔ y b < y a := ⟨l1, l2⟩
  refine ⟨?_, second⟩
  constructor
  · intro h
    exact lt_of_le_of_ne (not_lt.mp fun c => absurd (l2 c) h.le.not_gt) n2
  · intro h
    exact lt_of_le_of_ne (not_lt.mp fun c => absurd (l1 c) h.le.not_gt) n1

end interleave
end Races
