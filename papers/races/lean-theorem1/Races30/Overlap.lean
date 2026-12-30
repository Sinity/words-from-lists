import Races30.Count

/-! Overlaps of two windows (Lemma 1). -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- An event has few orders if only the pairs in `X₁ × Y₁` and `X₂ × Y₂` are undetermined. -/
theorem prob_le_mul {n : ℕ} (E : Set (ℕ → ℝ)) (X₁ Y₁ X₂ Y₂ : Finset ℕ)
    (h₁ : X₁ ∪ Y₁ ⊆ Finset.range n) (h₂ : X₂ ∪ Y₂ ⊆ Finset.range n)
    (d₁ : Disjoint X₁ Y₁) (d₂ : Disjoint X₂ Y₂)
    (det : ∀ x ∈ E, ∀ y ∈ E, InjOn x (Iio n) → InjOn y (Iio n) → ∀ i < n, ∀ j < n,
      ¬(i ∈ X₁ ∧ j ∈ Y₁) → ¬(i ∈ Y₁ ∧ j ∈ X₁) → ¬(i ∈ X₂ ∧ j ∈ Y₂) → ¬(i ∈ Y₂ ∧ j ∈ X₂) →
      (x i < x j ↔ y i < y j))
    (s₁ : ∀ x ∈ E, ∀ y ∈ E, InjOn x (Iio n) → InjOn y (Iio n) →
      (∀ a ∈ X₁, ∀ b ∈ X₁, (x a < x b ↔ y a < y b)) ∧ (∀ a ∈ Y₁, ∀ b ∈ Y₁, (x a < x b ↔ y a < y b)))
    (s₂ : ∀ x ∈ E, ∀ y ∈ E, InjOn x (Iio n) → InjOn y (Iio n) →
      (∀ a ∈ X₂, ∀ b ∈ X₂, (x a < x b ↔ y a < y b)) ∧ (∀ a ∈ Y₂, ∀ b ∈ Y₂, (x a < x b ↔ y a < y b))) :
    (law μ).real E ≤ ((X₁.card + Y₁.card).choose X₁.card * (X₂.card + Y₂.card).choose X₂.card : ℕ) / n ! := by
  have sub : ∀ {W : Finset ℕ} {x : ℕ → ℝ}, W ⊆ Finset.range n → InjOn x (Iio n) → InjOn x W :=
    fun h hx => hx.mono fun a ha => by simpa using h ha
  refine (prob_le μ (n := n) E (fun x => (mask X₁ Y₁ x, mask X₂ Y₂ x))
    (Finset.powersetCard X₁.card (Finset.range (X₁.card + Y₁.card)) ×ˢ
      Finset.powersetCard X₂.card (Finset.range (X₂.card + Y₂.card))) ?_ ?_).trans (le_of_eq ?_)
  · intro x _ inj
    exact Finset.mem_product.mpr ⟨mask_mem d₁ (sub h₁ inj), mask_mem d₂ (sub h₂ inj)⟩
  · intro x hx y hy ix iy e i hi j hj
    have e₁ := (Prod.mk.inj e).1
    have e₂ := (Prod.mk.inj e).2
    have m₁ := mask_det d₁ (sub h₁ ix) (sub h₁ iy) (s₁ x hx y hy ix iy).1 (s₁ x hx y hy ix iy).2 e₁
    have m₂ := mask_det d₂ (sub h₂ ix) (sub h₂ iy) (s₂ x hx y hy ix iy).1 (s₂ x hx y hy ix iy).2 e₂
    by_cases c1 : i ∈ X₁ ∧ j ∈ Y₁
    · exact (m₁ i c1.1 j c1.2).1
    by_cases c2 : i ∈ Y₁ ∧ j ∈ X₁
    · exact (m₁ j c2.2 i c2.1).2
    by_cases c3 : i ∈ X₂ ∧ j ∈ Y₂
    · exact (m₂ i c3.1 j c3.2).1
    by_cases c4 : i ∈ Y₂ ∧ j ∈ X₂
    · exact (m₂ j c4.2 i c4.1).2
    exact det x hx y hy ix iy i hi j hj c1 c2 c3 c4
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range,
      Finset.card_range]

/-- One rectangle of undetermined pairs. -/
theorem prob_le_choose {n : ℕ} (E : Set (ℕ → ℝ)) (X Y : Finset ℕ)
    (h : X ∪ Y ⊆ Finset.range n) (d : Disjoint X Y)
    (det : ∀ x ∈ E, ∀ y ∈ E, InjOn x (Iio n) → InjOn y (Iio n) → ∀ i < n, ∀ j < n,
      ¬(i ∈ X ∧ j ∈ Y) → ¬(i ∈ Y ∧ j ∈ X) → (x i < x j ↔ y i < y j)) :
    (law μ).real E ≤ ((X.card + Y.card).choose X.card : ℕ) / n ! := by
  have := prob_le_mul μ E X Y ∅ ∅ h (by simp) d (by simp)
    (fun x hx y hy ix iy i hi j hj a b _ _ => det x hx y hy ix iy i hi j hj a b)
    (fun x hx y hy ix iy => ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩) (by simp)
  · simpa using this
  · have la := Finset.mem_range.mp (h (Finset.mem_union_left _ ha))
    have lb := Finset.mem_range.mp (h (Finset.mem_union_left _ hb))
    exact det x hx y hy ix iy a la b lb (fun c => Finset.disjoint_left.mp d hb c.2)
      (fun c => Finset.disjoint_left.mp d ha c.1)
  · have la := Finset.mem_range.mp (h (Finset.mem_union_right _ ha))
    have lb := Finset.mem_range.mp (h (Finset.mem_union_right _ hb))
    exact det x hx y hy ix iy a la b lb (fun c => Finset.disjoint_left.mp d c.1 ha)
      (fun c => Finset.disjoint_left.mp d c.2 hb)

variable {k s : ℕ} {u v : ℕ → ℝ}

/-- `u` at the start and `v` at distance `s`: the overlap `u → v` at shift `s`. -/
def lap (k s : ℕ) (u v : ℕ → ℝ) : Set (ℕ → ℝ) := typ k u ∩ shift s ⁻¹' typ k v

lemma lap_right {x : ℕ → ℝ} (h : x ∈ lap k s u v) {i j : ℕ} (hi : s ≤ i) (hi' : i < k + s)
    (hj : s ≤ j) (hj' : j < k + s) : x i < x j ↔ v (i - s) < v (j - s) := by
  have := h.2 (i - s) (by omega) (j - s) (by omega)
  simpa only [shift, Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj] using this

/-- The orders of the shared entries agree. -/
lemma lap_shared (ne : (lap k s u v).Nonempty) {i j : ℕ} (hi : i + s < k) (hj : j + s < k) :
    u (i + s) < u (j + s) ↔ v i < v j := by
  obtain ⟨x, h⟩ := ne
  rw [← h.1 _ hi _ hj, lap_right h (by omega) (by omega) (by omega) (by omega)]
  simp

omit [NullSingletonClass μ] in
lemma lap_empty (h : ¬ (lap k s u v).Nonempty) : (law μ).real (lap k s u v) = 0 := by
  rw [not_nonempty_iff_eq_empty.mp h]; simp

/-- The bound `N_j ≤ H_j` of Lemma 1. -/
theorem lap_le (hs : s ≤ k) : (law μ).real (lap k s u v) ≤ ((2 * s).choose s : ℕ) / (k + s)! := by
  have := prob_le_choose μ (n := k + s) (lap k s u v) (Finset.range s) (Finset.Ico k (k + s))
    (by intro i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega)
    (Finset.disjoint_left.mpr fun i a b => by simp only [Finset.mem_range, Finset.mem_Ico] at a b; omega)
    (fun x hx y hy _ _ i hi j hj a b => by
      simp only [Finset.mem_range, Finset.mem_Ico] at a b
      by_cases c : i < k ∧ j < k
      · exact (hx.1 i c.1 j c.2).trans (hy.1 i c.1 j c.2).symm
      · rw [lap_right hx (by omega) hi (by omega) hj, lap_right hy (by omega) hi (by omega) hj])
  simpa [two_mul] using this

/-- The half bound of Lemma 1. It applies if some entry that only the first window has takes a rank there which no
entry that only the second window has takes in the second window. -/
theorem lap_half (hs : s ≤ k) (hu : InjOn u (Iio k)) (hv : InjOn v (Iio k))
    (diff : ∃ a < s, ∀ i, k - s ≤ i → i < k → rk (Finset.range k) u a ≠ rk (Finset.range k) v i) :
    2 * (law μ).real (lap k s u v) ≤ ((2 * s).choose s : ℕ) / (k + s)! := by
  classical
  let X := Finset.range s
  let Y := Finset.Ico k (k + s)
  have cX : X.card = s := by simp [X]
  have cY : Y.card = s := by simp [Y]
  have d : Disjoint X Y :=
    Finset.disjoint_left.mpr fun i a b => by simp only [X, Y, Finset.mem_range, Finset.mem_Ico] at a b; omega
  have inU : X ∪ Y ⊆ Finset.range (k + s) := by
    intro i; simp only [X, Y, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have sub : ∀ {x : ℕ → ℝ}, InjOn x (Iio (k + s)) → InjOn x (X ∪ Y : Finset ℕ) :=
    fun hx => hx.mono fun a ha => by simpa using inU ha
  let ok (m : Finset ℕ) : Prop := ∃ x ∈ lap k s u v, InjOn x (Iio (k + s)) ∧ mask X Y x = m
  let P := Finset.powersetCard s (Finset.range (s + s))
  have hP : ∀ x : ℕ → ℝ, InjOn x (Iio (k + s)) → mask X Y x ∈ P := by
    intro x hx; have := mask_mem d (sub hx); rwa [cX, cY] at this
  let S := P.filter ok
  have bound : (law μ).real (lap k s u v) ≤ S.card / (k + s)! := by
    refine prob_le μ (n := k + s) _ (mask X Y) S (fun x hx ix => Finset.mem_filter.mpr ⟨hP x ix, x, hx, ix, rfl⟩) ?_
    intro x hx y hy ix iy e i hi j hj
    have oX : ∀ a ∈ X, ∀ b ∈ X, (x a < x b ↔ y a < y b) := by
      intro a ha b hb
      have la := Finset.mem_range.mp ha; have lb := Finset.mem_range.mp hb
      exact (hx.1 a (by omega) b (by omega)).trans (hy.1 a (by omega) b (by omega)).symm
    have oY : ∀ a ∈ Y, ∀ b ∈ Y, (x a < x b ↔ y a < y b) := by
      intro a ha b hb
      have la := Finset.mem_Ico.mp ha; have lb := Finset.mem_Ico.mp hb
      rw [lap_right hx (by omega) la.2 (by omega) lb.2, lap_right hy (by omega) la.2 (by omega) lb.2]
    have m := mask_det d (sub ix) (sub iy) oX oY e
    by_cases c : i < k ∧ j < k
    · exact (hx.1 i c.1 j c.2).trans (hy.1 i c.1 j c.2).symm
    by_cases c' : s ≤ i ∧ s ≤ j
    · rw [lap_right hx c'.1 hi c'.2 hj, lap_right hy c'.1 hi c'.2 hj]
    by_cases is : i < s
    · exact (m i (Finset.mem_range.mpr is) j (Finset.mem_Ico.mpr (by omega))).1
    · exact (m j (Finset.mem_range.mpr (by omega)) i (Finset.mem_Ico.mpr (by omega))).2
  -- a mask and its complement cannot both occur
  have clash : ∀ x ∈ lap k s u v, ∀ y ∈ lap k s u v, InjOn x (Iio (k + s)) → InjOn y (Iio (k + s)) →
      mask X Y y = Finset.range (s + s) \ mask X Y x → False := by
    intro x hx y hy ix iy e
    let r (z : ℕ → ℝ) := rk (X ∪ Y) z
    have full : ∀ z : ℕ → ℝ, InjOn z (Iio (k + s)) →
        Y.image (r z) = Finset.range (s + s) \ X.image (r z) := by
      intro z iz
      have inj : InjOn (r z) (X ∪ Y : Finset ℕ) := rk_injOn (sub iz)
      have all : (X ∪ Y).image (r z) = Finset.range (s + s) := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
          have := rk_card (x := z) ha
          rw [Finset.card_union_of_disjoint d, cX, cY] at this
          exact Finset.mem_range.mpr this
        · rw [Finset.card_image_of_injOn inj, Finset.card_union_of_disjoint d, cX, cY, Finset.card_range]
      rw [← all, Finset.image_union, Finset.union_sdiff_left, eq_comm, Finset.sdiff_eq_self_iff_disjoint]
      refine Finset.disjoint_left.mpr fun q hq hq' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨b, hb, h⟩ := Finset.mem_image.mp hq'
      have := inj (Finset.mem_coe.mpr (Finset.mem_union_left _ hb)) (Finset.mem_coe.mpr (Finset.mem_union_right _ ha)) h
      exact Finset.disjoint_left.mp d hb (this ▸ ha)
    have e1 : X.image (r y) = Y.image (r x) := by rw [full x ix]; exact e
    have e2 : X.image (r x) = Y.image (r y) := by
      rw [full y iy, e1, full x ix]
      refine (Finset.sdiff_sdiff_eq_self ?_).symm
      have := (Finset.mem_powersetCard.mp (hP x ix)).1
      exact this
    -- pair the entries of `X` and `Y` with the same number of smaller entries in their own set
    let v' : ℕ → ℝ := fun i => v (i - s)
    have hu' : InjOn u X := hu.mono fun a ha => by
      have := Finset.mem_range.mp (Finset.mem_coe.mp ha); simp only [mem_Iio]; omega
    have hv' : InjOn v' Y := by
      intro a ha b hb h
      have la := Finset.mem_Ico.mp (Finset.mem_coe.mp ha); have lb := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
      have := hv (show a - s ∈ Iio k by simp only [mem_Iio]; omega) (show b - s ∈ Iio k by simp only [mem_Iio]; omega) h
      omega
    have uX : ∀ z ∈ lap k s u v, ∀ a ∈ X, ∀ b ∈ X, (z a < z b ↔ u a < u b) := by
      intro z hz a ha b hb
      have la := Finset.mem_range.mp ha; have lb := Finset.mem_range.mp hb
      exact hz.1 a (by omega) b (by omega)
    have vY : ∀ z ∈ lap k s u v, ∀ a ∈ Y, ∀ b ∈ Y, (z a < z b ↔ v' a < v' b) := by
      intro z hz a ha b hb
      have la := Finset.mem_Ico.mp ha; have lb := Finset.mem_Ico.mp hb
      exact lap_right hz (by omega) la.2 (by omega) lb.2
    have hXr : X.image (rk X u) = Finset.range s := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
        have := rk_card (x := u) ha; rw [cX] at this; exact Finset.mem_range.mpr this
      · rw [Finset.card_image_of_injOn (rk_injOn hu')]
    have hYr : Y.image (rk Y v') = Finset.range s := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
        have := rk_card (x := v') ha; rw [cY] at this; exact Finset.mem_range.mpr this
      · rw [Finset.card_image_of_injOn (rk_injOn hv'), cY, Finset.card_range]
    obtain ⟨a, as, no⟩ := diff
    have aX : a ∈ X := Finset.mem_range.mpr as
    have pair : ∀ i ∈ Finset.range s, ∃ p ∈ X, rk X u p = i := by
      intro i hi; rw [← hXr] at hi; simpa using hi
    have pair' : ∀ i ∈ Finset.range s, ∃ p ∈ Y, rk Y v' p = i := by
      intro i hi; rw [← hYr] at hi; simpa using hi
    let f : ℕ → ℕ := fun i => if h : i ∈ Finset.range s then (pair i h).choose else 0
    let g : ℕ → ℕ := fun i => if h : i ∈ Finset.range s then (pair' i h).choose else 0
    have fs : ∀ i ∈ Finset.range s, f i ∈ X ∧ rk X u (f i) = i := by
      intro i hi; simp only [f, hi, dite_true]; exact (pair i hi).choose_spec
    have gs : ∀ i ∈ Finset.range s, g i ∈ Y ∧ rk Y v' (g i) = i := by
      intro i hi; simp only [g, hi, dite_true]; exact (pair' i hi).choose_spec
    have fX : (Finset.range s).image f = X := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact (fs i hi).1
      · rw [Finset.card_image_of_injOn]
        intro i hi j hj h; rw [← (fs i hi).2, ← (fs j hj).2, h]
    have gY : (Finset.range s).image g = Y := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact (gs i hi).1
      · rw [Finset.card_image_of_injOn, cY, Finset.card_range]
        intro i hi j hj h; rw [← (gs i hi).2, ← (gs j hj).2, h]
    have fm : ∀ z ∈ lap k s u v, ∀ i ∈ Finset.range s, ∀ j ∈ Finset.range s,
        (r z (f i) < r z (f j) ↔ i < j) := by
      intro z hz i hi j hj
      rw [show r z (f i) < r z (f j) ↔ _ from rk_lt_iff (Finset.mem_union_left _ (fs i hi).1),
        uX z hz _ (fs i hi).1 _ (fs j hj).1, ← rk_lt_iff (W := X) (fs i hi).1, (fs i hi).2, (fs j hj).2]
    have gm : ∀ z ∈ lap k s u v, ∀ i ∈ Finset.range s, ∀ j ∈ Finset.range s,
        (r z (g i) < r z (g j) ↔ i < j) := by
      intro z hz i hi j hj
      rw [show r z (g i) < r z (g j) ↔ _ from rk_lt_iff (Finset.mem_union_right _ (gs i hi).1),
        vY z hz _ (gs i hi).1 _ (gs j hj).1, ← rk_lt_iff (W := Y) (gs i hi).1, (gs i hi).2, (gs j hj).2]
    have inj' : ∀ h : ℕ → ℕ, (∀ i ∈ Finset.range s, ∀ j ∈ Finset.range s, (h i < h j ↔ i < j)) →
        InjOn h (Finset.range s) := by
      intro h m i hi j hj e
      have a := m i hi j hj; have b := m j hj i hi; omega
    have swap : ∀ y' ∈ lap k s u v, ∀ x' ∈ lap k s u v, X.image (r y') = Y.image (r x') →
        ∀ i ∈ Finset.range s, r y' (f i) = r x' (g i) := by
      intro y' hy' x' hx' h
      refine eq_of_image (inj' _ (fm y' hy')) (inj' _ (gm x' hx'))
        (fun i hi j hj => (fm y' hy' i hi j hj).trans (gm x' hx' i hi j hj).symm) ?_
      change (Finset.range s).image (r y' ∘ f) = (Finset.range s).image (r x' ∘ g)
      rw [← Finset.image_image, ← Finset.image_image, fX, gY, h]
    have w1 := swap y hy x hx e1
    have w2 := swap x hx y hy e2
    let i := rk X u a
    have hi : i ∈ Finset.range s := by
      have := rk_card (x := u) aX; rw [cX] at this; exact Finset.mem_range.mpr this
    have fi : f i = a := rk_injOn hu' (Finset.mem_coe.mpr (fs i hi).1) (Finset.mem_coe.mpr aX) (fs i hi).2
    have bY := (gs i hi).1
    have lb := Finset.mem_Ico.mp bY
    refine no (g i - s) (by omega) (by omega) ?_
    -- no shared entry separates `a` from its partner
    have sep : ∀ c, s ≤ c → c < k → (u c < u a ↔ v (c - s) < v (g i - s)) := by
      intro c hc hc'
      have cx : ∀ z ∈ lap k s u v, (z c < z a ↔ u c < u a) := fun z hz => hz.1 c hc' a (by omega)
      have ax : ∀ z ∈ lap k s u v, (z a < z c ↔ u a < u c) := fun z hz => hz.1 a (by omega) c hc'
      have cb : ∀ z ∈ lap k s u v, (z c < z (g i) ↔ v (c - s) < v (g i - s)) :=
        fun z hz => lap_right hz hc (by omega) (by omega) lb.2
      have bc : ∀ z ∈ lap k s u v, (z (g i) < z c ↔ v (g i - s) < v (c - s)) :=
        fun z hz => lap_right hz (by omega) lb.2 hc (by omega)
      have q1 := w1 i hi; have q2 := w2 i hi
      rw [fi] at q1 q2
      have nu : u c ≠ u a := fun h => by
        have := hu (show c ∈ Iio k from hc') (show a ∈ Iio k by simp only [mem_Iio]; omega) h; omega
      have nv : v (c - s) ≠ v (g i - s) := fun h => by
        have := hv (show c - s ∈ Iio k by simp only [mem_Iio]; omega)
          (show g i - s ∈ Iio k by simp only [mem_Iio]; omega) h
        omega
      have up : ∀ z ∈ lap k s u v, z a < z (g i) → r z a < r z (g i) :=
        fun z _ h => rk_lt (Finset.mem_union_left _ aX) h
      have dn : ∀ z ∈ lap k s u v, z (g i) < z a → r z (g i) < r z a :=
        fun z _ h => rk_lt (Finset.mem_union_right _ bY) h
      constructor
      · intro h
        by_contra n
        have n' : v (g i - s) < v (c - s) := lt_of_le_of_ne (not_lt.mp n) nv.symm
        have o1 := dn x hx (((bc x hx).mpr n').trans ((cx x hx).mpr h))
        have o2 := dn y hy (((bc y hy).mpr n').trans ((cx y hy).mpr h))
        omega
      · intro h
        by_contra n
        have n' : u a < u c := lt_of_le_of_ne (not_lt.mp n) nu.symm
        have o1 := up x hx (((ax x hx).mpr n').trans ((cb x hx).mpr h))
        have o2 := up y hy (((ax y hy).mpr n').trans ((cb y hy).mpr h))
        omega
    -- count the smaller entries in each window
    have su : rk (Finset.range k) u a = i + ((Finset.Ico s k).filter fun c => u c < u a).card := by
      have : Finset.range k = X ∪ Finset.Ico s k := by
        ext c; simp only [X, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      unfold rk
      rw [this, Finset.filter_union, Finset.card_union_of_disjoint]
      · rfl
      · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun c a b => ?_)
        simp only [X, Finset.mem_range, Finset.mem_Ico] at a b; omega
    have sv : rk (Finset.range k) v (g i - s) =
        i + ((Finset.Ico s k).filter fun c => v (c - s) < v (g i - s)).card := by
      have e3 : rk (Finset.range k) v (g i - s) =
          ((Finset.Ico s (k + s)).filter fun c => v (c - s) < v (g i - s)).card := by
        unfold rk
        rw [← Finset.card_image_of_injOn (f := (· + s)) (fun a _ b _ h => by simpa using h)]
        congr 1
        ext c
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by simpa using h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨c - s, ⟨by omega, h2⟩, by omega⟩
      have : Finset.Ico s (k + s) = Y ∪ Finset.Ico s k := by
        ext c; simp only [Y, Finset.mem_union, Finset.mem_Ico]; omega
      rw [e3, this, Finset.filter_union, Finset.card_union_of_disjoint]
      · congr 1; exact (gs i hi).2
      · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun c a b => ?_)
        simp only [Y, Finset.mem_Ico] at a b; omega
    rw [su, sv]
    congr 2
    exact Finset.filter_congr fun c hc => sep c (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2
  have half : 2 * S.card ≤ (2 * s).choose s := by
    let T := S.image fun m => Finset.range (s + s) \ m
    have sP : ∀ m ∈ S, m ⊆ Finset.range (s + s) ∧ m.card = s :=
      fun m hm => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm).1
    have cT : T.card = S.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      simp only at h
      rw [← Finset.sdiff_sdiff_eq_self (sP a ha).1, h, Finset.sdiff_sdiff_eq_self (sP b hb).1]
    have TP : T ⊆ P := by
      intro q hq
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset (sP m hm).1, (sP m hm).2, Finset.card_range]; omega
    have dis : Disjoint S T := by
      refine Finset.disjoint_left.mpr fun q hq hq' => ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨y, hy, iy, e⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨x, hx, ix, rfl⟩ := (Finset.mem_filter.mp hm).2
      exact clash x hx y hy ix iy e
    have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) TP : S ∪ T ⊆ P)
    rw [Finset.card_union_of_disjoint dis, cT, Finset.card_powersetCard, Finset.card_range, ← two_mul, ← two_mul] at this
    exact this
  calc 2 * (law μ).real (lap k s u v) ≤ 2 * (S.card / (k + s)!) := by gcongr
    _ = ((2 * S.card : ℕ) : ℝ) / (k + s)! := by push_cast; ring
    _ ≤ _ := by gcongr

end Races
