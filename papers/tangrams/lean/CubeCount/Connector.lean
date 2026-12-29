import CubeCount.Thicken

/-! # A small set with a Hamilton cycle through given vertices

`connector`: for every set `X` of vertices of `Q_p`, `p = a + r + j`, `r + 2 ≤ 2 ^ j`, there is a
cyclic permutation along edges of `Q_p` whose support contains `X` and has at most
`2 ^ j (2 ^ a + (r + 1) #X)` vertices. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

theorem flip_ne_self {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) : flip i x ≠ x := by
  intro h
  have := congrFun h i
  simp at this

/-- Clear the first `k` coordinates. -/
def clear {r : ℕ} (k : ℕ) (z : Fin r → Bool) : Fin r → Bool := fun i => if (i : ℕ) < k then false else z i

theorem clear_zero {r : ℕ} (z : Fin r → Bool) : clear 0 z = z := by ext i; simp [clear]

theorem clear_all {r : ℕ} (z : Fin r → Bool) : clear r z = fun _ => false := by
  ext i; simp [clear]

theorem clear_succ {r : ℕ} (k : Fin r) (z : Fin r → Bool) :
    clear k z = clear (k + 1) z ∨ clear k z = flip k (clear (k + 1) z) := by
  cases h : z k
  · left
    ext i
    by_cases hi : i = k
    · subst hi; simp [clear, h]
    · have : (i : ℕ) ≠ k := fun e => hi (Fin.ext e)
      have : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
      simp [clear, this]
  · right
    ext i
    by_cases hi : i = k
    · subst hi; simp [clear, h]
    · have : (i : ℕ) ≠ k := fun e => hi (Fin.ext e)
      have : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
      simp [flip_ne hi, clear, this]

theorem append_flip_left {m n : ℕ} (i : Fin m) (x : Fin m → Bool) (y : Fin n → Bool) :
    Fin.append (flip i x) y = flip (Fin.castAdd n i) (Fin.append x y) := by
  ext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : k = i
    · subst h; simp
    · rw [Fin.append_left, flip_ne h, flip_ne (by simpa using h), Fin.append_left]
  · rw [Fin.append_right, flip_ne (by intro h; have := congrArg Fin.val h; simp at this; omega),
      Fin.append_right]

theorem append_flip_right {m n : ℕ} (i : Fin n) (x : Fin m → Bool) (y : Fin n → Bool) :
    Fin.append x (flip i y) = flip (Fin.natAdd m i) (Fin.append x y) := by
  ext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [Fin.append_left, flip_ne (by intro h; have := congrArg Fin.val h; simp at this; omega),
      Fin.append_left]
  · by_cases h : k = i
    · subst h; simp
    · rw [Fin.append_right, flip_ne h, flip_ne (by simpa using h), Fin.append_right]

theorem connector (a r j : ℕ) (hr : r + 2 ≤ 2 ^ (j + 1))
    (X : Finset (Fin (a + 1 + r + (j + 1)) → Bool)) :
    ∃ κ : Perm (Fin (a + 1 + r + (j + 1)) → Bool),
      (∀ x ∈ κ.supportFinset, ∃ i, κ x = flip i x) ∧
      (∀ x ∈ κ.supportFinset, ∀ y ∈ κ.supportFinset, κ.SameCycle x y) ∧ X ⊆ κ.supportFinset ∧
      κ.supportFinset.card ≤ 2 ^ (j + 1) * (2 ^ (a + 1) + X.card * (r + 1)) := by
  classical
  obtain ⟨γ, g1, g2⟩ := gray a
  obtain ⟨C, c1, c2⟩ := gray j
  have godd : ∀ y, odd (γ y) = !odd y := fun y => by
    obtain ⟨i, hi⟩ := g1 y
    rw [hi, odd_flip]
  have godd' : ∀ y, odd (γ⁻¹ y) = !odd y := fun y => by
    have := godd (γ⁻¹ y)
    rw [ap_inv] at this
    rw [this, Bool.not_not]
  let e : ((Fin (a + 1) → Bool) × (Fin r → Bool)) × (Fin (j + 1) → Bool) ≃
      (Fin (a + 1 + r + (j + 1)) → Bool) :=
    ((Fin.appendEquiv (a + 1) r).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv _ _)
  have he : ∀ y x t, e ((y, x), t) = Fin.append (Fin.append y x) t := fun _ _ _ => rfl
  let X' := X.image fun v => (e.symm v).1
  let A : Finset ((Fin (a + 1) → Bool) × (Fin r → Bool)) :=
    (univ.image fun y => (y, fun _ => false)) ∪
      X'.biUnion fun u => (range (r + 1)).image fun k => (u.1, clear k u.2)
  have A0 : ∀ y, (y, fun _ => false) ∈ A := fun y =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ y))
  have A1 : ∀ u ∈ X', ∀ k ≤ r, (u.1, clear k u.2) ∈ A := fun u hu k hk =>
    mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_image_of_mem _ (mem_range.mpr (by omega))⟩)
  have cardA : A.card ≤ 2 ^ (a + 1) + X.card * (r + 1) := by
    refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) ?_)
    refine (card_biUnion_le_card_mul _ _ (r + 1) fun u _ => card_image_le.trans (by simp)).trans ?_
    exact Nat.mul_le_mul_right _ card_image_le
  let sgn : (Fin (a + 1) → Bool) × (Fin r → Bool) → Bool := fun u => xor (odd u.1) (odd u.2)
  let ngb : Fin r ⊕ Bool → (Fin (a + 1) → Bool) × (Fin r → Bool) →
      (Fin (a + 1) → Bool) × (Fin r → Bool) := fun k u => k.elim (fun i => (u.1, flip i u.2))
        fun b => (if odd u.1 = b then γ u.1 else γ⁻¹ u.1, u.2)
  have s1 : ∀ k u, sgn (ngb k u) = !sgn u := by
    rintro (i | b) ⟨y, x⟩
    · simp [sgn, ngb, odd_flip]
    · by_cases h : odd y = b <;> simp only [sgn, ngb, Sum.elim_inr, h, ite_true, ite_false, godd,
        godd'] <;> simp
  have s2 : ∀ k u, ngb k (ngb k u) = u := by
    rintro (i | b) ⟨y, x⟩
    · simp [ngb]
    · by_cases h : odd y = b
      · have h' : ¬odd (γ y) = b := by rw [godd, h]; cases b <;> simp
        simp only [ngb, Sum.elim_inr, h, h', ite_true, ite_false, inv_ap]
      · have h' : odd (γ⁻¹ y) = b := by
          rw [godd']; revert h; cases odd y <;> cases b <;> simp
        simp only [ngb, Sum.elim_inr, h, h', ite_true, ite_false, ap_inv]
  obtain ⟨pos⟩ : Nonempty ((Fin r ⊕ Bool) ↪ (Fin (j + 1) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  obtain ⟨κ, k0, k1, k2⟩ := thicken A sgn ngb s1 s2 C c2 pos pos.injective (A0 fun _ => false) (by
    intro Q h0 hQ
    have row : ∀ y, Q (y, fun _ => false) := by
      intro y
      obtain ⟨m, _, rfl⟩ := (g2 (fun _ => false) y).exists_pow_eq'
      induction m with
      | zero => exact h0
      | succ m ih =>
        have := hQ _ (A0 ((γ ^ m) fun _ => false)) (Sum.inr (odd ((γ ^ m) fun _ => false)))
        simp only [ngb, Sum.elim_inr, ite_true] at this
        rw [pow_succ', Perm.mul_apply]
        exact this (A0 _) (ih (by omega))
    intro u hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨y, _, rfl⟩ := mem_image.mp h
      exact row y
    · obtain ⟨v, hv, h⟩ := mem_biUnion.mp h
      obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      have down : ∀ m k, k + m = r → Q (v.1, clear k v.2) := by
        intro m
        induction m with
        | zero =>
          intro k hk
          rw [show k = r by omega, clear_all]
          exact row _
        | succ m ih =>
          intro k hk
          have h1 := ih (k + 1) (by omega)
          rcases clear_succ ⟨k, by omega⟩ v.2 with h2 | h2
          · simp only at h2
            rw [h2]; exact h1
          · simp only at h2
            have h3 := hQ _ (A1 v hv (k + 1) (by omega)) (Sum.inl ⟨k, by omega⟩)
            simp only [ngb, Sum.elim_inl, ← h2] at h3
            exact h3 (A1 v hv k (by omega)) h1
      exact down (r - k) k (by have := mem_range.mp hk; omega))
  -- transport
  have supp : ∀ u t, e (u, t) ∈ (e.permCongr κ).supportFinset ↔ u ∈ A := by
    intro u t
    rw [mem_supportFinset_iff, Equiv.permCongr_apply, Equiv.symm_apply_apply, e.injective.ne_iff]
    by_cases hu : u ∈ A
    · simp only [hu, iff_true]
      rcases k1 u hu t with h | h | ⟨k, _, h⟩ <;> rw [h] <;> intro h'
      · obtain ⟨i, hi⟩ := c1 t
        rw [hi] at h'
        exact flip_ne_self i t (Prod.mk.inj h').2
      · obtain ⟨i, hi⟩ := c1 (C⁻¹ t)
        rw [ap_inv] at hi
        have := (Prod.mk.inj h').2
        rw [this] at hi
        exact flip_ne_self i t hi.symm
      · have := congrArg sgn (Prod.mk.inj h').1
        rw [s1] at this
        simp at this
    · simp [hu, k0 u hu t]
  refine ⟨e.permCongr κ, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨u, t⟩, rfl⟩ := e.surjective v
    have hu := (supp u t).mp hv
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨y, x⟩ := u
    have left : ∀ i, e ((flip i y, x), t) = flip (Fin.castAdd _ (Fin.castAdd _ i)) (e ((y, x), t)) :=
      fun i => by rw [he, he, append_flip_left, append_flip_left]
    rcases k1 _ hu t with h | h | ⟨k, _, h⟩ <;> rw [h]
    · obtain ⟨i, hi⟩ := c1 t
      exact ⟨Fin.natAdd _ i, by rw [hi, he, he, append_flip_right]⟩
    · obtain ⟨i, hi⟩ := c1 (C⁻¹ t)
      rw [ap_inv] at hi
      refine ⟨Fin.natAdd _ i, ?_⟩
      rw [he, he, ← append_flip_right]
      conv_rhs => rw [hi, flip_flip]
    · rcases k with i | b
      · refine ⟨Fin.castAdd _ (Fin.natAdd _ i), ?_⟩
        simp only [ngb, Sum.elim_inl]
        rw [he, he, append_flip_right, append_flip_left]
      · by_cases hb : odd y = b
        · obtain ⟨i, hi⟩ := g1 y
          simp only [ngb, Sum.elim_inr, hb, ite_true, hi]
          exact ⟨_, left i⟩
        · obtain ⟨i, hi⟩ := g1 (γ⁻¹ y)
          rw [ap_inv] at hi
          have hi' : γ⁻¹ y = flip i y := by
            conv_rhs => rw [hi, flip_flip]
          simp only [ngb, Sum.elim_inr, hb, ite_false, hi']
          exact ⟨_, left i⟩
  · intro v hv w hw
    obtain ⟨⟨u, t⟩, rfl⟩ := e.surjective v
    obtain ⟨⟨u', t'⟩, rfl⟩ := e.surjective w
    exact sameCycle_congr e (k2 u ((supp u t).mp hv) u' ((supp u' t').mp hw) t t')
  · intro v hv
    obtain ⟨⟨u, t⟩, rfl⟩ := e.surjective v
    refine (supp u t).mpr ?_
    have hu : u ∈ X' := mem_image.mpr ⟨_, hv, by rw [Equiv.symm_apply_apply]⟩
    have := A1 u hu 0 (Nat.zero_le _)
    rwa [clear_zero] at this
  · have : (e.permCongr κ).supportFinset = (A ×ˢ univ).map e.toEmbedding := by
      ext v
      obtain ⟨⟨u, t⟩, rfl⟩ := e.surjective v
      rw [supp, mem_map_equiv, Equiv.symm_apply_apply]
      simp
    rw [this, card_map, card_product, mul_comm]
    refine Nat.mul_le_mul (by simp) cardA

end CubeCount
