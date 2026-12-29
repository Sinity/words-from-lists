import CubeCount.Merge
import CubeCount.Walks

/-! # Hamilton cycles in thickened connected sets

`thicken`: a connected set `A`, each of whose vertices is replaced by a copy of a cycle with more
vertices than there are colours of edges in `A`, has a Hamilton cycle. `gray`: the cube has a
Hamilton cycle. Both by `merge_all`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {U T K : Type*} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype K]
  [DecidableEq K]

theorem thicken (A : Finset U) (sgn : U → Bool) (ngb : K → U → U)
    (h1 : ∀ k u, sgn (ngb k u) = !sgn u) (h2 : ∀ k u, ngb k (ngb k u) = u) (C : Perm T)
    (hC : ∀ s t, C.SameCycle s t) (pos : K → T) (hpos : Function.Injective pos) {u₀ : U} (h0 : u₀ ∈ A)
    (conn : ∀ Q : U → Prop, Q u₀ → (∀ u ∈ A, ∀ k, ngb k u ∈ A → Q u → Q (ngb k u)) →
      ∀ u ∈ A, Q u) :
    ∃ κ : Perm (U × T), (∀ u ∉ A, ∀ t, κ (u, t) = (u, t)) ∧
      (∀ u ∈ A, ∀ t, κ (u, t) = (u, C t) ∨ κ (u, t) = (u, C⁻¹ t) ∨
        ∃ k, ngb k u ∈ A ∧ κ (u, t) = (ngb k u, t)) ∧
      ∀ u ∈ A, ∀ u' ∈ A, ∀ t t', κ.SameCycle (u, t) (u', t') := by
  classical
  -- the copies of the cycle, directed by the sign
  let B : Perm (U × T) := Equiv.prodShear (Equiv.refl U) fun u =>
    if u ∈ A then (if sgn u then C⁻¹ else C) else 1
  have B0 : ∀ u ∈ A, sgn u = false → ∀ t, B (u, t) = (u, C t) := fun u hu hs t => by
    simp [B, hu, hs]
  have B1 : ∀ u ∈ A, sgn u = true → ∀ t, B (u, t) = (u, C⁻¹ t) := fun u hu hs t => by
    simp [B, hu, hs]
  have B2 : ∀ u ∉ A, ∀ t, B (u, t) = (u, t) := fun u hu t => by simp [B, hu]
  have hB : ∀ u ∈ A, ∀ t t', B.SameCycle (u, t) (u, t') := by
    intro u hu t t'
    have step : ∀ t, B.SameCycle (u, t) (u, C t) := by
      intro t
      cases hs : sgn u
      · rw [← B0 u hu hs]; exact sameCycle_apply_self _ _
      · have := sameCycle_apply_self B (u, C t)
        rw [B1 u hu hs, inv_ap] at this
        exact this.symm
    obtain ⟨k, _, rfl⟩ := (hC t t').exists_pow_eq'
    clear * - step
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)
  let L : Finset (U × K) := univ.filter fun l => l.1 ∈ A ∧ sgn l.1 = false ∧ ngb l.2 l.1 ∈ A
  have hL : ∀ l : U × K, l ∈ L ↔ l.1 ∈ A ∧ sgn l.1 = false ∧ ngb l.2 l.1 ∈ A := fun l => by
    simp [L]
  obtain ⟨L', hL', κ, k1, k2, k3, k4⟩ := merge_all L (fun l => (l.1, pos l.2))
    (fun l => (ngb l.2 l.1, C (pos l.2)))
    (by
      rintro ⟨u, k⟩ _ ⟨u', k'⟩ _ h
      simp only [Prod.mk.injEq] at h
      rw [h.1, hpos h.2])
    (by
      rintro ⟨u, k⟩ _ ⟨u', k'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h3, h4⟩ := h
      have := hpos (C.injective h4)
      subst this
      rw [← h2 k u, h3, h2])
    (by
      rintro ⟨u, k⟩ hu ⟨u', k'⟩ hu' h
      simp only [Prod.mk.injEq] at h
      have h3 := ((hL _).mp hu).2.1
      have h4 := ((hL _).mp hu').2.1
      simp only at h3 h4
      rw [h.1, h1, h4] at h3
      simp at h3) B
  refine ⟨κ, fun u hu t => ?_, fun u hu t => ?_, ?_⟩
  · rw [k2, B2 u hu]
    intro l hl
    have := (hL _).mp (hL' hl)
    refine ⟨fun e => hu ?_, fun e => hu ?_⟩
    · rw [(Prod.mk.injEq _ _ _ _ ▸ e : u = l.1 ∧ _).1]; exact this.1
    · rw [(Prod.mk.injEq _ _ _ _ ▸ e : u = ngb l.2 l.1 ∧ _).1]; exact this.2.2
  · by_cases h : ∀ l ∈ L', (u, t) ≠ (l.1, pos l.2) ∧ (u, t) ≠ (ngb l.2 l.1, C (pos l.2))
    · rw [k2 _ h]
      cases hs : sgn u
      · exact Or.inl (B0 u hu hs t)
      · exact Or.inr (Or.inl (B1 u hu hs t))
    · push Not at h
      obtain ⟨⟨v, k⟩, hl, h⟩ := h
      obtain ⟨a1, a2, a3⟩ := (hL _).mp (hL' hl)
      obtain ⟨b1, b2⟩ := k1 _ hl
      simp only at a1 a2 a3 b1 b2 h
      refine Or.inr (Or.inr ⟨k, ?_⟩)
      by_cases h5 : (u, t) = (v, pos k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
        refine ⟨a3, ?_⟩
        rw [b1, B1 _ a3 (by rw [h1, a2]; rfl), inv_ap]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h h5)
        rw [h2]
        exact ⟨a1, by rw [b2, B0 _ a1 a2]⟩
  · have hU : ∀ u ∈ A, ∀ t t', κ.SameCycle (u, t) (u, t') := fun u hu t t' => k3 _ _ (hB u hu t t')
    have link : ∀ u ∈ A, ∀ k, ngb k u ∈ A → ∀ t t', κ.SameCycle (u, t) (ngb k u, t') := by
      intro u hu k hk t t'
      cases hs : sgn u
      · have := k4 (u, k) ((hL _).mpr ⟨hu, hs, hk⟩)
        exact ((hU u hu _ _).trans this).trans (hU _ hk _ _)
      · have := k4 (ngb k u, k) ((hL _).mpr ⟨hk, by rw [h1, hs]; rfl, by rw [h2]; exact hu⟩)
        simp only [h2] at this
        exact ((hU _ hk _ _).trans (this.trans (hU u hu _ _))).symm
    intro u hu u' hu' t t'
    have key := fun t => conn (fun v => ∀ s, κ.SameCycle (u₀, t) (v, s)) (hU u₀ h0 t)
      fun v hv k hk h s => (h s).trans (link v hv k hk s s)
    exact (key t u hu t).symm.trans (key t u' hu' t')

end

/-- A vertex has odd weight. -/
def odd {ι : Type*} [Fintype ι] (x : ι → Bool) : Bool := decide (∑ i, vec x i = 1)

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem odd_flip {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Bool) :
    odd (flip i x) = !odd x := by
  have : ∑ j, vec (flip i x) j = ∑ j, vec x j + 1 := by
    rw [vec_flip]; simp [sum_add_distrib]
  rw [odd, odd, this]
  rcases zmod2_cases (∑ j, vec x j) with h | h <;> rw [h] <;> decide

/-- **The cube has a Hamilton cycle**, here for `d ≥ 1` as a cyclic permutation. -/
theorem gray : ∀ d : ℕ, ∃ γ : Perm (Fin (d + 1) → Bool), (∀ x, ∃ i, γ x = flip i x) ∧
    ∀ x y, γ.SameCycle x y
  | 0 => by
    refine ⟨⟨flip 0, flip 0, flip_flip 0, flip_flip 0⟩, fun x => ⟨0, rfl⟩, fun x y => ?_⟩
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    by_cases h : y = x
    · rw [h]
    · have : y = flip 0 x := by
        ext i
        rw [Subsingleton.elim i 0, flip_same]
        by_contra h'
        refine h (funext fun j => ?_)
        rw [Subsingleton.elim j 0]
        cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
      rw [this]
      exact sameCycle_apply_self (⟨flip 0, flip 0, flip_flip 0, flip_flip 0⟩ : Perm _) x
  | d + 1 => by
    obtain ⟨γ, h1, h2⟩ := gray d
    obtain ⟨κ, _, k1, k2⟩ := thicken (U := Bool) (K := Unit) univ id (fun _ b => !b)
      (by simp) (by simp) γ h2 (fun _ => fun _ => false) (Function.injective_of_subsingleton _)
      (u₀ := false) (mem_univ _) (fun Q h3 h4 u _ => by
        cases u
        · exact h3
        · exact h4 false (mem_univ _) () (mem_univ _) h3)
    let e : Bool × (Fin (d + 1) → Bool) ≃ (Fin (d + 2) → Bool) := Fin.consEquiv fun _ => Bool
    have e0 : ∀ b x, e (!b, x) = flip 0 (e (b, x)) := by
      intro b x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e, Fin.consEquiv]
      · simp [e, Fin.consEquiv]
    have e1 : ∀ b x i, e (b, flip i x) = flip i.succ (e (b, x)) := by
      intro b x i
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [e, Fin.consEquiv, (Fin.succ_ne_zero i).symm]
      · by_cases h : j = i
        · subst h; simp [e, Fin.consEquiv]
        · simp [e, Fin.consEquiv, h]
    refine ⟨e.permCongr κ, fun x => ?_, fun x y => ?_⟩
    · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases k1 b (mem_univ _) x with h | h | ⟨_, _, h⟩
      · obtain ⟨i, hi⟩ := h1 x
        exact ⟨i.succ, by rw [h, hi, e1]⟩
      · obtain ⟨i, hi⟩ := h1 (γ⁻¹ x)
        rw [ap_inv] at hi
        refine ⟨i.succ, ?_⟩
        rw [h]
        conv_rhs => rw [hi]
        rw [e1, flip_flip]
      · exact ⟨0, by rw [h, e0]⟩
    · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective x
      obtain ⟨⟨c, y⟩, rfl⟩ := e.surjective y
      exact sameCycle_congr e (k2 b (mem_univ _) c (mem_univ _) x y)

end CubeCount
