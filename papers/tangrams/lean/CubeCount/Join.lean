import CubeCount.Merge

/-! # Joining two layers

Two permutations `σ`, `σ'` of `V` along edges of a graph, which agree on a set `S`, whose cycles all
meet `S`, and a Hamilton cycle of `S` give a Hamilton cycle of the prism `V × Bool` which has in layer
`false` (`true`) outside `S` exactly the edges of `σ` (`σ'`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- Reverse some cycles of a permutation. -/
def rev {W : Type*} (ρ : Perm W) (B : W → Prop) [DecidablePred B] (hB : ∀ w, B (ρ w) ↔ B w) :
    Perm W where
  toFun w := if B w then ρ⁻¹ w else ρ w
  invFun w := if B w then ρ w else ρ⁻¹ w
  left_inv w := by
    have h : B (ρ⁻¹ w) ↔ B w := by rw [← hB, ap_inv]
    by_cases hw : B w <;> simp only [hw, h, hB, ite_true, ite_false, ap_inv, inv_ap]
  right_inv w := by
    have h : B (ρ⁻¹ w) ↔ B w := by rw [← hB, ap_inv]
    by_cases hw : B w <;> simp only [hw, h, hB, ite_true, ite_false, ap_inv, inv_ap]

theorem rev_apply {W : Type*} (ρ : Perm W) (B : W → Prop) [DecidablePred B]
    (hB : ∀ w, B (ρ w) ↔ B w) (w : W) : rev ρ B hB w = if B w then ρ⁻¹ w else ρ w := rfl

theorem rev_sameCycle {W : Type*} [Finite W] {ρ : Perm W} {B : W → Prop} [DecidablePred B]
    {hB : ∀ w, B (ρ w) ↔ B w} {x y : W} (h : ρ.SameCycle x y) : (rev ρ B hB).SameCycle x y := by
  refine sameCycle_of_step (fun x => ?_) h
  by_cases hx : B x
  · have := sameCycle_apply_self (rev ρ B hB) (ρ x)
    rw [rev_apply, ite_eq_left ((hB x).mpr hx), inv_ap] at this
    exact this.symm
  · have := sameCycle_apply_self (rev ρ B hB) x
    rwa [rev_apply, ite_eq_right hx] at this

/-- Adjacency in the prism over a graph. -/
def prism {V : Type*} (Γ : SimpleGraph V) (w w' : V × Bool) : Prop :=
  (Γ.Adj w.1 w'.1 ∧ w'.2 = w.2) ∨ (w'.1 = w.1 ∧ w'.2 = !w.2)

theorem prism_symm {V : Type*} {Γ : SimpleGraph V} {w w' : V × Bool} (h : prism Γ w w') :
    prism Γ w' w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by rw [h2, Bool.not_not]⟩

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} (par : V → Bool)
  (S : Finset V) (κ σ σ' : Perm V)

/-- The map before the units are joined. -/
def baseFun (w : V × Bool) : V × Bool :=
  if w.1 ∈ S then
    if par w.1 = w.2 then (w.1, !w.2) else (κ w.1, w.2)
  else if w.2 then if σ'⁻¹ w.1 ∈ S then (w.1, false) else (σ'⁻¹ w.1, true)
  else if σ w.1 ∈ S then (w.1, true) else (σ w.1, false)

variable {par S κ σ σ'}

omit [Fintype V] [DecidableEq V] in
theorem agree_out (agree : ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s) (v : V) :
    σ v ∈ S ↔ σ' v ∈ S := by
  constructor <;> intro h
  · have := (agree _ h).2; rw [inv_ap] at this
    have h2 := ap_inv σ' (σ v); rw [← this] at h2; rwa [h2]
  · have := (agree _ h).2; rw [inv_ap] at this
    have h2 := ap_inv σ (σ' v); rw [this] at h2; rwa [h2]

omit [Fintype V] [DecidableEq V] in
theorem agree_in (agree : ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s) (v : V) :
    σ⁻¹ v ∈ S ↔ σ'⁻¹ v ∈ S := by
  constructor <;> intro h
  · have := (agree _ h).1; rw [ap_inv] at this
    have h2 := inv_ap σ' (σ⁻¹ v); rw [← this] at h2; rwa [h2]
  · have := (agree _ h).1; rw [ap_inv] at this
    have h2 := inv_ap σ (σ'⁻¹ v); rw [this] at h2; rwa [h2]

omit [Fintype V] in
theorem base_mem (hκ : ∀ s ∈ S, κ s ∈ S) (w : V × Bool) :
    (baseFun par S κ σ σ' w).1 ∈ S ↔ w.1 ∈ S := by
  unfold baseFun
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all

omit [Fintype V] in
theorem base_injective (hpar : ∀ s ∈ S, par (κ s) = !par s) (hκ : ∀ s ∈ S, κ s ∈ S)
    (agree : ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s) :
    Function.Injective (baseFun par S κ σ σ') := by
  rintro ⟨v, b⟩ ⟨v', b'⟩ h
  have hS := (base_mem (par := par) (σ := σ) (σ' := σ') hκ (v, b)).symm.trans
    ((by rw [h] : _ ↔ _).trans (base_mem (par := par) (σ := σ) (σ' := σ') hκ (v', b')))
  simp only at hS
  by_cases hv : v ∈ S
  · have hv' := hS.mp hv
    simp only [baseFun, hv, hv', ite_true] at h
    by_cases h1 : par v = b <;> by_cases h2 : par v' = b' <;>
      simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at h
    · rw [h.1, Bool.not_inj h.2]
    · obtain ⟨h3, h4⟩ := h
      have := hpar v' hv'
      rw [← h3, h1, ← Bool.not_not b, h4] at this
      exact absurd (Bool.not_inj this).symm h2
    · obtain ⟨h3, h4⟩ := h
      have := hpar v hv
      rw [h3, h2, ← Bool.not_not b', ← h4] at this
      exact absurd (Bool.not_inj this).symm h1
    · rw [κ.injective h.1, h.2]
  · have hv' := fun h => hv (hS.mpr h)
    have o := agree_out agree
    have i := agree_in agree
    have hv'' : (v' ∈ S) = False := eq_false hv'
    simp only [baseFun, hv, hv'', ite_false] at h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
      split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq, and_true, and_false,
        Bool.false_eq_true, Bool.true_eq_false] at h
    · rw [h]
    · rw [σ.injective h]
    · -- `(v, true)` from `σ v ∈ S` and `(σ'⁻¹ v', true)`
      rw [h, o, ap_inv] at h1
      exact absurd h1 hv'
    · rw [← h, ← i, inv_ap] at h2
      exact absurd h2 hv
    · rw [h, ← i, inv_ap] at h1
      exact absurd h1 hv'
    · rw [← h, o, ap_inv] at h2
      exact absurd h2 hv
    · rw [h]
    · rw [σ'⁻¹.injective h]

/-- The undirected edges of a permutation. -/
def links {W : Type*} (τ : Perm W) (w w' : W) : Prop := τ w = w' ∨ τ w' = w

/-- Going backwards along `σ` until the set `S` is met. -/
theorem back {v : V} (hv : v ∉ S) (h : ∃ s ∈ S, σ.SameCycle v s) (P : V → Prop) (h0 : P v)
    (step : ∀ u ∉ S, σ⁻¹ u ∉ S → P u → P (σ⁻¹ u)) : ∃ s ∈ S, σ s ∉ S ∧ P (σ s) := by
  classical
  have ex : ∃ k, ((σ⁻¹) ^ k) v ∈ S := by
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨k, _, hk⟩ := (sameCycle_inv.mpr h).exists_pow_eq'
    exact ⟨k, hk ▸ hs⟩
  have h1 := Nat.find_spec ex
  have hmin := fun k => Nat.find_min ex (m := k)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := by
    refine ⟨Nat.find ex - 1, ?_⟩
    have : Nat.find ex ≠ 0 := fun h => hv (by rw [h] at h1; simpa using h1)
    omega
  rw [hm] at h1 hmin
  have walk : ∀ k ≤ m, P (((σ⁻¹) ^ k) v) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h2 := hmin k (by omega)
      have h3 := hmin (k + 1) (by omega)
      rw [pow_succ', Perm.mul_apply] at h3 ⊢
      exact step _ h2 h3 (ih (by omega))
  rw [pow_succ', Perm.mul_apply] at h1
  refine ⟨_, h1, ?_, ?_⟩ <;> rw [ap_inv]
  · exact hmin m (by omega)
  · exact walk m le_rfl

/-- **Joining two layers.** -/
theorem join_pair (hpar : ∀ u v, Γ.Adj u v → par v = !par u)
    (hκ : ∀ s ∈ S, κ s ∈ S ∧ Γ.Adj s (κ s)) (hκ' : ∀ s ∈ S, ∀ t ∈ S, κ.SameCycle s t)
    (hσ : ∀ v, Γ.Adj v (σ v)) (hσ' : ∀ v, Γ.Adj v (σ' v))
    (mσ : ∀ v, ∃ s ∈ S, σ.SameCycle v s) (mσ' : ∀ v, ∃ s ∈ S, σ'.SameCycle v s)
    (agree : ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s) :
    ∃ τ : Perm (V × Bool), (∀ w, prism Γ w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧
      (∀ v ∉ S, ∀ u ∉ S, links τ (v, false) (u, false) ↔ links σ v u) ∧
      (∀ v ∉ S, ∀ u ∉ S, links τ (v, true) (u, true) ↔ links σ' v u) ∧
      ∀ v b, links τ (v, b) (v, !b) → v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S := by
  classical
  have o := agree_out agree
  have i := agree_in agree
  let ρ : Perm (V × Bool) := Equiv.ofBijective (baseFun par S κ σ σ')
    (Finite.injective_iff_bijective.mp (base_injective (fun s hs => hpar _ _ (hκ s hs).2)
      (fun s hs => (hκ s hs).1) agree))
  -- the values of `ρ`
  have r1 : ∀ s ∈ S, ρ (s, par s) = (s, !par s) := fun s hs => by simp [ρ, baseFun, hs]
  have r2 : ∀ s ∈ S, ρ (s, !par s) = (κ s, !par s) := fun s hs => by simp [ρ, baseFun, hs]
  have r3 : ∀ v ∉ S, σ v ∈ S → ρ (v, false) = (v, true) := fun v h h' => by
    simp [ρ, baseFun, h, h']
  have r4 : ∀ v ∉ S, σ v ∉ S → ρ (v, false) = (σ v, false) := fun v h h' => by
    simp [ρ, baseFun, h, h']
  have r5 : ∀ v ∉ S, σ'⁻¹ v ∈ S → ρ (v, true) = (v, false) := fun v h h' => by
    simp only [ρ, Equiv.ofBijective_apply, baseFun, h, h', ite_true, ite_false]
  have r6 : ∀ v ∉ S, σ'⁻¹ v ∉ S → ρ (v, true) = (σ'⁻¹ v, true) := fun v h h' => by
    simp only [ρ, Equiv.ofBijective_apply, baseFun, h, h', ite_true, ite_false]
  have rS : ∀ w, (ρ w).1 ∈ S ↔ w.1 ∈ S := base_mem fun s hs => (hκ s hs).1
  have rstep : ∀ w, prism Γ w (ρ w) := by
    rintro ⟨v, b⟩
    by_cases hv : v ∈ S
    · by_cases hb : par v = b
      · subst hb; rw [r1 v hv]; exact Or.inr ⟨rfl, rfl⟩
      · have hb : b = !par v := by revert hb; cases b <;> cases par v <;> simp
        subst hb; rw [r2 v hv]; exact Or.inl ⟨(hκ v hv).2, rfl⟩
    · cases b
      · by_cases h : σ v ∈ S
        · rw [r3 v hv h]; exact Or.inr ⟨rfl, rfl⟩
        · rw [r4 v hv h]; exact Or.inl ⟨hσ v, rfl⟩
      · by_cases h : σ'⁻¹ v ∈ S
        · rw [r5 v hv h]; exact Or.inr ⟨rfl, rfl⟩
        · rw [r6 v hv h]
          refine Or.inl ⟨?_, rfl⟩
          have := hσ' (σ'⁻¹ v)
          rw [ap_inv] at this
          exact this.symm
  -- the vertices over `S` form one cycle
  have rung : ∀ s ∈ S, ∀ b b', ρ.SameCycle (s, b) (s, b') := by
    intro s hs
    have h := sameCycle_apply_self ρ (s, par s)
    rw [r1 s hs] at h
    intro b b'
    revert h
    cases par s <;> cases b <;> cases b' <;> intro h <;>
      first | exact SameCycle.refl _ _ | exact h | exact h.symm
  have ring : ∀ s ∈ S, ∀ t ∈ S, ∀ b b', ρ.SameCycle (s, b) (t, b') := by
    intro s hs t ht b b'
    obtain ⟨k, _, rfl⟩ := (hκ' s hs t ht).exists_pow_eq'
    clear ht
    have : (κ ^ k) s ∈ S ∧ ∀ b b', ρ.SameCycle (s, b) ((κ ^ k) s, b') := by
      induction k with
      | zero => exact ⟨hs, rung s hs⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih (by omega)
        rw [pow_succ', Perm.mul_apply]
        refine ⟨(hκ _ h1).1, fun b b' => ?_⟩
        have := sameCycle_apply_self ρ ((κ ^ k) s, !par ((κ ^ k) s))
        rw [r2 _ h1] at this
        exact (h2 _ _).trans (this.trans (rung _ (hκ _ h1).1 _ _))
    exact this.2 b b'
  -- every other cycle goes down a rung next to `S`
  have side : ∀ s ∈ S, σ s ∉ S → ρ (σ s, true) = (σ s, false) := fun s hs h =>
    r5 _ h (by rw [← i, inv_ap]; exact hs)
  have down : ∀ v ∉ S, ∀ b, ∃ s ∈ S, σ s ∉ S ∧ ρ.SameCycle (v, b) (σ s, false) := by
    intro v hv b
    cases b
    · refine back hv (mσ v) (fun u => ρ.SameCycle (v, false) (u, false)) (SameCycle.refl _ _) ?_
      intro u hu hu' h
      have := sameCycle_apply_self ρ (σ⁻¹ u, false)
      rw [r4 _ hu' (by rwa [ap_inv]), ap_inv] at this
      exact h.trans this.symm
    · obtain ⟨s, hs, h1, h2⟩ := back hv (mσ' v) (fun u => ρ.SameCycle (v, true) (u, true))
        (SameCycle.refl _ _) fun u hu hu' h => by
          have := sameCycle_apply_self ρ (u, true)
          rw [r6 _ hu hu'] at this
          exact h.trans this
      rw [← (agree s hs).1] at h1 h2
      have := sameCycle_apply_self ρ (σ s, true)
      rw [side s hs h1] at this
      exact ⟨s, hs, h1, h2.trans this⟩
  -- the cycles that have to be reversed
  let Bad : V × Bool → Prop := fun w => w.1 ∉ S ∧ ∀ s ∈ S, σ s ∉ S → par s = false →
    ¬ρ.SameCycle w (σ s, false)
  have badρ : ∀ w, Bad (ρ w) ↔ Bad w := fun w => by simp only [Bad, rS, sameCycle_apply_left]
  let ρ' := rev ρ Bad badρ
  have p1 : ∀ w, Bad w → ρ' w = ρ⁻¹ w := fun w h => by simp only [ρ', rev_apply, h, ite_true]
  have p2 : ∀ w, ¬Bad w → ρ' w = ρ w := fun w h => by simp only [ρ', rev_apply, h, ite_false]
  let L := S.filter fun s => σ s ∉ S ∧ (par s = false ∨ Bad (σ s, false))
  have hL : ∀ s ∈ L, s ∈ S ∧ σ s ∉ S ∧ (par s = false ∨ Bad (σ s, false)) := fun s hs => by
    simpa [L] using hs
  have q1 : ∀ s ∈ S, ρ' (s, par s) = (s, !par s) := fun s hs => by
    rw [p2 _ fun h => h.1 hs, r1 s hs]
  have q2 : ∀ s ∈ L, ρ' (σ s, !par s) = (σ s, par s) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hL s hs
    have h4 := side s h1 h2
    cases hp : par s
    · rw [p2, Bool.not_false, h4]
      intro h
      refine h.2 s h1 h2 hp ?_
      have := sameCycle_apply_self ρ (σ s, true)
      rwa [h4] at this
    · rw [hp] at h3
      rw [p1 _ (by simpa using h3), Bool.not_true, ← h4, inv_ap]
  obtain ⟨L', hL', τ, t1, t2, t3, t4⟩ := merge_all L (fun s => (s, par s)) (fun s => (σ s, !par s))
    (fun s _ s' _ h => (Prod.mk.inj h).1) (fun s _ s' _ h => σ.injective (Prod.mk.inj h).1)
    (fun s hs s' hs' h => (hL s' hs').2.1 ((Prod.mk.inj h).1 ▸ (hL s hs).1)) ρ'
  -- arcs outside `S` are not changed
  have D : ∀ w w', w.1 ∉ S → w'.1 ∉ S → τ w = w' → ρ' w = w' := by
    intro w w' h1 h2 h
    rw [← h, t2]
    intro s hs
    have hs' := hL s (hL' hs)
    refine ⟨fun e => h1 (e ▸ hs'.1), fun e => h2 ?_⟩
    have := (t1 s hs).2
    rw [← e, h, q1 s hs'.1] at this
    rw [this]
    exact hs'.1
  have D1 : ∀ w w', ρ' w = w' → links ρ w w' := by
    intro w w' h
    by_cases hw : Bad w
    · rw [p1 w hw] at h
      exact Or.inr (by rw [← h, ap_inv])
    · rw [p2 w hw] at h
      exact Or.inl h
  have E1 : ∀ w w', w.1 ∉ S → w'.1 ∉ S → links τ w w' → links ρ w w' := by
    intro w w' h1 h2 h
    rcases h with h | h
    · exact D1 _ _ (D _ _ h1 h2 h)
    · exact (D1 _ _ (D _ _ h2 h1 h)).symm
  have E2 : ∀ w w', w.1 ∉ S → w'.1 ∉ S → w.2 = w'.2 → ρ' w = w' → τ w = w' := by
    intro w w' h1 h2 h3 h
    rw [t2, h]
    intro s hs
    have hs' := hL s (hL' hs)
    refine ⟨fun e => h1 (e ▸ hs'.1), fun e => ?_⟩
    rw [e, q2 s (hL' hs)] at h
    rw [e, ← h] at h3
    simp at h3
  have E3 : ∀ w w', w.1 ∉ S → w'.1 ∉ S → w.2 = w'.2 → ρ w = w' → links τ w w' := by
    intro w w' h1 h2 h3 h
    by_cases hw : Bad w
    · refine Or.inr (E2 _ _ h2 h1 h3.symm ?_)
      rw [p1 _ (by rw [← h]; exact (badρ w).mpr hw), ← h, inv_ap]
    · exact Or.inl (E2 _ _ h1 h2 h3 (by rw [p2 w hw, h]))
  have v0 : ∀ v ∉ S, ∀ u ∉ S, ρ (v, false) = (u, false) ↔ σ v = u := by
    intro v hv u hu
    by_cases h : σ v ∈ S
    · rw [r3 v hv h]
      simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, false_iff]
      exact fun e => hu (e ▸ h)
    · rw [r4 v hv h]; simp
  have v1 : ∀ v ∉ S, ∀ u ∉ S, ρ (v, true) = (u, true) ↔ σ' u = v := by
    intro v hv u hu
    by_cases h : σ'⁻¹ v ∈ S
    · rw [r5 v hv h]
      simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, false_iff]
      exact fun e => hu (by rw [← e, inv_ap] at h; exact h)
    · rw [r6 v hv h]
      simp only [Prod.mk.injEq, and_true]
      exact ⟨fun e => by rw [← e, ap_inv], fun e => by rw [← e, inv_ap]⟩
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · -- every step is an edge
    have hρ' : ∀ w, prism Γ w (ρ' w) := by
      intro w
      rcases D1 w _ rfl with h | h
      · rw [← h]; exact rstep w
      · have := rstep (ρ' w)
        rw [h] at this
        exact prism_symm this
    intro w
    by_cases h : ∀ s ∈ L', w ≠ (s, par s) ∧ w ≠ (σ s, !par s)
    · rw [t2 w h]; exact hρ' w
    · push Not at h
      obtain ⟨s, hs, h⟩ := h
      have hs' := hL s (hL' hs)
      by_cases h5 : w = (s, par s)
      · rw [h5, (t1 s hs).1, q2 s (hL' hs)]
        exact Or.inl ⟨hσ s, rfl⟩
      · rw [h h5, (t1 s hs).2, q1 s hs'.1]
        exact Or.inl ⟨(hσ s).symm, rfl⟩
  · -- one cycle
    have t3' : ∀ w w', ρ.SameCycle w w' → τ.SameCycle w w' := fun w w' h =>
      t3 _ _ (rev_sameCycle h)
    have out : ∀ v ∉ S, ∀ b, ∃ s ∈ S, τ.SameCycle (v, b) (s, par s) := by
      intro v hv b
      by_cases hb : Bad (v, b)
      · obtain ⟨s, hs, h1, h2⟩ := down v hv b
        have h3 : par s = true := by
          cases h : par s
          · exact absurd h2 (hb.2 s hs h1 h)
          · rfl
        have h4 : s ∈ L := mem_filter.mpr ⟨hs, h1, Or.inr ⟨h1, fun s' a1 a2 a3 a4 =>
          hb.2 s' a1 a2 a3 (h2.trans a4)⟩⟩
        have h5 := t4 s h4
        simp only [h3, Bool.not_true] at h5
        exact ⟨s, hs, by rw [h3]; exact (t3' _ _ h2).trans h5.symm⟩
      · have : ∃ s ∈ S, σ s ∉ S ∧ par s = false ∧ ρ.SameCycle (v, b) (σ s, false) := by
          by_contra hn
          push Not at hn
          exact hb ⟨hv, hn⟩
        obtain ⟨s, hs, h1, h2, h3⟩ := this
        have h4 : s ∈ L := mem_filter.mpr ⟨hs, h1, Or.inl h2⟩
        have h5 := t4 s h4
        simp only [h2, Bool.not_false] at h5
        have h6 := sameCycle_apply_self ρ (σ s, true)
        rw [side s hs h1] at h6
        exact ⟨s, hs, by rw [h2]; exact (t3' _ _ (h3.trans h6.symm)).trans h5.symm⟩
    have out' : ∀ w, ∃ s ∈ S, τ.SameCycle w (s, par s) := by
      rintro ⟨v, b⟩
      by_cases hv : v ∈ S
      · exact ⟨v, hv, t3' _ _ (rung v hv _ _)⟩
      · exact out v hv b
    intro w w'
    obtain ⟨s, hs, h⟩ := out' w
    obtain ⟨s', hs', h'⟩ := out' w'
    exact h.trans ((t3' _ _ (ring s hs s' hs' _ _)).trans h'.symm)
  · intro v hv u hu
    constructor
    · intro h
      rcases E1 _ _ hv hu h with h | h
      · exact Or.inl ((v0 v hv u hu).mp h)
      · exact Or.inr ((v0 u hu v hv).mp h)
    · rintro (h | h)
      · exact E3 _ _ hv hu rfl ((v0 v hv u hu).mpr h)
      · exact Or.symm (E3 (u, false) (v, false) hu hv rfl ((v0 u hu v hv).mpr h))
  · intro v hv u hu
    constructor
    · intro h
      rcases E1 _ _ hv hu h with h | h
      · exact Or.inr ((v1 v hv u hu).mp h)
      · exact Or.inl ((v1 u hu v hv).mp h)
    · rintro (h | h)
      · exact Or.symm (E3 (u, true) (v, true) hu hv rfl ((v1 u hu v hv).mpr h))
      · exact E3 _ _ hv hu rfl ((v1 v hv u hu).mpr h)
  · intro v b h
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      have key : ∀ b, ρ (v, b) = (v, !b) → σ v ∈ S ∨ σ⁻¹ v ∈ S := by
        intro b h
        cases b
        · left
          by_contra h'
          rw [r4 v hv h'] at h
          simp at h
        · right
          by_contra h'
          rw [i] at h'
          rw [r6 v hv h'] at h
          simp at h
      rcases E1 _ _ hv hv h with h | h
      · exact key b h
      · exact key (!b) (by rw [h, Bool.not_not])

/-- The edges outside `S` and the values next to `S` determine the permutation. -/
theorem links_injective (mσ : ∀ v, ∃ s ∈ S, σ.SameCycle v s)
    (agree : ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s)
    (h : ∀ v ∉ S, ∀ u ∉ S, links σ v u ↔ links σ' v u) : σ = σ' := by
  have o := agree_out agree
  have walk : ∀ s ∈ S, ∀ k : ℕ, (σ ^ k) s = (σ' ^ k) s ∧
      (σ⁻¹ ((σ ^ k) s) = σ'⁻¹ ((σ ^ k) s)) := by
    intro s hs k
    induction k with
    | zero => simpa using (agree s hs).2
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      set x := (σ ^ k) s with hx
      have key : σ x = σ' x := by
        by_cases h3 : x ∈ S
        · exact (agree x h3).1
        · by_cases h4 : σ x ∈ S
          · have := (agree _ h4).2
            rw [inv_ap] at this
            conv_rhs => rw [this, ap_inv]
          · have h4' : σ' x ∉ S := fun e => h4 ((o x).mpr e)
            rcases (h x h3 _ h4).mp (Or.inl rfl) with h5 | h5
            · exact h5.symm
            · rcases (h x h3 _ h4').mpr (Or.inl rfl) with h6 | h6
              · exact h6
              · -- both are the previous vertex
                have a1 : σ x = σ'⁻¹ x := by conv_rhs => rw [← h5, inv_ap]
                have a2 : σ' x = σ⁻¹ x := by conv_rhs => rw [← h6, inv_ap]
                rw [a1, a2, h2]
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← h1, ← hx]
      refine ⟨key, ?_⟩
      rw [inv_ap, key, inv_ap]
  ext x
  obtain ⟨s, hs, h1⟩ := mσ x
  obtain ⟨k, _, rfl⟩ := h1.symm.exists_pow_eq'
  have a := (walk s hs (k + 1)).1
  have b := (walk s hs k).1
  rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← b] at a
  exact a

/-- The set of edges of a permutation. -/
def edges {W : Type*} [Fintype W] [DecidableEq W] (τ : Perm W) : Finset (Sym2 W) :=
  univ.image fun w => s(w, τ w)

theorem mem_edges {W : Type*} [Fintype W] [DecidableEq W] {τ : Perm W} {w w' : W} :
    s(w, w') ∈ edges τ ↔ links τ w w' := by
  simp only [edges, mem_image, mem_univ, true_and, Sym2.eq_iff, links]
  constructor
  · rintro ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact ⟨w, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨w', Or.inr ⟨rfl, h⟩⟩

/-- **Counting by joining.** A family of covers with the same values on `S` and only cycles that
meet `S` gives at least the square of its size of Hamilton cycles of the prism. -/
theorem join_count (hpar : ∀ u v, Γ.Adj u v → par v = !par u)
    (hκ : ∀ s ∈ S, κ s ∈ S ∧ Γ.Adj s (κ s)) (hκ' : ∀ s ∈ S, ∀ t ∈ S, κ.SameCycle s t)
    (F : Finset (Perm V)) (h1 : ∀ σ ∈ F, ∀ v, Γ.Adj v (σ v))
    (h2 : ∀ σ ∈ F, ∀ v, ∃ s ∈ S, σ.SameCycle v s)
    (h3 : ∀ σ ∈ F, ∀ σ' ∈ F, ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s) :
    F.card ^ 2 ≤ {E : Finset (Sym2 (V × Bool)) | ∃ τ : Perm (V × Bool),
      (∀ w, prism Γ w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧ edges τ = E}.ncard := by
  have ex : ∀ q ∈ F ×ˢ F, ∃ E, (∃ τ : Perm (V × Bool), (∀ w, prism Γ w (τ w)) ∧
      (∀ w w', τ.SameCycle w w') ∧ edges τ = E) ∧
      (∀ v ∉ S, ∀ u ∉ S, s((v, false), (u, false)) ∈ E ↔ links q.1 v u) ∧
      ∀ v ∉ S, ∀ u ∉ S, s((v, true), (u, true)) ∈ E ↔ links q.2 v u := by
    intro q hq
    obtain ⟨a, b⟩ := mem_product.mp hq
    obtain ⟨τ, t1, t2, t3, t4, _⟩ := join_pair hpar hκ hκ' (h1 _ a) (h1 _ b) (h2 _ a) (h2 _ b)
      (h3 _ a _ b)
    exact ⟨edges τ, ⟨τ, t1, t2, rfl⟩, fun v hv u hu => mem_edges.trans (t3 v hv u hu),
      fun v hv u hu => mem_edges.trans (t4 v hv u hu)⟩
  choose! J j1 j2 j3 using ex
  rw [sq, ← card_product, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn J (fun q hq => j1 q hq) ?_ (Set.toFinite _)
  intro q hq q' hq' h
  obtain ⟨a, b⟩ := mem_product.mp hq
  obtain ⟨a', b'⟩ := mem_product.mp hq'
  refine Prod.ext ?_ ?_
  · refine links_injective (h2 _ a) (h3 _ a _ a') fun v hv u hu => ?_
    rw [← j2 q hq v hv u hu, ← j2 q' hq' v hv u hu, h]
  · refine links_injective (h2 _ b) (h3 _ b _ b') fun v hv u hu => ?_
    rw [← j3 q hq v hv u hu, ← j3 q' hq' v hv u hu, h]

end
end CubeCount
