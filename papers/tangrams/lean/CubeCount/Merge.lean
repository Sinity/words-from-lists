import Mathlib

/-! # Merging cycles of a permutation

Multiplying by a transposition of two points in different cycles joins the cycles. `merge_all` applies
transpositions from a family without common points until every pair of the family is joined. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

theorem inv_ap {W : Type*} (σ : Perm W) (x : W) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem ap_inv {W : Type*} (σ : Perm W) (x : W) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

variable {W : Type*} [Finite W] [DecidableEq W]

omit [Finite W] [DecidableEq W] in
theorem sameCycle_apply_self (σ : Perm W) (x : W) : σ.SameCycle x (σ x) :=
  (sameCycle_apply_right.mpr (SameCycle.refl σ x))

omit [DecidableEq W] in
theorem sameCycle_of_step {σ τ : Perm W} (h : ∀ x, τ.SameCycle x (σ x)) {x y : W}
    (hxy : σ.SameCycle x y) : τ.SameCycle x y := by
  obtain ⟨k, _, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact (ih (by omega)).trans (h _)

omit [DecidableEq W] in
theorem sameCycle_congr {W' : Type*} (e : W ≃ W') {κ : Perm W} {x y : W} (h : κ.SameCycle x y) :
    (e.permCongr κ).SameCycle (e x) (e y) := by
  obtain ⟨k, _, rfl⟩ := h.exists_pow_eq'
  clear h
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    refine (ih (by omega)).trans ?_
    have := sameCycle_apply_self (e.permCongr κ) (e ((κ ^ k) x))
    rwa [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← mul_apply, ← pow_succ'] at this

theorem merge_two {σ : Perm W} {a c : W} (h : ¬σ.SameCycle a c) :
    (∀ x y, σ.SameCycle x y → (σ * swap a c).SameCycle x y) ∧ (σ * swap a c).SameCycle a c := by
  set τ := σ * swap a c with hτ
  have ta : τ a = σ c := by simp [hτ]
  have tc : τ c = σ a := by simp [hτ]
  have tx : ∀ x, x ≠ a → x ≠ c → τ x = σ x := fun x h1 h2 => by
    simp [hτ, swap_apply_of_ne_of_ne h1 h2]
  have ex : ∃ m, 0 < m ∧ (σ ^ m) c = c :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, one_apply]⟩
  classical
  obtain ⟨hm0, hm⟩ := Nat.find_spec ex
  have hmin := fun k => Nat.find_min ex (m := k)
  set m := Nat.find ex
  have key : ∀ k, k < m → (τ ^ (k + 1)) a = (σ ^ (k + 1)) c := by
    intro k
    induction k with
    | zero => intro _; simpa using ta
    | succ k ih =>
      intro hk
      rw [pow_succ', mul_apply, ih (by omega), pow_succ' σ (k + 1), mul_apply]
      refine tx _ (fun h1 => h ?_) fun h1 => hmin (k + 1) hk ⟨by omega, h1⟩
      refine SameCycle.symm ⟨(k + 1 : ℕ), ?_⟩
      rw [zpow_natCast, h1]
  have hac : τ.SameCycle a c := by
    refine ⟨(m : ℕ), ?_⟩
    have := key (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm0, hm] at this
    rw [zpow_natCast, this]
  refine ⟨fun x y hxy => sameCycle_of_step (fun x => ?_) hxy, hac⟩
  by_cases h1 : x = a
  · rw [h1, ← tc]
    exact hac.trans (sameCycle_apply_self _ _)
  · by_cases h2 : x = c
    · rw [h2, ← ta]
      exact hac.symm.trans (sameCycle_apply_self _ _)
    · rw [← tx x h1 h2]
      exact sameCycle_apply_self _ _

/-- Apply transpositions from a family without common points until every pair is joined. -/
theorem merge_all {ι : Type*} (L : Finset ι) (a c : ι → W) (ha : Set.InjOn a L)
    (hc : Set.InjOn c L) (hac : ∀ i ∈ L, ∀ j ∈ L, a i ≠ c j) (σ : Perm W) :
    ∃ L' ⊆ L, ∃ τ : Perm W, (∀ i ∈ L', τ (a i) = σ (c i) ∧ τ (c i) = σ (a i)) ∧
      (∀ x, (∀ i ∈ L', x ≠ a i ∧ x ≠ c i) → τ x = σ x) ∧
      (∀ x y, σ.SameCycle x y → τ.SameCycle x y) ∧ ∀ i ∈ L, τ.SameCycle (a i) (c i) := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, σ, by simp, by simp, fun _ _ h => h, by simp⟩
  | insert l L hl ih =>
    obtain ⟨L', hL, τ, h1, h2, h3, h4⟩ := ih (ha.mono (by simp)) (hc.mono (by simp))
      fun i hi j hj => hac i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    by_cases h : τ.SameCycle (a l) (c l)
    · refine ⟨L', hL.trans (subset_insert _ _), τ, h1, h2, h3, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact h
      · exact h4 i hi
    · obtain ⟨m1, m2⟩ := merge_two h
      have hlL : ∀ i ∈ L', i ∈ insert l L := fun i hi => mem_insert_of_mem (hL hi)
      have hll := mem_insert_self l L
      have hne : ∀ i ∈ L', i ≠ l := fun i hi e => hl (e ▸ hL hi)
      have ta : τ (a l) = σ (a l) := h2 _ fun i hi =>
        ⟨fun e => hne i hi (ha (hlL i hi) hll e.symm), hac l hll i (hlL i hi)⟩
      have tc : τ (c l) = σ (c l) := h2 _ fun i hi =>
        ⟨(hac i (hlL i hi) l hll).symm, fun e => hne i hi (hc (hlL i hi) hll e.symm)⟩
      refine ⟨insert l L', insert_subset_insert _ hL, τ * swap (a l) (c l), fun i hi => ?_,
        fun x hx => ?_, fun x y hxy => m1 x y (h3 x y hxy), fun i hi => ?_⟩
      · rcases mem_insert.mp hi with rfl | hi
        · simp [ta, tc]
        · have e1 := swap_apply_of_ne_of_ne (a := a l) (b := c l) (x := a i)
            (fun e => hne i hi (ha (hlL i hi) hll e)) (hac i (hlL i hi) l hll)
          have e2 := swap_apply_of_ne_of_ne (a := a l) (b := c l) (x := c i)
            (hac l hll i (hlL i hi)).symm (fun e => hne i hi (hc (hlL i hi) hll e))
          rw [mul_apply, mul_apply, e1, e2]
          exact h1 i hi
      · obtain ⟨h5, h6⟩ := hx l (mem_insert_self _ _)
        rw [mul_apply, swap_apply_of_ne_of_ne h5 h6]
        exact h2 x fun i hi => hx i (mem_insert_of_mem hi)
      · rcases mem_insert.mp hi with rfl | hi
        · exact m2
        · exact m1 _ _ (h4 i hi)

end CubeCount
