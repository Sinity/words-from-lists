import Mathlib

/-! # Permutations with many marked cycles

`cov A U` is the set of permutations with support `U` all of whose cycles lie in `A`. If there are at
most `M g ^ #U` of them for every `U`, then those with many cycles in a set `R` are few. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The permutations with support `U` all of whose cycles lie in `A`. -/
def cov (A : Finset (Perm V)) (U : Finset V) : Finset (Perm V) :=
  univ.filter fun σ => σ.supportFinset = U ∧ σ.cycleFactorsFinset ⊆ A

theorem mem_cov {A : Finset (Perm V)} {U : Finset V} {σ : Perm V} :
    σ ∈ cov A U ↔ σ.supportFinset = U ∧ σ.cycleFactorsFinset ⊆ A := by simp [cov]

theorem support_remove {σ c : Perm V} (hc : c ∈ σ.cycleFactorsFinset) :
    (σ * c⁻¹).supportFinset = σ.supportFinset \ c.supportFinset := by
  have h := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have h1 : σ.supportFinset = (σ * c⁻¹).supportFinset ∪ c.supportFinset := by
    conv_lhs => rw [← inv_mul_cancel_right σ c]
    exact h.supportFinset_mul
  rw [h1, union_sdiff_cancel_right (disjoint_iff_disjoint_supportFinset.mp h)]

theorem marked_bound (A R : Finset (Perm V)) {M g : ℝ} (hM : 0 ≤ M) (hg : 0 < g)
    (h : ∀ U, ((cov A U).card : ℝ) ≤ M * g ^ U.card) (b : ℕ) : ∀ U : Finset V,
    ∑ σ ∈ cov A U, ((σ.cycleFactorsFinset ∩ R).card.choose b : ℝ) ≤
      M * ((∑ c ∈ A ∩ R, (g ^ c.supportFinset.card)⁻¹) ^ b / b.factorial) * g ^ U.card := by
  set Q := ∑ c ∈ A ∩ R, (g ^ c.supportFinset.card)⁻¹ with hQ
  induction b with
  | zero => intro U; simpa using h U
  | succ b ih =>
    intro U
    set F : Perm V → Finset (Perm V) := fun σ => σ.cycleFactorsFinset ∩ R with hF
    -- choosing the marked cycle to remove
    have h1 : (b + 1 : ℝ) * ∑ σ ∈ cov A U, ((F σ).card.choose (b + 1) : ℝ) =
        ∑ σ ∈ cov A U, ∑ c ∈ F σ, ((F (σ * c⁻¹)).card.choose b : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      have : ∀ c ∈ F σ, ((F (σ * c⁻¹)).card.choose b : ℝ) = (((F σ).card - 1).choose b : ℝ) := by
        intro c hc
        have h2 : F (σ * c⁻¹) = (F σ).erase c := by
          simp only [hF]
          rw [cycleFactorsFinset_mul_inv_mem_eq_sdiff (mem_inter.mp hc).1, ← erase_eq,
            erase_inter]
        rw [h2, card_erase_of_mem hc]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (F σ).card with h0 | h0
      · simp [h0]
      · obtain ⟨m, hm⟩ : ∃ m, (F σ).card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        rw [hm, Nat.add_sub_cancel]
        have := Nat.add_one_mul_choose_eq m b
        rw [mul_comm]
        exact_mod_cast this.symm
    have h2 : ∑ σ ∈ cov A U, ∑ c ∈ F σ, ((F (σ * c⁻¹)).card.choose b : ℝ) ≤
        ∑ c ∈ (A ∩ R).filter (fun c => c.supportFinset ⊆ U), ∑ τ ∈ cov A (U \ c.supportFinset),
          ((F τ).card.choose b : ℝ) := by
      rw [sum_sigma', sum_sigma']
      refine sum_le_sum_of_injOn (fun x => ⟨x.2, x.1 * x.2⁻¹⟩) ?_ ?_ ?_ ?_
      · rintro ⟨σ, c⟩ _ ⟨σ', c'⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [mul_right_cancel h]
      · intro y hy
        obtain ⟨⟨σ, c⟩, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨h3, h4⟩ := mem_sigma.mp hx
        obtain ⟨h5, h6⟩ := mem_inter.mp h4
        obtain ⟨h7, h8⟩ := mem_cov.mp h3
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨h8 h5, h6⟩, ?_⟩, mem_cov.mpr ⟨?_, ?_⟩⟩
        · rw [← h7]
          exact mem_cycleFactorsFinset_supportFinset_le h5
        · rw [← h7]
          exact support_remove h5
        · rw [cycleFactorsFinset_mul_inv_mem_eq_sdiff h5]
          exact sdiff_subset.trans h8
      · intro x _
        exact le_rfl
      · intro x _ _
        positivity
    have h3 : ∑ c ∈ (A ∩ R).filter (fun c => c.supportFinset ⊆ U),
        ∑ τ ∈ cov A (U \ c.supportFinset), ((F τ).card.choose b : ℝ) ≤
        ∑ c ∈ (A ∩ R).filter (fun c => c.supportFinset ⊆ U),
          M * (Q ^ b / b.factorial) * g ^ U.card * (g ^ c.supportFinset.card)⁻¹ := by
      refine sum_le_sum fun c hc => (ih _).trans_eq ?_
      have hcU := (mem_filter.mp hc).2
      have : g ^ U.card = g ^ (U \ c.supportFinset).card * g ^ c.supportFinset.card := by
        rw [← pow_add, card_sdiff_add_card_eq_card hcU]
      rw [this]
      field_simp
    have hQ0 : 0 ≤ Q := sum_nonneg fun c _ => by positivity
    have h4 : ∑ c ∈ (A ∩ R).filter (fun c => c.supportFinset ⊆ U),
          M * (Q ^ b / b.factorial) * g ^ U.card * (g ^ c.supportFinset.card)⁻¹ ≤
        M * (Q ^ b / b.factorial) * g ^ U.card * Q := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => by positivity
    have h5 := h1.le.trans (h2.trans (h3.trans h4))
    have hb : (0 : ℝ) < b + 1 := by positivity
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) hb
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Few permutations have at least `b` marked cycles. -/
theorem card_marked (A R : Finset (Perm V)) {M g : ℝ} (hM : 0 ≤ M) (hg : 0 < g)
    (h : ∀ U, ((cov A U).card : ℝ) ≤ M * g ^ U.card) (b : ℕ) (U : Finset V) :
    (#{σ ∈ cov A U | b ≤ (σ.cycleFactorsFinset ∩ R).card} : ℝ) ≤
      M * ((∑ c ∈ A ∩ R, (g ^ c.supportFinset.card)⁻¹) ^ b / b.factorial) * g ^ U.card := by
  refine le_trans ?_ (marked_bound A R hM hg h b U)
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun σ _ => ?_
  split_ifs with hb
  · exact_mod_cast Nat.choose_pos hb
  · positivity

end CubeCount

