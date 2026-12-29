import CubeCount.Bregman
import RegularPieces.Permanent
import RegularPieces.Assign

/-! # Schrijver's lower bound

`schrijver`: if every list has `D` entries and every value lies in `D` lists then there are at least
`(D (1 - 1/D) ^ (D-1)) ^ n` bijections choosing from the lists. It is the case of equal weights in
the entrywise permanent bound `RegularPieces.row_intact`. -/

namespace CubeCount
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem m_eq_card (h : Fintype.card ι = Fintype.card κ) (s : ι → Finset κ) :
    RegularPieces.m (fun i k => if k ∈ s i then (1 : ℝ) else 0) (fun _ => 0) (fun _ => 0) univ univ
      = (choices s).card := by
  classical
  rw [RegularPieces.m_univ h, card_eq_sum_ones, Nat.cast_sum]
  simp only [prod_ite_zero, prod_const_one, Nat.cast_one]
  rw [← sum_filter]
  refine (sum_nbij' (fun e : ι ≃ κ => (e : ι → κ))
    (fun f => if h' : Function.Injective f then
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h', h⟩)
      else Fintype.equivOfCardEq h) ?_ ?_ ?_ ?_ ?_).symm
  · intro e he
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨e.injective, fun i _ => mem_choices.mp he i⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    rw [dite_eq_left hf.1]
    exact mem_choices.mpr fun i => hf.2 i trivial
  · intro e _
    ext i
    simp [e.injective]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    simp [hf.1]
  · intros; rfl

theorem schrijver {D : ℕ} (hD : 0 < D) (h : Fintype.card ι = Fintype.card κ) (s : ι → Finset κ)
    (hrow : ∀ i, (s i).card = D) (hcol : ∀ k, #{i | k ∈ s i} = D) :
    ((D : ℝ) * (1 - 1 / D) ^ (D - 1)) ^ Fintype.card ι ≤ (choices s).card := by
  classical
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hinv : (1 : ℝ) / D ≤ 1 := by rw [div_le_one hD']; exact_mod_cast hD
  have h01 : (0 : ℝ) ≤ 1 - 1 / D := by linarith
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨R⟩⟩
  · have : Nonempty (ι ≃ κ) := ⟨Fintype.equivOfCardEq h⟩
    have : 0 < (choices s).card := card_pos.mpr ⟨this.some, mem_choices.mpr fun i => hι.elim i⟩
    simpa using this
  rw [← m_eq_card h]
  have key := RegularPieces.row_intact (p := fun i k => if k ∈ s i then 1 / (D : ℝ) else 0)
    (w := fun i k => if k ∈ s i then (1 : ℝ) else 0) h
    (fun i k => by positivity)
    (fun i => by rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, hrow, nsmul_eq_mul]; field_simp)
    (fun k => by rw [← sum_filter, sum_const, hcol, nsmul_eq_mul]; field_simp)
    (fun i k => by positivity)
    (fun i k hp => by by_cases hk : k ∈ s i <;> simp [hk] at hp ⊢) R
  refine le_trans ?_ key
  have a1 : ∀ i, ∏ k, ((if k ∈ s i then (1 : ℝ) else 0) / if k ∈ s i then 1 / (D : ℝ) else 0) ^
      (if k ∈ s i then 1 / (D : ℝ) else 0) = D := by
    intro i
    have : ∀ k, ((if k ∈ s i then (1 : ℝ) else 0) / if k ∈ s i then 1 / (D : ℝ) else 0) ^
      (if k ∈ s i then 1 / (D : ℝ) else 0) = if k ∈ s i then (D : ℝ) ^ (1 / (D : ℝ)) else 1 := by
      intro k
      by_cases hk : k ∈ s i <;> simp [hk]
    rw [prod_congr rfl fun k _ => this k, prod_ite_mem, univ_inter, prod_const, hrow,
      ← Real.rpow_natCast, ← Real.rpow_mul hD'.le]
    field_simp
    simp
  have a2 : ∀ i, ∏ k, (1 - if k ∈ s i then 1 / (D : ℝ) else 0) ^
      (1 - if k ∈ s i then 1 / (D : ℝ) else 0) = (1 - 1 / (D : ℝ)) ^ (D - 1) := by
    intro i
    have : ∀ k, (1 - if k ∈ s i then 1 / (D : ℝ) else 0) ^
      (1 - if k ∈ s i then 1 / (D : ℝ) else 0) =
        if k ∈ s i then (1 - 1 / (D : ℝ)) ^ (1 - 1 / (D : ℝ)) else 1 := by
      intro k
      by_cases hk : k ∈ s i <;> simp [hk]
    rw [prod_congr rfl fun k _ => this k, prod_ite_mem, univ_inter, prod_const, hrow,
      ← Real.rpow_natCast, ← Real.rpow_mul h01, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub hD]
    field_simp
    simp
  have hc := @card_erase_of_mem ι univ R (fun a b => Classical.propDecidable (a = b)) (mem_univ R)
  rw [prod_congr rfl fun i _ => a1 i, prod_congr rfl fun i _ => a2 i, prod_const, prod_const,
    hc, card_univ, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ h01 (by simp)) (Nat.sub_le _ _)

/-- The weaker form `(D/e) ^ n`. -/
theorem exp_le_choices {D : ℕ} (hD : 0 < D) (h : Fintype.card ι = Fintype.card κ)
    (s : ι → Finset κ) (hrow : ∀ i, (s i).card = D) (hcol : ∀ k, #{i | k ∈ s i} = D) :
    ((D : ℝ) / Real.exp 1) ^ Fintype.card ι ≤ (choices s).card := by
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (schrijver hD h s hrow hcol)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_or_lt_of_le hD with h1 | h1
  · rw [← h1]
    simp only [Nat.sub_self, pow_zero]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  · have hD1 : (0 : ℝ) < D - 1 := by
      have : (1 : ℝ) < D := by exact_mod_cast h1
      linarith
    have e1 : 1 - 1 / (D : ℝ) = (1 / ((D : ℝ) - 1) + 1)⁻¹ := by
      field_simp
      ring
    rw [e1, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    calc (1 / ((D : ℝ) - 1) + 1) ^ (D - 1) ≤ Real.exp (1 / ((D : ℝ) - 1)) ^ (D - 1) :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul, Nat.cast_sub hD]
          congr 1
          push_cast
          field_simp

end CubeCount

