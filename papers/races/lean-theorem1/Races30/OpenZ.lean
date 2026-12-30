import Races30.ZLaps

/-! The opening `Z` for every odd length at least nine. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap)

variable {k s : ℕ} {C : ℕ → ℤ}

/-- Majorant for the loss of `Z` at shift `j ≥ 4`, except the last shift. -/
noncomputable def zg (k j : ℕ) : ℝ :=
  if j = 4 then 6 * wt k 4 else if j = 5 then 60 * wt k 5 else if j = 6 then 20 * wt k 6 else
    if j = 7 then 280 * wt k 7 else ((j + 1) * j.choose (j / 2) : ℕ) * wt k j

lemma zg_nonneg (k j : ℕ) : 0 ≤ zg k j := by
  have h4 := (wt_pos k 4).le; have h5 := (wt_pos k 5).le; have h6 := (wt_pos k 6).le
  have h7 := (wt_pos k 7).le; have hj := (wt_pos k j).le
  unfold zg; split_ifs <;> positivity

lemma choose_half (j : ℕ) : (j + 1).choose ((j + 1) / 2) ≤ 2 * j.choose (j / 2) := by
  cases h : (j + 1) / 2 with
  | zero => have := Nat.choose_pos (Nat.div_le_self j 2); simp; omega
  | succ r =>
    rw [Nat.choose_succ_succ]
    have a := Nat.choose_le_middle r j
    have b := Nat.choose_le_middle (r + 1) j
    simp only [Nat.succ_eq_add_one]; omega

lemma zg_tail (hk : 9 ≤ k) : ∑ j ∈ Finset.Ico 4 k, zg k j ≤
    6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 := by
  have k9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  let t : ℕ → ℝ := fun j => ((j + 1) * j.choose (j / 2) : ℕ) * wt k j
  have g := geom_tail t (1 / 4) 8 (fun j => mul_nonneg (by positivity) (wt_pos k j).le)
    (fun j hj => by
      have j8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
      have w := wt_pos k (j + 1)
      have c : ((j + 1).choose ((j + 1) / 2) : ℝ) ≤ 2 * j.choose (j / 2) := by exact_mod_cast choose_half j
      have c0 : (0 : ℝ) ≤ j.choose (j / 2) := by positivity
      simp only [t]
      rw [wt_succ k j]
      push_cast
      have h : ((j : ℝ) + 1 + 1) * 2 ≤ 1 / 4 * ((j + 1) * (k + j + 1)) := by nlinarith
      calc ((j : ℝ) + 1 + 1) * ((j + 1).choose ((j + 1) / 2) : ℝ) * wt k (j + 1)
          ≤ ((j : ℝ) + 1 + 1) * (2 * j.choose (j / 2)) * wt k (j + 1) := by gcongr
        _ = ((j : ℝ) + 1 + 1) * 2 * (j.choose (j / 2) * wt k (j + 1)) := by ring
        _ ≤ 1 / 4 * ((j + 1) * (k + j + 1)) * (j.choose (j / 2) * wt k (j + 1)) := by gcongr
        _ = _ := by ring) (by norm_num) k
  have t8 : t 8 = 630 * wt k 8 := by
    have : Nat.choose 8 4 = 70 := by decide
    simp only [t, Nat.reduceDiv, this]; norm_num
  rw [t8] at g
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have e : ∑ j ∈ Finset.Ico (4 + 1 + 1 + 1 + 1) k, zg k j = ∑ j ∈ Finset.Ico 8 k, t j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).1
    simp only [zg, t, show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega, ite_false]
  rw [e]
  have z4 : zg k 4 = 6 * wt k 4 := by simp [zg]
  have z5 : zg k (4 + 1) = 60 * wt k 5 := by simp [zg]
  have z6 : zg k (4 + 1 + 1) = 20 * wt k 6 := by simp [zg]
  have z7 : zg k (4 + 1 + 1 + 1) = 280 * wt k 7 := by simp [zg]
  rw [z4, z5, z6, z7]
  linarith

/-- Numbers for odd lengths at least nine. -/
lemma z_numbers (hk : 9 ≤ k) :
    6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 + hw k (k - 2) + 4 * hw k (k - 1) +
      6 * (1 / (k ! : ℝ)) ≤ 49 / 50 * wt k 3 ∧ wt k 1 ≤ 1 / 10 ∧ wt k 1 * wt k 1 = (1 + wt k 1) * wt k 2 ∧
    wt k 2 ≤ 1 / 11 * wt k 1 ∧ wt k 3 ≤ 1 / 12 * wt k 2 := by
  have k9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have p := fun j => wt_pos k j
  have w0 := wt_succ k 0
  have w1 := wt_succ k 1
  have w2 := wt_succ k 2
  have w3 := wt_succ k 3
  have w4 := wt_succ k 4
  have w5 := wt_succ k 5
  have w6 := wt_succ k 6
  have w7 := wt_succ k 7
  rw [wt_zero] at w0
  push_cast at w0 w1 w2 w3 w4 w5 w6 w7
  have p1 := p 1; have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6
  have p7 := p 7; have p8 := p 8
  have a1 : wt k 1 ≤ 1 / 10 := by nlinarith
  have a2 : wt k 2 ≤ 1 / 11 * wt k 1 := by nlinarith
  have a3 : wt k 3 ≤ 1 / 12 * wt k 2 := by nlinarith
  have a4 : wt k 4 ≤ 1 / 13 * wt k 3 := by nlinarith
  have a5 : wt k 5 ≤ 1 / 14 * wt k 4 := by nlinarith
  have a6 : wt k 6 ≤ 1 / 15 * wt k 5 := by nlinarith
  have a7 : wt k 7 ≤ 1 / 16 * wt k 6 := by nlinarith
  have a8 : wt k 8 ≤ 1 / 17 * wt k 7 := by nlinarith
  have c7 : (2 * 7).choose 7 = 3432 := by decide
  have c8 : (2 * 8).choose 8 = 12870 := by decide
  have h7 : hw k 7 = 3432 * wt k 7 := by unfold hw; rw [c7]; norm_num
  have h8 : hw k 8 = 12870 * wt k 8 := by unfold hw; rw [c8]; norm_num
  have g7 := hw_anti (k := k) (m := 7) (j := k - 2) (by omega) (by omega)
  have g8 := hw_anti (k := k) (m := 8) (j := k - 1) (by omega) (by omega)
  have F : 6 * (1 / (k ! : ℝ)) ≤ 22 / 1000 * wt k 3 := by
    have f : 6000 * ((k + 1) * (k + 2) * (k + 3)) ≤ 22 * k ! := by
      clear * - hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        rw [Nat.factorial_succ]
        have h : n + 4 ≤ (n + 1) * (n + 1) := by nlinarith
        calc 6000 * ((n + 1 + 1) * (n + 1 + 2) * (n + 1 + 3)) = 6000 * ((n + 2) * (n + 3)) * (n + 4) := by ring
          _ ≤ 6000 * ((n + 2) * (n + 3)) * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left _ h
          _ = (n + 1) * (6000 * ((n + 1) * (n + 2) * (n + 3))) := by ring
          _ ≤ (n + 1) * (22 * n !) := Nat.mul_le_mul_left _ ih
          _ = _ := by ring
    have e3 : wt k 3 = 1 / ((k + 1) * (k + 2) * (k + 3)) := by
      have : wt k 3 * ((k + 1) * (k + 2) * (k + 3)) = 1 := by rw [w1, w2] at w0; linarith
      field_simp; linarith
    rw [e3, mul_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (6000 * ((k + 1) * (k + 2) * (k + 3)) : ℝ) ≤ 22 * k ! := by exact_mod_cast f
    linarith
  exact ⟨by rw [h7] at g7; rw [h8] at g8; linarith, a1, by nlinarith, a2, a3⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- The loss of `Z` at shifts from four on, in the race against some `C(b)`. -/
lemma z_far (hk : k % 2 = 1) (h9 : 9 ≤ k) (pre : overlap C (zW k) k 1) :
    ∑ j ∈ Finset.Ico 4 k, k ! * (law μ).real (near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) j) ≤
      6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 + 2 * hw k (k - 1) := by
  have T : ∀ j, 4 ≤ j → j + 1 < k →
      k ! * (law μ).real (near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) j) ≤ zg k j := by
    intro j j4 jk
    have n := near_le μ (k := k) (s := j) (a := zW k) (b := C) (v := zW k)
    have w := wt_pos k j
    refine n.trans ?_
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [ov_zero μ (z_pred_even hk pre (j := 2 * i) (by omega) (by omega) jk), add_zero]
      refine (z_self μ hk (i := i) (by omega) (by omega)).trans ?_
      by_cases h2 : i = 2
      · subst h2
        have : Nat.choose 4 2 = 6 := by decide
        simp [zg, this]
      by_cases h3 : i = 3
      · subst h3
        have : Nat.choose 6 3 = 20 := by decide
        simp [zg, this]
      simp only [zg, show 2 * i ≠ 4 by omega, show 2 * i ≠ 5 by omega, show 2 * i ≠ 6 by omega,
        show 2 * i ≠ 7 by omega, ite_false, show 2 * i / 2 = i by omega]
      gcongr
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [ov_zero μ (z_self_odd hk (j := 2 * i + 1) (by omega) jk), zero_add]
      refine (z_pred μ hk pre (i := i) (by omega)).trans ?_
      by_cases h2 : i = 2
      · subst h2
        have : Nat.choose 5 2 = 10 := by decide
        simp [zg, this]
      by_cases h3 : i = 3
      · subst h3
        have : Nat.choose 7 3 = 35 := by decide
        simp [zg, this]
      simp only [zg, show 2 * i + 1 ≠ 4 by omega, show 2 * i + 1 ≠ 5 by omega, show 2 * i + 1 ≠ 6 by omega,
        show 2 * i + 1 ≠ 7 by omega, ite_false, show (2 * i + 1) / 2 = i by omega]
      rw [show (2 * i + 1).choose i * (2 * i + 2) = (2 * i + 1 + 1) * (2 * i + 1).choose i by ring]
  have t := zg_tail h9
  have e : Finset.Ico 4 k = Finset.Ico 4 (k - 1 + 1) := by congr 1; omega
  rw [e, Finset.sum_Ico_succ_top (by omega)] at t ⊢
  have s := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico 4 (k - 1)) =>
    T j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
  have n := near_le μ (k := k) (s := k - 1) (a := zW k) (b := C) (v := zW k)
  have b1 : ov μ k (k - 1) (zW k) (zW k) ≤ hw k (k - 1) := ov_le μ (by omega)
  have b2 : ov μ k (k - 1) C (zW k) ≤ hw k (k - 1) := ov_le μ (by omega)
  have g0 := zg_nonneg k (k - 1)
  linarith

/-- Section 6 for `Z`: the reply `C(m+2)` beats every other reply. -/
theorem openZ (hk : k % 2 = 1) (h9 : 9 ≤ k) (hC : Ranks k C) (ca : ∃ i < k, C i ≠ zW k i)
    (cb : ∃ i < k, C i ≠ zB k i) :
    score μ k (up (zW k)) (up (zB k)) (up (zW k)) * score μ k (up (zW k)) (up C) (up C) <
      score μ k (up (zW k)) (up (zB k)) (up (zB k)) * score μ k (up (zW k)) (up C) (up (zW k)) := by
  have k0 : 0 < k := by omega
  have hA := ranks_zW hk
  have hB := ranks_zB hk (by omega)
  have abne : ¬ Same k (up (zW k)) (up (zB k)) := fun h => by
    have := hA.eq_of_same hB h 0 k0
    simp only [zW, zB] at this; split_ifs at this <;> omega
  have acne : ¬ Same k (up (zW k)) (up C) := fun h => by
    obtain ⟨i, hi, n⟩ := ca; exact n (hA.eq_of_same hC h i hi).symm
  have n1 := z_near1 μ hk (by omega : 7 ≤ k)
  have n2 := z_near2 μ hk (by omega : 7 ≤ k)
  have n3 := z_near3 μ hk (by omega : 7 ≤ k)
  have lo1 := (loss_tail μ (by omega) (z_loss1 hk (by omega)) (z_loss2 hk (by omega))).trans
    (score_lower μ k0 hA.injOn hB.injOn (b := up (zB k)))
  have up2 := score_upper μ k0 hA.injOn hC.injOn (v := up C) hC.injOn acne (t := 0) (by omega)
  simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_div,
    add_zero, sub_zero] at up2
  have lo2 := score_lower μ k0 hA.injOn hA.injOn (b := up C)
  obtain ⟨num, a1, sq, a2, a3⟩ := z_numbers h9
  have p1 := wt_pos k 1; have p2 := wt_pos k 2; have p3 := wt_pos k 3
  have q4 := (wt_pos k 4).le; have q5 := (wt_pos k 5).le; have q6 := (wt_pos k 6).le
  have q7 := (wt_pos k 7).le; have q8 := (wt_pos k 8).le
  have h6 := hw_nonneg k (k - 1); have h5 := hw_nonneg k (k - 2)
  have pA0 : 0 ≤ score μ k (up (zW k)) (up (zB k)) (up (zW k)) := by unfold score; positivity
  have F0 : (0 : ℝ) ≤ 1 / k ! := by positivity
  let D (j : ℕ) := (k ! : ℝ) * (law μ).real (near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) j)
  have Dle : ∀ j, D j ≤ ov μ k j (zW k) (zW k) + ov μ k j C (zW k) := fun j => near_le μ
  change 1 - ∑ j ∈ Finset.Ico 1 k, D j ≤ _ at lo2
  have c4 : ((2 * 1).choose 1 : ℕ) = 2 := by decide
  by_cases pre : overlap C (zW k) k 1
  · have far : ∑ j ∈ Finset.Ico 4 k, D j ≤ _ := z_far μ hk h9 pre
    have ne1 : C 0 ≠ ((k / 2 + 1 : ℕ) : ℤ) := by
      intro h
      obtain ⟨i, hi, n⟩ := cb
      rw [eq_ins hA hC k0 pre i hi, h, zB_eq hk i hi] at n
      exact n rfl
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega)] at lo2
    simp only [Nat.reduceAdd] at lo2
    have d1 := Dle 1
    rw [ov_zero μ (z_self_odd hk (j := 1) rfl (by omega)), zero_add] at d1
    by_cases c0 : C 0 = ((k / 2 : ℕ) : ℤ)
    · -- the rotation
      have ceq : ∀ i < k, C i = rot k (zW k) i := by
        intro i hi
        rw [eq_ins hA hC k0 pre i hi, c0, ← ins_rot hA k0 i hi]
        congr 1
        simp only [zW, show (k - 1) % 2 = 0 by omega, ite_true]; omega
      have o1 := ov_le μ (k := k) (s := 1) (u := C) (v := zW k) (by omega)
      rw [c4] at o1; push_cast at o1
      have d2 : D 2 = 0 := by
        simp only [D, z_two_rot hk h9 pre ceq, measureReal_empty, mul_zero]
      have d3 := Dle 3
      rw [ov_zero μ (z_self_odd hk (j := 3) rfl (by omega)), zero_add] at d3
      have o3 := z_rot3 μ hk h9 pre ceq
      have up1 := score_upper μ k0 hA.injOn hA.injOn (v := up (zW k)) hB.injOn abne (t := 2) (by omega)
      rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide),
        show (2 * (2 : ℕ) : ℝ) / k ! = 4 * (1 / k !) by push_cast; ring] at up1
      have up3 := score_upper μ k0 hA.injOn hC.injOn (v := up C) hC.injOn acne (t := 1) (by omega)
      have n4 := z_near_rot μ hk (by omega : 7 ≤ k) ceq
      rw [Finset.Icc_self, Finset.sum_singleton, show (2 * (1 : ℕ) : ℝ) / k ! = 2 * (1 / k !) by push_cast; ring] at up3
      have pC0 : 0 ≤ score μ k (up (zW k)) (up C) (up C) := by unfold score; positivity
      generalize score μ k (up (zW k)) (up (zB k)) (up (zW k)) = pA at *
      generalize score μ k (up (zW k)) (up (zB k)) (up (zB k)) = pB at *
      generalize score μ k (up (zW k)) (up C) (up (zW k)) = pA' at *
      generalize score μ k (up (zW k)) (up C) (up C) = pC at *
      generalize wt k 1 = w1 at *
      generalize wt k 2 = w2 at *
      generalize wt k 3 = w3 at *
      generalize (1 / k ! : ℝ) = F at *
      have q1 : pA ≤ 1 - w1 - 2 * w2 + 4 * F := by linarith
      have q2 : pC ≤ 1 - w1 + 2 * F := by linarith
      have Fle : 6 * F ≤ 1 / 12 * w2 := by linarith
      have q3 : 1 - 1 / 12 * w2 ≤ pB := by linarith
      have q4 : 1 - 2 * w1 - (7 / 12) * w2 + 6 * F ≤ pA' := by linarith
      have w1p : 0 < 1 - 2 * w1 - (7 / 12) * w2 + 6 * F := by linarith
      calc pA * pC ≤ (1 - w1 - 2 * w2 + 4 * F) * (1 - w1 + 2 * F) := by
            apply mul_le_mul q1 q2 pC0; linarith
        _ < (1 - 1 / 12 * w2) * (1 - 2 * w1 - (7 / 12) * w2 + 6 * F) := by nlinarith
        _ ≤ pB * pA' := by
            apply mul_le_mul q3 q4 w1p.le (by linarith)
    · -- the other `C(b)`
      have o1 : ov μ k 1 C (zW k) ≤ wt k 1 := by
        have := ov_half μ (k := k) (s := 1) (u := C) (v := zW k) (by omega) hC hA ⟨0, one_pos, fun j a b e => by
          have : j = k - 1 := by omega
          subst this
          refine c0 (e.trans ?_)
          simp only [zW, show (k - 1) % 2 = 0 by omega, ite_true]; omega⟩
        rw [c4] at this; push_cast at this; linarith
      have d2 := Dle 2
      rw [ov_zero μ (z_pred_even hk pre (j := 2) rfl two_pos (by omega)), add_zero] at d2
      have o2 := z_self μ hk (i := 1) one_pos (by omega)
      rw [c4] at o2; push_cast at o2
      have d3 : D 3 ≤ 2 * wt k 3 := z_three μ hk h9 hC pre c0 ne1
      have up1 := score_upper μ k0 hA.injOn hA.injOn (v := up (zW k)) hB.injOn abne (t := 3) (by omega)
      rw [show Finset.Icc 1 3 = {1, 2, 3} from rfl, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        show (2 * (3 : ℕ) : ℝ) / k ! = 6 * (1 / k !) by push_cast; ring] at up1
      generalize score μ k (up (zW k)) (up (zB k)) (up (zW k)) = pA at *
      generalize score μ k (up (zW k)) (up (zB k)) (up (zB k)) = pB at *
      generalize score μ k (up (zW k)) (up C) (up (zW k)) = pA' at *
      generalize score μ k (up (zW k)) (up C) (up C) = pC at *
      generalize hJ : 6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 = J at *
      have J0 : 0 ≤ J := by rw [← hJ]; positivity
      generalize wt k 1 = w1 at *
      generalize wt k 2 = w2 at *
      generalize wt k 3 = w3 at *
      generalize (1 / k ! : ℝ) = F at *
      generalize hw k (k - 2) = g at *
      generalize hw k (k - 1) = h at *
      have r1 : pA ≤ 1 - w1 - 2 * w2 - 3 * w3 + 6 * F := by linarith
      have r4 : 1 - (w1 + 2 * w2 + 2 * w3 + J + 2 * h) ≤ pA' := by linarith
      calc pA * pC ≤ pA * 1 := by gcongr
        _ < 1 - (g + 2 * h) - (w1 + 2 * w2 + 2 * w3 + J + 2 * h) := by linarith
        _ ≤ (1 - (g + 2 * h)) * (1 - (w1 + 2 * w2 + 2 * w3 + J + 2 * h)) := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ g + 2 * h) (by linarith : 0 ≤ w1 + 2 * w2 + 2 * w3 + J + 2 * h)]
        _ ≤ pB * pA' := by
            apply mul_le_mul lo1 r4 (by linarith) (by linarith)
  · -- replies that do not overlap at shift one
    have k9 : (9 : ℝ) ≤ k := by exact_mod_cast h9
    have up1 := score_upper μ k0 hA.injOn hA.injOn (v := up (zW k)) hB.injOn abne (t := 2) (by omega)
    rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide),
      show (2 * (2 : ℕ) : ℝ) / k ! = 4 * (1 / k !) by push_cast; ring] at up1
    have d1 := Dle 1
    rw [ov_zero μ (z_self_odd hk (j := 1) rfl (by omega)), ov_zero μ pre, add_zero] at d1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at lo2
    simp only [Nat.reduceAdd] at lo2
    have split : ∑ j ∈ Finset.Ico 2 k, D j ≤
        ∑ j ∈ Finset.Ico 2 k, ov μ k j (zW k) (zW k) + ∑ j ∈ Finset.Ico 2 k, hw k j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj => (Dle j).trans
        (add_le_add le_rfl (ov_le μ (Finset.mem_Ico.mp hj).2.le))
    have h2 : hw k 2 = 6 * wt k 2 := by
      have c2 : (2 * 2).choose 2 = 6 := by decide
      unfold hw; rw [c2]; norm_num
    have g := geom_tail (hw k) (1 / 3) 2 (hw_nonneg k)
      (fun j hj => hw_ratio hj (by push_cast; linarith)) (by norm_num) k
    rw [h2] at g
    -- the overlaps of `Z` with itself, bounded through the race against its rotation
    have self : ∑ j ∈ Finset.Ico 2 k, ov μ k j (zW k) (zW k) ≤ 2 * wt k 2 +
        (6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 + 2 * hw k (k - 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have o2 := z_self μ hk (i := 1) one_pos (by omega)
      rw [c4] at o2; push_cast at o2
      rw [ov_zero μ (z_self_odd hk (j := 2 + 1) rfl (by omega)), zero_add]
      have t := zg_tail h9
      have e : Finset.Ico (2 + 1 + 1) k = Finset.Ico 4 (k - 1 + 1) := by congr 1; omega
      rw [show Finset.Ico 4 k = Finset.Ico 4 (k - 1 + 1) from e] at t
      rw [e, Finset.sum_Ico_succ_top (by omega)]
      rw [Finset.sum_Ico_succ_top (by omega)] at t
      have b1 : ov μ k (k - 1) (zW k) (zW k) ≤ hw k (k - 1) := ov_le μ (by omega)
      have g0 := zg_nonneg k (k - 1)
      have s : ∑ j ∈ Finset.Ico 4 (k - 1), ov μ k j (zW k) (zW k) ≤ ∑ j ∈ Finset.Ico 4 (k - 1), zg k j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_Ico.mp hj
        have w := wt_pos k j
        rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
        · refine (z_self μ hk (i := i) (by omega) (by omega)).trans ?_
          by_cases h2 : i = 2
          · subst h2
            have : Nat.choose 4 2 = 6 := by decide
            simp [zg, this]
          by_cases h3 : i = 3
          · subst h3
            have : Nat.choose 6 3 = 20 := by decide
            simp [zg, this]
          simp only [zg, show 2 * i ≠ 4 by omega, show 2 * i ≠ 5 by omega, show 2 * i ≠ 6 by omega,
            show 2 * i ≠ 7 by omega, ite_false, show 2 * i / 2 = i by omega]
          gcongr
          exact Nat.le_mul_of_pos_left _ (by omega)
        · rw [ov_zero μ (z_self_odd hk (j := 2 * i + 1) (by omega) (by omega))]
          exact zg_nonneg k _
      linarith
    generalize score μ k (up (zW k)) (up (zB k)) (up (zW k)) = pA at *
    generalize score μ k (up (zW k)) (up (zB k)) (up (zB k)) = pB at *
    generalize score μ k (up (zW k)) (up C) (up (zW k)) = pA' at *
    generalize score μ k (up (zW k)) (up C) (up C) = pC at *
    generalize hJ : 6 * wt k 4 + 60 * wt k 5 + 20 * wt k 6 + 280 * wt k 7 + 840 * wt k 8 = J at *
    have J0 : 0 ≤ J := by rw [← hJ]; positivity
    generalize wt k 1 = w1 at *
    generalize wt k 2 = w2 at *
    generalize wt k 3 = w3 at *
    generalize (1 / k ! : ℝ) = F at *
    generalize hw k (k - 2) = g at *
    generalize hw k (k - 1) = h at *
    have r1 : pA ≤ 1 - w1 - 2 * w2 + 4 * F := by linarith
    have r4 : 1 - (11 * w2 + J + 2 * h) ≤ pA' := by linarith
    calc pA * pC ≤ pA * 1 := by gcongr
      _ < 1 - (g + 2 * h) - (11 * w2 + J + 2 * h) := by linarith
      _ ≤ (1 - (g + 2 * h)) * (1 - (11 * w2 + J + 2 * h)) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ g + 2 * h) (by linarith : 0 ≤ 11 * w2 + J + 2 * h)]
      _ ≤ pB * pA' := by
          apply mul_le_mul lo1 r4 (by linarith) (by linarith)

end Races
