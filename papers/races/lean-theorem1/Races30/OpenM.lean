import Races30.Rect

/-! The opening `M` for every length at least seven. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap)

variable {k s : ℕ} {C : ℕ → ℤ} {b : ℤ}

/-- The best reply `C(k)` to `M`. -/
def mB (k : ℕ) : ℕ → ℤ := fun i => if i = 0 then (k : ℤ) - 1 else i - 1

lemma mB_eq (hk : 2 ≤ k) : ∀ i < k, ins k (mW k) ((k : ℤ) - 1) i = mB k i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [ins_mW hk hi]
    simp only [mB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega

lemma ranks_mB (hk : 2 ≤ k) : Ranks k (mB k) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · unfold mB; split <;> omega
  · unfold mB; split <;> omega
  · unfold mB at e; split at e <;> split at e <;> omega

lemma m_loss1 (hk : 7 ≤ k) : ∀ j, 0 < j → j + 2 < k → ¬ overlap (mW k) (mB k) k j := by
  intro j j0 jk o
  have := o 0 1 (by omega) (by omega)
  simp only [mW, mB] at this
  split_ifs at this <;> omega

lemma m_loss2 (hk : 7 ≤ k) : ∀ j, 0 < j → j + 1 < k → ¬ overlap (mB k) (mB k) k j := by
  intro j j0 jk o
  have := o 0 1 (by omega) (by omega)
  simp only [mB] at this
  split_ifs at this <;> omega

lemma m_self (hk : 7 ≤ k) : ∀ j, 0 < j → j + 1 < k → ¬ overlap (mW k) (mW k) k j := by
  intro j j0 jk o
  have := o 0 (k - 1 - j) (by omega) (by omega)
  simp only [mW] at this
  split_ifs at this <;> omega

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

lemma m_near1 (hk : 7 ≤ k) :
    1 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up (mW k)) (up (mB k))) (typ k (up (mW k))) 1) := by
  let f : Fin 1 → ℕ → ℤ := fun _ i => if i = 0 then k + 5 else if i = k then 0 else i
  have := le_near μ (k := k) (s := 1) (a := mW k) (b := mB k) (v := mW k) f ?_ ?_ ?_ ?_ ?_
  · simpa using this
  · intro _ p hp q hq e
    simp only [f] at e
    split_ifs at e <;> omega
  · intro _; right
    intro p hp q hq
    simp only [f, mB]; split_ifs <;> omega
  · intro _ t; omega
  · intro _ p hp q hq
    simp only [f, mW]; split_ifs <;> omega
  · intro i j ij; omega

lemma m_near2 (hk : 7 ≤ k) :
    4 * wt k 2 ≤ k ! * (law μ).real (near (hit k (up (mW k)) (up (mB k))) (typ k (up (mW k))) 2) := by
  let f : Fin 4 → ℕ → ℤ := fun c i =>
    if i = 0 then 10 * k - 5 + 10 * ((c : ℕ) / 2 : ℕ) else if i = 1 then 5 + 10 * ((c : ℕ) % 2 : ℕ)
    else if i = k + 1 then 10 else 10 * i
  refine le_near μ (k := k) (s := 2) (c := 4) f ?_ ?_ ?_ ?_ ?_
  · intro c p hp q hq e
    have := c.2
    simp only [f] at e
    split_ifs at e <;> omega
  · intro c; right
    have := c.2
    intro p hp q hq
    simp only [f, mB]; split_ifs <;> omega
  · intro c t t0 t2
    have t1 : t = 1 := by omega
    subst t1
    have := c.2
    constructor
    · intro h
      have := h 0 (by omega) (k - 1) (by omega)
      simp only [f, mW] at this
      split_ifs at this <;> omega
    · intro h
      have := h 0 (by omega) 1 (by omega)
      simp only [f, mB] at this
      split_ifs at this <;> omega
  · intro c p hp q hq
    have := c.2
    simp only [f, mW]; split_ifs <;> omega
  · intro i j ij
    have := i.2; have := j.2
    have ij' : (i : ℕ) < j := ij
    by_cases h : (i : ℕ) / 2 < (j : ℕ) / 2
    · refine ⟨0, by omega, k, by omega, ?_⟩
      simp only [f, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ k + 1 by omega, ite_true, ite_false]
      omega
    · refine ⟨1, by omega, k + 1, by omega, ?_⟩
      simp only [f, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show 1 ≠ 0 by omega, ite_true, ite_false]
      omega

/-- A reply `C(b)`, `b ≠ k`, has at most `s + 1` orders with `M` at shift `s`. -/
lemma m_pred (hk : 7 ≤ k) (hC : Ranks k C) (pre : overlap C (mW k) k 1) (ne : C 0 ≠ k - 1) (s0 : 0 < s) (hs : s < k) :
    ov μ k s C (mW k) ≤ (s + 1) * wt k s := by
  have e := eq_ins (ranks_mW (by omega)) hC (by omega) pre
  have c0 := hC.lt 0 (by omega)
  have big : ∀ p, p < k - 1 → C p < C (k - 1) := by
    intro p hp
    have h2 := ins_mW (b := C 0) (by omega : 2 ≤ k) (i := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at h2
    rw [e (k - 1) (by omega), h2]
    cases p with
    | zero => split_ifs <;> omega
    | succ p =>
      rw [e _ (by omega), ins_mW (by omega) (by omega)]; split_ifs <;> omega
  have := sub_choose μ (k := k) (s := s) hs.le (E := lap k s (up C) (up (mW k))) Subset.rfl (Finset.range s) {k + s - 1}
    (by simp) (by simp; omega) (fun p hp q h1 h2 => by
      by_cases h : q = k + s - 1
      · exact .inl ⟨by simpa using hp, by simpa using h⟩
      · refine .inr (.inl (lap_below hs.le hp h1 h2 (c := k - 1) (by omega) (by omega) (big p (by omega)) ?_))
        simp only [mW]; split_ifs <;> omega)
  unfold ov
  simpa using this

/-- The common tail for replies `C(b)`. -/
lemma m_tail (hk : 7 ≤ k) : ∑ j ∈ Finset.Ico 3 k, ((j : ℝ) + 1) * wt k j ≤ 32 / 7 * wt k 3 := by
  have k7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have := geom_tail (fun j => ((j : ℝ) + 1) * wt k j) (1 / 8) 3 (fun j => by have := wt_pos k j; positivity)
    (fun j hj => by
      have j3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
      have w := wt_pos k (j + 1)
      rw [wt_succ k j]
      push_cast
      have : ((j : ℝ) + 1 + 1) ≤ 1 / 8 * ((j + 1) * (k + j + 1)) := by nlinarith
      calc ((j : ℝ) + 1 + 1) * wt k (j + 1) ≤ (1 / 8 * ((j + 1) * (k + j + 1))) * wt k (j + 1) := by gcongr
        _ = _ := by ring) (by norm_num) k
  norm_num at this ⊢; linarith

/-- Numbers for lengths at least seven, all in units of `w_2`. -/
lemma m_numbers (hk : 7 ≤ k) : wt k 3 ≤ 1 / 10 * wt k 2 ∧ hw k (k - 2) + 3 * hw k (k - 1) ≤ 9 / 25 * wt k 2 ∧
    6 / (k ! : ℝ) ≤ 9 / 100 * wt k 2 ∧ wt k 1 ≤ 1 / 8 ∧ wt k 1 * wt k 1 = (1 + wt k 1) * wt k 2 ∧
    wt k 2 ≤ 1 / 9 * wt k 1 := by
  have k7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have p := fun j => wt_pos k j
  have w0 := wt_succ k 0
  have w1 := wt_succ k 1
  have w2 := wt_succ k 2
  have w3 := wt_succ k 3
  have w4 := wt_succ k 4
  have w5 := wt_succ k 5
  rw [wt_zero] at w0
  push_cast at w0 w1 w2 w3 w4 w5
  have p1 := p 1; have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6
  have a3 : wt k 3 ≤ 1 / 10 * wt k 2 := by nlinarith
  have a4 : wt k 4 ≤ 1 / 11 * wt k 3 := by nlinarith
  have a5 : wt k 5 ≤ 1 / 12 * wt k 4 := by nlinarith
  have a6 : wt k 6 ≤ 1 / 13 * wt k 5 := by nlinarith
  have a1 : wt k 1 ≤ 1 / 8 := by nlinarith
  have c5 : (2 * 5).choose 5 = 252 := by decide
  have c6 : (2 * 6).choose 6 = 924 := by decide
  have h5 : hw k 5 = 252 * wt k 5 := by unfold hw; rw [c5]; norm_num
  have h6 : hw k 6 = 924 * wt k 6 := by unfold hw; rw [c6]; norm_num
  have g5 := hw_anti (k := k) (m := 5) (j := k - 2) (by omega) (by omega)
  have g6 := hw_anti (k := k) (m := 6) (j := k - 1) (by omega) (by omega)
  refine ⟨a3, by rw [h5] at g5; rw [h6] at g6; linarith, ?_, a1, by nlinarith, by nlinarith⟩
  have f : 70 * ((k + 1) * (k + 2)) ≤ k ! := by
    clear * - hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.factorial_succ]
      have := Nat.mul_le_mul_left (n + 1) ih
      nlinarith
  have e2 : wt k 2 = 1 / ((k + 1) * (k + 2)) := by
    have : wt k 2 * ((k + 1) * (k + 2)) = 1 := by rw [w1] at w0; linarith
    field_simp; linarith
  rw [e2, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (70 * ((k + 1) * (k + 2)) : ℝ) ≤ k ! := by exact_mod_cast f
  linarith

/-- Section 6 for `M`: the reply `C(k)` beats every other reply. -/
theorem openM (hk : 7 ≤ k) (hC : Ranks k C) (ca : ∃ i < k, C i ≠ mW k i) (cb : ∃ i < k, C i ≠ mB k i) :
    score μ k (up (mW k)) (up (mB k)) (up (mW k)) * score μ k (up (mW k)) (up C) (up C) <
      score μ k (up (mW k)) (up (mB k)) (up (mB k)) * score μ k (up (mW k)) (up C) (up (mW k)) := by
  have k0 : 0 < k := by omega
  have hA := ranks_mW k0
  have hB := ranks_mB (k := k) (by omega)
  have abne : ¬ Same k (up (mW k)) (up (mB k)) := fun h => by
    have := hA.eq_of_same hB h 0 k0
    simp only [mW, mB] at this; split_ifs at this <;> omega
  have acne : ¬ Same k (up (mW k)) (up C) := fun h => by
    obtain ⟨i, hi, n⟩ := ca; exact n (hA.eq_of_same hC h i hi).symm
  have up1 := score_upper μ k0 hA.injOn hA.injOn (v := up (mW k)) hB.injOn abne (t := 2) (by omega)
  rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide)] at up1
  have n1 := m_near1 μ hk
  have n2 := m_near2 μ hk
  have lo1 := (loss_tail μ hk (m_loss1 hk) (m_loss2 hk)).trans (score_lower μ k0 hA.injOn hB.injOn (b := up (mB k)))
  have up2 := score_upper μ k0 hA.injOn hC.injOn (v := up C) hC.injOn acne (t := 0) (by omega)
  simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_div,
    add_zero, sub_zero] at up2
  have lo2 := score_lower μ k0 hA.injOn hA.injOn (b := up C)
  obtain ⟨a3, aL, aF, a1, sq, a2⟩ := m_numbers hk
  have p1 := wt_pos k 1; have p2 := wt_pos k 2
  have h6 := hw_nonneg k (k - 1); have h5 := hw_nonneg k (k - 2)
  have pA0 : 0 ≤ score μ k (up (mW k)) (up (mB k)) (up (mW k)) := by unfold score; positivity
  have F0 : (0 : ℝ) ≤ 1 / k ! := by positivity
  have F4 : (2 * (2 : ℕ) : ℝ) / k ! = 4 * (1 / k !) := by push_cast; ring
  have F6 : (6 : ℝ) / k ! = 6 * (1 / k !) := by ring
  rw [F4] at up1; rw [F6] at aF
  let D (j : ℕ) := (k ! : ℝ) * (law μ).real (near (hit k (up (mW k)) (up C)) (typ k (up (mW k))) j)
  have Dle : ∀ j, D j ≤ ov μ k j (mW k) (mW k) + ov μ k j C (mW k) := fun j => near_le μ
  have D0 : ∀ j, 0 < j → j + 1 < k → D j ≤ ov μ k j C (mW k) := fun j j0 jk => by
    have := Dle j; rwa [ov_zero μ (m_self hk j j0 jk), zero_add] at this
  have selfL : ov μ k (k - 1) (mW k) (mW k) ≤ hw k (k - 1) := ov_le μ (by omega)
  -- an upper bound for the losses at all shifts from `m` on
  have tail : ∀ m, m + 1 < k → 0 < m → ∑ j ∈ Finset.Ico m k, D j ≤
      ∑ j ∈ Finset.Ico m k, ov μ k j C (mW k) + hw k (k - 1) := by
    intro m hm m0
    have e : Finset.Ico m k = Finset.Ico m (k - 1 + 1) := by congr 1; omega
    rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    have := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico m (k - 1)) =>
      D0 j (by have := Finset.mem_Ico.mp hj; omega) (by have := Finset.mem_Ico.mp hj; omega)
    have := Dle (k - 1)
    linarith
  change 1 - ∑ j ∈ Finset.Ico 1 k, D j ≤ _ at lo2
  by_cases pre : overlap C (mW k) k 1
  · have c0k : C 0 ≠ k - 1 := by
      intro h
      obtain ⟨i, hi, n⟩ := cb
      rw [eq_ins hA hC k0 pre i hi, h, mB_eq (by omega) i hi] at n
      exact n rfl
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)] at lo2
    have t3 := tail 3 (by omega) (by omega)
    have t3' : ∑ j ∈ Finset.Ico 3 k, ov μ k j C (mW k) ≤ 32 / 7 * wt k 3 :=
      (Finset.sum_le_sum fun j hj => m_pred μ hk hC pre c0k (by have := Finset.mem_Ico.mp hj; omega)
        (Finset.mem_Ico.mp hj).2).trans (m_tail hk)
    have d1 := D0 1 one_pos (by omega)
    have d2 := D0 2 two_pos (by omega)
    simp only [Nat.reduceAdd] at lo2 t3
    by_cases c0 : C 0 = 0
    · -- the rotation
      have o1 := m_pred μ hk hC pre c0k one_pos (by omega)
      push_cast at o1
      have ceq : ∀ i < k, C i = i := by
        intro i hi
        rw [eq_ins hA hC k0 pre i hi, c0]
        cases i with
        | zero => rfl
        | succ i => rw [ins_mW (by omega) hi]; split_ifs <;> push_cast <;> omega
      have d2' : D 2 ≤ 0 := by
        have em : near (hit k (up (mW k)) (up C)) (typ k (up (mW k))) 2 = ∅ := by
          rw [← not_nonempty_iff_eq_empty]
          rintro ⟨x, h, no, hv⟩
          rcases h with h | h
          · exact m_self hk 2 two_pos (by omega) (overlap_of_nonempty ⟨x, h, hv⟩)
          · refine no 1 one_pos (by omega) (.inr ?_)
            have g : ∀ i, i + 1 < k → x i < x (i + 1) := fun i hi =>
              (h i (by omega) (i + 1) hi).mpr (by simp [up, ceq i (by omega), ceq (i + 1) hi])
            have l : x (k - 1) < x k := by
              refine (lap_right (u := up C) ⟨h, hv⟩ (by omega) (by omega) (by omega) (by omega)).mpr ?_
              simp only [up, Int.cast_lt, mW]; split_ifs <;> omega
            have st : ∀ i, i < k → x i < x (i + 1) := by
              intro i hi
              by_cases c : i + 1 < k
              · exact g i c
              · rw [show i = k - 1 by omega, show k - 1 + 1 = k by omega]; exact l
            have mono : ∀ d i, i + d < k → x i < x (i + d + 1) := by
              intro d
              induction d with
              | zero => intro i hi; exact st i (by omega)
              | succ d ih => intro i hi; exact (ih i (by omega)).trans (st (i + d + 1) (by omega))
            intro p hp q hq
            simp only [shift, up, Int.cast_lt, ceq p hp, ceq q hq, Nat.cast_lt]
            rcases lt_trichotomy p q with l | l | l
            · have := mono (q - p - 1) (1 + p) (by omega)
              rw [show 1 + p + (q - p - 1) + 1 = 1 + q by omega] at this; simp [this, l]
            · simp [l]
            · have := mono (p - q - 1) (1 + q) (by omega)
              rw [show 1 + q + (p - q - 1) + 1 = 1 + p by omega] at this
              simp only [this.le.not_gt, l.le.not_gt]
        simp only [D, em, measureReal_empty, mul_zero, le_refl]
      have up3 := score_upper μ k0 hA.injOn hC.injOn (v := up C) hC.injOn acne (t := 1) (by omega)
      have n3 : 1 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up (mW k)) (up C)) (typ k (up C)) 1) := by
        let f : Fin 1 → ℕ → ℤ := fun _ i => i
        have := le_near μ (k := k) (s := 1) (a := mW k) (b := C) (v := C) f ?_ ?_ ?_ ?_ ?_
        · simpa using this
        · intro _ p hp q hq e; simpa [f] using e
        · intro _; right; intro p hp q hq; simp [f, ceq p hp, ceq q hq]
        · intro _ t; omega
        · intro _ p hp q hq; simp only [f, ceq p hp, ceq q hq]; omega
        · intro i j ij; omega
      rw [Finset.Icc_self, Finset.sum_singleton, show (2 * (1 : ℕ) : ℝ) / k ! = 2 * (1 / k !) by push_cast; ring] at up3
      have pC0 : 0 ≤ score μ k (up (mW k)) (up C) (up C) := by unfold score; positivity
      generalize score μ k (up (mW k)) (up (mB k)) (up (mW k)) = pA at *
      generalize score μ k (up (mW k)) (up (mB k)) (up (mB k)) = pB at *
      generalize score μ k (up (mW k)) (up C) (up (mW k)) = pA' at *
      generalize score μ k (up (mW k)) (up C) (up C) = pC at *
      generalize wt k 1 = w1 at *
      generalize wt k 2 = w2 at *
      generalize (1 / k ! : ℝ) = F at *
      have q1 : pA ≤ 1 - w1 - 4 * w2 + 4 * F := by linarith
      have q2 : pC ≤ 1 - w1 + 2 * F := by linarith
      have q3 : 1 - 9 / 25 * w2 ≤ pB := by linarith
      have q4 : 1 - 2 * w1 - 81 / 100 * w2 ≤ pA' := by linarith
      calc pA * pC ≤ (1 - w1 - 4 * w2 + 4 * F) * (1 - w1 + 2 * F) := by
            apply mul_le_mul q1 q2 pC0; linarith
        _ < (1 - 9 / 25 * w2) * (1 - 2 * w1 - 81 / 100 * w2) := by nlinarith
        _ ≤ pB * pA' := by
            apply mul_le_mul q3 q4 (by linarith) (by linarith)
    · -- the other `C(b)`
      have o1 : ov μ k 1 C (mW k) ≤ wt k 1 := by
        have := ov_half μ (k := k) (s := 1) (u := C) (v := mW k) (by omega) hC hA ⟨0, one_pos, fun j a b e => by
          have : j = k - 1 := by omega
          subst this
          simp only [mW, show k - 1 + 1 = k by omega, ite_true] at e; exact c0 e⟩
        have c1 : (2 * 1).choose 1 = 2 := by decide
        rw [c1] at this; push_cast at this; linarith
      have o2 := m_pred μ hk hC pre c0k two_pos (by omega)
      push_cast at o2
      generalize score μ k (up (mW k)) (up (mB k)) (up (mW k)) = pA at *
      generalize score μ k (up (mW k)) (up (mB k)) (up (mB k)) = pB at *
      generalize score μ k (up (mW k)) (up C) (up (mW k)) = pA' at *
      generalize score μ k (up (mW k)) (up C) (up C) = pC at *
      generalize wt k 1 = w1 at *
      generalize wt k 2 = w2 at *
      generalize (1 / k ! : ℝ) = F at *
      have q1 : pA ≤ 1 - w1 - 4 * w2 + 4 * F := by linarith
      -- at the last shift the loss is counted once
      have q3 : 1 - (hw k (k - 2) + 2 * hw k (k - 1)) ≤ pB := by linarith
      have q4 : 1 - w1 - 3 * w2 - 16 / 35 * w2 - hw k (k - 1) ≤ pA' := by linarith
      generalize hw k (k - 2) = g at *
      generalize hw k (k - 1) = h at *
      calc pA * pC ≤ pA * 1 := by gcongr
        _ < 1 - (g + 2 * h) - (w1 + 3 * w2 + 16 / 35 * w2 + h) := by linarith
        _ ≤ (1 - (g + 2 * h)) * (1 - w1 - 3 * w2 - 16 / 35 * w2 - h) := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ g + 2 * h) (by linarith : 0 ≤ w1 + 3 * w2 + 16 / 35 * w2 + h)]
        _ ≤ pB * pA' := by
            apply mul_le_mul q3 q4 (by linarith) (by linarith)
  · -- replies that do not overlap at shift one
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at lo2
    have d1 := D0 1 one_pos (by omega)
    rw [ov_zero μ pre] at d1
    have t2 := tail 2 (by omega) (by omega)
    simp only [Nat.reduceAdd] at lo2
    have o : ∑ j ∈ Finset.Ico 2 k, ov μ k j C (mW k) ≤ ∑ j ∈ Finset.Ico 2 k, hw k j :=
      Finset.sum_le_sum fun j hj => ov_le μ (Finset.mem_Ico.mp hj).2.le
    have k7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have g := geom_tail (hw k) (2 / 5) 2 (hw_nonneg k)
      (fun j hj => hw_ratio hj (by push_cast; linarith)) (by norm_num) k
    have h2 : hw k 2 = 6 * wt k 2 := by
      have c2 : (2 * 2).choose 2 = 6 := by decide
      unfold hw; rw [c2]; norm_num
    rw [h2] at g
    have q4 : 1 - 10 * wt k 2 - hw k (k - 1) ≤ score μ k (up (mW k)) (up C) (up (mW k)) := by linarith
    generalize score μ k (up (mW k)) (up (mB k)) (up (mW k)) = pA at *
    generalize score μ k (up (mW k)) (up (mB k)) (up (mB k)) = pB at *
    generalize score μ k (up (mW k)) (up C) (up (mW k)) = pA' at *
    generalize score μ k (up (mW k)) (up C) (up C) = pC at *
    generalize wt k 1 = w1 at *
    generalize wt k 2 = w2 at *
    generalize (1 / k ! : ℝ) = F at *
    have q1 : pA ≤ 1 - w1 - 4 * w2 + 4 * F := by linarith
    generalize hw k (k - 2) = g at *
    generalize hw k (k - 1) = h at *
    calc pA * pC ≤ pA * 1 := by gcongr
      _ < 1 - (g + 2 * h) - (10 * w2 + h) := by linarith
      _ ≤ (1 - (g + 2 * h)) * (1 - 10 * w2 - h) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ g + 2 * h) (by linarith : 0 ≤ 10 * w2 + h)]
      _ ≤ pB * pA' := by
          apply mul_le_mul lo1 q4 (by linarith) (by linarith)

end Races
