import Tangrams.Lower

/-! # The maximum, the minimum and the formula for `t(k)` -/

namespace Tangrams
open Filter Topology Real

/-! ## `K` and `t` are a maximum and a minimum -/

theorem admits_zero {q : ℕ} (hq : 1 ≤ q) : Admits q 0 := by
  intro n
  refine ⟨List.replicate n ⟨0, hq⟩, by simp, ?_⟩
  rintro a f z - ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩
  have h7 := h4.length_eq
  rw [List.length_append] at h7
  have hu : u ≠ [] := by rintro rfl; simp at h6
  have hv : v ≠ [] := by rintro rfl; simp [h5] at h6
  have := List.length_pos_iff.mpr hu
  have := List.length_pos_iff.mpr hv
  omega

/-- Lemma 1(c), the part that is needed: only finitely many `k` are admitted. -/
theorem admits_lt {q k : ℕ} (h : Admits q k) : k < 2 ^ q := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw, ha⟩ := h (2 ^ q)
  obtain ⟨a, f, z, e, hf, hl, he⟩ := evenFactor w (by simpa using hw)
  rw [Fintype.card_fin] at hl
  obtain ⟨s, hs⟩ := pairLetters f he
  refine ha a f z e ⟨singles f, singles s, singles s, by simp, nil_notMem_singles f, by simp; omega, ?_, rfl, ?_⟩
  · rw [← singles_append]; exact hs.map _
  · rw [flatten_singles]
    rintro rfl
    exact hf (by simpa using hs)

/-- For `q ≥ 1` the number `K q` is a maximum. -/
theorem isGreatest_K {q : ℕ} (hq : 1 ≤ q) : IsGreatest {k | Admits q k} (K q) := by
  have hb : BddAbove {k | Admits q k} := ⟨2 ^ q, fun k hk => (admits_lt hk).le⟩
  exact ⟨Nat.sSup_mem ⟨0, admits_zero hq⟩ hb, fun k hk => le_csSup hb hk⟩

/-- `Admits q k` means `k ≤ K q`. -/
theorem admits_iff {q k : ℕ} (hq : 1 ≤ q) : Admits q k ↔ k ≤ K q :=
  ⟨fun h => (isGreatest_K hq).2 h, fun h => (isGreatest_K hq).1.anti h⟩

/-! ## Theorem 1, bounds for `K` -/

theorem K_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) * K q / 2 ^ q ≤ 1 / 2 * logb 2 q + ε := by
  filter_upwards [admits_upper hε, eventually_ge_atTop 1] with q h hq
  exact h _ (isGreatest_K hq).1

theorem K_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 1 / 2 * logb 2 q - logb 2 (exp 1) - ε ≤ (q : ℝ) * K q / 2 ^ q := by
  have h1 : Tendsto (fun q : ℕ => (q : ℝ) ^ 1 / 2 ^ q) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two'
  filter_upwards [admits_lower (half_pos hε), h1.eventually (gt_mem_nhds (half_pos hε)),
    eventually_ge_atTop 1] with q h h2 hq
  by_contra hlt
  push Not at hlt
  have := (admits_iff hq).mp (h (K q + 1) ?_)
  · omega
  · push_cast
    calc (q : ℝ) * (K q + 1) / 2 ^ q = q * K q / 2 ^ q + (q : ℝ) ^ 1 / 2 ^ q := by ring
      _ ≤ _ := by linarith

/-! ## Every `k` is admitted by some alphabet -/

theorem exists_admits (k : ℕ) : ∃ q, Admits q k := by
  have h1 : Tendsto (fun q : ℕ => (q : ℝ) ^ 1 / 2 ^ q * k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two').mul_const (k : ℝ)
  obtain ⟨q, h2, h3, h4⟩ := ((admits_lower one_pos).and ((h1.eventually (gt_mem_nhds one_pos)).and
    (tendsto_logb_nat.eventually_ge_atTop (2 * logb 2 (exp 1) + 4)))).exists
  refine ⟨q, h2 k ?_⟩
  calc (q : ℝ) * k / 2 ^ q = (q : ℝ) ^ 1 / 2 ^ q * k := by ring
    _ ≤ _ := by linarith

/-- `t k` is a minimum. -/
theorem isLeast_t (k : ℕ) : IsLeast {q | Admits q k} (t k) :=
  ⟨Nat.sInf_mem (exists_admits k), fun _ hq => Nat.sInf_le hq⟩

/-- `t k ≤ q` means `Admits q k`. -/
theorem t_le_iff {q k : ℕ} : t k ≤ q ↔ Admits q k :=
  ⟨fun h => (isLeast_t k).1.mono h, fun h => (isLeast_t k).2 h⟩

/-! ## The formula for `t(k)` -/

theorem logb_one_add_le {x : ℝ} (hx : 0 ≤ x) : logb 2 (1 + x) ≤ 2 * x := by
  have l2 := log_two_gt_d9
  rw [logb, div_le_iff₀ (by linarith)]
  have := log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  nlinarith

/-- Constants for the bounds of `K`. -/
theorem K_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
    (1 / 2 * logb 2 q - C) * 2 ^ q / q ≤ K q ∧ (K q : ℝ) ≤ (1 / 2 * logb 2 q + C) * 2 ^ q / q := by
  have he : 0 < logb 2 (exp 1) := logb_pos one_lt_two' (by linarith [exp_one_gt_d9])
  refine ⟨logb 2 (exp 1) + 1, by linarith, ?_⟩
  filter_upwards [K_upper one_pos, K_lower one_pos, eventually_ge_atTop 1] with q h1 h2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : (0 : ℝ) < 2 ^ q := by positivity
  rw [div_le_iff₀ hN] at h1
  rw [le_div_iff₀ hN] at h2
  constructor
  · rw [div_le_iff₀ hq0]; linarith
  · rw [le_div_iff₀ hq0]
    have : (0 : ℝ) ≤ logb 2 (exp 1) * 2 ^ q := by positivity
    linarith

/-- The size of `q` against `R k`: with `L = log k`, `l = log L` and `q = L + l - log l + 1 + x`, where
`|x| ≤ 3`, the number `log ((log q) / 2 * 2 ^ q / q)` is `L + x` up to `8 / l`. -/
theorem size {L l q x : ℝ} (hl : l = logb 2 L) (hl8 : 8 ≤ l) (hlL : 16 * l ^ 2 ≤ L)
    (hq : q = L + l - logb 2 l + 1 + x) (h1 : -3 ≤ x) (h2 : x ≤ 3) :
    0 < logb 2 q ∧ l ≤ logb 2 q ∧ q - logb 2 q + logb 2 (logb 2 q) - 1 ≤ L + x ∧
      L + x - 1 / l ≤ q - logb 2 q + logb 2 (logb 2 q) - 1 := by
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by nlinarith
  have hll : 0 ≤ logb 2 l := logb_nonneg one_lt_two' (by linarith)
  have hll2 : logb 2 l ≤ l - 3 := by
    -- `log l ≤ l - 3` for `l ≥ 8`
    have h3 : logb 2 l = logb 2 8 + logb 2 (l / 8) := by
      rw [← logb_mul (by norm_num) (by positivity)]; congr 1; ring
    have h4 : logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
    have h5 := logb_one_add_le (show 0 ≤ l / 8 - 1 by linarith)
    rw [show 1 + (l / 8 - 1) = l / 8 by ring] at h5
    rw [h3, h4]; linarith
  have hqL : L ≤ q := by rw [hq]; linarith
  have hqL2 : q ≤ L + (l + 4) := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  set y := (q - L) / L with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hL0.le
  have hqy : q = L * (1 + y) := by rw [hy]; field_simp; ring
  have hlog : logb 2 q = l + logb 2 (1 + y) := by
    rw [hl, ← logb_mul hL0.ne' (by linarith), ← hqy]
  have hd0 : 0 ≤ logb 2 (1 + y) := logb_nonneg one_lt_two' (by linarith)
  have hd1 : logb 2 (1 + y) ≤ 2 * y := logb_one_add_le hy0
  have hyl : 2 * y ≤ 1 / l := by
    rw [hy, le_div_iff₀ hl0]
    rw [show 2 * ((q - L) / L) * l = 2 * (q - L) * l / L by ring, div_le_one hL0]
    nlinarith
  have hlq : l ≤ logb 2 q := by linarith
  -- the iterated logarithm
  have hm1 : logb 2 l ≤ logb 2 (logb 2 q) := logb_le_logb_of_le one_lt_two' hl0 hlq
  have hm2 : logb 2 (logb 2 q) ≤ logb 2 l + logb 2 (1 + y) := by
    have h3 : logb 2 q = l * (1 + logb 2 (1 + y) / l) := by rw [hlog]; field_simp
    rw [h3, logb_mul hl0.ne' (by positivity)]
    have h4 := logb_one_add_le (show 0 ≤ logb 2 (1 + y) / l by positivity)
    have h5 : 2 * (logb 2 (1 + y) / l) ≤ logb 2 (1 + y) := by
      rw [mul_div_assoc', div_le_iff₀ hl0]; nlinarith
    linarith
  refine ⟨by linarith, hlq, ?_, ?_⟩
  · linarith
  · linarith

/-- **The formula for `t(k)`.** -/
theorem t_formula : ∃ (ε : ℕ → ℝ) (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k →
    |ε k| ≤ C / logb 2 (logb 2 k) ∧ (t k : ℤ) = ⌈R k + 1 + ε k⌉ := by
  obtain ⟨C, hC, hK⟩ := K_bounds
  set c : ℝ := 8 * C + 1 with hc
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp hK
  refine ⟨fun k => min (c / logb 2 (logb 2 k)) (t k - (R k + 1)), c, ?_⟩
  refine eventually_atTop.mp ?_
  have hL : Tendsto (fun k : ℕ => logb 2 (k : ℝ)) atTop atTop := tendsto_logb_nat
  have hl : Tendsto (fun k : ℕ => logb 2 (logb 2 (k : ℝ))) atTop atTop :=
    (tendsto_logb_atTop one_lt_two').comp hL
  have hs := ((tendsto_logb_pow_div 2).comp hL).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [hl.eventually_ge_atTop 8, hl.eventually_ge_atTop c, hs, eventually_ge_atTop 1,
    hL.eventually_ge_atTop (q₀ + 1)] with k h8 hlc hs hk1 hLq
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  set L := logb 2 (k : ℝ) with hLd
  set l := logb 2 L with hld
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by have : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _; linarith
  have h16 : 16 * l ^ 2 ≤ L := by
    simp only [Function.comp] at hs
    rw [div_lt_iff₀ hL0] at hs
    linarith
  have hR : R k = L + l - logb 2 l := rfl
  set δ := c / l with hδ
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hl0).mpr hlc
  -- the size of `q` with `|x| ≤ 3`
  have near : ∀ (q : ℕ) (x : ℝ), (q : ℝ) = R k + 1 + x → -3 ≤ x → x ≤ 3 → 1 ≤ q ∧ q₀ ≤ q ∧
      0 < logb 2 q ∧ l ≤ logb 2 q ∧ q - logb 2 q + logb 2 (logb 2 q) - 1 ≤ L + x ∧
      L + x - 1 / l ≤ q - logb 2 q + logb 2 (logb 2 q) - 1 := by
    intro q x hq h1 h2
    have h3 := size (q := (q : ℝ)) hld h8 h16 (by rw [hq, hR]) h1 h2
    have h4 : (q₀ : ℝ) + 1 ≤ q := by
      have h5 := logb_one_add_le (show 0 ≤ l / 8 - 1 by linarith)
      have h6 : logb 2 l = logb 2 8 + logb 2 (l / 8) := by
        rw [← logb_mul (by norm_num) (by positivity)]; congr 1; ring
      have h7 : logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
      rw [show 1 + (l / 8 - 1) = l / 8 by ring] at h5
      rw [hq, hR]
      linarith
    have h5 : q₀ + 1 ≤ q := by exact_mod_cast h4
    exact ⟨by omega, by omega, h3⟩
  -- the logarithm of the main term
  have main : ∀ (q : ℕ) (y : ℝ), 1 ≤ q → 0 < logb 2 (q : ℝ) → 0 < y →
      logb 2 (1 / 2 * logb 2 q * y * 2 ^ q / q) = q - logb 2 q + logb 2 (logb 2 q) - 1 + logb 2 y := by
    intro q y h1 h2 h3
    have hq : (0 : ℝ) < q := by exact_mod_cast h1
    rw [logb_div (by positivity) hq.ne', logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) h3.ne', logb_mul (by norm_num) h2.ne', logb_pow, logb_self_eq_one one_lt_two',
      show (1 : ℝ) / 2 = 2⁻¹ by norm_num, logb_inv, logb_self_eq_one one_lt_two']
    ring
  -- enough letters
  have yes : ∀ (q : ℕ) (x : ℝ), (q : ℝ) = R k + 1 + x → δ ≤ x → x ≤ 3 → Admits q k := by
    intro q x hq h1 h2
    obtain ⟨g1, g2, g3, g4, -, g6⟩ := near q x hq (by linarith) h2
    rw [admits_iff g1]
    have h3 := (hq₀ q g2).1
    set u := 2 * C / logb 2 q with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 2 * C / l := div_le_div_of_nonneg_left (by positivity) hl0 g4
    have hu2 : u ≤ 1 / 2 := by
      refine hu1.trans ?_
      rw [div_le_iff₀ hl0]; linarith
    have h4 : 1 / 2 * logb 2 q * (1 - u) = 1 / 2 * logb 2 q - C := by rw [hu]; field_simp
    have h5 : -(4 * u) ≤ logb 2 (1 - u) := by
      have h6 := logb_one_add_le (show 0 ≤ u / (1 - u) by exact div_nonneg hu0 (by linarith))
      have h7 : 1 + u / (1 - u) = (1 - u)⁻¹ := by
        have : (1 - u) ≠ 0 := by linarith
        field_simp; ring
      rw [h7, logb_inv] at h6
      have h8 : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h6 := main q (1 - u) g1 g3 (by linarith)
    rw [h4] at h6
    have h7 : L ≤ logb 2 ((1 / 2 * logb 2 q - C) * 2 ^ q / q) := by
      rw [h6]
      have h8 : δ = 4 * (2 * C / l) + 1 / l := by rw [hδ, hc]; ring
      linarith
    have hq : (0 : ℝ) < q := by exact_mod_cast g1
    have h8 : 0 < (1 / 2 * logb 2 q - C) * 2 ^ q / q := by
      rw [← h4]
      have : 0 < 1 - u := by linarith
      positivity
    have h9 := (logb_le_logb one_lt_two' hk h8).mp h7
    exact_mod_cast h9.trans h3
  -- too few letters
  have no : ∀ (q : ℕ) (x : ℝ), (q : ℝ) = R k + 1 + x → -3 ≤ x → x ≤ -δ → ¬ Admits q k := by
    intro q x hq h1 h2 ha
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := near q x hq h1 (by linarith)
    rw [admits_iff g1] at ha
    have h3 := (hq₀ q g2).2
    set u := 2 * C / logb 2 q with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 2 * C / l := div_le_div_of_nonneg_left (by positivity) hl0 g4
    have h4 : 1 / 2 * logb 2 q * (1 + u) = 1 / 2 * logb 2 q + C := by rw [hu]; field_simp
    have h5 := logb_one_add_le hu0
    have h6 := main q (1 + u) g1 g3 (by linarith)
    rw [h4] at h6
    have h7 : (k : ℝ) ≤ (1 / 2 * logb 2 q + C) * 2 ^ q / q := le_trans (by exact_mod_cast ha) h3
    have h8 := logb_le_logb_of_le one_lt_two' hk h7
    rw [h6] at h8
    have h9 : δ = 4 * (2 * C / l) + 1 / l := by rw [hδ, hc]; ring
    have h10 : 0 < 1 / l := by positivity
    have h11 : 0 ≤ 2 * C / l := by positivity
    linarith
  have hy0 : 1 < R k + 1 := by
    have h5 := logb_one_add_le (show 0 ≤ l / 8 - 1 by linarith)
    have h6 : logb 2 l = logb 2 8 + logb 2 (l / 8) := by
      rw [← logb_mul (by norm_num) (by positivity)]; congr 1; ring
    have h7 : logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
    rw [show 1 + (l / 8 - 1) = l / 8 by ring] at h5
    rw [hR]; linarith
  have up : (t k : ℝ) < R k + 1 + 1 + δ := by
    have h1 := Nat.le_ceil (R k + 1 + δ)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ R k + 1 + δ by linarith)
    have h3 := t_le_iff.mpr (yes ⌈R k + 1 + δ⌉₊ (⌈R k + 1 + δ⌉₊ - (R k + 1)) (by ring) (by linarith) (by linarith))
    have h4 : (t k : ℝ) ≤ ⌈R k + 1 + δ⌉₊ := by exact_mod_cast h3
    linarith
  have low : R k + 1 - δ < t k := by
    by_contra hlt
    push Not at hlt
    have h1 := Nat.floor_le (show 0 ≤ R k + 1 - δ by linarith)
    have h2 := Nat.lt_floor_add_one (R k + 1 - δ)
    exact no ⌊R k + 1 - δ⌋₊ (⌊R k + 1 - δ⌋₊ - (R k + 1)) (by ring) (by linarith) (by linarith)
      (t_le_iff.mp (Nat.le_floor hlt))
  constructor
  · rw [abs_le]
    exact ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
  · symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rcases min_choice δ (t k - (R k + 1)) with h | h <;> rw [h] <;> linarith
    · linarith [min_le_right δ (t k - (R k + 1))]

end Tangrams
