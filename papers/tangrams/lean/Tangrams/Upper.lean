import Tangrams.Pairs

/-! # The upper bound for `K` -/

namespace Tangrams
open Filter Topology Real

theorem one_lt_two' : (1 : ℝ) < 2 := by norm_num

theorem tendsto_logb_nat : Tendsto (fun q : ℕ => logb 2 (q : ℝ)) atTop atTop :=
  (tendsto_logb_atTop one_lt_two').comp tendsto_natCast_atTop_atTop

theorem tendsto_logb_pow_div (n : ℕ) :
    Tendsto (fun x : ℝ => logb 2 x ^ n / x) atTop (𝓝 0) := by
  have h := (isLittleO_pow_log_id_atTop (n := n)).tendsto_div_nhds_zero.div_const (log 2 ^ n)
  rw [zero_div] at h
  refine h.congr fun x => ?_
  simp only [logb, id, div_pow]
  rw [div_div, div_div, mul_comm]

theorem tendsto_logb_nat_pow_div (n : ℕ) :
    Tendsto (fun q : ℕ => logb 2 (q : ℝ) ^ n / q) atTop (𝓝 0) :=
  (tendsto_logb_pow_div n).comp tendsto_natCast_atTop_atTop

theorem eventually_pow_le (n : ℕ) : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ n ≤ 2 ^ q := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt n one_lt_two'
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with q hq
  rw [div_lt_one (by positivity)] at hq
  exact hq.le

/-- Every even word with at most `2 ^ q` letters has a cheap cut. -/
theorem cheap : ∀ᶠ q : ℕ in atTop, ∀ (w : List (Fin q)) (k : ℕ), w ≠ [] → EvenWord w → w.length ≤ 2 ^ q →
    (2 ^ q : ℝ) * (1 / 2 * logb 2 q + 11 * (logb 2 q ^ 2 / q) + 15 / q) ≤ q * (k + 1) → Cut w k := by
  have h11 : ∀ᶠ q : ℕ in atTop, logb 2 (q : ℝ) ^ 1 / q < 1 / 22 :=
    (tendsto_logb_nat_pow_div 1).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h11, tendsto_logb_nat.eventually_ge_atTop 1, eventually_pow_le 3, eventually_ge_atTop 1]
    with q h1 h2 h3 h4 w k hw he hlen hk
  set L := logb 2 (q : ℝ) with hL
  set N : ℝ := 2 ^ q with hN
  have hq : (0 : ℝ) < q := by exact_mod_cast h4
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast h4
  have hN0 : 0 < N := by positivity
  have hL0 : 0 < L := by linarith
  rw [pow_one, div_lt_iff₀ hq] at h1
  -- the length of the blocks
  have hqL : 22 < (q : ℝ) / L := by rw [lt_div_iff₀ hL0]; linarith
  have hfl : (q : ℝ) / L < ⌊(q : ℝ) / L⌋₊ + 1 := Nat.lt_floor_add_one _
  have hfl' : (⌊(q : ℝ) / L⌋₊ : ℝ) ≤ q / L := Nat.floor_le (by positivity)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ⌊(q : ℝ) / L⌋₊ = b + 10 := by
    refine ⟨⌊(q : ℝ) / L⌋₊ - 10, ?_⟩
    have : (21 : ℝ) < ⌊(q : ℝ) / L⌋₊ := by linarith
    have : 21 < ⌊(q : ℝ) / L⌋₊ := by exact_mod_cast this
    omega
  rw [hb] at hfl hfl'
  push_cast at hfl hfl'
  have hb1 : (11 : ℝ) < b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hbq : (b : ℝ) ≤ q := by
    have : (q : ℝ) / L ≤ q := div_le_self hq.le h2
    linarith
  have hV : (q : ℝ) ^ b ≤ N / q ^ 10 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    refine (logb_le_logb one_lt_two' (by positivity) (by positivity)).mp ?_
    rw [hN, logb_pow, logb_pow, logb_self_eq_one one_lt_two', mul_one]
    push_cast
    rwa [le_div_iff₀ hL0] at hfl'
  set y : ℝ := N / q ^ 3 with hy
  have hy1 : 1 ≤ y := by rw [hy, one_le_div (by positivity)]; exact h3
  have hVy : (q : ℝ) ^ b ≤ y := by
    refine hV.trans ?_
    rw [hy]
    exact div_le_div_of_nonneg_left hN0.le (by positivity) (pow_le_pow_right₀ hq1 (by norm_num))
  have hlen' : (w.length : ℝ) ≤ N := by rw [hN]; exact_mod_cast hlen
  refine cut_pairs (b := b) (m := q ^ 3) w hw he (by exact_mod_cast hb0) (by positivity) (y + 1) ?_ ?_
  · push_cast
    refine add_le_add ?_ le_rfl
    refine (Nat.cast_div_le).trans ?_
    rw [hy]
    push_cast
    refine div_le_div_of_nonneg_right (Nat.cast_div_le.trans ?_) (by positivity)
    exact (div_le_self (by positivity) (by linarith)).trans hlen'
  · rw [Fintype.card_fin]
    have s1 : √((q : ℝ) ^ b * (y + 1)) ≤ 2 * N / q ^ 6 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (q : ℝ) ^ b * (y + 1) ≤ N / q ^ 10 * (2 * y) := by gcongr; linarith
        _ = 2 * N ^ 2 / q ^ 13 := by rw [hy]; field_simp
        _ ≤ 2 * N ^ 2 / q ^ 12 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hq1 (by norm_num))
        _ ≤ 4 * N ^ 2 / q ^ 12 := by gcongr; norm_num
        _ = _ := by ring
    have s2 : ((q ^ 3 : ℕ) : ℝ) * √((q : ℝ) ^ b * (y + 1)) ≤ 2 * y := by
      push_cast
      calc (q : ℝ) ^ 3 * √((q : ℝ) ^ b * (y + 1)) ≤ q ^ 3 * (2 * N / q ^ 6) := by gcongr
        _ = 2 * y := by rw [hy]; field_simp
    have s3 : (b : ℝ) * (2 * (q : ℝ) ^ b + 2 * (((q ^ 3 : ℕ) : ℝ) * √((q : ℝ) ^ b * (y + 1)) + (y + 1)) +
        2 * (y + 1) + 1) ≤ q * (15 * y) := by
      refine mul_le_mul hbq ?_ (by positivity) hq.le
      linarith
    have s4 : (w.length : ℝ) / (2 * b) ≤ N / q * (1 / 2 * L + 11 * (L ^ 2 / q)) := by
      have t1 : q / L - 11 ≤ b := by linarith
      have t2 : 0 < q / L - 11 := by linarith
      have t3 : (1 : ℝ) / b ≤ L / q * (1 + 22 * (L / q)) := by
        rw [div_le_iff₀ hb0]
        have t4 : 0 < L / q := by positivity
        have t5 : L / q * (q / L) = 1 := by field_simp
        have t6 : L / q ≤ 1 / 22 := by rw [div_le_iff₀ hq]; linarith
        calc (1 : ℝ) ≤ L / q * (1 + 22 * (L / q)) * (q / L - 11) := by
              have : L / q * (1 + 22 * (L / q)) * (q / L - 11) =
                  L / q * (q / L) + 22 * (L / q) * (L / q * (q / L)) - 11 * (L / q) - 242 * (L / q) ^ 2 := by
                ring
              rw [this, t5]
              nlinarith
          _ ≤ _ := by gcongr
      calc (w.length : ℝ) / (2 * b) ≤ N / (2 * b) := by gcongr
        _ = N / 2 * (1 / b) := by field_simp
        _ ≤ N / 2 * (L / q * (1 + 22 * (L / q))) := by gcongr
        _ = _ := by ring
    calc _ ≤ N / q * (1 / 2 * L + 11 * (L ^ 2 / q)) + q * (15 * y) := add_le_add s4 s3
      _ = N * (1 / 2 * L + 11 * (L ^ 2 / q) + 15 / q) / q := by rw [hy]; field_simp
      _ ≤ k + 1 := by rw [div_le_iff₀ hq]; linarith

/-- **Upper bound**: if arbitrarily long words exist, then `q k / 2 ^ q ≤ (log q) / 2 + ε`. -/
theorem admits_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, Admits q k → (q : ℝ) * k / 2 ^ q ≤ 1 / 2 * logb 2 q + ε := by
  have h1 : Tendsto (fun q : ℕ => 11 * (logb 2 (q : ℝ) ^ 2 / q) + 15 / q) atTop (𝓝 0) := by
    have := ((tendsto_logb_nat_pow_div 2).const_mul 11).add (tendsto_const_div_atTop_nhds_zero_nat 15)
    simpa using this
  filter_upwards [cheap, h1.eventually (gt_mem_nhds hε)] with q h2 h3 k hk
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw, ha⟩ := hk (2 ^ q)
  obtain ⟨a, f, z, e, hf, hl, he⟩ := evenFactor w (by simpa using hw)
  refine ha a f z e (h2 f k hf he (by simpa using hl) ?_)
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h4 : (2 ^ q : ℝ) * (1 / 2 * logb 2 q + 11 * (logb 2 q ^ 2 / q) + 15 / q) ≤
      (1 / 2 * logb 2 q + ε) * 2 ^ q := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

end Tangrams
