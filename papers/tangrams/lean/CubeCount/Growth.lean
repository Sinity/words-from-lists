import CubeCount.Short

/-! # The growth rate

`lower_main`: an explicit lower bound for `H (p + 1)`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- At most `2 ^ d / L` cycles have more than `L` vertices. -/
theorem card_long {V : Type*} [Fintype V] [DecidableEq V] (σ : Perm V) (L : ℕ) :
    (σ.cycleFactorsFinset \ short V L).card * L ≤ Fintype.card V := by
  have h1 : ∑ c ∈ σ.cycleFactorsFinset, c.supportFinset.card = σ.supportFinset.card := by
    rw [← sum_cycleType, cycleType_def]; rfl
  calc (σ.cycleFactorsFinset \ short V L).card * L
      ≤ ∑ c ∈ σ.cycleFactorsFinset \ short V L, c.supportFinset.card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun c hc => ?_
        have := (mem_sdiff.mp hc).2
        simp only [short, mem_filter, mem_univ, true_and, not_le] at this
        exact this.le
    _ ≤ ∑ c ∈ σ.cycleFactorsFinset, c.supportFinset.card :=
        sum_le_sum_of_subset sdiff_subset
    _ ≤ _ := by rw [h1]; exact card_le_univ _

/-- Sums of binomial coefficients. -/
theorem sum_choose_le (N m : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (∑ i ∈ range (m + 1), (N.choose i : ℝ)) ≤ L ^ m * Real.exp (N / L) := by
  have hL0 : 0 < L := by linarith
  have h1 : ∀ i ∈ range (m + 1), (N.choose i : ℝ) ≤ L ^ m * ((1 / L) ^ i * N.choose i) := by
    intro i hi
    have h2 : 1 ≤ L ^ m * (1 / L) ^ i := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ hL (by have := mem_range.mp hi; omega)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h2
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : ∑ i ∈ range (m + 1), (1 / L) ^ i * (N.choose i : ℝ) ≤
      ∑ i ∈ range (max m N + 1), (1 / L) ^ i * (N.choose i : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by positivity
  have h4 : ∑ i ∈ range (max m N + 1), (1 / L) ^ i * (N.choose i : ℝ) =
      ∑ i ∈ range (N + 1), (1 / L) ^ i * (N.choose i : ℝ) := by
    refine (sum_subset (range_mono (by omega)) fun i _ hi => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
    simp
  rw [h4] at h3
  refine h3.trans ?_
  have h5 := add_pow (1 / L) 1 N
  simp only [one_pow, mul_one] at h5
  rw [← h5]
  calc (1 / L + 1) ^ N ≤ Real.exp (1 / L) ^ N :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem two_pow_ge (u : ℕ) (hu : 2 ≤ u) : u + 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u _ ih => rw [pow_succ]; omega

theorem pow64_ge (u : ℕ) (hu : 1 ≤ u) : 2 * (8 * u + 9) ≤ 64 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u _ ih => rw [pow_succ]; omega

theorem exp_bound : 2 * Real.exp 1 ^ 3 / 256 ≤ Real.exp (-1) := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [Real.exp_neg, div_le_iff₀ (by norm_num), ← div_eq_inv_mul, le_div_iff₀ h0]
  have : Real.exp 1 ^ 2 ≤ 7.4 := by nlinarith
  nlinarith [mul_le_mul this this (by positivity) (by norm_num)]

/-- Many covers with few cycles. -/
theorem many_good {u p : ℕ} (hu : 2 ≤ u) (h1 : 2 ^ (8 * u) ≤ p) (h2 : p < 2 ^ (8 * (u + 1))) :
    ∃ 𝒢 : Finset (Perm (Fin p → Bool)), (∀ σ ∈ 𝒢, ∀ v, (cube _).Adj v (σ v)) ∧
      (∀ σ ∈ 𝒢, σ.cycleFactorsFinset.card ≤ 2 * 2 ^ (p - 2 * u)) ∧
      1 / 2 * Real.exp (2 ^ p * (Real.log p - 1)) ≤ 𝒢.card := by
  classical
  have hup : 8 * u < p := lt_of_lt_of_le Nat.lt_two_pow_self h1
  have hp0 : 0 < p := by omega
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  set b := 2 ^ (p - 2 * u) with hb
  set L := 2 ^ (2 * u) with hL
  have hbL : b * L = 2 ^ p := by rw [hb, hL, ← pow_add]; congr 1; omega
  have hbL' : (b : ℝ) * L = 2 ^ p := by exact_mod_cast hbL
  have hb0 : 0 < b := by positivity
  have hL0 : 0 < L := by positivity
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  have he := Real.exp_pos 1
  -- sizes
  have hLp : (L : ℝ) ^ 2 * 2 ^ (4 * u) ≤ p := by
    have : L ^ 2 * 2 ^ (4 * u) ≤ p := by
      rw [hL, ← pow_mul, ← pow_add]
      refine le_trans (le_of_eq ?_) h1
      congr 1; ring
    exact_mod_cast this
  have h256 : (256 : ℝ) ≤ 2 ^ (4 * u) := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL2 : 256 * (L : ℝ) ^ 2 ≤ p := by nlinarith [sq_nonneg (L : ℝ)]
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have he2 : Real.exp 1 ^ 2 ≤ 7.4 := by nlinarith [Real.exp_one_lt_d9]
  have h4 : 4 * Real.exp 1 ^ 2 * L ≤ p := by nlinarith
  -- the two bounds
  have lower := le_card_cov (Γ := cube p) hp0 card_nbrs
  have upper := card_short_le h4 hp0 hb0
  have cV : Fintype.card (Fin p → Bool) = 2 ^ p := by simp
  rw [cV] at lower
  have e1 : ((p : ℝ) / Real.exp 1) ^ 2 ^ p = Real.exp (2 ^ p * (Real.log p - 1)) := by
    have : (p : ℝ) / Real.exp 1 = Real.exp (Real.log p - 1) := by
      rw [Real.exp_sub, Real.exp_log hp]
    rw [this, ← Real.exp_natCast_mul]; push_cast; rfl
  rw [e1] at lower
  have logp : Real.log p ≤ 8 * (u + 1) := by
    have h3 : (p : ℝ) ≤ 2 ^ (8 * (u + 1)) := by exact_mod_cast h2.le
    have h5 := Real.log_le_log hp h3
    rw [Real.log_pow] at h5
    push_cast at h5
    have := Real.log_two_lt_d9
    nlinarith [show (0 : ℝ) ≤ u by positivity]
  have bad : (#{σ ∈ cov (graphCycles (cube p)) univ | b ≤ (σ.cycleFactorsFinset ∩ short _ L).card} :
      ℝ) ≤ 1 / 2 * Real.exp (2 ^ p * (Real.log p - 1)) := by
    refine upper.trans ?_
    have f1 : 2 ^ p * (2 * Real.exp 1 ^ 3 * L / p) / b ≤ Real.exp (-1) := by
      rw [← hbL']
      have : (b : ℝ) * L * (2 * Real.exp 1 ^ 3 * L / p) / b = 2 * Real.exp 1 ^ 3 * (L ^ 2 / p) := by
        field_simp
      rw [this]
      refine le_trans ?_ exp_bound
      have h5 : (L : ℝ) ^ 2 / p ≤ 1 / 256 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
      calc 2 * Real.exp 1 ^ 3 * ((L : ℝ) ^ 2 / p) ≤ 2 * Real.exp 1 ^ 3 * (1 / 256) := by gcongr
        _ = _ := by ring
    have f2 : Real.exp (G p) ^ 2 ^ p ≤
        Real.exp (2 ^ p * (Real.log p - 1) + 2 ^ p * ((1 + Real.log p) / p)) := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_add]
      push_cast
      exact mul_le_mul_of_nonneg_left (G_le hp0) (by positivity)
    have f3 : (2 : ℝ) ^ p * ((1 + Real.log p) / p) ≤ b / 2 := by
      rw [← hbL', mul_assoc]
      have : (L : ℝ) * ((1 + Real.log p) / p) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hp]
        have h5 : 2 * ((L : ℝ) * (8 * u + 9)) ≤ p := by
          have : 2 * (L * (8 * u + 9)) ≤ p := by
            calc 2 * (L * (8 * u + 9)) = L * (2 * (8 * u + 9)) := by ring
              _ ≤ L * 64 ^ u := Nat.mul_le_mul_left _ (pow64_ge u (by omega))
              _ = 2 ^ (8 * u) := by
                rw [hL, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
              _ ≤ p := h1
          exact_mod_cast this
        nlinarith
      calc (b : ℝ) * (L * ((1 + Real.log p) / p)) ≤ b * (1 / 2) := by gcongr
        _ = _ := by ring
    have f4 : (2 : ℝ) ≤ b := by
      have : 2 ^ 1 ≤ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have f5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc _ ≤ Real.exp (-1) ^ b *
          Real.exp (2 ^ p * (Real.log p - 1) + 2 ^ p * ((1 + Real.log p) / p)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) f1 b) f2 (by positivity) (by positivity)
      _ = Real.exp (-b + (2 ^ p * (Real.log p - 1) + 2 ^ p * ((1 + Real.log p) / p))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1 + 2 ^ p * (Real.log p - 1)) := by
          rw [Real.exp_le_exp]; linarith
      _ = Real.exp (-1) * Real.exp (2 ^ p * (Real.log p - 1)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right f5 (Real.exp_pos _).le
  refine ⟨(cov (graphCycles (cube p)) univ).filter
    fun σ => ¬b ≤ (σ.cycleFactorsFinset ∩ short _ L).card, ?_, ?_, ?_⟩
  · intro σ hσ v
    exact (mem_cov_graph.mp (mem_filter.mp hσ).1).2 v (mem_univ v)
  · intro σ hσ
    have h5 := (mem_filter.mp hσ).2
    have h6 := card_long σ L
    rw [cV, ← hbL] at h6
    have h7 := Nat.le_of_mul_le_mul_right h6 hL0
    have h8 := card_inter_add_card_sdiff σ.cycleFactorsFinset (short (Fin p → Bool) L)
    omega
  · have h5 := card_filter_add_card_filter_not (s := cov (graphCycles (cube p)) univ)
      (fun σ => b ≤ (σ.cycleFactorsFinset ∩ short _ L).card)
    have h6 := congrArg (Nat.cast (R := ℝ)) h5
    rw [Nat.cast_add] at h6
    linarith

/-- **Explicit lower bound**, `u` about `log₂ p / 8`. -/
theorem lower_main {u p : ℕ} (hu : 2 ≤ u) (h1 : 2 ^ (8 * u) ≤ p) (h2 : p < 2 ^ (8 * (u + 1))) :
    0 < H (p + 1) ∧ Real.log p - 1 - 100 * (u + 1) ^ 2 / 2 ^ u ≤
      Real.log (H (p + 1)) / 2 ^ (p + 1) := by
  obtain ⟨𝒢, g1, g2, g3⟩ := many_good hu h1 h2
  have hup : 8 * u < p := lt_of_lt_of_le Nat.lt_two_pow_self h1
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set b := 2 ^ (p - 2 * u) with hb
  set s := 2 ^ u * (2 ^ (p - 2 * u) + 2 * b * (u + 1)) with hs
  have hbL : b * 2 ^ (2 * u) = 2 ^ p := by rw [hb, ← pow_add]; congr 1; omega
  have hbL' : (b : ℝ) * 2 ^ (2 * u) = 2 ^ p := by exact_mod_cast hbL
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ b)
  have key := hamilton_lower (p := p) (a := p - 2 * u - 1) (r := u) (j := u - 1) (m := 2 * b) (s := s)
    (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact two_pow_ge u hu)
    (by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]) 𝒢 g1 g2
  set T := (∑ i ∈ range (2 * b + 1), (2 ^ p).choose i) * p ^ (2 * s) with hT
  have g0 : (0 : ℝ) < 𝒢.card := lt_of_lt_of_le (by positivity) g3
  have key' : (𝒢.card : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 * H (p + 1) := by exact_mod_cast key
  have hpos : (0 : ℝ) < (T : ℝ) ^ 2 * H (p + 1) := lt_of_lt_of_le (by positivity) key'
  have hT0 : (0 : ℝ) < T := by
    rcases (Nat.cast_nonneg T : (0 : ℝ) ≤ T).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hH0 : (0 : ℝ) < H (p + 1) := by
    rcases (Nat.cast_nonneg (H (p + 1)) : (0 : ℝ) ≤ H (p + 1)).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  refine ⟨by exact_mod_cast hH0, ?_⟩
  have logkey := Real.log_le_log (by positivity) key'
  rw [Real.log_mul (by positivity) hH0.ne', Real.log_pow, Real.log_pow] at logkey
  push_cast at logkey
  have logG := Real.log_le_log (by positivity) g3
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at logG
  have l2 := Real.log_two_lt_d9
  have l2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have logp : Real.log p ≤ 8 * (u + 1) := by
    have h3 : (p : ℝ) ≤ 2 ^ (8 * (u + 1)) := by exact_mod_cast h2.le
    have h5 := Real.log_le_log hp h3
    rw [Real.log_pow] at h5
    push_cast at h5
    nlinarith
  have logp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  -- the number of possible boundary data
  have logT : Real.log T ≤ b * (4 * u + 1) + 2 * s * (8 * (u + 1)) := by
    have h3 := sum_choose_le (2 ^ p) (2 * b) (L := 2 ^ (2 * u)) (one_le_pow₀ (by norm_num))
    have h4 : ((2 ^ p : ℕ) : ℝ) / 2 ^ (2 * u) = b := by
      push_cast; rw [← hbL']; field_simp
    rw [h4] at h3
    have h5 : (T : ℝ) ≤ (2 ^ (2 * u)) ^ (2 * b) * Real.exp b * p ^ (2 * s) := by
      rw [hT]; push_cast
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    refine (Real.log_le_log hT0 h5).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h6 : (2 : ℝ) * s * Real.log p ≤ 2 * s * (8 * (u + 1)) :=
      mul_le_mul_of_nonneg_left logp (by positivity)
    have h7 : 2 * (b : ℝ) * (2 * u * Real.log 2) ≤ b * (4 * u) := by
      have : (b : ℝ) * u * Real.log 2 ≤ b * u * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hsr : (s : ℝ) = b * (2 ^ u * (2 * u + 3)) := by
    rw [hs, hb]; push_cast; ring
  have hn : (0 : ℝ) < 2 ^ p := by positivity
  rw [le_div_iff₀ (by positivity), pow_succ (2 : ℝ) p]
  have hU : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
  have e2 : (2 : ℝ) ^ p = b * (2 ^ u * 2 ^ u) := by
    rw [← hbL', ← pow_add]; congr 2; ring
  have e3 : 100 * ((u : ℝ) + 1) ^ 2 / 2 ^ u * 2 ^ p = b * (2 ^ u * (100 * (u + 1) ^ 2)) := by
    rw [e2]; field_simp
  have total : Real.log 2 + (b * (4 * u + 1) + 2 * s * (8 * (u + 1))) ≤
      b * (2 ^ u * (100 * (u + 1) ^ 2)) := by
    rw [hsr]
    have h8 : Real.log 2 + (b * (4 * u + 1) + 2 * (b * (2 ^ u * (2 * u + 3))) * (8 * (u + 1))) ≤
        b * (2 ^ u * (1 + (4 * u + 1) + 16 * (2 * u + 3) * (u + 1))) := by
      have a1 : Real.log 2 ≤ b * 2 ^ u := by nlinarith
      have a2 : (b : ℝ) * (4 * u + 1) ≤ b * (2 ^ u * (4 * u + 1)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hU) (by positivity)
      nlinarith
    refine h8.trans ?_
    gcongr
    nlinarith
  have e4 : (Real.log p - 1 - 100 * ((u : ℝ) + 1) ^ 2 / 2 ^ u) * (2 ^ p * 2) =
      2 * (2 ^ p * (Real.log p - 1)) - 2 * (100 * ((u : ℝ) + 1) ^ 2 / 2 ^ u * 2 ^ p) := by ring
  rw [e4, e3]
  linarith

theorem upper_main {d : ℕ} (hd : 0 < d) (h : 0 < H d) :
    Real.log (H d) / 2 ^ d ≤ Real.log d - 1 + (1 + Real.log d) / d := by
  have h0 : (0 : ℝ) < H d := by exact_mod_cast h
  have h1 := Real.log_le_log h0 (H_le d)
  rw [Real.log_pow, Real.log_exp] at h1
  push_cast at h1
  refine le_trans ?_ (G_le hd)
  rw [div_le_iff₀ (by positivity)]
  linarith

open Filter Topology in
/-- `log H(d) / 2 ^ d = log d - 1 + o(1)`. -/
theorem growth_log : (∀ᶠ d in atTop, 0 < H d) ∧
    Tendsto (fun d : ℕ => Real.log (H d) / 2 ^ d - (Real.log d - 1)) atTop (𝓝 0) := by
  let U : ℕ → ℕ := fun d => Nat.log 2 (d - 1) / 8
  have hU : Tendsto U atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [eventually_ge_atTop (2 ^ (8 * M) + 1)] with d hd
    have : 8 * M ≤ Nat.log 2 (d - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    change M ≤ Nat.log 2 (d - 1) / 8
    omega
  have low : ∀ᶠ d in atTop, 0 < H d ∧ Real.log ((d - 1 : ℕ) : ℝ) - 1 -
      100 * ((U d : ℝ) + 1) ^ 2 / 2 ^ U d ≤ Real.log (H d) / 2 ^ d := by
    filter_upwards [hU.eventually_ge_atTop 2, eventually_ge_atTop 2] with d h1 h2
    have h3 : d - 1 ≠ 0 := by omega
    have h4 : 2 ^ (8 * U d) ≤ d - 1 :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 h3)
    have h5 : d - 1 < 2 ^ (8 * (U d + 1)) :=
      (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by simp only [U]; omega))
    have := lower_main h1 h4 h5
    rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨low.mono fun _ h => h.1, ?_⟩
  -- the error terms
  have t1 : Tendsto (fun d : ℕ => Real.log ((d - 1 : ℕ) : ℝ) - Real.log d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => (((d - 1 : ℕ) : ℝ) / d)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun d : ℕ => 1 - 1 / (d : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have : (0 : ℝ) < d := by exact_mod_cast hd
      rw [Nat.cast_sub hd]
      field_simp
      simp
    have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have a : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
    have b : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact Real.log_div a b
  have t2 : Tendsto (fun d : ℕ => 100 * ((U d : ℝ) + 1) ^ 2 / 2 ^ U d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℕ => 100 * ((u : ℝ) + 1) ^ 2 / 2 ^ u) atTop (𝓝 0) := by
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (r := (2 : ℝ)) (by norm_num)
      have h3 := ((tendsto_add_atTop_iff_nat 1).mpr h2).const_mul 200
      rw [mul_zero] at h3
      refine h3.congr fun u => ?_
      push_cast
      rw [pow_succ]
      field_simp
      ring
    exact h1.comp hU
  have t3 : Tendsto (fun d : ℕ => (1 + Real.log d) / d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (h1.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h2
    refine h2.congr fun d => ?_
    simp only [Function.comp]
    ring
  have t4 := t1.sub t2
  rw [sub_zero] at t4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t4 t3 ?_ ?_
  · filter_upwards [low] with d hd
    linarith [hd.2]
  · filter_upwards [low, eventually_gt_atTop 0] with d hd h0
    linarith [upper_main h0 hd.1]

open Filter Topology in
/-- **Theorem (problem P12).** `H(d) ^ (1 / 2 ^ d) = (1 + o(1)) d / e`, where `H d` is the number of
Hamilton cycles of the `d`-dimensional hypercube, counted as edge sets. -/
theorem growth_rate : Tendsto (fun d : ℕ => (H d : ℝ) ^ (1 / 2 ^ d : ℝ) / (d / Real.exp 1))
    atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := growth_log
  have h3 := (Real.continuous_exp.tendsto 0).comp h2
  rw [Real.exp_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h1, eventually_gt_atTop 0] with d hd h0
  have a : (0 : ℝ) < H d := by exact_mod_cast hd
  have b : (0 : ℝ) < d := by exact_mod_cast h0
  simp only [Function.comp]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log b, Real.rpow_def_of_pos a]
  congr 2
  ring

end CubeCount
