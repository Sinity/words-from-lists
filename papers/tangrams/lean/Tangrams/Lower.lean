import Tangrams.Long
import Tangrams.Cycles
import Tangrams.Upper
import CubeCount.Growth

/-! # The lower bound for `K` -/

namespace Tangrams
open Filter Topology Real CubeCount

/-- The number of markers. -/
noncomputable def mark (q : ℕ) : ℕ := ⌈logb 2 (q : ℝ)⌉₊

theorem tendsto_mark : Tendsto mark atTop atTop :=
  (tendsto_nat_ceil_atTop).comp tendsto_logb_nat

theorem mark_div : Tendsto (fun q : ℕ => (mark q : ℝ) / q) atTop (𝓝 0) := by
  have h := (tendsto_logb_nat_pow_div 1).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun q => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (mark q : ℝ) < logb 2 q + 1 := Nat.ceil_lt_add_one (logb_nonneg one_lt_two' hq1)
  rw [← add_div, pow_one]
  exact div_le_div_of_nonneg_right h1.le (by linarith)

theorem le_two_pow_mark {q : ℕ} (hq : 1 ≤ q) : (q : ℝ) ≤ 2 ^ mark q := by
  have hq1 : (0 : ℝ) < q := by exact_mod_cast hq
  refine (logb_le_logb one_lt_two' hq1 (by positivity)).mp ?_
  rw [logb_pow, logb_self_eq_one one_lt_two', mul_one]
  exact Nat.le_ceil _

theorem mark_lt : ∀ᶠ q : ℕ in atTop, 2 * mark q < q := by
  filter_upwards [mark_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop 1]
    with q h hq
  have hq1 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_iff₀ hq1] at h
  have : (2 * mark q : ℝ) < q := by linarith
  exact_mod_cast this

theorem tendsto_rest : Tendsto (fun q => q - mark q) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [mark_lt, eventually_ge_atTop (2 * M)] with q h1 h2
  omega

theorem log_rest : Tendsto (fun q : ℕ => log ((q - mark q : ℕ) : ℝ) - log q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ => 1 - (mark q : ℝ) / q) atTop (𝓝 1) := by
    simpa using mark_div.const_sub 1
  have h2 := (continuousAt_log (one_ne_zero)).tendsto.comp h1
  rw [log_one] at h2
  refine h2.congr' ?_
  filter_upwards [mark_lt, eventually_ge_atTop 1] with q h3 hq
  have hq1 : (0 : ℝ) < q := by exact_mod_cast hq
  have h4 : ((q - mark q : ℕ) : ℝ) = q - mark q := Nat.cast_sub (by omega)
  have h5 : (2 * mark q : ℝ) < q := by exact_mod_cast h3
  have h6 : (0 : ℝ) ≤ mark q := Nat.cast_nonneg _
  simp only [Function.comp]
  rw [h4, ← log_div (by linarith) hq1.ne', sub_div, div_self hq1.ne']

/-- **Lower bound**: if `q k / 2 ^ q ≤ (log q) / 2 - log e - ε`, then arbitrarily long words exist. -/
theorem admits_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, (q : ℝ) * k / 2 ^ q ≤ 1 / 2 * logb 2 q - logb 2 (exp 1) - ε →
      Admits q k := by
  obtain ⟨g1, g2⟩ := growth_log
  have l2 : 0 < log 2 := log_pos one_lt_two'
  set δ : ℝ := ε * log 2 / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  -- the count of cycles
  have c1 : ∀ᶠ q : ℕ in atTop, -δ < log (H (q - mark q)) / 2 ^ (q - mark q) -
      (log ((q - mark q : ℕ) : ℝ) - 1) :=
    (g2.comp tendsto_rest).eventually (lt_mem_nhds (by linarith))
  have c2 : ∀ᶠ q : ℕ in atTop, -δ < log ((q - mark q : ℕ) : ℝ) - log q :=
    log_rest.eventually (lt_mem_nhds (by linarith))
  -- small terms
  have c3 : ∀ᶠ q : ℕ in atTop, 4 * log 2 * ((q : ℝ) ^ 1 / 2 ^ q) < δ := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two').const_mul (4 * log 2)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ0)
  have c4 : ∀ᶠ q : ℕ in atTop, log 2 * (logb 2 (q : ℝ) ^ 1 / q) < δ := by
    have := (tendsto_logb_nat_pow_div 1).const_mul (log 2)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ0)
  have c5 : ∀ᶠ q : ℕ in atTop, log 8 * ((1 / 2 : ℝ) ^ (q - mark q)) < δ := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp tendsto_rest).const_mul (log 8)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ0)
  filter_upwards [c1, c2, c3, c4, c5, tendsto_rest.eventually g1, tendsto_mark.eventually g1, mark_lt,
    eventually_ge_atTop 1, tendsto_mark.eventually_ge_atTop 1, tendsto_rest.eventually_ge_atTop 1]
    with q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 k hk
  have hq : (0 : ℝ) < q := by exact_mod_cast h9
  have hTq := le_two_pow_mark h9
  set a := mark q with ha
  set p := q - a with hp
  have hpa : p + a = q := by omega
  obtain ⟨P, p1, p2, p3⟩ := cycle_words p
  obtain ⟨g, hg⟩ := markers h7
  have card : Fintype.card (Fin p ⊕ Fin a) = q := by simp [hpa]
  refine admits_of (α := Fin p ⊕ Fin a) card.le ?_
  refine long_words (B := 2 ^ p) (T := 2 ^ a) (by calc 2 = 2 ^ 1 := rfl
                                                  _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h11)
    (by calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h10)
    (Finset.card_pos.mp (by rw [p1]; exact h6)) p2 p3 g hg (by rw [card]; exact h9) ?_
  rw [card, p1]
  push_cast
  have hTB : (2 : ℝ) ^ a * 2 ^ p = 2 ^ q := by rw [← pow_add, add_comm, hpa]
  rw [hTB, log_pow]
  have hlogq : log 2 * logb 2 q = log q := by rw [logb, mul_div_cancel₀ _ l2.ne']
  have hloge : log 2 * logb 2 (exp 1) = 1 := by rw [logb, log_exp, mul_one_div_cancel l2.ne']
  have t1 : ((k : ℝ) + 4) * (q * log 2 / 2 ^ q) ≤ 1 / 2 * log q - 1 - 8 * δ + δ := by
    have e1 : ((k : ℝ) + 4) * (q * log 2 / 2 ^ q) =
        log 2 * (q * k / 2 ^ q) + 4 * log 2 * ((q : ℝ) ^ 1 / 2 ^ q) := by ring
    have e2 : log 2 * (q * k / 2 ^ q) ≤ 1 / 2 * log q - 1 - 8 * δ := by
      calc log 2 * (q * k / 2 ^ q) ≤ log 2 * (1 / 2 * logb 2 q - logb 2 (exp 1) - ε) := by gcongr
        _ = 1 / 2 * (log 2 * logb 2 q) - log 2 * logb 2 (exp 1) - ε * log 2 := by ring
        _ = _ := by rw [hlogq, hloge, hδ]; ring
    rw [e1]; linarith
  have t2 : (1 : ℝ) / 2 ^ a * log q ≤ δ := by
    have : (0 : ℝ) ≤ log q := log_nonneg (by exact_mod_cast h9)
    calc (1 : ℝ) / 2 ^ a * log q ≤ 1 / q * log q := by gcongr
      _ = log 2 * (logb 2 (q : ℝ) ^ 1 / q) := by rw [← hlogq]; ring
      _ ≤ δ := h4.le
  have t3 : log 8 / 2 ^ p ≤ δ := by
    refine le_of_eq_of_le ?_ h5.le
    rw [one_div, inv_pow, div_eq_mul_inv]
  have t4 : (1 / 2 + 1 / 2 ^ a) * log q = 1 / 2 * log q + 1 / 2 ^ a * log q := by ring
  rw [t4]
  linarith

end Tangrams
