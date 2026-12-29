import CubeCount.Family

/-! # Covers with many short cycles are rare

`card_short_le`: in `Q_p` at most `(e Q / b) ^ b exp(G p) ^ (2 ^ p)` covers have `b` cycles of length
at most `L`, where `Q = 2 e² L 2 ^ p / p`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- `log d! ≥ d log d - d`. -/
theorem le_G {d : ℕ} (hd : 0 < d) : Real.log d - 1 ≤ G d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.pow_div_factorial_le_exp (x := d) hd'.le d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h1
  rw [G, le_div_iff₀ hd']
  linarith

/-- `log d! ≤ d log d - d + 1 + log d`. -/
theorem G_le {d : ℕ} (hd : 0 < d) : G d ≤ Real.log d - 1 + (1 + Real.log d) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : Real.log d.factorial ≤ d * Real.log d - d + 1 + Real.log d := by
    clear hd'
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ d hd ih =>
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
      push_cast
      have h1 : Real.log d ≤ Real.log (d + 1) - 1 / (d + 1) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d / (d + 1) by positivity)
        rw [Real.log_div hd'.ne' (by positivity)] at this
        have e : (d : ℝ) / (d + 1) - 1 = -(1 / (d + 1)) := by field_simp; ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d + 1 by positivity)
      have e : ((d : ℝ) + 1) * (Real.log (d + 1) - 1 / (d + 1)) =
          (d + 1) * Real.log (d + 1) - 1 := by field_simp
      rw [e] at h2
      linarith
  rw [G, div_le_iff₀ hd']
  have e : (Real.log d - 1 + (1 + Real.log d) / d) * d = d * Real.log d - d + 1 + Real.log d := by
    field_simp; ring
  linarith

theorem le_exp_G {d : ℕ} (hd : 0 < d) : (d : ℝ) / Real.exp 1 ≤ Real.exp (G d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc (d : ℝ) / Real.exp 1 = Real.exp (Real.log d - 1) := by rw [Real.exp_sub, Real.exp_log hd']
    _ ≤ _ := Real.exp_le_exp.mpr (le_G hd)

/-- The short cycles. -/
def short (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) : Finset (Perm V) :=
  univ.filter fun c => c.supportFinset.card ≤ L

theorem sum_short_le {p L : ℕ} (hL : 4 * Real.exp 1 ^ 2 * L ≤ p) (hp : 0 < p) {g : ℝ}
    (hg : (p : ℝ) / Real.exp 1 ≤ g) :
    ∑ c ∈ graphCycles (cube p) ∩ short _ L, (g ^ c.supportFinset.card)⁻¹ ≤
      2 ^ p * (2 * Real.exp 1 ^ 2 * L / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he := Real.exp_pos 1
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  set θ := √(L * p) * Real.exp 1 / p with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : θ ^ 2 = Real.exp 1 ^ 2 * L / p := by
    rw [hθ, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hθ1 : θ ≤ 1 / 2 := by
    have : θ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [hθ2, div_le_iff₀ hp']; linarith
    exact (pow_le_pow_iff_left₀ hθ0 (by norm_num) two_ne_zero).mp this
  rw [← sum_fiberwise_of_maps_to (t := Ico 2 (L + 1)) (g := fun c => c.supportFinset.card)]
  · have h1 : ∀ l ∈ Ico 2 (L + 1), ∑ c ∈ (graphCycles (cube p) ∩ short _ L) with
        c.supportFinset.card = l, (g ^ c.supportFinset.card)⁻¹ ≤ 2 ^ p * θ ^ l := by
      intro l hl
      have hl' : l ≤ L := by have := (mem_Ico.mp hl).2; omega
      rw [sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2], sum_const, nsmul_eq_mul]
      have h2 : ((#{c ∈ graphCycles (cube p) ∩ short _ L | c.supportFinset.card = l} : ℕ) : ℝ) ≤
          2 ^ p * √(l * p) ^ l := by
        refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (card_cycles_le p l)
        exact filter_subset_filter _ inter_subset_left
      have h3 : √(l * p) * g⁻¹ ≤ θ := by
        have h4 : g⁻¹ ≤ Real.exp 1 / p := by
          rw [← inv_div]; exact inv_anti₀ (by positivity) hg
        rw [hθ, mul_div_assoc]
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) h4 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hp'.le
      calc _ ≤ 2 ^ p * √(l * p) ^ l * (g ^ l)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 ^ p * (√(l * p) * g⁻¹) ^ l := by rw [mul_pow, inv_pow]; ring
        _ ≤ _ := by gcongr
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (geom_sum_Ico_le_of_lt_one hθ0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith), hθ2]
    have : (0 : ℝ) ≤ Real.exp 1 ^ 2 * L / p := by positivity
    have e : 2 * Real.exp 1 ^ 2 * L / p = 2 * (Real.exp 1 ^ 2 * L / p) := by ring
    rw [e]
    nlinarith
  · intro c hc
    obtain ⟨h1, h2⟩ := mem_inter.mp hc
    have h3 := (mem_graphCycles.mp h1).1.two_le_card_supportFinset
    have h4 := (mem_filter.mp h2).2
    exact mem_Ico.mpr ⟨h3, by omega⟩

/-- `b! ≥ (b/e)^b`. -/
theorem factorial_ge (b : ℕ) : ((b : ℝ) / Real.exp 1) ^ b ≤ b.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := b) b.cast_nonneg b
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast b.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_natCast_mul, mul_one]
  linarith

theorem card_short_le {p L b : ℕ} (hL : 4 * Real.exp 1 ^ 2 * L ≤ p) (hp : 0 < p) (hb : 0 < b) :
    (#{σ ∈ cov (graphCycles (cube p)) univ | b ≤ (σ.cycleFactorsFinset ∩ short _ L).card} : ℝ) ≤
      (2 ^ p * (2 * Real.exp 1 ^ 3 * L / p) / b) ^ b * Real.exp (G p) ^ 2 ^ p := by
  have h := card_marked (graphCycles (cube p)) (short _ L) (M := 1) (g := Real.exp (G p))
    zero_le_one (Real.exp_pos _) (fun U => by
      rw [one_mul]; exact card_cov_le (fun v => (card_nbrs v).le) U) b univ
  refine h.trans ?_
  rw [one_mul, card_univ]
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := sum_short_le hL hp (le_exp_G hp)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < ((b : ℝ) / Real.exp 1) ^ b := by positivity
  calc _ ≤ (2 ^ p * (2 * Real.exp 1 ^ 2 * L / p)) ^ b / ((b : ℝ) / Real.exp 1) ^ b := by
        refine div_le_div₀ (by positivity) ?_ h2 (factorial_ge b)
        exact pow_le_pow_left₀ (sum_nonneg fun c _ => by positivity) h1 b
    _ = _ := by
        rw [← div_pow]
        congr 1
        field_simp

end CubeCount
