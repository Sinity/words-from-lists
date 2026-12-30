import Limits.Tail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace WordLimits
open Filter Real Topology

def moment (j : ℕ) : ℝ := 2^j * Gamma (1+(j:ℝ)/2)

lemma moment_one : moment 1 = √π := by
  unfold moment
  rw [Nat.cast_one,add_comm,Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq]
  ring

lemma step (j : ℕ) : moment (j+2) = 2*((j:ℝ)+2) * moment j := by
  unfold moment
  push_cast
  rw [show 1+((j:ℝ)+2)/2 = (1+j/2)+1 by ring,Real.Gamma_add_one (by positivity),pow_add]
  ring

lemma scale : ∀ j : ℕ, Tendsto (fun n : ℕ => (Pairs.mu n j : ℝ) / (√(n:ℝ))^j)
    atTop (𝓝 (moment j))
  | 0 => by simp [Pairs.mu,moment]
  | 1 => by simpa [Pairs.mu,moment_one] using z_limit
  | j+2 => by
    rw [step]
    apply ((scale j).const_mul (2*((j:ℝ)+2))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a : (0:ℝ) < n := by exact_mod_cast hn
    rw [Pairs.mu,pow_add,Real.sq_sqrt a.le]
    push_cast
    field_simp
    <;> ring

theorem moments (j : ℕ) :
    Tendsto (fun n : ℕ => (Pairs.mean n j : ℝ) / (√(n:ℝ))^j)
      atTop (𝓝 (2^j * Gamma (1+(j:ℝ)/2))) := by
  obtain ⟨C,h⟩ := Pairs.moments j
  let r (n : ℕ) := (Pairs.mean n j : ℝ) / (Pairs.mu n j : ℝ)
  have z : Tendsto (fun n => r n - 1) atTop (𝓝 0) := by
    apply vanishing (C := C)
    intro n hn
    unfold r
    have d := (Rat.cast_le (K := ℝ)).mpr (h n hn)
    push_cast at d
    exact d
  have g : Tendsto r atTop (𝓝 1) := by simpa using z.add_const 1
  have t := g.mul (scale j)
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [g.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
  have a : (Pairs.mu n j : ℝ) ≠ 0 := by
    intro e
    simp [r,e] at hn
  dsimp [r]
  rw [← mul_div_assoc,div_mul_cancel₀ _ a]

theorem mean :
    Tendsto (fun n : ℕ => (Pairs.mean n 1 : ℝ) / √(π*n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (Pairs.mean n 1 : ℝ) / √(n:ℝ)) atTop (𝓝 (√π)) := by
    rw [← moment_one]
    simpa only [moment,pow_one] using moments 1
  have g := h.div_const (√π)
  rw [div_self (Real.sqrt_pos.mpr pi_pos).ne'] at g
  apply g.congr'
  filter_upwards with n
  rw [Real.sqrt_mul pi_pos.le,div_div,mul_comm (√π)]

open Set MeasureTheory

/-- The limiting variable is 2√t under the unit exponential density. -/
theorem law_tail {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (Pairs.share n (threshold x n) : ℝ)) atTop
      (𝓝 (∫ t : ℝ in {t | 0 < t ∧ x < 2 * √t}, exp (-t))) := by
  have e : {t : ℝ | 0 < t ∧ x < 2 * √t} = Ioi (x^2/4) := by
    ext t
    change 0 < t ∧ x < 2 * √t ↔ x^2/4 < t
    constructor
    · rintro ⟨ht,h⟩
      nlinarith [Real.sq_sqrt ht.le,mul_pos (sub_pos.mpr h) (by linarith : 0 < 2 * √t + x)]
    · intro h
      have ht : 0 < t := by nlinarith
      exact ⟨ht,by nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg t]⟩
  rw [e,integral_exp_neg_Ioi,← neg_div]
  exact tail hx

theorem law_moments (j : ℕ) :
    Tendsto (fun n : ℕ => (Pairs.mean n j : ℝ) / (√(n:ℝ))^j)
      atTop (𝓝 (∫ t : ℝ in Ioi 0, exp (-t) * (2 * √t)^j)) := by
  have e : (∫ t : ℝ in Ioi 0, exp (-t) * (2 * √t)^j) = moment j := by
    rw [moment,Real.Gamma_eq_integral (by positivity),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change exp (-t) * (2 * √t)^j = 2^j * (exp (-t) * t^(1 + (j:ℝ)/2 - 1))
    rw [mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (le_of_lt (mem_Ioi.mp ht)),
      show (1:ℝ)/2*j = 1+(j:ℝ)/2-1 by ring]
    ring
  rw [e]
  exact moments j

#print axioms moments
#print axioms mean
#print axioms law_tail
#print axioms law_moments
end WordLimits
