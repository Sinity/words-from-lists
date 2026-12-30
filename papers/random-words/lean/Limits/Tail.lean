import Limits.Wallis
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! The finite rational bounds have the form n · error² ≤ C.
The positive integer threshold for a strict tail is floor(x√n)+1. -/
noncomputable section
namespace WordLimits
open Filter Real Topology

lemma vanishing {f : ℕ → ℝ} {C : ℝ} (h : ∀ n : ℕ, 0 < n → (n:ℝ) * (f n)^2 ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have sq : Tendsto (fun n => (f n)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ g
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h n hn
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (by simpa [Real.sqrt_sq_eq_abs,Function.comp_def] using sq.sqrt)

def threshold (x : ℝ) (n : ℕ) := ⌊x * √(n:ℝ)⌋₊ + 1

lemma floor_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (threshold x n : ℝ) / √(n:ℝ)) atTop (𝓝 x) := by
  have h := (tendsto_nat_floor_mul_div_atTop hx).comp root_large
  have g : Tendsto (fun n : ℕ => 1 / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_large
  simpa only [threshold,Nat.cast_add,Nat.cast_one,add_div,Function.comp_def,add_zero] using h.add g

lemma exponential {x : ℝ} {m : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (m n : ℝ) / √(n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (1-1/(4*(n:ℝ)))^(m n * m n)) atTop (𝓝 (exp (-(x^2)/4))) := by
  have g := (Real.tendsto_mul_log_one_add_div_atTop (-1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have e := (Real.continuous_exp.tendsto _).comp ((h.pow 2).mul g)
  rw [show x^2 * (-1/4) = -(x^2)/4 by ring] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : 0 < 1-1/(4*(n:ℝ)) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]))
  simp only [Function.comp_apply,div_pow,sq_sqrt a.le]
  rw [show 1+(-1/4)/(n:ℝ) = 1-1/(4*n) by ring,
    show (m n : ℝ)^2 / n * (n * log (1-1/(4*(n:ℝ)))) =
      ((m n * m n : ℕ) : ℝ) * log (1-1/(4*(n:ℝ))) by push_cast; field_simp,
    exp_natCast_mul,exp_log b]

theorem tail {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (Pairs.share n (threshold x n) : ℝ)) atTop
      (𝓝 (exp (-(x^2)/4))) := by
  obtain ⟨C,h⟩ := Pairs.limit_law
  let m := threshold x
  have g : Tendsto (fun n : ℕ => (Pairs.share n (m n) : ℝ) -
      (1-1/(4*(n:ℝ)))^(m n*m n)) atTop (𝓝 0) := by
    apply vanishing (C := C)
    intro n hn
    have d := (Rat.cast_le (K := ℝ)).mpr (h n (m n) hn)
    push_cast at d
    exact d
  simpa only [sub_add_cancel,zero_add] using g.add (exponential (m := m) (floor_limit hx))

#print axioms tail
end WordLimits
