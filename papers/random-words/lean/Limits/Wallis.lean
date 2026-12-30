import Pairs
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the rational Wallis identity to the count asymptotic. -/
noncomputable section
namespace WordLimits
open Real Filter Topology

lemma wallis (n : ℕ) : (Pairs.wallis n : ℝ) = Real.Wallis.W n := by
  induction n with
  | zero => simp [Pairs.wallis,Real.Wallis.W]
  | succ n ih =>
    rw [Pairs.wallis,Real.Wallis.W_succ]
    push_cast
    rw [ih]
    congr 1
    have e : 4 * ((n:ℝ)+1) * (n+1) - 1 = (2*n+1)*(2*n+3) := by ring
    rw [e]
    field_simp
    <;> ring

lemma z_sq (n : ℕ) : (Pairs.z n : ℝ)^2 = (2*(n:ℝ)+1)*Real.Wallis.W n := by
  rw [← wallis,sq]
  exact_mod_cast Pairs.z_wallis n

lemma z_error (n : ℕ) : |(Pairs.z n : ℝ) - √π * √(n:ℝ)| ≤ √(π/2) := by
  have hz : 0 < (Pairs.z n : ℝ) := by exact_mod_cast Pairs.z_pos n
  have up : (Pairs.z n : ℝ)^2 ≤ π*n+π/2 := by
    rw [z_sq]
    nlinarith [mul_le_mul_of_nonneg_left (Real.Wallis.W_le n)
      (by positivity : 0 ≤ 2*(n:ℝ)+1)]
  have low : (√π * √(n:ℝ))^2 ≤ (Pairs.z n : ℝ)^2 := by
    rw [mul_pow,sq_sqrt pi_pos.le,sq_sqrt (Nat.cast_nonneg _),z_sq]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.Wallis.le_W n) (by positivity))
    field_simp
    <;> nlinarith [pi_pos]
  have h : √π * √(n:ℝ) ≤ (Pairs.z n : ℝ) := le_of_sq_le_sq low hz.le
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity : 0 ≤ π/2)]
  have a : (√π * √(n:ℝ))^2 = π*n := by
    rw [mul_pow,sq_sqrt pi_pos.le,sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √π * √(n:ℝ))]

lemma root_large : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma z_limit : Tendsto (fun n : ℕ => (Pairs.z n : ℝ) / √(n:ℝ)) atTop (𝓝 (√π)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := √(π/2))).div_atTop root_large)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have g : 0 < √(n:ℝ) := by positivity
  rw [Real.dist_eq,div_sub' g.ne',abs_div,abs_of_pos g,mul_comm (√(n:ℝ)) (√π)]
  exact div_le_div_of_nonneg_right (z_error n) g.le

/-- Bounded additive remainder after division by (n!)ⁿ. -/
theorem count :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |(Pairs.A n : ℝ) / (Pairs.fac n : ℝ)^n - (2*n + √π * √(n:ℝ)/3)| ≤ C := by
  obtain ⟨C,h⟩ := Pairs.number_of_words
  refine ⟨C + √(π/2)/3,?_⟩
  intro n hn
  have a : |(Pairs.A n : ℝ) / (Pairs.fac n : ℝ)^n - (2*n + (Pairs.z n : ℝ)/3)| ≤ C := by
    have eq (x : ℚ) : x.abs = |x| := by
      rcases le_total 0 x with hx|hx
      · rw [Rat.abs_of_nonneg hx,abs_of_nonneg hx]
      · rw [Rat.abs_of_nonpos hx,abs_of_nonpos hx]
    have b := h n hn
    rw [eq] at b
    have d := (Rat.cast_le (K := ℝ)).mpr b
    push_cast at d
    exact d
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,
    (abs_le.mp (z_error n)).1,(abs_le.mp (z_error n)).2])

#print axioms count
#print axioms z_limit
end WordLimits
