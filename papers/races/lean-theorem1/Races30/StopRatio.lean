import Races30.Lower

namespace Races.Stopping

lemma linearize {k : ℕ} (hk : 12 ≤ k) {c z : ℝ} (hc : 0 ≤ c) (hu : c ≤ 3)
    (bounds : 1 - c * wt k 1 - 20 * wt k 2 ≤ z ∧ z ≤ 1 - c * wt k 1) :
    (k:ℝ)*c-3 ≤ (k:ℝ)^2*(1-z) ∧ (k:ℝ)^2*(1-z) ≤ (k:ℝ)*c+20 ∧
    0 ≤ (k:ℝ)*(1-z) ∧ (k:ℝ)*(1-z) ≤ 5 := by
  have K : (12:ℝ) ≤ k := by exact_mod_cast hk
  have w := wt_succ k 0
  rw [wt_zero,Nat.cast_zero,add_zero] at w
  have v := wt_succ k 1
  rw [Nat.cast_one] at v
  have g : (k:ℝ)^2 * wt k 1 = k - (k:ℝ)*wt k 1 := by
    linarith [congrArg (fun x => (k:ℝ)*x) w]
  have a : (k:ℝ)*wt k 1 ≤ 1 := by linarith [wt_pos k 1]
  have b : (k:ℝ)^2*wt k 2 ≤ 1 := by
    linarith [congrArg (fun x => (k:ℝ)*x) v,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (wt_pos k 2).le]
  have u : (k:ℝ)^2*(1-z) ≤ (k:ℝ)*c+20 := by
    linarith [mul_le_mul_of_nonneg_left bounds.1 (sq_nonneg (k:ℝ)),
      congrArg (fun x => c*x) g,mul_nonneg hc
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (wt_pos k 1).le)]
  refine ⟨?_,u,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left bounds.2 (sq_nonneg (k:ℝ)),
      congrArg (fun x => c*x) g,mul_le_mul_of_nonneg_left a hc]
  · exact mul_nonneg (by positivity) (by linarith [bounds.2,mul_nonneg hc (wt_pos k 1).le])
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k)]

lemma conditional {k : ℕ} (hk : 12 ≤ k) {a b x y : ℝ}
    (ha : 2 ≤ a) (ha' : a ≤ 3) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 1 - a * wt k 1 - 20 * wt k 2 ≤ x ∧ x ≤ 1 - a * wt k 1)
    (hy : 1 - b * wt k 1 - 20 * wt k 2 ≤ y ∧ y ≤ 1 - b * wt k 1) :
    0 < x+y ∧ |y/(x+y) - (1/2+(a-b)/(4*(k:ℝ)))| ≤ 20/(k:ℝ)^2 := by
  have K : (12:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < k := by linarith
  obtain ⟨xl,xu,xp,xq⟩ := linearize hk (by linarith) ha' hx
  obtain ⟨yl,yu,yp,yq⟩ := linearize hk hb (by linarith) hy
  have h : 1 ≤ x+y := by
    apply le_of_mul_le_mul_left _ p
    linarith
  have s : 0 < x+y := by linarith
  have b₁ : 0 ≤ (a-b)*((k:ℝ)*(2-(x+y))) :=
    mul_nonneg (by linarith) (by linarith)
  have b₂ : (a-b)*((k:ℝ)*(2-(x+y))) ≤ 3*10 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  refine ⟨s,abs_le.mpr ⟨?_,?_⟩⟩ <;> field_simp <;> linarith

#print axioms conditional
end Races.Stopping
