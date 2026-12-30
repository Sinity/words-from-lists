import Races30.StopPattern

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped ENNReal Nat

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {k : ℕ}

lemma distribution (hk : 0 < k) (a b : Pattern k) (ne : b ≠ a) :
    HasSum (fun m => atTime μ a b b (m+k)) (win μ b a) ∧
    HasSum (fun m => atTime μ a b a (m+k) + atTime μ a b b (m+k)) 1 := by
  let G := hit k (up (toWord a)) (up (toWord b))
  have total : front μ G G = 1 :=
    front_total μ measurable_hit upto_hit hk (law_hit_pos μ (ranks_toWord a).injOn)
  have part (v : Pattern k) (sub : typ k (up (toWord v)) ⊆ G) :
      HasSum (fun m => atTime μ a b v (m+k)) (front μ G (typ k (up (toWord v)))).toReal := by
    have fin := ne_top_of_le_ne_top (show front μ G G ≠ ∞ by rw [total]; exact ENNReal.one_ne_top)
      (measure_mono sub)
    rw [front_apply μ measurable_typ] at fin ⊢
    simp only [translate,p,measureReal_def]
    rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal fin
  have x := part a subset_union_left
  have y := part b subset_union_right
  rw [win_eq_front μ ne]
  refine ⟨y,?_⟩
  have dis : ¬ Same k (up (toWord a)) (up (toWord b)) :=
    fun e => ne (same_toWord_eq.mp e).symm
  have h := x.add y
  unfold G at h
  rw [front_add μ hk (ranks_toWord a).injOn dis] at h
  exact h

lemma average_error {x y : ℕ → ℝ} {w c : ℝ} (hk : 0 < k)
    (hc : 0 ≤ c) (hu : c ≤ 3) (init : x 0 = 1/(k ! : ℝ) ∧ y 0 = 1/(k ! : ℝ))
    (wy : HasSum y w) (total : HasSum (fun m => x m + y m) 1)
    (localBound : ∀ m, 0 < m → 0 < x m + y m ∧
      |y m/(x m+y m) - (1/2+c/(4*k))| ≤ 20/(k:ℝ)^2) :
    |w - (1/2+c/(4*k))| ≤ 22/(k:ℝ)^2 := by
  let z : ℝ := 1/2+c/(4*k)
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hs := wy.sub (total.mul_left z)
  have hb := (total.mul_left (20/(k:ℝ)^2)).add (hasSum_ite_eq (0:ℕ) (2/(k:ℝ)^2))
  rw [mul_one] at hs hb
  rw [show (22:ℝ)/(k:ℝ)^2 = 20/(k:ℝ)^2 + 2/(k:ℝ)^2 by ring,← Real.norm_eq_abs]
  apply hs.norm_le_of_bounded hb
  intro m
  rw [Real.norm_eq_abs]
  by_cases hm : m = 0
  · rw [hm,init.1,init.2,if_pos rfl]
    have hf : (k:ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.self_le_factorial k
    have hf' : (0:ℝ) < (k ! : ℝ) := hp.trans_le hf
    apply le_add_of_nonneg_of_le (by positivity)
    rw [show 1/(k ! : ℝ) - z * (1/(k ! : ℝ)+1/(k ! : ℝ)) = -(c/(2*k*(k ! : ℝ))) by
      unfold z; ring,abs_neg,abs_of_nonneg (by positivity)]
    field_simp
    nlinarith
  · obtain ⟨pos,e⟩ := localBound m (Nat.pos_of_ne_zero hm)
    rw [if_neg hm,add_zero]
    have g := mul_le_mul_of_nonneg_right e pos.le
    have eq : |y m/(x m+y m) - (1/2+c/(4*k))| * (x m+y m) = |(y m/(x m+y m) - (1/2+c/(4*k))) * (x m+y m)| := by rw [abs_mul,abs_of_pos pos]
    rw [eq] at g
    simpa only [abs_of_pos pos,sub_mul,div_mul_cancel₀ _ pos.ne',z] using g

#print axioms distribution
#print axioms average_error
end Races.Stopping
