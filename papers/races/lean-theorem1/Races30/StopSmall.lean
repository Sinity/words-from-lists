import Races30.StopPattern
import Races30.Finite

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat

def budget (b : Bool) (j : ℕ) : ℕ :=
  if j = 1 then (if b then 1 else 0)
  else if j ≤ 3 then (if b then 2 else (2*j).choose j)
  else 2 * (2*j).choose j

lemma numeric (k : ℕ) (hl : 5 ≤ k) (hu : k ≤ 7) (b : Bool) :
    r^k * (2/(k ! : ℝ)) ≤ r-1 ∧
    (∑ j ∈ Finset.Ico 1 k, r^(j-1) * ((budget b j : ℝ) * wt k j)) +
      r^(k-1) * (2/(k ! : ℝ)) < 2 * wt k 1 := by
  interval_cases k <;> cases b <;>
    norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,budget,r,wt,
      Nat.factorial,Nat.choose]

def few {d : ℕ} (a : Pattern (d+1)) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ 3 →
    ovCount a (rotation a) j + ovCount (rotation a) (rotation a) j ≤ 2

variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a : Pattern (d+1))

local notation "A" => toWord a
local notation "R" => rot (d+1) A
local notation "H" => hit (d+1) (up A) (up R)
local notation "V" => typ (d+1) (up R)

lemma counted (h : few a) {j : ℕ} (hj : 2 ≤ j) (hu : j ≤ 3) (hk : 5 ≤ d+1) :
    ov μ (d+1) j A R + ov μ (d+1) j R R ≤ 2 * wt (d+1) j := by
  have e := add_le_add (ov_le_ovCount μ (j := j) (by omega) a (rotation a))
    (ov_le_ovCount μ (j := j) (by omega) (rotation a) (rotation a))
  have g : (ovCount a (rotation a) j : ℝ) + ovCount (rotation a) (rotation a) j ≤ 2 := by
    exact_mod_cast h j hj hu
  rw [← add_mul] at e
  have z := e.trans (mul_le_mul_of_nonneg_right g (wt_pos _ _).le)
  simp only [ov,lap,typ_congr (toWord_rotation a)] at z ⊢
  exact z

lemma window_bound (hk : 5 ≤ d+1) (b : Bool)
    (test : if b then few a else ¬ Exc (d+1) A)
    (j : ℕ) (lo : 1 ≤ j) (hi : j < d+1) :
    ((d+1)! : ℝ) * overlap μ H V j ≤ budget b j * wt (d+1) j := by
  by_cases u : j = 1
  · subst j
    cases b
    · simp only [Bool.false_eq_true,if_false] at test
      have inc := Penney.incoming (by omega : 3 ≤ d+1)
        (rot_last (by omega)) (simple_rot (ranks_toWord a))
      rw [opener_rot] at inc
      have ar : ¬ Penney.overlap A R (d+1) 1 := fun e => test (inc.mp (.inr e))
      have rr : ¬ Penney.overlap R R (d+1) 1 := fun e => test (inc.mp (.inl e))
      apply (spoiled μ 1).trans
      simp [ov_zero μ ar,ov_zero μ rr,budget]
    · simpa [budget] using one μ (by omega) (ranks_toWord a)
  apply (spoiled μ j).trans
  by_cases hj : j ≤ 3
  · cases b
    · have ha := ranks_toWord a
      have f := ar_half μ ha (s := j) (by omega) lo
      have g := self_half μ (ha.rot (by omega)) hi lo
      simp [budget,u,hj]
      linarith
    · simp only [if_true] at test
      simpa [budget,u,hj] using counted μ a test (by omega) hj hk
  · have h₁ := ov_le μ (u := A) (v := R) hi.le
    have h₂ := ov_le μ (u := R) (v := R) hi.le
    simpa [budget,u,hj,Nat.cast_add,add_mul,two_mul] using add_le_add h₁ h₂

theorem medium (hk : 5 ≤ d+1) (hu : d+1 ≤ 7) (b : Bool)
    (test : if b then few a else ¬ Exc (d+1) A) (m : ℕ) :
    atTime μ a (rotation a) a (m+1+(d+1)) <
    atTime μ a (rotation a) (rotation a) (m+1+(d+1)) := by
  have ha := ranks_toWord a
  have hr := ha.rot (by omega)
  have ne : ¬ Same (d+1) (up A) (up R) := fun g => by
    have e := ha.eq_of_same hr g 0 (by omega)
    rw [rot_zero] at e
    have := ha.inj _ (by omega) _ (by omega) e
    omega
  have w : (law μ).real H = 2/((d+1)! : ℝ) := by
    rw [measureReal_def,law_hit μ ha.injOn hr.injOn ne]
    simp [div_eq_mul_inv]
  have v : (law μ).real V = ((d+1)! : ℝ)⁻¹ := by
    rw [measureReal_def,law_typ μ hr.injOn]; simp
  rw [translate,translate]
  simp only [hit,typ_congr (toWord_rotation a)]
  change p μ H (typ (d+1) (up A)) (m+1) < p μ H V (m+1)
  apply wins μ measurable_hit upto_hit (by omega) (by norm_num [r] : 1 ≤ r)
    (by rw [w]; exact (numeric _ hk hu b).1) measurable_typ measurable_typ
  · rw [v,measureReal_def,law_typ μ ha.injOn]; simp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((d+1)! : ℝ))
  have l : 2 * wt (d+1) 1 ≤ ((d+1)! : ℝ) * overlap μ H (typ (d+1) (up A)) 1 := by
    apply (two_endings μ (by omega) ha).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact measureReal_mono fun x hx => ⟨hx.1,hx.2.2⟩
  apply lt_of_lt_of_le _ l
  apply lt_of_le_of_lt _ (numeric _ hk hu b).2
  rw [score,mul_add,Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (window_bound μ a hk b test j
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) (by unfold r; positivity)
  · rw [w,v,mul_comm ((d+1)! : ℝ),mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

#print axioms medium
end Races.Stopping
