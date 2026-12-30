import Races30.Lower

noncomputable section
namespace Races.Stopping
open scoped Nat

def r : ℝ := 51/50
def ρ : ℝ := 371/1000
def t (k j : ℕ) := r^(j-1) * hw k j

lemma scale_cap {k : ℕ} (hk : 8 ≤ k) :
    2*r^(k-1)*((k:ℝ)+1) ≤ (k ! : ℝ)/1000 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [r,Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Nat.add_sub_cancel]
    have e : r^k = r^(k-1)*r := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [e]
    have h : (8:ℝ) ≤ k := by exact_mod_cast hk
    have a : r*((k:ℝ)+1+1) ≤ ((k:ℝ)+1)*((k:ℝ)+1) := by unfold r; nlinarith
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*r^(k-1) by unfold r; positivity)
    linarith [mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ k+1 by positivity)]

lemma small {k : ℕ} (hk : 8 ≤ k) :
    r^k * (2/(k ! : ℝ)) ≤ r-1 ∧ r^(k-1) * (2/(k ! : ℝ)) ≤ wt k 1/1000 := by
  have v := scale_cap hk
  have w := wt_succ k 0
  rw [wt_zero,Nat.cast_zero,add_zero] at w
  have p := wt_pos k 1
  have f : (0:ℝ) < k ! := by positivity
  have e : r^k = r^(k-1)*r := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have l : 0 ≤ r^(k-1) := by unfold r; positivity
  constructor
  · rw [e,← mul_div_assoc,div_le_iff₀ f]
    have b := mul_nonneg l (Nat.cast_nonneg (α := ℝ) k)
    unfold r at *
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ f]
    have b := mul_le_mul_of_nonneg_right v p.le
    rw [mul_assoc (2*r^(k-1)),mul_comm ((k:ℝ)+1),← w] at b
    linarith

lemma step {k j : ℕ} (hk : 8 ≤ k) (hj : 2 ≤ j) :
    t k (j+1) ≤ ρ * t k j := by
  have b : 4 ≤ (4/11:ℝ) * ((k:ℝ)+(2:ℕ)+1) := by
    push_cast; linarith [show (8:ℝ) ≤ k by exact_mod_cast hk]
  have e := hw_ratio hj b
  unfold t
  rw [Nat.add_sub_cancel,show r^j = r^(j-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  have a : 0 ≤ r^(j-1) := by unfold r; positivity
  have l := mul_le_mul_of_nonneg_left e a
  have v := mul_nonneg a (hw_nonneg k j)
  unfold ρ r at *
  linarith

lemma tiny {k : ℕ} (hk : 8 ≤ k) :
    (∑ j ∈ Finset.Ico 2 (k-1), t k j) + 2*t k (k-1) < (99/100)*wt k 1 := by
  have h (j : ℕ) : 0 ≤ t k j :=
    mul_nonneg (by unfold r; positivity) (hw_nonneg k j)
  have a := geom_tail (t k) ρ 2 h (fun _ => step hk) (by norm_num [ρ]) (k-1)
  have b (j : ℕ) (hj : 2 ≤ j) : t k j ≤ ρ^(j-2)*t k 2 := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [show j+1-2 = j-2+1 by omega,pow_succ',mul_assoc]
      exact (step hk hj).trans (mul_le_mul_of_nonneg_left ih (by norm_num [ρ]))
  have c := (b (k-1) (by omega)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num [ρ] : 0 ≤ ρ) (by norm_num [ρ])
      (by omega : 5 ≤ k-1-2)) (h 2))
  have g : t k 2 ≤ (612/1000)*wt k 1 := by
    have w := wt_succ k 1
    have p := mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ k by exact_mod_cast hk) (wt_pos k 2).le
    norm_num [t,r,hw,Nat.choose] at w ⊢
    linarith
  unfold ρ at a c
  linarith [wt_pos k 1]

#print axioms tiny
end Races.Stopping
