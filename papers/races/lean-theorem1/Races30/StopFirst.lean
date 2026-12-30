import Races30.StopLarge
import Races30.Finite

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat Classical
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} {a : ℕ → ℤ}

def sigma (k : ℕ) (a : ℕ → ℤ) : ℝ := if Mono k a then 1 else 0
def epsilon (k : ℕ) (a : ℕ → ℤ) : ℝ := if Exc k a then 1 else 0

lemma open_one (hk : 3 ≤ k) (ha : Ranks k a) :
    (k ! : ℝ) * overlap μ (hit k (up a) (up (rot k a))) (typ k (up a)) 1 =
      (2 + sigma k a) * wt k 1 := by
  let G := hit k (up a) (up (rot k a))
  let V := typ k (up a)
  have e : G ∩ shift 1 ⁻¹' V = near G V 1 := by
    ext x
    exact ⟨fun h => ⟨h.1,fun i hi hj => by omega,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  change (k ! : ℝ) * (law μ).real (G ∩ shift 1 ⁻¹' V) = _
  rw [e]
  have u := near_le μ (a := a) (b := rot k a) (v := a) (k := k) (s := 1)
  have g := ov_le μ (u := rot k a) (v := a) (k := k) (s := 1) (by omega)
  have f := self_half μ ha (s := 1) (by omega) one_pos
  norm_num [Nat.choose] at g f
  unfold G V sigma
  split
  · rename_i h
    linarith [three_endings μ (by omega) ha h]
  · rename_i h
    have z := ov_zero μ (k := k) (u := a) (v := a) (s := 1) fun s => h (mono_of_self ha s)
    linarith [two_endings μ (by omega) ha]

lemma incoming_lower (hk : 3 ≤ k) (a b : Pattern k)
    (h : Penney.overlap (toWord a) (toWord b) k 1) :
    wt k 1 ≤ ov μ k 1 (toWord a) (toWord b) := by
  have g : 0 < ovCount a b 1 := by
    rw [ovCount,if_pos ((overlapBool_eq_true_iff a b 1).mpr h)]
    exact Finset.prod_pos fun i _ => Nat.choose_pos (by omega)
  apply le_trans _ (ovCount_one_le μ (by omega) a b)
  exact le_mul_of_one_le_left (wt_pos k 1).le (by exact_mod_cast (show 1 ≤ ovCount a b 1 from g))

variable {d : ℕ} (a₀ : Pattern (d+1))
local notation "A" => toWord a₀
local notation "R" => rot (d+1) A
local notation "H" => hit (d+1) (up A) (up R)
local notation "V" => typ (d+1) (up R)

lemma rotate_one (hk : 3 ≤ d+1) :
    ((d+1)! : ℝ) * overlap μ H V 1 = epsilon (d+1) A * wt (d+1) 1 := by
  have ha := ranks_toWord a₀
  have inc := Penney.incoming hk (rot_last (by omega)) (simple_rot ha)
  rw [opener_rot] at inc
  have er := toWord_rotation a₀
  unfold epsilon
  split
  · rename_i ex
    rw [one_mul]
    refine le_antisymm (one μ hk ha) ?_
    have lower (u : Pattern (d+1)) (h : Penney.overlap (toWord u) (toWord (rotation a₀)) (d+1) 1)
        (sub : typ (d+1) (up (toWord u)) ⊆ H) :
        wt (d+1) 1 ≤ ((d+1)! : ℝ)*overlap μ H V 1 := by
      apply (incoming_lower μ hk u (rotation a₀) h).trans
      rw [ov,lap,typ_congr er,overlap]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact measureReal_mono fun x hx => ⟨sub hx.1,hx.2⟩
    rcases inc.mpr ex with rr|ar
    · apply lower (rotation a₀)
      · rw [typ_congr er]; exact subset_union_right
      · intro i j hi hj
        rw [er _ hi,er _ hj,er i (by omega),er j (by omega)]
        exact rr i j hi hj
    · apply lower a₀
      · exact subset_union_left
      · intro i j hi hj
        rw [er i (by omega),er j (by omega)]
        exact ar i j hi hj
  · rename_i ex
    rw [zero_mul]
    have ar : ¬ Penney.overlap A R (d+1) 1 := fun e => ex (inc.mp (.inr e))
    have rr : ¬ Penney.overlap R R (d+1) 1 := fun e => ex (inc.mp (.inl e))
    refine le_antisymm ((spoiled μ 1).trans ?_) (mul_nonneg (by positivity) measureReal_nonneg)
    simp [ov_zero μ ar,ov_zero μ rr]

#print axioms open_one
#print axioms rotate_one
end Races.Stopping
