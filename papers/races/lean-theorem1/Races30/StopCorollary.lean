import Races30.StopOverall
import Races30.Main

noncomputable section
namespace Races.Stopping
open MeasureTheory
variable {d : ℕ} (a : Pattern (d+1))

lemma exceptional_turns (hk : 4 ≤ d+1) (h : IsM a ∨ IsZ a) :
    ¬ Mono (d+1) (toWord a) := by
  intro m
  rcases h with h|h
  · rcases m with m|m
    · have e := m (d-1) (by omega)
      rw [toWord_isM h _ (by omega),toWord_isM h _ (by omega)] at e
      simp only [mW] at e
      split_ifs at e <;> omega
    · have e := m 0 (by omega)
      unfold Penney.neg at e
      rw [toWord_isM h _ (by omega),toWord_isM h _ (by omega)] at e
      simp only [mW] at e
      split_ifs at e <;> omega
  · rcases m with m|m
    · have e := m 1 (by omega)
      rw [toWord_isZ h _ (by omega),toWord_isZ h _ (by omega)] at e
      norm_num [zW] at e
      <;> omega
    · have e := m 0 (by omega)
      unfold Penney.neg at e
      rw [toWord_isZ h _ (by omega),toWord_isZ h _ (by omega)] at e
      norm_num [zW] at e
      <;> omega

lemma no_bonus (hk : 4 ≤ d+1) (h : Exc (d+1) (toWord a)) :
    sigma (d+1) (toWord a) = 0 := by
  unfold sigma
  apply if_neg
  intro m
  rcases (exc_iff a).mp h with h|h|h
  · exact exceptional_turns a hk (.inl h) m
  · exact exceptional_turns a hk (.inr h) m
  apply exceptional_turns (co a) hk h
  rcases m with m|m
  · right
    intro i hi
    have e := m i hi
    unfold Penney.neg
    rw [toWord_co a _ (by omega),toWord_co a _ hi]
    omega
  · left
    intro i hi
    have e := m i hi
    unfold Penney.neg at e
    rw [toWord_co a _ (by omega),toWord_co a _ hi]
    omega

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem criterion (hk : 4 ≤ d+1) :
    IsBest μ a (rotation a) ↔ epsilon (d+1) (toWord a) = 0 := by
  rw [(bestReply μ d a (by omega)).2.2.1 hk,← exc_iff]
  unfold epsilon
  split <;> simp_all

def gain (k p : ℝ) (bad : Prop) : Prop :=
  (bad → |p - (1/2+1/(4*k))| ≤ 22/k^2) ∧
  (¬ bad → 1/2+1/(2*k) - 22/k^2 ≤ p)

lemma gain_of_expansion (hk : 12 ≤ d+1) (p : ℝ)
    (e : |p - (1/2+(2 + sigma (d+1) (toWord a) - epsilon (d+1) (toWord a))/(4*((d+1:ℕ):ℝ)))| ≤
      22/((d+1:ℕ):ℝ)^2) :
    gain ((d+1:ℕ):ℝ) p (Exc (d+1) (toWord a)) := by
  constructor
  · intro h
    rw [no_bonus a (by omega) h,epsilon,if_pos h,add_zero,show (2:ℝ)-1=1 by norm_num] at e
    exact e
  · intro h
    rw [epsilon,if_neg h,sub_zero] at e
    have b : 0 ≤ sigma (d+1) (toWord a) := by unfold sigma; split <;> norm_num
    have c := div_nonneg b (by positivity : (0:ℝ) ≤ 4*((d+1:ℕ):ℝ))
    have u := (abs_le.mp e).1
    rw [add_div,show (2:ℝ)/(4*((d+1:ℕ):ℝ)) = 1/(2*((d+1:ℕ):ℝ)) by ring] at u
    linarith

theorem corollary (hk : 12 ≤ d+1) :
    let k : ℝ := ((d+1:ℕ):ℝ)
    let bad := Exc (d+1) (toWord a)
    gain k (win μ (rotation a) a) bad ∧
    ∀ n, d+1 < n →
      let x := atTime μ a (rotation a) a n
      let y := atTime μ a (rotation a) (rotation a) n
      gain k (y/(x+y)) bad := by
  refine ⟨gain_of_expansion a hk _ (overall μ a hk),?_⟩
  intro n hn
  apply gain_of_expansion a hk
  exact (expansion μ a hk n hn).2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

#print axioms criterion
#print axioms corollary
end Races.Stopping
