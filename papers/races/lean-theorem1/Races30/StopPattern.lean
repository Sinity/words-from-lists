import Races30.StopLarge
import Races30.Bridge

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}

/-- The probability that V occurs on the last k observations at time n,
and no earlier completed window formed either A or B. -/
def atTime (A B V : Pattern k) (n : ℕ) :=
  (law μ).real {x | k ≤ n ∧ Forms V x (n-k) ∧
    ∀ j, j+k < n → ¬ Forms A x j ∧ ¬ Forms B x j}

lemma translate (A B V : Pattern k) (m : ℕ) :
    atTime μ A B V (m+k) =
      p μ (hit k (up (toWord A)) (up (toWord B))) (typ k (up (toWord V))) m := by
  unfold atTime p
  apply congrArg (law μ).real
  ext x
  simp only [mem_ofPred_eq,Nat.le_add_left,Nat.add_sub_cancel,true_and,
    Nat.add_lt_add_iff_right,mem_inter_iff,mem_preimage,before,hit,mem_union,
    same_toWord_iff,not_or]
  exact and_comm

variable [NullSingletonClass μ]

lemma initial (A B V : Pattern k) : atTime μ A B V k = 1/(k ! : ℝ) := by
  have b (H : Set (ℕ → ℝ)) : before H 0 = univ :=
    eq_univ_of_forall fun _ _ h => by omega
  have g := translate μ A B V 0
  rw [zero_add,p,b,univ_inter,measureReal_def,law_shift μ _ measurable_typ,
    law_typ μ (ranks_toWord V).injOn] at g
  simpa using g

theorem tie (A B : Pattern k) :
    atTime μ A B A k = 1/(k ! : ℝ) ∧ atTime μ A B B k = 1/(k ! : ℝ) :=
  ⟨initial μ A B A,initial μ A B B⟩

theorem every_late_time {d : ℕ} (hk : 8 ≤ d+1) (A : Pattern (d+1))
    (n : ℕ) (hn : d+1 < n) :
    atTime μ A (rotation A) A n < atTime μ A (rotation A) (rotation A) n := by
  let m := n-(d+1)-1
  have e : n = (m+1)+(d+1) := by unfold m; omega
  rw [e,translate,translate]
  simp only [hit,typ_congr (toWord_rotation A)]
  exact large μ hk (ranks_toWord A) m

#print axioms tie
#print axioms every_late_time
end Races.Stopping
