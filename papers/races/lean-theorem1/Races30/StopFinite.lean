import Races30.StopTable
import Races30.StopPattern
import Races30.Finite

namespace Races.Stopping
open MeasureTheory Set
open scoped Nat
variable {d : ℕ} (a b : Pattern (d+1))

def passes (m : ℕ) :=
  check (table a b m) && (List.range m).all fun j =>
    decide (j = 0 ∨ 0 < eval (fun _ => 1) (table a b j))

lemma passed (hd : 2 ≤ d) (m : ℕ) (hm : passes a b m = true) (j : ℕ) (hj : 0 < j) :
    count a b a j < count a b b j := by
  simp only [passes,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hm
  have e : 0 < diff a b j (fun _ => 1) := by
    rcases lt_or_ge j m with h|h
    · rw [← table_correct]
      exact (hm.2 j h).resolve_left hj.ne'
    · exact certified a b hd m hm.1 j h
  rw [ones,sub_pos] at e
  exact_mod_cast e

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def Advantage (a : Pattern (d+1)) : Prop :=
  ∀ n : ℕ, d+1 < n →
    atTime μ a (rotation a) a n < atTime μ a (rotation a) (rotation a) n

theorem sufficient [NullSingletonClass μ] (hd : 2 ≤ d)
    (m : ℕ) (h : passes a (rotation a) m = true) : Advantage μ a := by
  intro n hn
  let j := n-(d+1)
  have e : n = j+(d+1) := by unfold j; omega
  rw [e,translate,translate,probability,probability]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast passed a (rotation a) hd m h j (by unfold j; omega)

lemma reflect (v : Pattern (d+1)) (j : ℕ) :
    haveI := neg_measure_prob μ
    atTime μ (co a) (co b) (co v) (j+(d+1)) =
      atTime (μ.map (fun r : ℝ => -r)) a b v (j+(d+1)) := by
  haveI := neg_measure_prob μ
  let neg := fun (x : ℕ → ℝ) i => -x i
  have hm : Measurable neg := Measurable.of_eval fun i => measurable_neg.comp (measurable_pi_apply i)
  rw [translate,translate,p,p,measureReal_def,measureReal_def,← map_neg_law,
    Measure.map_apply hm ((measurable_before measurable_hit _).inter (measurable_shift _ measurable_typ))]
  congr 2
  ext x
  simp only [mem_preimage,mem_inter_iff,before,mem_ofPred_eq,hit,mem_union,same_toWord_iff,forms_co_iff,neg]

lemma complement (h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
    Advantage ν a) [NullSingletonClass μ] : Advantage μ (co a) := by
  intro n hn
  haveI := neg_measure_prob μ
  haveI := neg_measure_nullSingleton μ
  rw [rotation_co,show n = n-(d+1)+(d+1) by omega,reflect,reflect]
  exact h _ _ (by omega)

#print axioms sufficient
#print axioms complement
end Races.Stopping
