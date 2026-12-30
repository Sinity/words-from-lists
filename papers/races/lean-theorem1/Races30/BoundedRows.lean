import Races30.Finite

open MeasureTheory
namespace Races.Cert

/-- Two initial ranks leave only a small list to check at once. -/
def ordinary {n : ℕ} (a : Pattern (n+1)) : Bool :=
  if listLe (patList a) (patList (co a)) then
    isMBool a || isZBool a || checkOpeningPre [] a (bestReplyRule n a)
  else true

def batch {m : ℕ} (p : Fin (m+2)) (q : Fin (m+1)) : Bool :=
  (allPerms m).all fun e => ordinary (prependPerm p (prependPerm q e))

theorem from_batches {m : ℕ} (hm : 1 ≤ m)
    (test : ∀ (p : Fin (m+2)) (q : Fin (m+1)), batch p q = true)
    (exc : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
      (x : Pattern (m+2)), IsM x ∨ IsZ x → IsBest μ x (bestReplyRule (m+1) x))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : Pattern (m+2)) : IsBest μ x (bestReplyRule (m+1) x) := by
  have all (a : Pattern (m+2)) : ordinary a = true := by
    obtain ⟨⟨p,b⟩,rfl⟩ := (prependPermEquiv (m+1)).surjective a
    obtain ⟨⟨q,e⟩,rfl⟩ := (prependPermEquiv m).surjective b
    exact List.all_eq_true.mp (test p q) e (mem_allPerms e)
  have half (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
      (a : Pattern (m+2)) (hle : listLe (patList a) (patList (co a)) = true) :
      IsBest ν a (bestReplyRule (m+1) a) := by
    have h := all a
    simp only [ordinary, hle, if_true, Bool.or_eq_true, isMBool_eq_true_iff,
      isZBool_eq_true_iff] at h
    exact h.elim (exc ν a) (checkOpeningPre_sound ν (by omega) [])
  rcases listLe_total (patList x) (patList (co x)) with h|h
  · exact half μ x h
  · have H := isBest_co_of_forall (fun ν _ _ => half ν (co x) (by simpa [co_co] using h)) μ
    rw [co_co, bestReplyRule_co (m+1) (by omega) x, co_co] at H
    exact H

end Races.Cert
