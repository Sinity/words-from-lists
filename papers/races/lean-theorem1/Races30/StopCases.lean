import Races30.StopSmall

namespace Races.Stopping
open MeasureTheory
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private lemma exceptions5 (a : Pattern 5)
    (h : IsM a ∨ IsZ a ∨ IsM (co a) ∨ IsZ (co a)) : few (d := 4) a := by
  rcases h with h|h|h|h
  · have e : a = (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : a = (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h.2 i]
      fin_cases i <;> decide +kernel
    rw [e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : co a = (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [← co_co a,e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : co a = (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h.2 i]
      fin_cases i <;> decide +kernel
    rw [← co_co a,e]
    intro j hl hu
    interval_cases j <;> decide +kernel
private lemma exceptions6 (a : Pattern 6)
    (h : IsM a ∨ IsZ a ∨ IsM (co a) ∨ IsZ (co a)) : few (d := 5) a := by
  rcases h with h|h|h|h
  · have e : a = (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have := h.1; omega
  · have e : co a = (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [← co_co a,e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have := h.1; omega
private lemma exceptions7 (a : Pattern 7)
    (h : IsM a ∨ IsZ a ∨ IsM (co a) ∨ IsZ (co a)) : few (d := 6) a := by
  rcases h with h|h|h|h
  · have e : a = (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : a = (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h.2 i]
      fin_cases i <;> decide +kernel
    rw [e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : co a = (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h i]
      fin_cases i <;> decide +kernel
    rw [← co_co a,e]
    intro j hl hu
    interval_cases j <;> decide +kernel
  · have e : co a = (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))) := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [h.2 i]
      fin_cases i <;> decide +kernel
    rw [← co_co a,e]
    intro j hl hu
    interval_cases j <;> decide +kernel
theorem from_five (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {d : ℕ} (hk : 5 ≤ d+1) (a : Pattern (d+1)) (n : ℕ) (hn : d+1 < n) :
    atTime μ a (rotation a) a n < atTime μ a (rotation a) (rotation a) n := by
  by_cases big : 8 ≤ d+1
  · exact every_late_time μ big a n hn
  have hu : d+1 ≤ 7 := by omega
  let m := n-(d+1)-1
  rw [show n = m+1+(d+1) by unfold m; omega]
  by_cases ex : Exc (d+1) (toWord a)
  · apply medium μ a hk hu true _ m
    change few a
    have e := (exc_iff a).mp ex
    have u : d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases u with rfl|rfl|rfl
    · exact exceptions5 a e
    · exact exceptions6 a e
    · exact exceptions7 a e
  · exact medium μ a hk hu false ex m

#print axioms from_five
end Races.Stopping
