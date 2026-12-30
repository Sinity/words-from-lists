import Races30.RenewalDP
import Races30.Cut

noncomputable section
namespace Races.Stopping
open MeasureTheory Set
open scoped Nat

variable {k n : ℕ} (a b v : Pattern k)

/-- Hit at the last window with no hit earlier. -/
def lastHit (m : ℕ) (π : Pattern (k+m)) : Bool :=
  formsAt k v m π (by omega) &&
    (List.finRange m).all fun i => !(hitAt k a b i.val π (by omega))

lemma spec (m : ℕ) (π : Pattern (k+m)) :
    lastHit a b v m π = true ↔ formsAt k v m π (by omega) = true ∧
      ∀ i, ∀ h : i < m, hitAt k a b i π (by omega) = false := by
  simp only [lastHit,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.not_eq_true',Fin.forall_iff]

lemma extend (m : ℕ) (π : Pattern (k+m)) (u : Fin (k+m+1)) :
    lastHit a b v (m+1) (prependPerm u π) =
      if hitAt k a b 0 (prependPerm u π) (by omega) then false else lastHit a b v m π := by
  apply Bool.eq_iff_iff.mpr
  rw [spec,formsAt_prependPerm]
  split
  · rename_i h
    simp only [Bool.false_eq_true,iff_false]
    exact fun g => Bool.noConfusion (h.symm.trans (g.2 0 (by omega)))
  · rename_i h
    rw [spec]
    refine and_congr_right fun _ => ⟨fun g i hi => ?_,fun g i hi => ?_⟩
    · have hgi := g (i+1) (by omega)
      rw [hitAt_prependPerm_succ a b i u π (by omega)] at hgi
      exact hgi
    · cases i with
      | zero => exact Bool.eq_false_iff.mpr h
      | succ i =>
        rw [hitAt_prependPerm_succ a b i u π (by omega)]
        exact g i (by omega)

lemma event (m : ℕ) (π : Pattern (k+m)) (x : ℕ → ℝ)
    (hx : Same (k+m) x (up (toWord π))) :
    lastHit a b v m π = true ↔
      x ∈ before (hit k (up (toWord a)) (up (toWord b))) m ∩
        shift m ⁻¹' typ k (up (toWord v)) := by
  have E (w : Pattern k) (i : ℕ) (hi : i ≤ m) :
      formsAt k w i π (by omega) = true ↔ shift i x ∈ typ k (up (toWord w)) := by
    rw [formsAt_eq_true_iff]
    have s : Same k (shift i x) (shift i (up (toWord π))) :=
      fun p hp q hq => hx (i+p) (by omega) (i+q) (by omega)
    exact ⟨fun h => s.trans h,fun h => s.symm.trans h⟩
  rw [spec,E v m le_rfl,mem_inter_iff,mem_preimage,and_comm]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  cases ha : formsAt k a i π (by omega) <;>
    cases hb : formsAt k b i π (by omega)
  all_goals simp_all [hitAt,hit]
  · constructor
    · intro h
      exact Bool.noConfusion (ha.symm.trans ((E a i hi.le).mpr h))
    · intro h
      exact Bool.noConfusion (hb.symm.trans ((E b i hi.le).mpr h))
  · intro _
    exact (E b i hi.le).mp hb
  · intro h
    exact (h ((E a i hi.le).mp ha)).elim
  · intro _
    exact (E b i hi.le).mp hb

def count (m : ℕ) := (Finset.univ.filter fun π => lastHit a b v m π = true).card

theorem probability (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (m : ℕ) :
    p μ (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) m =
      (count a b v m : ℝ) / ((k+m)! : ℝ) := by
  rw [count,← measureReal_of_permPred μ (k+m) (lastHit a b v m)]
  apply measureReal_congr
  filter_upwards [no_ties μ] with x hx
  constructor
  · intro h
    obtain ⟨π,g⟩ := exists_perm_same (n := k+m) hx.injOn
    exact ⟨π,(event a b v m π x g).mpr h,g⟩
  · rintro ⟨π,h,g⟩
    exact (event a b v m π x g).mp h

#print axioms probability
#print axioms extend
end Races.Stopping
