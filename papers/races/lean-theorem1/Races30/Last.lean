import Races30.Projected
import Races30.Seven
open MeasureTheory
namespace Races.Direct.Seven
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
def L : (i : ℕ) → List (Pattern (7+i))
  | 1 => [(prependPerm (n := 7) 5 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  | 2 => [(prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  | 3 => [(prependPerm (n := 9) 4 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 5 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 6 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  | _ => []
def R : (i : ℕ) → List (Pattern (7+i))
  | 0 => [(prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))]
  | 1 => [(prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  | 2 => [(prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  | _ => []

private lemma six_cases (P : ∀ j e : ℕ, e < j → Prop)
    (a : P 1 0 (by decide)) (b : P 2 0 (by decide)) (c : P 2 1 (by decide))
    (d : P 3 0 (by decide)) (f : P 3 1 (by decide)) (g : P 3 2 (by decide)) :
    ∀ j, j ≤ 3 → ∀ e, ∀ h : e < j, P j e h := by
  intro j hj e he
  interval_cases j <;> interval_cases e <;> assumption

private lemma closed10 : (L 1).all (fun p => (R 0).any fun r => formsAt (7+0) r (1-0) p (by decide)) = true := by decide +kernel
private lemma closed20 : (L 2).all (fun p => (R 0).any fun r => formsAt (7+0) r (2-0) p (by decide)) = true := by decide +kernel
private lemma closed21 : (L 2).all (fun p => (R 1).any fun r => formsAt (7+1) r (2-1) p (by decide)) = true := by decide +kernel
private lemma closed30 : (L 3).all (fun p => (R 0).any fun r => formsAt (7+0) r (3-0) p (by decide)) = true := by decide +kernel
private lemma closed31 : (L 3).all (fun p => (R 1).any fun r => formsAt (7+1) r (3-1) p (by decide)) = true := by decide +kernel
private lemma closed32 : (L 3).all (fun p => (R 2).any fun r => formsAt (7+2) r (3-2) p (by decide)) = true := by decide +kernel

lemma upper4 : chance μ A B4 A ≤ (43776304:ℝ)/51891840 := by
  have H := projected_bound μ A B4 A (ne 4).symm (t := 3) (by decide) L R
    (by intro j; rcases j with _|_|_|_|j <;> first | exact List.nodup_nil | decide +kernel)
    (by intro j; rcases j with _|_|_|j <;> first | exact List.nodup_nil | decide +kernel)
    (by intro j; rcases j with _|_|_|_|j <;> first | rfl | decide +kernel)
    (six_cases (fun j e he => (L j).all (fun p => (R e).any fun r =>
      formsAt (7+e) r (j-e) p (by omega)) = true)
      closed10 closed20 closed21 closed30 closed31 closed32)
  rw [show Finset.Icc 1 3 = {1,2,3} by decide,
    show Finset.range 3 = {0,1,2} by decide] at H
  norm_num [L,R,wt,Nat.factorial,Finset.sum_insert] at H
  linarith

lemma lower6 : (14600404:ℝ)/17297280 ≤ chance μ A B6 A := by
  have H := score_down μ A B6 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B6 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B6 A (j := 2) (by decide) 2 (by decide +kernel)
  let D3 : List (Pattern (7+3)) := [(prependPerm (n := 9) 8 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 9 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 8 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 9 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  have h3 := discount μ A B6 A (j := 3) (by decide) 2 D3
    (by unfold D3; decide +kernel) (by unfold D3; decide +kernel) (by unfold D3; decide +kernel)
  let D4 : List (Pattern (7+4)) := [(prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))), (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))), (prependPerm (n := 10) 0 (prependPerm (n := 9) 4 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))), (prependPerm (n := 10) 0 (prependPerm (n := 9) 4 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))), (prependPerm (n := 10) 0 (prependPerm (n := 9) 5 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))]
  have h4 := discount μ A B6 A (j := 4) (by decide) 1 D4
    (by unfold D4; decide +kernel) (by unfold D4; decide +kernel) (by unfold D4; decide +kernel)
  let D5 : List (Pattern (7+5)) := [(prependPerm (n := 11) 9 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 10 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 11 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 9 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 10 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 11 (prependPerm (n := 10) 0 (prependPerm (n := 9) 2 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 9 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 10 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 11 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 9 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 10 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 11 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 9 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 10 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))))), (prependPerm (n := 11) 11 (prependPerm (n := 10) 0 (prependPerm (n := 9) 3 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))))]
  have h5 := discount μ A B6 A (j := 5) (by decide) 15 D5
    (by unfold D5; decide +kernel) (by unfold D5; decide +kernel) (by unfold D5; decide +kernel)
  have h6 := coarse μ A B6 A (j := 6) (by decide) 91 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]

theorem bestZ (x : Pattern 7) (h : IsZ x) : IsBest μ x (bestReplyRule 6 x) :=
  reduce μ (Direct.compare μ A B4 (by decide) (ne 4) (ne 6) (upper4 μ) (lo4 μ) (lower6 μ)
    (unit μ A B6 B6 (ne 6).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)) x h

theorem all7 (x : Pattern 7) : Conclusion μ 6 x := by
  refine assemble (by decide) ?_ μ
  intro ν _ _
  by_cases hz : IsZ x
  · exact bestZ ν x hz
  by_cases hc : IsZ (co x)
  · have H := isBest_co_of_forall (fun η _ _ => bestZ η (co x) hc) ν
    rwa [co_co,bestReplyRule_co 6 (by decide),co_co] at H
  exact rule_large (by decide) ν x (fun _ => not_or.mpr ⟨hz,hc⟩)

#print axioms all7
end Races.Direct.Seven
