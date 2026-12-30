import Races30.DirectBounds
import Races30.Assembly
open MeasureTheory
namespace Races.Direct.Six
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
def A : Pattern 6 := (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))
def B0 : Pattern 6 := C A 0
def B1 : Pattern 6 := C A 1
def B2 : Pattern 6 := C A 2
def B3 : Pattern 6 := C A 3
def B4 : Pattern 6 := C A 4
def B5 : Pattern 6 := C A 5
lemma ne (r : Fin 6) : C A r ≠ A := by
  intro h
  have H := congrArg (fun e : Pattern 6 => e 1) h
  fin_cases r <;> revert H <;> decide +kernel

lemma up5 : chance μ A B5 A ≤ (516384:ℝ)/665280 := by
  have H := score_up μ A B5 A (ne 5).symm (t := 3) (by decide)
  rw [show Finset.Icc 1 3 = {1,2,3} by decide] at H
  let L1 : List (Pattern (6+1)) := [(prependPerm (n := 6) 6 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))]
  have hn1 : L1.Nodup := by unfold L1; decide +kernel
  have hv1 : L1.all (valid (j := 1) A B5 A false) = true := by unfold L1; decide +kernel
  have h1 := credit μ A B5 A (j := 1) L1 hn1 hv1
  rw [show L1.length = 1 from rfl] at h1
  let L2 : List (Pattern (6+2)) := [(prependPerm (n := 7) 6 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 7 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 6 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 7 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  have hn2 : L2.Nodup := by unfold L2; decide +kernel
  have hv2 : L2.all (valid (j := 2) A B5 A false) = true := by unfold L2; decide +kernel
  have h2 := credit μ A B5 A (j := 2) L2 hn2 hv2
  rw [show L2.length = 4 from rfl] at h2
  let L3 : List (Pattern (6+3)) := [(prependPerm (n := 8) 6 (prependPerm (n := 7) 0 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 7 (prependPerm (n := 7) 0 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 8 (prependPerm (n := 7) 0 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 6 (prependPerm (n := 7) 0 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 7 (prependPerm (n := 7) 0 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 8 (prependPerm (n := 7) 0 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 6 (prependPerm (n := 7) 1 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 7 (prependPerm (n := 7) 1 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 8 (prependPerm (n := 7) 1 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  have hn3 : L3.Nodup := by unfold L3; decide +kernel
  have hv3 : L3.all (valid (j := 3) A B5 A false) = true := by unfold L3; decide +kernel
  have h3 := credit μ A B5 A (j := 3) L3 hn3 hv3
  rw [show L3.length = 9 from rfl] at h3
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3
  linarith only [H,h1,h2,h3]
lemma lo5 : (654516:ℝ)/665280 ≤ chance μ A B5 B5 := by
  have H := score_down μ A B5 B5 (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B5 B5 (j := 1) (by decide) 0 (by decide +kernel)
  have h2 := coarse μ A B5 B5 (j := 2) (by decide) 0 (by decide +kernel)
  have h3 := coarse μ A B5 B5 (j := 3) (by decide) 0 (by decide +kernel)
  have h4 := coarse μ A B5 B5 (j := 4) (by decide) 70 (by decide +kernel)
  have h5 := coarse μ A B5 B5 (j := 5) (by decide) 127 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma lo0 : (467676:ℝ)/665280 ≤ chance μ A B0 A := by
  have H := score_down μ A B0 A (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B0 A (j := 1) (by decide) 2 (by decide +kernel)
  let L2 : List (Pattern (6+2)) := [(prependPerm (n := 7) 0 (prependPerm (n := 6) 0 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 0 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))), (prependPerm (n := 7) 1 (prependPerm (n := 6) 1 (prependPerm (n := 5) 1 (prependPerm (n := 4) 1 (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  have hn2 : L2.Nodup := by unfold L2; decide +kernel
  have hv2 : L2.all (valid (j := 2) A B0 A true) = true := by unfold L2; decide +kernel
  have h2 := discount μ A B0 A (j := 2) (by decide) 0 L2 hn2 hv2 (by unfold L2; decide +kernel)
  have h3 := coarse μ A B0 A (j := 3) (by decide) 4 (by decide +kernel)
  have h4 := coarse μ A B0 A (j := 4) (by decide) 5 (by decide +kernel)
  have h5 := coarse μ A B0 A (j := 5) (by decide) 132 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma up0 : chance μ A B0 B0 ≤ (572088:ℝ)/665280 := by
  have H := score_up μ A B0 B0 (ne 0).symm (t := 1) (by decide)
  rw [show Finset.Icc 1 1 = {1} by decide] at H
  let L1 : List (Pattern (6+1)) := [(prependPerm (n := 6) 0 (prependPerm (n := 5) 0 (prependPerm (n := 4) 0 (prependPerm (n := 3) 0 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))]
  have hn1 : L1.Nodup := by unfold L1; decide +kernel
  have hv1 : L1.all (valid (j := 1) A B0 B0 false) = true := by unfold L1; decide +kernel
  have h1 := credit μ A B0 B0 (j := 1) L1 hn1 hv1
  rw [show L1.length = 1 from rfl] at h1
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1
  linarith only [H,h1]
lemma win0 : win μ B0 A < win μ B5 A := by
  exact Direct.compare μ A B5 (by decide) (ne 5) (ne 0) (up5 μ) (lo5 μ) (lo0 μ) (up0 μ) (by norm_num) (by norm_num) (by norm_num)
lemma lo1 : (527076:ℝ)/665280 ≤ chance μ A B1 A := by
  have H := score_down μ A B1 A (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B1 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B1 A (j := 2) (by decide) 3 (by decide +kernel)
  have h3 := coarse μ A B1 A (j := 3) (by decide) 4 (by decide +kernel)
  have h4 := coarse μ A B1 A (j := 4) (by decide) 5 (by decide +kernel)
  have h5 := coarse μ A B1 A (j := 5) (by decide) 132 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma win1 : win μ B1 A < win μ B5 A := by
  exact Direct.compare μ A B5 (by decide) (ne 5) (ne 1) (up5 μ) (lo5 μ) (lo1 μ) (unit μ A B1 B1 (ne 1).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)
lemma lo2 : (538956:ℝ)/665280 ≤ chance μ A B2 A := by
  have H := score_down μ A B2 A (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B2 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B2 A (j := 2) (by decide) 2 (by decide +kernel)
  have h3 := coarse μ A B2 A (j := 3) (by decide) 4 (by decide +kernel)
  have h4 := coarse μ A B2 A (j := 4) (by decide) 5 (by decide +kernel)
  have h5 := coarse μ A B2 A (j := 5) (by decide) 132 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma win2 : win μ B2 A < win μ B5 A := by
  exact Direct.compare μ A B5 (by decide) (ne 5) (ne 2) (up5 μ) (lo5 μ) (lo2 μ) (unit μ A B2 B2 (ne 2).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)
lemma lo3 : (540276:ℝ)/665280 ≤ chance μ A B3 A := by
  have H := score_down μ A B3 A (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B3 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B3 A (j := 2) (by decide) 2 (by decide +kernel)
  have h3 := coarse μ A B3 A (j := 3) (by decide) 3 (by decide +kernel)
  have h4 := coarse μ A B3 A (j := 4) (by decide) 5 (by decide +kernel)
  have h5 := coarse μ A B3 A (j := 5) (by decide) 132 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma win3 : win μ B3 A < win μ B5 A := by
  exact Direct.compare μ A B5 (by decide) (ne 5) (ne 3) (up5 μ) (lo5 μ) (lo3 μ) (unit μ A B3 B3 (ne 3).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)
lemma lo4 : (540408:ℝ)/665280 ≤ chance μ A B4 A := by
  have H := score_down μ A B4 A (by decide)
  rw [show Finset.Ico 1 6 = {1,2,3,4,5} by decide] at H
  have h1 := coarse μ A B4 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B4 A (j := 2) (by decide) 2 (by decide +kernel)
  have h3 := coarse μ A B4 A (j := 3) (by decide) 3 (by decide +kernel)
  have h4 := coarse μ A B4 A (j := 4) (by decide) 4 (by decide +kernel)
  have h5 := coarse μ A B4 A (j := 5) (by decide) 132 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5
  linarith only [H,h1,h2,h3,h4,h5]
lemma win4 : win μ B4 A < win μ B5 A := by
  exact Direct.compare μ A B5 (by decide) (ne 5) (ne 4) (up5 μ) (lo5 μ) (lo4 μ) (unit μ A B4 B4 (ne 4).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)

lemma nonpre {c : Pattern 6} (hc : c ≠ A) (hn : overlapBool c A 1 = false) :
    win μ c A < win μ B5 A := by
  have h : (553824:ℝ)/665280 ≤ chance μ A c A := by
    have H := nonpreLoInt_le μ (by decide) hn
    rw [show nonpreLoInt A = 553824 by decide +kernel,
      show wtInt 6 0 = 665280 by decide +kernel] at H
    exact_mod_cast H
  exact Direct.compare μ A B5 (by decide) (ne 5) hc (up5 μ) (lo5 μ) h
    (unit μ A c c hc.symm (by decide)) (by norm_num) (by norm_num) (by norm_num)

theorem reduce (x : Pattern 6) (h : IsM x) :
    IsBest μ x (bestReplyRule 5 x) := by
  have e : x = A := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [h i]
    fin_cases i <;> decide +kernel
  subst x
  rw [rule_M (by decide) h 5 (by decide)]
  refine ⟨ne 5,fun c hca hcb => ?_⟩
  by_cases hov : overlapBool c A 1 = true
  · obtain ⟨r,rfl⟩ := exists_C_of_overlapBool_one (by decide) hov
    fin_cases r
    · exact win0 μ
    · exact win1 μ
    · exact win2 μ
    · exact win3 μ
    · exact win4 μ
    · exact False.elim (hcb rfl)
  exact nonpre μ hca (Bool.eq_false_iff.mpr hov)

#print axioms reduce
end Races.Direct.Six
