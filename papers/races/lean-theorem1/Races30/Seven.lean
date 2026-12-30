import Races30.DirectBounds
import Races30.Assembly
open MeasureTheory
namespace Races.Direct.Seven
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
def A : Pattern 7 := (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))
def B0 : Pattern 7 := C A 0
def B1 : Pattern 7 := C A 1
def B2 : Pattern 7 := C A 2
def B3 : Pattern 7 := C A 3
def B4 : Pattern 7 := C A 4
def B5 : Pattern 7 := C A 5
def B6 : Pattern 7 := C A 6
lemma ne (r : Fin 7) : C A r ≠ A := by
  intro h
  have H := congrArg (fun e : Pattern 7 => e 1) h
  fin_cases r <;> revert H <;> decide +kernel

lemma up4 : chance μ A B4 A ≤ (14603160:ℝ)/17297280 := by
  have H := score_up μ A B4 A (ne 4).symm (t := 3) (by decide)
  rw [show Finset.Icc 1 3 = {1,2,3} by decide] at H
  let L1 : List (Pattern (7+1)) := [(prependPerm (n := 7) 5 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  have hn1 : L1.Nodup := by unfold L1; decide +kernel
  have hv1 : L1.all (valid (j := 1) A B4 A false) = true := by unfold L1; decide +kernel
  have h1 := credit μ A B4 A (j := 1) L1 hn1 hv1
  rw [show L1.length = 1 from rfl] at h1
  let L2 : List (Pattern (7+2)) := [(prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  have hn2 : L2.Nodup := by unfold L2; decide +kernel
  have hv2 : L2.all (valid (j := 2) A B4 A false) = true := by unfold L2; decide +kernel
  have h2 := credit μ A B4 A (j := 2) L2 hn2 hv2
  rw [show L2.length = 2 from rfl] at h2
  let L3 : List (Pattern (7+3)) := [(prependPerm (n := 9) 4 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 5 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 6 (prependPerm (n := 8) 0 (prependPerm (n := 7) 2 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  have hn3 : L3.Nodup := by unfold L3; decide +kernel
  have hv3 : L3.all (valid (j := 3) A B4 A false) = true := by unfold L3; decide +kernel
  have h3 := credit μ A B4 A (j := 3) L3 hn3 hv3
  rw [show L3.length = 3 from rfl] at h3
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3
  linarith only [H,h1,h2,h3]
lemma lo4 : (17287620:ℝ)/17297280 ≤ chance μ A B4 B4 := by
  have H := score_down μ A B4 B4 (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B4 B4 (j := 1) (by decide) 0 (by decide +kernel)
  have h2 := coarse μ A B4 B4 (j := 2) (by decide) 0 (by decide +kernel)
  have h3 := coarse μ A B4 B4 (j := 3) (by decide) 0 (by decide +kernel)
  have h4 := coarse μ A B4 B4 (j := 4) (by decide) 0 (by decide +kernel)
  have h5 := coarse μ A B4 B4 (j := 5) (by decide) 10 (by decide +kernel)
  have h6 := coarse μ A B4 B4 (j := 6) (by decide) 560 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma lo0 : (14614502:ℝ)/17297280 ≤ chance μ A B0 A := by
  have H := score_down μ A B0 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B0 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B0 A (j := 2) (by decide) 2 (by decide +kernel)
  let L3 : List (Pattern (7+3)) := [(prependPerm (n := 9) 0 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 0 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  have hn3 : L3.Nodup := by unfold L3; decide +kernel
  have hv3 : L3.all (valid (j := 3) A B0 A true) = true := by unfold L3; decide +kernel
  have h3 := discount μ A B0 A (j := 3) (by decide) 1 L3 hn3 hv3 (by unfold L3; decide +kernel)
  have h4 := coarse μ A B0 A (j := 4) (by decide) 6 (by decide +kernel)
  have h5 := coarse μ A B0 A (j := 5) (by decide) 10 (by decide +kernel)
  have h6 := coarse μ A B0 A (j := 6) (by decide) 85 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma win0 : win μ B0 A < win μ B4 A := by
  exact Direct.compare μ A B4 (by decide) (ne 4) (ne 0) (up4 μ) (lo4 μ) (lo0 μ) (unit μ A B0 B0 (ne 0).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)
lemma lo1 : (14614502:ℝ)/17297280 ≤ chance μ A B1 A := by
  have H := score_down μ A B1 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B1 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B1 A (j := 2) (by decide) 2 (by decide +kernel)
  let L3 : List (Pattern (7+3)) := [(prependPerm (n := 9) 1 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 1 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  have hn3 : L3.Nodup := by unfold L3; decide +kernel
  have hv3 : L3.all (valid (j := 3) A B1 A true) = true := by unfold L3; decide +kernel
  have h3 := discount μ A B1 A (j := 3) (by decide) 1 L3 hn3 hv3 (by unfold L3; decide +kernel)
  have h4 := coarse μ A B1 A (j := 4) (by decide) 6 (by decide +kernel)
  have h5 := coarse μ A B1 A (j := 5) (by decide) 10 (by decide +kernel)
  have h6 := coarse μ A B1 A (j := 6) (by decide) 85 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma win1 : win μ B1 A < win μ B4 A := by
  exact Direct.compare μ A B4 (by decide) (ne 4) (ne 1) (up4 μ) (lo4 μ) (lo1 μ) (unit μ A B1 B1 (ne 1).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)
lemma lo2 : (14566454:ℝ)/17297280 ≤ chance μ A B2 A := by
  have H := score_down μ A B2 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B2 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B2 A (j := 2) (by decide) 2 (by decide +kernel)
  have h3 := coarse μ A B2 A (j := 3) (by decide) 3 (by decide +kernel)
  have h4 := coarse μ A B2 A (j := 4) (by decide) 6 (by decide +kernel)
  have h5 := coarse μ A B2 A (j := 5) (by decide) 10 (by decide +kernel)
  have h6 := coarse μ A B2 A (j := 6) (by decide) 85 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma up2 : chance μ A B2 B2 ≤ (17070768:ℝ)/17297280 := by
  have H := score_up μ A B2 B2 (ne 2).symm (t := 2) (by decide)
  rw [show Finset.Icc 1 2 = {1,2} by decide] at H
  have h1 : 0 ≤ points μ A B2 B2 1 := by unfold points; positivity
  let L2 : List (Pattern (7+2)) := [(prependPerm (n := 8) 2 (prependPerm (n := 7) 0 (prependPerm (n := 6) 2 (prependPerm (n := 5) 0 (prependPerm (n := 4) 2 (prependPerm (n := 3) 0 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  have hn2 : L2.Nodup := by unfold L2; decide +kernel
  have hv2 : L2.all (valid (j := 2) A B2 B2 false) = true := by unfold L2; decide +kernel
  have h2 := credit μ A B2 B2 (j := 2) L2 hn2 hv2
  rw [show L2.length = 1 from rfl] at h2
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2
  linarith only [H,h1,h2]
lemma win2 : win μ B2 A < win μ B4 A := by
  exact Direct.compare μ A B4 (by decide) (ne 4) (ne 2) (up4 μ) (lo4 μ) (lo2 μ) (up2 μ) (by norm_num) (by norm_num) (by norm_num)
lemma lo3 : (12810882:ℝ)/17297280 ≤ chance μ A B3 A := by
  have H := score_down μ A B3 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B3 A (j := 1) (by decide) 2 (by decide +kernel)
  let L2 : List (Pattern (7+2)) := [(prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))), (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))]
  have hn2 : L2.Nodup := by unfold L2; decide +kernel
  have hv2 : L2.all (valid (j := 2) A B3 A true) = true := by unfold L2; decide +kernel
  have h2 := discount μ A B3 A (j := 2) (by decide) 0 L2 hn2 hv2 (by unfold L2; decide +kernel)
  have h3 := coarse μ A B3 A (j := 3) (by decide) 6 (by decide +kernel)
  have h4 := coarse μ A B3 A (j := 4) (by decide) 6 (by decide +kernel)
  have h5 := coarse μ A B3 A (j := 5) (by decide) 20 (by decide +kernel)
  have h6 := coarse μ A B3 A (j := 6) (by decide) 85 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma up3 : chance μ A B3 B3 ≤ (15141984:ℝ)/17297280 := by
  have H := score_up μ A B3 B3 (ne 3).symm (t := 1) (by decide)
  rw [show Finset.Icc 1 1 = {1} by decide] at H
  let L1 : List (Pattern (7+1)) := [(prependPerm (n := 7) 0 (prependPerm (n := 6) 3 (prependPerm (n := 5) 0 (prependPerm (n := 4) 2 (prependPerm (n := 3) 0 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))]
  have hn1 : L1.Nodup := by unfold L1; decide +kernel
  have hv1 : L1.all (valid (j := 1) A B3 B3 false) = true := by unfold L1; decide +kernel
  have h1 := credit μ A B3 B3 (j := 1) L1 hn1 hv1
  rw [show L1.length = 1 from rfl] at h1
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1
  linarith only [H,h1]
lemma win3 : win μ B3 A < win μ B4 A := by
  exact Direct.compare μ A B4 (by decide) (ne 4) (ne 3) (up4 μ) (lo4 μ) (lo3 μ) (up3 μ) (by norm_num) (by norm_num) (by norm_num)
lemma lo5 : (14612682:ℝ)/17297280 ≤ chance μ A B5 A := by
  have H := score_down μ A B5 A (by decide)
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide] at H
  have h1 := coarse μ A B5 A (j := 1) (by decide) 1 (by decide +kernel)
  have h2 := coarse μ A B5 A (j := 2) (by decide) 2 (by decide +kernel)
  let L3 : List (Pattern (7+3)) := [(prependPerm (n := 9) 7 (prependPerm (n := 8) 0 (prependPerm (n := 7) 3 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))))))))), (prependPerm (n := 9) 7 (prependPerm (n := 8) 0 (prependPerm (n := 7) 4 (prependPerm (n := 6) 0 (prependPerm (n := 5) 3 (prependPerm (n := 4) 0 (prependPerm (n := 3) 2 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))))))))]
  have hn3 : L3.Nodup := by unfold L3; decide +kernel
  have hv3 : L3.all (valid (j := 3) A B5 A true) = true := by unfold L3; decide +kernel
  have h3 := discount μ A B5 A (j := 3) (by decide) 1 L3 hn3 hv3 (by unfold L3; decide +kernel)
  have h4 := coarse μ A B5 A (j := 4) (by decide) 6 (by decide +kernel)
  have h5 := coarse μ A B5 A (j := 5) (by decide) 20 (by decide +kernel)
  have h6 := coarse μ A B5 A (j := 6) (by decide) 85 (by decide +kernel)
  norm_num [wt,Nat.factorial,Finset.sum_insert] at H h1 h2 h3 h4 h5 h6
  linarith only [H,h1,h2,h3,h4,h5,h6]
lemma win5 : win μ B5 A < win μ B4 A := by
  exact Direct.compare μ A B4 (by decide) (ne 4) (ne 5) (up4 μ) (lo4 μ) (lo5 μ) (unit μ A B5 B5 (ne 5).symm (by decide)) (by norm_num) (by norm_num) (by norm_num)

lemma nonpre {c : Pattern 7} (hc : c ≠ A) (hn : overlapBool c A 1 = false) :
    win μ c A < win μ B4 A := by
  have h : (14668920:ℝ)/17297280 ≤ chance μ A c A := by
    have H := nonpreLoInt_le μ (by decide) hn
    rw [show nonpreLoInt A = 14668920 by decide +kernel,
      show wtInt 7 0 = 17297280 by decide +kernel] at H
    exact_mod_cast H
  exact Direct.compare μ A B4 (by decide) (ne 4) hc (up4 μ) (lo4 μ) h
    (unit μ A c c hc.symm (by decide)) (by norm_num) (by norm_num) (by norm_num)

theorem reduce (last : win μ B6 A < win μ B4 A) (x : Pattern 7) (h : IsZ x) :
    IsBest μ x (bestReplyRule 6 x) := by
  have e : x = A := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [h.2 i]
    fin_cases i <;> decide +kernel
  subst x
  rw [rule_Z (by decide) h 4 (by decide)]
  refine ⟨ne 4,fun c hca hcb => ?_⟩
  by_cases hov : overlapBool c A 1 = true
  · obtain ⟨r,rfl⟩ := exists_C_of_overlapBool_one (by decide) hov
    fin_cases r
    · exact win0 μ
    · exact win1 μ
    · exact win2 μ
    · exact win3 μ
    · exact False.elim (hcb rfl)
    · exact win5 μ
    · exact last
  exact nonpre μ hca (Bool.eq_false_iff.mpr hov)

#print axioms reduce
end Races.Direct.Seven
