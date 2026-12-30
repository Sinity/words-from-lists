import Races30.Race
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Local estimates for Theorem 2. Index times by the start of the final window.
The observation count at the stopping time is m+k. -/
noncomputable section
namespace Races.Stopping
open MeasureTheory Set
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} {H V : Set (ℕ → ℝ)}

def q (k : ℕ) (H : Set (ℕ → ℝ)) (m : ℕ) := (law μ).real (quiet k H m)
def p (H V : Set (ℕ → ℝ)) (m : ℕ) := (law μ).real (before H m ∩ shift m ⁻¹' V)
def overlap (H V : Set (ℕ → ℝ)) (j : ℕ) := (law μ).real (H ∩ shift j ⁻¹' V)

lemma fresh (hH : MeasurableSet H) (dep : Upto k H) (hV : MeasurableSet V) (m : ℕ) :
    (law μ).real (quiet k H m ∩ shift m ⁻¹' V) = q μ k H m * (law μ).real V := by
  simp only [q,measureReal_def,law_indep μ (measurable_quiet hH m) hV (upto_quiet dep m),
    ENNReal.toReal_mul]

lemma short {m : ℕ} (hm : m < k) : q μ k H m = 1 := by
  have e : quiet k H m = univ := eq_univ_of_forall fun _ _ h => by omega
  simp [q,e]

lemma drop (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k) (m : ℕ) :
    q μ k H m ≤ q μ k H (m+1) + q μ k H (m+1-k) * (law μ).real H := by
  rw [← fresh μ hH dep hH]
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  by_cases a : x ∈ quiet k H (m+1)
  · exact .inl a
  right
  refine ⟨fun i hi => hx i (by omega),?_⟩
  by_contra b
  apply a
  intro i hi
  by_cases h : i+k ≤ m
  · exact hx i h
  · rw [show i = m+1-k by omega]
    exact b

/-- Keeping the preceding window alone gives a sharper form of the
lower bound on the loss. -/
lemma previous (hH : MeasurableSet H) (dep : Upto k H) (hk : 0 < k)
    (hV : MeasurableSet V) (m : ℕ) :
    p μ H V (m+1) ≤ q μ k H m * ((law μ).real V - overlap μ H V 1) := by
  have e : (law μ).real ((shift 1 ⁻¹' V) ∩ Hᶜ) = (law μ).real V - overlap μ H V 1 := by
    have a := measureReal_inter_add_sdiff (μ := law μ) (s := shift 1 ⁻¹' V) hH
    rw [inter_comm,show (law μ).real (shift 1 ⁻¹' V) = (law μ).real V by
      rw [measureReal_def,law_shift μ 1 hV]; rfl] at a
    exact eq_sub_of_add_eq' a
  rw [← e,← fresh μ hH dep ((measurable_shift 1 hV).inter hH.compl)]
  refine measureReal_mono ?_
  rintro x ⟨b,h⟩
  refine ⟨fun i hi => b i (by omega),?_,b m (by omega)⟩
  change shift 1 (shift m x) ∈ V
  rw [shift_shift]
  exact h

lemma cut (hH : MeasurableSet H) (dep : Upto k H) (hV : MeasurableSet V) (m : ℕ) :
    q μ k H m * (law μ).real V ≤ p μ H V m +
      ∑ j ∈ Finset.Ico 1 k, q μ k H (m-j) * overlap μ H V j := by
  let D (j : ℕ) := quiet k H (m-j) ∩ shift (m-j) ⁻¹' (H ∩ shift j ⁻¹' V)
  have e (j : ℕ) : q μ k H (m-j) * overlap μ H V j = (law μ).real (D j) :=
    (fresh μ hH dep (hH.inter (measurable_shift j hV)) _).symm
  simp_rw [e]
  rw [← fresh μ hH dep hV]
  apply le_trans _ (add_le_add (le_refl _) (measureReal_biUnion_finset_le _ D))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x ⟨a,h⟩
  by_cases b : x ∈ before H m
  · exact .inl ⟨b,h⟩
  have ex : ∃ i, i < m ∧ shift i x ∈ H := by simpa [before] using b
  obtain ⟨i,hi,hx⟩ := ex
  have gt : m < i+k := lt_of_not_ge fun g => a i g hx
  right
  refine mem_iUnion.mpr ⟨m-i,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr (by omega),?_⟩⟩
  unfold D
  rw [show m-(m-i) = i by omega]
  refine ⟨fun j hj => a j (by omega),hx,?_⟩
  change shift (m-i) (shift i x) ∈ V
  rw [shift_shift,show i+(m-i) = m by omega]
  exact h

#print axioms previous
#print axioms cut
end Races.Stopping
