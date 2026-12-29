import CubeCount.Statement
import CubeCount.Schrijver
import CubeCount.Marked

/-! # Directed covers of a graph

A directed cover of `U` is a permutation with support `U` that moves every vertex of `U` to a
neighbour. Schrijver's and Brègman's theorems bound their number. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

open Classical in
/-- The directed cycles of a graph (including the 2-cycles along an edge). -/
noncomputable def graphCycles : Finset (Perm V) :=
  univ.filter fun c => c.IsCycle ∧ ∀ v ∈ c.supportFinset, Γ.Adj v (c v)

variable {Γ}

theorem mem_graphCycles {c : Perm V} :
    c ∈ graphCycles Γ ↔ c.IsCycle ∧ ∀ v ∈ c.supportFinset, Γ.Adj v (c v) := by
  classical
  simp [graphCycles]

theorem mem_cov_graph {U : Finset V} {σ : Perm V} :
    σ ∈ cov (graphCycles Γ) U ↔ σ.supportFinset = U ∧ ∀ v ∈ U, Γ.Adj v (σ v) := by
  rw [mem_cov]
  refine and_congr_right fun hU => ⟨fun h v hv => ?_, fun h c hc => ?_⟩
  · rw [← hU] at hv
    have h1 := cycleOf_mem_cycleFactorsFinset_iff.mpr hv
    have h2 := (mem_graphCycles.mp (h h1)).2 v (by
      rw [mem_supportFinset_cycleOf_iff]; exact ⟨SameCycle.refl _ _, hv⟩)
    rwa [cycleOf_apply_self] at h2
  · obtain ⟨h1, h2⟩ := mem_cycleFactorsFinset_iff.mp hc
    refine mem_graphCycles.mpr ⟨h1, fun v hv => ?_⟩
    rw [h2 v hv]
    exact h v (hU ▸ mem_cycleFactorsFinset_supportFinset_le hc hv)

variable [DecidableRel Γ.Adj]

/-- Brègman's bound for covers, with the degrees inside `U`. -/
theorem card_cov_le_sum (U : Finset V) :
    ((cov (graphCycles Γ) U).card : ℝ) ≤ Real.exp (∑ u ∈ U, G (#{w ∈ U | Γ.Adj u w})) := by
  classical
  let s : U → Finset U := fun u => univ.filter fun w => Γ.Adj u w
  have h1 : (cov (graphCycles Γ) U).card ≤ (choices s).card := by
    refine card_le_card_of_injOn (fun σ => if h : ∀ x, σ x ∈ U ↔ x ∈ U then σ.subtypePerm h else 1)
      ?_ ?_
    · intro σ hσ
      obtain ⟨h2, h3⟩ := mem_cov_graph.mp hσ
      have h4 : ∀ x, σ x ∈ U ↔ x ∈ U := fun x => by rw [← h2, apply_mem_supportFinset]
      simp only [h4, implies_true, dite_true]
      refine mem_choices.mpr fun u => ?_
      simp only [s, mem_filter, mem_univ, true_and, subtypePerm_apply]
      exact h3 u u.2
    · intro σ hσ τ hτ h
      obtain ⟨h2, h3⟩ := mem_cov_graph.mp hσ
      obtain ⟨h2', h3'⟩ := mem_cov_graph.mp hτ
      have h4 : ∀ x, σ x ∈ U ↔ x ∈ U := fun x => by rw [← h2, apply_mem_supportFinset]
      have h4' : ∀ x, τ x ∈ U ↔ x ∈ U := fun x => by rw [← h2', apply_mem_supportFinset]
      simp only [h4, h4', implies_true, dite_true] at h
      ext x
      by_cases hx : x ∈ U
      · have := congrArg (fun e : Perm U => ((e ⟨x, hx⟩ : U) : V)) h
        simpa using this
      · have hx1 : x ∉ σ.supportFinset := by rwa [h2]
        have hx2 : x ∉ τ.supportFinset := by rwa [h2']
        rw [mem_supportFinset_iff, not_not] at hx1 hx2
        rw [hx1, hx2]
  refine (Nat.cast_le.mpr h1).trans ((bregman s).trans_eq ?_)
  congr 1
  rw [← sum_coe_sort U]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  refine card_nbij (fun w => (w : V)) (fun w hw => ?_) Subtype.val_injective.injOn fun w hw => ?_
  · exact mem_filter.mpr ⟨w.2, by simpa [s] using hw⟩
  · obtain ⟨h2, h3⟩ := mem_filter.mp hw
    exact ⟨⟨w, h2⟩, by simpa [s] using h3, rfl⟩

/-- Brègman's bound for covers. -/
theorem card_cov_le {D : ℕ} (hD : ∀ v, #{w | Γ.Adj v w} ≤ D) (U : Finset V) :
    ((cov (graphCycles Γ) U).card : ℝ) ≤ Real.exp (G D) ^ U.card := by
  refine (card_cov_le_sum U).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u _ => G_mono (le_trans (card_le_card fun w hw => ?_) (hD u))
  simpa using (mem_filter.mp hw).2

/-- Schrijver's bound for covers of a regular graph. -/
theorem le_card_cov {D : ℕ} (hD0 : 0 < D) (hD : ∀ v, #{w | Γ.Adj v w} = D) :
    ((D : ℝ) / Real.exp 1) ^ Fintype.card V ≤ (cov (graphCycles Γ) univ).card := by
  have h := exp_le_choices hD0 rfl (fun v => univ.filter fun w => Γ.Adj v w) hD fun k => by
    rw [← hD k]
    congr 1
    ext i
    simp [Γ.adj_comm]
  refine h.trans (Nat.cast_le.mpr (card_le_card fun σ hσ => ?_))
  rw [mem_choices] at hσ
  simp only [mem_filter, mem_univ, true_and] at hσ
  refine mem_cov_graph.mpr ⟨?_, fun v _ => hσ v⟩
  ext v
  simpa using (hσ v).ne'

end CubeCount
