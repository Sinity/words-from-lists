import Races30.Finite

open MeasureTheory
namespace Races
variable {n : ℕ} {A : Pattern (n + 1)}

lemma rule_M (h4 : 4 ≤ n + 1) (hm : IsM A) (b : Fin (n+1))
    (hb : ((n + 1 = 4 ∨ n + 1 = 5) ∧ (b : ℕ) + 1 = 2 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = n + 1)) :
    bestReplyRule n A = C A b := by
  rw [bestReplyRule, dif_neg (by omega), if_neg (by omega), if_pos ((isMBool_eq_true_iff A).mpr hm)]
  split <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega

lemma rule_Z (h4 : 4 ≤ n + 1) (hz : IsZ A) (b : Fin (n+1))
    (hb : (n + 1 = 5 ∧ (b : ℕ) + 1 = 1 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = (n + 1) / 2 + 2)) :
    bestReplyRule n A = C A b := by
  have hm : ¬ IsM A := fun h => isM_not_isZ h4 h hz
  have hc : ¬ IsM (co A) := fun h => isM_not_isZ_co h4 h (by rwa [co_co])
  rw [bestReplyRule, dif_neg (by omega), if_neg (by omega),
    if_neg (mt (isMBool_eq_true_iff A).mp hm),
    if_neg (mt (isMBool_eq_true_iff (co A)).mp hc), if_pos ((isZBool_eq_true_iff A).mpr hz)]
  split <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega

lemma rule_ordinary (h4 : 4 ≤ n + 1)
    (h : ¬ (IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A))) :
    bestReplyRule n A = rotation A := by
  push Not at h
  simp [bestReplyRule, show ¬ n < 2 by omega, show n+1 ≠ 3 by omega,
    isMBool_eq_true_iff, isZBool_eq_true_iff, h.1, h.2.1, h.2.2.1, h.2.2.2]

lemma exc_diff (h4 : 4 ≤ n + 1) (h : IsM A ∨ IsZ A) :
    bestReplyRule n A ≠ rotation A := by
  intro he
  have e := DFunLike.congr_fun he 0
  have hr : rotation A 0 = A (Fin.last n) := by
    simp only [rotation, Equiv.trans_apply, finRotate_symm_zero]
  rw [hr] at e
  rcases h with hm | hz
  · have hl := hm (Fin.last n)
    simp only [Fin.val_last, Nat.mod_self] at hl
    by_cases h5 : n+1 = 4 ∨ n+1 = 5
    · rw [rule_M h4 hm ⟨1,by omega⟩ (by left; exact ⟨h5,rfl⟩), C_zero] at e
      have hv := congrArg Fin.val e; rw [hl] at hv; simp only at hv; omega
    · rw [rule_M h4 hm ⟨n,by omega⟩ (by right; exact ⟨by omega,rfl⟩), C_zero] at e
      have hv := congrArg Fin.val e; rw [hl] at hv; simp only at hv; omega
  · have hl := hz.2 (Fin.last n)
    have ho := hz.1
    simp only [Fin.val_last, if_pos (show n % 2 = 0 by omega)] at hl
    by_cases h5 : n+1 = 5
    · rw [rule_Z h4 hz ⟨0,by omega⟩ (by left; exact ⟨h5,rfl⟩), C_zero] at e
      have hv := congrArg Fin.val e; rw [hl] at hv; simp only at hv; omega
    · rw [rule_Z h4 hz ⟨(n+1)/2+1,by omega⟩ (by right; exact ⟨by omega,rfl⟩), C_zero] at e
      have hv := congrArg Fin.val e; rw [hl] at hv; simp only at hv; omega

lemma rule_large (h7 : 7 ≤ n+1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (A : Pattern (n+1))
    (hex : n+1 = 7 → ¬ (IsZ A ∨ IsZ (co A))) :
    IsBest μ A (bestReplyRule n A) := by
  have special (B : Pattern (n+1)) (h : IsM B ∨ IsZ B) (hz7 : n+1 = 7 → ¬ IsZ B)
      (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
      IsBest ν B (bestReplyRule n B) := by
    rcases h with hm | hz
    · rw [rule_M (by omega) hm ⟨n,by omega⟩ (by right; exact ⟨by omega,rfl⟩)]
      exact best_M_ge7 ν (by omega) hm rfl
    · have ho := hz.1
      have hn : n+1 ≠ 7 := fun e => hz7 e hz
      rw [rule_Z (by omega) hz ⟨(n+1)/2+1,by omega⟩ (by right; exact ⟨by omega,rfl⟩)]
      exact best_Z_ge9 ν (by omega) hz rfl
  by_cases h : IsM A ∨ IsZ A
  · exact special A h (fun e z => hex e (.inl z)) μ
  by_cases hc : IsM (co A) ∨ IsZ (co A)
  · have H := isBest_co_of_forall (special (co A) hc (fun e z => hex e (.inr z))) μ
    rwa [co_co, bestReplyRule_co n (by omega), co_co] at H
  have ho : ¬ (IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A)) := by tauto
  rw [rule_ordinary (by omega) ho]
  exact best_ordinary_ge7 μ (by omega) ho


def Conclusion (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (A : Pattern (n+1)) : Prop :=
    -- exactly one reply has the greatest probability of winning
    (∃! B, B ≠ A ∧ ∀ C, C ≠ A → win μ C A ≤ win μ B A) ∧
    -- for k = 3 it is the rotation
    (n + 1 = 3 → IsBest μ A (rotation A)) ∧
    -- for k ≥ 4 it is the rotation exactly when neither the opening nor its complement is M or Z
    (4 ≤ n + 1 → (IsBest μ A (rotation A) ↔ ¬ (IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A)))) ∧
    -- the table
    (IsM A → ∀ b : Fin (n + 1),
      ((n + 1 = 4 ∨ n + 1 = 5) ∧ (b : ℕ) + 1 = 2 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = n + 1) → IsBest μ A (C A b)) ∧
    (IsZ A → ∀ b : Fin (n + 1),
      (n + 1 = 5 ∧ (b : ℕ) + 1 = 1 ∨ 6 ≤ n + 1 ∧ (b : ℕ) + 1 = (n + 1) / 2 + 2) → IsBest μ A (C A b)) ∧
    -- the best reply to a complement is the complement of the best reply
    (∀ B, IsBest μ A B → IsBest μ (co A) (co B))


lemma assemble (h3 : 3 ≤ n+1)
    (h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
      IsBest ν A (bestReplyRule n A))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Conclusion μ n A := by
  have hb := h μ
  have unique (B : Pattern (n+1)) (hB : IsBest μ A B) : B = bestReplyRule n A := by
    by_contra he
    exact (hb.2 B hB.1 he).asymm (hB.2 _ hb.1 (Ne.symm he))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨bestReplyRule n A, ⟨hb.1,fun C hc => ?_⟩,fun C hc => ?_⟩
    · by_cases e : C = bestReplyRule n A
      · exact le_of_eq (by rw [e])
      exact (hb.2 C hc e).le
    · by_contra he
      exact (hb.2 C hc.1 he).not_ge (hc.2 _ hb.1)
  · intro hk
    simpa [bestReplyRule,hk,show ¬ n < 2 by omega] using hb
  · intro hk
    constructor
    · intro hr he
      have e := (unique _ hr).symm
      rcases he with hm | hz | hc
      · exact exc_diff hk (.inl hm) e
      · exact exc_diff hk (.inr hz) e
      · apply exc_diff hk hc
        rw [bestReplyRule_co n (by omega),rotation_co,e]
    · intro ho
      rwa [rule_ordinary hk ho] at hb
  · intro hm b hc
    rwa [rule_M (by omega) hm b hc] at hb
  · intro hz b hc
    rwa [rule_Z (by omega) hz b hc] at hb
  · intro B hB
    rw [unique B hB]
    exact isBest_co_of_forall h μ

theorem large (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (A : Pattern (n+1)) (h : 8 ≤ n+1) : Conclusion μ n A :=
  assemble (by omega) (fun ν _ _ => rule_large (by omega) ν A (by omega)) μ

theorem reduce_to_short (h : ∀ n : ℕ, 3 ≤ n+1 → n+1 ≤ 6 → ∀ A : Pattern (n+1),
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
    IsBest ν A (bestReplyRule n A))
    (z : ∀ A : Pattern 7, IsZ A → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
      [NullSingletonClass ν], IsBest ν A (bestReplyRule 6 A)) : BestReplyTheorem := by
  intro μ _ _ n A hn
  by_cases hs : n+1 ≤ 6
  · exact assemble hn (h n hn hs A) μ
  by_cases he : n+1 = 7
  · have h6 : n = 6 := by omega
    subst n
    by_cases hz : IsZ A
    · exact assemble hn (z A hz) μ
    by_cases hc : IsZ (co A)
    · refine assemble hn ?_ μ
      intro ν _ _
      have H := isBest_co_of_forall (z (co A) hc) ν
      rwa [co_co, bestReplyRule_co 6 (by omega), co_co] at H
    exact assemble hn (fun ν _ _ => rule_large (by omega) ν A (by tauto)) μ
  exact large μ n A (by omega)

#print axioms large
#print axioms reduce_to_short
end Races
