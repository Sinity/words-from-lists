import Races30.OpenZ
import Statement

/-!
# Bridge from integer words (`Words`, `Ordinary`, `OpenM`, `OpenZ`) to `Statement.lean` (`Pattern`)

Establishes:
1. `win_lt_of_score`: score comparison implies `win μ C A < win μ B A`.
2. Complement symmetry: `win μ (co B) (co A) = win (μ.map (-·)) B A`.
3. Exact correspondence of `rotation`, `C`, `IsM`, `IsZ` with `rot`, `ins`, `mW`, `mB`, `zW`, `zB`, `Exc`.
4. `best_ordinary_ge7`, `best_M_ge7`, `best_Z_ge9`.
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- Convert a `Pattern k = Equiv.Perm (Fin k)` to an integer word `ℕ → ℤ`. -/
def toWord {k : ℕ} (P : Pattern k) : ℕ → ℤ :=
  fun i => if h : i < k then ((P ⟨i, h⟩ : ℕ) : ℤ) else 0

lemma ranks_toWord {k : ℕ} (P : Pattern k) : Ranks k (toWord P) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · simp [toWord, hi]
  · simp only [toWord, hi, dite_true]
    exact_mod_cast (P ⟨i, hi⟩).2
  · simp only [toWord, hi, hj, dite_true, Nat.cast_inj] at e
    have := P.injective (Fin.ext e)
    exact congrArg Fin.val this

lemma same_toWord_iff {k : ℕ} (P : Pattern k) (x : ℕ → ℝ) (t : ℕ) :
    shift t x ∈ typ k (up (toWord P)) ↔ Forms P x t := by
  simp only [typ, mem_ofPred_eq, Same, shift, up, toWord, Forms]
  constructor
  · intro h i j
    have := h i.1 i.2 j.1 j.2
    simp only [i.2, j.2, dite_true, Int.cast_natCast, Nat.cast_lt] at this
    exact this
  · intro h i hi j hj
    have := h ⟨i, hi⟩ ⟨j, hj⟩
    simp only [hi, hj, dite_true, Int.cast_natCast, Nat.cast_lt]
    exact this

lemma same_toWord_eq {k : ℕ} {P Q : Pattern k} :
    Same k (up (toWord P)) (up (toWord Q)) ↔ P = Q := by
  constructor
  · intro h
    ext ⟨i, hi⟩
    have := (ranks_toWord P).eq_of_same (ranks_toWord Q) h i hi
    simp only [toWord, hi, dite_true, Nat.cast_inj] at this
    exact this
  · rintro rfl
    exact fun _ _ _ _ => Iff.rfl

lemma beats_toWord {k : ℕ} (B A : Pattern k) :
    {x | Beats B A x} = beats k (up (toWord B)) (up (toWord A)) := by
  ext x
  simp only [mem_ofPred_eq, Beats, beats, same_toWord_iff]

lemma win_eq_front {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {B A : Pattern k} (hBA : B ≠ A) :
    win μ B A = (front μ (hit k (up (toWord A)) (up (toWord B))) (typ k (up (toWord B)))).toReal := by
  unfold win Measure.real
  rw [beats_toWord, law_beats μ (fun h => hBA (same_toWord_eq.1 h).symm)]

/-- Winning comparison from scores of integer words. -/
lemma win_lt_of_score {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hk : 0 < k) {A B C : Pattern k} (hBA : B ≠ A) (hCA : C ≠ A)
    (h : score μ k (up (toWord A)) (up (toWord B)) (up (toWord A)) *
         score μ k (up (toWord A)) (up (toWord C)) (up (toWord C)) <
         score μ k (up (toWord A)) (up (toWord B)) (up (toWord B)) *
         score μ k (up (toWord A)) (up (toWord C)) (up (toWord A))) :
    win μ C A < win μ B A := by
  rw [win_eq_front μ hCA, win_eq_front μ hBA]
  exact compare μ hk (ranks_toWord A).injOn (fun he => hBA (same_toWord_eq.1 he).symm)
    (fun he => hCA (same_toWord_eq.1 he).symm) h

/-! ### Complement symmetry -/

lemma neg_measure_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun r : ℝ => -r)) :=
  ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma neg_measure_nullSingleton (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (μ.map (fun r : ℝ => -r)) := by
  refine ⟨fun r => ?_⟩
  rw [Measure.map_apply measurable_neg (measurableSet_singleton r)]
  have : (fun x : ℝ => -x) ⁻¹' {r} = {-r} := by ext x; simp [neg_eq_iff_eq_neg]
  rw [this]
  exact measure_singleton (-r)

lemma map_neg_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (law μ).map (fun (x : ℕ → ℝ) i => -x i) = law (μ.map (fun r : ℝ => -r)) := by
  haveI := neg_measure_prob μ
  have hm : Measurable (fun (x : ℕ → ℝ) i => -x i) :=
    Measurable.of_eval fun i => measurable_neg.comp (measurable_pi_apply i)
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have e : (fun (x : ℕ → ℝ) i => -x i) ⁻¹' ((s : Set ℕ).pi t) =
      (s : Set ℕ).pi (fun i => (fun r : ℝ => -r) ⁻¹' t i) := by
    ext x; simp [Set.mem_pi]
  unfold law
  rw [e, Measure.infinitePi_pi (fun _ => μ) (fun i hi => measurable_neg (ht i hi))]
  exact Finset.prod_congr rfl fun i hi => (Measure.map_apply measurable_neg (ht i hi)).symm

lemma forms_co_iff {k : ℕ} (P : Pattern k) (x : ℕ → ℝ) (t : ℕ) :
    Forms (co P) x t ↔ Forms P (fun i => -x i) t := by
  simp only [Forms, co, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev, neg_lt_neg_iff]
  exact ⟨fun h i j => h j i, fun h i j => h j i⟩

lemma beats_co_iff {k : ℕ} (B A : Pattern k) (x : ℕ → ℝ) :
    Beats (co B) (co A) x ↔ Beats B A (fun i => -x i) := by
  simp only [Beats, forms_co_iff]

lemma measurable_beats {k : ℕ} (B A : Pattern k) :
    MeasurableSet {x : ℕ → ℝ | Beats B A x} := by
  rw [beats_toWord]
  have h1 : beats k (up (toWord B)) (up (toWord A)) =
      ⋃ t : ℕ, (shift t ⁻¹' typ k (up (toWord B))) ∩ ⋂ s : ℕ, ⋂ (_ : s ≤ t), (shift s ⁻¹' typ k (up (toWord A)))ᶜ := by
    ext x; simp [beats]
  rw [h1]
  exact .iUnion fun t => (measurable_shift t measurable_typ).inter
    (.iInter fun s => .iInter fun _ => (measurable_shift s measurable_typ).compl)

lemma win_co (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} (B A : Pattern k) :
    haveI := neg_measure_prob μ
    win μ (co B) (co A) = win (μ.map (fun r : ℝ => -r)) B A := by
  haveI := neg_measure_prob μ
  unfold win Measure.real
  congr 1
  have hm : Measurable (fun (x : ℕ → ℝ) i => -x i) :=
    Measurable.of_eval fun i => measurable_neg.comp (measurable_pi_apply i)
  change (law μ) {x | Beats (co B) (co A) x} = (law (μ.map (fun r : ℝ => -r))) {x | Beats B A x}
  rw [← map_neg_law μ, Measure.map_apply hm (measurable_beats B A)]
  congr 1
  ext x
  simp [beats_co_iff]

lemma co_co {k : ℕ} (P : Pattern k) : co (co P) = P := by
  ext i
  simp [co]

lemma co_injective {k : ℕ} : Function.Injective (@co k) :=
  Function.LeftInverse.injective co_co

/-- If `B` is the best reply to `A` for EVERY atomless probability measure, then `co B` is the
best reply to `co A` for every atomless probability measure. -/
lemma isBest_co_of_forall {k : ℕ} {A B : Pattern k}
    (h : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν], IsBest ν A B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsBest μ (co A) (co B) := by
  haveI := neg_measure_prob μ
  haveI := neg_measure_nullSingleton μ
  have hν := h (μ.map (fun r : ℝ => -r))
  refine ⟨fun e => hν.1 (co_injective e), fun C hCA hCB => ?_⟩
  have h1 : win μ C (co A) = win (μ.map (fun r : ℝ => -r)) (co C) A := by
    have := win_co μ (co C) A
    simpa [co_co] using this
  have h2 : win μ (co B) (co A) = win (μ.map (fun r : ℝ => -r)) B A := win_co μ B A
  rw [h1, h2]
  exact hν.2 (co C) (fun e => hCA (by rw [← co_co C, e])) (fun e => hCB (by rw [← co_co C, e]))

/-! ### Relating `rotation`, `C`, `IsM`, `IsZ` to `rot`, `ins`, `mW`, `mB`, `zW`, `zB`, `Exc` -/

lemma finRotate_symm_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n :=
  (finRotate (n + 1)).symm_apply_eq.2 finRotate_last.symm

lemma finRotate_symm_succ {n i : ℕ} (hi : i + 1 < n + 1) :
    (finRotate (n + 1)).symm ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
  refine (finRotate (n + 1)).symm_apply_eq.2 ?_
  ext
  rw [coe_finRotate]
  have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
  simp [hne]

lemma toWord_rotation {n : ℕ} (A : Pattern (n + 1)) (i : ℕ) (hi : i < n + 1) :
    toWord (rotation A) i = rot (n + 1) (toWord A) i := by
  simp only [toWord, rotation, rot, hi, dite_true, Equiv.trans_apply]
  cases i with
  | zero =>
    simp only [ite_true, Nat.add_sub_cancel, Nat.lt_succ_self, dite_true]
    change ((A ((finRotate (n + 1)).symm 0) : ℕ) : ℤ) = ((A (Fin.last n) : ℕ) : ℤ)
    rw [finRotate_symm_zero]
  | succ i =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have hlt : i < n + 1 := by omega
    simp only [hlt, dite_true]
    rw [finRotate_symm_succ hi]

lemma toWord_C {n : ℕ} (A : Pattern (n + 1)) (b : Fin (n + 1)) (i : ℕ) (hi : i < n + 1) :
    toWord (C A b) i = ins (n + 1) (toWord A) (b : ℤ) i := by
  have h0 : toWord (C A b) 0 = (b : ℤ) := by
    simp only [toWord, Nat.zero_lt_succ, dite_true, C, rotation, Equiv.trans_apply]
    change (((finSuccEquiv' b).symm (finSuccEquiv' (A (Fin.last n)) (A ((finRotate (n + 1)).symm 0))) : ℕ) : ℤ) = _
    rw [finRotate_symm_zero, finSuccEquiv'_at]
    simp
  have hpre : Penney.overlap (toWord (C A b)) (toWord A) (n + 1) 1 := by
    intro p q hp hq
    simp only [toWord, show p + 1 < n + 1 by omega, show q + 1 < n + 1 by omega,
      show p < n + 1 by omega, show q < n + 1 by omega, dite_true, Nat.cast_lt]
    simp only [C, rotation, Equiv.trans_apply, finRotate_symm_succ (show p + 1 < n + 1 by omega),
      finRotate_symm_succ (show q + 1 < n + 1 by omega)]
    set l := A (Fin.last n)
    set ap := A ⟨p, by omega⟩
    set aq := A ⟨q, by omega⟩
    have hne_p : ap ≠ l := fun h => by
      have := congrArg Fin.val (A.injective h); simp at this; omega
    have hne_q : aq ≠ l := fun h => by
      have := congrArg Fin.val (A.injective h); simp at this; omega
    obtain ⟨yp, hyp⟩ := Fin.exists_succAbove_eq hne_p
    obtain ⟨yq, hyq⟩ := Fin.exists_succAbove_eq hne_q
    rw [← hyp, ← hyq]
    simp only [finSuccEquiv'_succAbove, finSuccEquiv'_symm_some, ← Fin.lt_def,
      b.succAbove_lt_succAbove_iff, l.succAbove_lt_succAbove_iff]
  have := eq_ins (ranks_toWord A) (ranks_toWord (C A b)) (Nat.succ_pos n) hpre i hi
  rwa [h0] at this

lemma toWord_isM {n : ℕ} {A : Pattern (n + 1)} (hM : IsM A) (i : ℕ) (hi : i < n + 1) :
    toWord A i = mW (n + 1) i := by
  have := hM ⟨i, hi⟩
  simp only [toWord, mW, hi, dite_true, this]
  split_ifs with h
  · rw [h, Nat.mod_self]; rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; rfl

lemma toWord_isZ {n : ℕ} {A : Pattern (n + 1)} (hZ : IsZ A) (i : ℕ) (hi : i < n + 1) :
    toWord A i = zW (n + 1) i := by
  have := hZ.2 ⟨i, hi⟩
  simp only [toWord, zW, hi, dite_true, this]
  split_ifs <;> push_cast <;> rfl

lemma toWord_co {k : ℕ} (A : Pattern k) (i : ℕ) (hi : i < k) :
    toWord (co A) i = (k : ℤ) - 1 - toWord A i := by
  simp only [toWord, co, hi, dite_true, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
  have hlt := (A ⟨i, hi⟩).2
  omega

lemma penneyM_rot_iff {n : ℕ} (A : Pattern (n + 1)) :
    Penney.M (rot (n + 1) (toWord A)) (n + 1) ↔ IsM A := by
  have hA := ranks_toWord A
  have hR := hA.rot (by omega)
  constructor
  · intro hm i
    have hord : ∀ p q, p < n + 1 → q < n + 1 →
        (rot (n + 1) (toWord A) p < rot (n + 1) (toWord A) q ↔ p < q) :=
      fun p q hp hq => Penney.mOrder hm p q hp hq
    have hsame : Same (n + 1) (up (rot (n + 1) (toWord A))) (up (fun j => (j : ℤ))) := by
      intro p hp q hq
      simpa [up] using hord p q hp hq
    have hId : Ranks (n + 1) (fun j => (j : ℤ)) :=
      ⟨fun _ _ => by omega, fun _ hi => by omega, fun _ _ _ _ e => by omega⟩
    have heq := hR.eq_of_same hId hsame
    have hi1 := heq ((i.1 + 1) % (n + 1)) (Nat.mod_lt _ (by omega))
    by_cases hlast : i.1 = n
    · have h0 : (i.1 + 1) % (n + 1) = 0 := by rw [hlast, Nat.mod_self]
      rw [h0, rot_zero] at hi1
      simp only [toWord, Nat.add_sub_cancel, Nat.lt_succ_self, dite_true] at hi1
      have hAi : (A i : ℕ) = (A ⟨n, Nat.lt_succ_self n⟩ : ℕ) := congrArg (fun x => (A x : ℕ)) (Fin.ext hlast)
      have hi1' : (A ⟨n, Nat.lt_succ_self n⟩ : ℕ) = 0 := by exact_mod_cast hi1
      rw [hAi, h0, hi1']
    · have hlt : i.1 + 1 < n + 1 := by omega
      have hmod : (i.1 + 1) % (n + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod, rot_succ] at hi1
      simp only [toWord, i.2, dite_true, Fin.eta] at hi1
      rw [hmod]; omega
  · intro hM i hi
    have h1 := toWord_isM hM
    change rot (n + 1) (toWord A) i < rot (n + 1) (toWord A) (i + 1)
    unfold rot
    by_cases hi0 : i = 0
    · subst hi0
      have h0 := h1 n (by omega)
      have h0' := h1 0 (by omega)
      simp only [ite_true, Nat.add_sub_cancel, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ite_false]
      rw [h0, h0']; simp [mW]; omega
    · have ha := h1 (i - 1) (by omega)
      have hb := h1 i (by omega)
      simp only [hi0, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [ha, hb]; simp [mW]; split_ifs <;> omega

lemma penneyZ_rot_iff {n : ℕ} (A : Pattern (n + 1)) :
    Penney.Z (rot (n + 1) (toWord A)) (n + 1) ↔ IsZ A := by
  have hA := ranks_toWord A
  have hR := hA.rot (by omega)
  constructor
  · intro hz
    have hodd : (n + 1) % 2 = 1 := hz.1
    refine ⟨hodd, fun i => ?_⟩
    have hord := fun p q hp hq => Penney.zOrder (rot_last (by omega)) hz p q hp hq
    have hZ_word : Penney.Z (rot (n + 1) (zW (n + 1))) (n + 1) := by
      refine ⟨hodd, fun j hj => ?_⟩
      unfold rot
      cases j with
      | zero =>
        simp only [ite_true, Nat.add_sub_cancel, zero_add, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
          and_false, ite_false, show 2 - 1 = 1 from rfl, zW]
        split_ifs <;> norm_cast <;> omega
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
          show j + 1 + 2 ≠ 0 by omega, show j + 1 + 2 - 1 = j + 2 by omega, zW]
        split_ifs <;> norm_cast <;> omega
    have hordZ := fun p q hp hq => Penney.zOrder (rot_last (A := zW (n + 1)) (by omega)) hZ_word p q hp hq
    have hsame : Same (n + 1) (up (rot (n + 1) (toWord A))) (up (rot (n + 1) (zW (n + 1)))) := by
      intro p hp q hq
      simp only [up, Int.cast_lt]
      rw [hord p q (le_of_lt hp) (le_of_lt hq), ← hordZ p q (le_of_lt hp) (le_of_lt hq)]
    have heq := hR.eq_of_same ((ranks_zW hodd).rot (by omega)) hsame
    by_cases hlast : i.1 = n
    · have h0 := heq 0 (by omega)
      simp only [rot_zero, toWord, Nat.add_sub_cancel, Nat.lt_succ_self, dite_true, zW] at h0
      have hAi : (A i : ℕ) = (A ⟨n, Nat.lt_succ_self n⟩ : ℕ) := congrArg (fun x => (A x : ℕ)) (Fin.ext hlast)
      rw [hAi, hlast]; split_ifs at h0 ⊢ <;> norm_cast at h0 ⊢ <;> omega
    · have hs := heq (i.1 + 1) (by omega)
      simp only [rot_succ, toWord, i.2, dite_true, Fin.eta, zW] at hs
      split_ifs at hs ⊢ <;> norm_cast at hs ⊢ <;> omega
  · intro hZ
    have hodd := hZ.1
    refine ⟨hodd, fun i hi => ?_⟩
    have h1 := toWord_isZ hZ
    unfold rot
    cases i with
    | zero =>
      simp only [ite_true, Nat.add_sub_cancel, zero_add, OfNat.ofNat_ne_zero,
        ite_false, show 2 - 1 = 1 from rfl]
      rw [h1 n (by omega), h1 1 (by omega)]
      simp only [zW]; split_ifs <;> norm_cast <;> omega
    | succ i =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        show i + 1 + 2 ≠ 0 by omega, show i + 1 + 2 - 1 = i + 2 by omega]
      rw [h1 i (by omega), h1 (i + 2) (by omega)]
      simp only [zW]; split_ifs <;> norm_cast <;> omega

/-- `Exc (n + 1) (toWord A)` is equivalent to `IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A)`. -/
lemma exc_iff {n : ℕ} (A : Pattern (n + 1)) :
    Exc (n + 1) (toWord A) ↔ IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A) := by
  have hneg_co : ∀ i ≤ n + 1, Penney.neg (rot (n + 1) (toWord A)) i =
      rot (n + 1) (toWord (co A)) i - ((n + 1 : ℤ) - 1) := by
    intro i hi
    unfold Penney.neg rot
    split_ifs with h0
    · simp only [Nat.add_sub_cancel]
      rw [toWord_co A n (by omega)]; push_cast; ring
    · rw [toWord_co A (i - 1) (by omega)]; push_cast; ring
  have hM_co : Penney.M (Penney.neg (rot (n + 1) (toWord A))) (n + 1) ↔ IsM (co A) := by
    have : Penney.M (Penney.neg (rot (n + 1) (toWord A))) (n + 1) ↔
        Penney.M (rot (n + 1) (toWord (co A))) (n + 1) := by
      unfold Penney.M
      refine forall₂_congr fun i hi => ?_
      rw [hneg_co i (by omega), hneg_co (i + 1) (by omega)]
      omega
    exact this.trans (penneyM_rot_iff (co A))
  have hZ_co : Penney.Z (Penney.neg (rot (n + 1) (toWord A))) (n + 1) ↔ IsZ (co A) := by
    have : Penney.Z (Penney.neg (rot (n + 1) (toWord A))) (n + 1) ↔
        Penney.Z (rot (n + 1) (toWord (co A))) (n + 1) := by
      unfold Penney.Z
      refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [hneg_co i (by omega), hneg_co (i + 2) (by omega)]
      omega
    exact this.trans (penneyZ_rot_iff (co A))
  unfold Exc
  rw [penneyM_rot_iff, penneyZ_rot_iff, hM_co, hZ_co]
  tauto

lemma rotation_ne_self {n : ℕ} (h2 : 2 ≤ n + 1) (A : Pattern (n + 1)) : rotation A ≠ A := by
  intro h
  have h0 := congrArg (fun P : Pattern (n + 1) => P 0) h
  have hrot0 : rotation A 0 = A (Fin.last n) := by
    simp only [rotation, Equiv.trans_apply, finRotate_symm_zero]
  rw [hrot0] at h0
  have := congrArg Fin.val (A.injective h0)
  simp at this; omega

/-- Ordinary openings of length `k ≥ 7`: `rotation A` is the best reply. -/
theorem best_ordinary_ge7 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (h7 : 7 ≤ n + 1) {A : Pattern (n + 1)}
    (hord : ¬ (IsM A ∨ IsZ A ∨ IsM (co A) ∨ IsZ (co A))) :
    IsBest μ A (rotation A) := by
  refine ⟨rotation_ne_self (by omega) A, fun C hCA hCR => ?_⟩
  refine win_lt_of_score μ (by omega) (rotation_ne_self (by omega) A) hCA ?_
  have hnex : ¬ Exc (n + 1) (toWord A) := fun h => hord ((exc_iff A).1 h)
  have hca : ∃ i < n + 1, toWord C i ≠ toWord A i := by
    by_contra! h
    exact hCA (same_toWord_eq.1 (by intro i hi j hj; simp [up, h i hi, h j hj]))
  have hcr : ∃ i < n + 1, toWord C i ≠ rot (n + 1) (toWord A) i := by
    by_contra! h
    refine hCR (same_toWord_eq.1 ?_)
    intro i hi j hj
    simp only [up, h i hi, h j hj, toWord_rotation A i hi, toWord_rotation A j hj]
  have hsc := ordinary μ (k := n + 1) (A := toWord A) (C := toWord C) h7 (ranks_toWord A) hnex
    (ranks_toWord C) hca hcr
  have h1 := score_congr μ (k := n + 1) (a := toWord A) (a' := toWord A)
    (b := toWord (rotation A)) (b' := rot (n + 1) (toWord A))
    (v := toWord A) (v' := toWord A) (fun _ _ => rfl) (toWord_rotation A) (fun _ _ => rfl)
  have h2 := score_congr μ (k := n + 1) (a := toWord A) (a' := toWord A)
    (b := toWord (rotation A)) (b' := rot (n + 1) (toWord A))
    (v := toWord (rotation A)) (v' := rot (n + 1) (toWord A))
    (fun _ _ => rfl) (toWord_rotation A) (toWord_rotation A)
  rw [h1, h2]
  exact hsc

/-- Opening `M` of length `k ≥ 7`: `C A (Fin.last n)` is the best reply. -/
theorem best_M_ge7 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (h7 : 7 ≤ n + 1) {A : Pattern (n + 1)} (hM : IsM A)
    {b : Fin (n + 1)} (hb : (b : ℕ) + 1 = n + 1) :
    IsBest μ A (C A b) := by
  have hb_eq : (b : ℤ) = (n + 1 : ℕ) - 1 := by omega
  have hB : ∀ i < n + 1, toWord (C A b) i = mB (n + 1) i := fun i hi => by
    rw [toWord_C A b i hi, ← mB_eq (by omega) i hi]
    have hA := toWord_isM hM
    unfold ins
    rw [hb_eq]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ite_false, Nat.add_sub_cancel, hA (i - 1) (by omega), hA n (by omega)]
  have hBA : C A b ≠ A := by
    intro h
    have h0 : toWord (C A b) 0 = toWord A 0 := by rw [h]
    rw [hB 0 (by omega), toWord_isM hM 0 (by omega)] at h0
    simp [mB, mW] at h0; omega
  refine ⟨hBA, fun Q hQA hQB => ?_⟩
  refine win_lt_of_score μ (by omega) hBA hQA ?_
  have hqa : ∃ i < n + 1, toWord Q i ≠ mW (n + 1) i := by
    by_contra! h
    refine hQA (same_toWord_eq.1 ?_)
    intro i hi j hj
    simp only [up, h i hi, h j hj, toWord_isM hM i hi, toWord_isM hM j hj]
  have hqb : ∃ i < n + 1, toWord Q i ≠ mB (n + 1) i := by
    by_contra! h
    refine hQB (same_toWord_eq.1 ?_)
    intro i hi j hj
    simp only [up, h i hi, h j hj, hB i hi, hB j hj]
  have hsc := openM μ (k := n + 1) (C := toWord Q) h7 (ranks_toWord Q) hqa hqb
  rw [score_congr μ (toWord_isM hM) hB (toWord_isM hM),
      score_congr μ (toWord_isM hM) (fun _ _ => rfl) (fun _ _ => rfl),
      score_congr μ (toWord_isM hM) hB hB,
      score_congr μ (toWord_isM hM) (fun _ _ => rfl) (toWord_isM hM)]
  exact hsc

/-- Opening `Z` of odd length `k ≥ 9`: `C A b` with `b + 1 = k/2 + 2` is the best reply. -/
theorem best_Z_ge9 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (h9 : 9 ≤ n + 1) {A : Pattern (n + 1)} (hZ : IsZ A)
    {b : Fin (n + 1)} (hb : (b : ℕ) + 1 = (n + 1) / 2 + 2) :
    IsBest μ A (C A b) := by
  have hb_eq : (b : ℤ) = (((n + 1) / 2 + 1 : ℕ) : ℤ) := by omega
  have hB : ∀ i < n + 1, toWord (C A b) i = zB (n + 1) i := fun i hi => by
    rw [toWord_C A b i hi, ← zB_eq hZ.1 i hi]
    have hA := toWord_isZ hZ
    unfold ins
    rw [hb_eq]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ite_false, Nat.add_sub_cancel, hA (i - 1) (by omega), hA n (by omega)]
  have hBA : C A b ≠ A := by
    intro h
    have h0 : toWord (C A b) 0 = toWord A 0 := by rw [h]
    rw [hB 0 (by omega), toWord_isZ hZ 0 (by omega)] at h0
    simp [zB, zW] at h0; omega
  refine ⟨hBA, fun Q hQA hQB => ?_⟩
  refine win_lt_of_score μ (by omega) hBA hQA ?_
  have hqa : ∃ i < n + 1, toWord Q i ≠ zW (n + 1) i := by
    by_contra! h
    refine hQA (same_toWord_eq.1 ?_)
    intro i hi j hj
    simp only [up, h i hi, h j hj, toWord_isZ hZ i hi, toWord_isZ hZ j hj]
  have hqb : ∃ i < n + 1, toWord Q i ≠ zB (n + 1) i := by
    by_contra! h
    refine hQB (same_toWord_eq.1 ?_)
    intro i hi j hj
    simp only [up, h i hi, h j hj, hB i hi, hB j hj]
  have hsc := openZ μ (k := n + 1) (C := toWord Q) hZ.1 h9 (ranks_toWord Q) hqa hqb
  rw [score_congr μ (toWord_isZ hZ) hB (toWord_isZ hZ),
      score_congr μ (toWord_isZ hZ) (fun _ _ => rfl) (fun _ _ => rfl),
      score_congr μ (toWord_isZ hZ) hB hB,
      score_congr μ (toWord_isZ hZ) (fun _ _ => rfl) (toWord_isZ hZ)]
  exact hsc

end Races
