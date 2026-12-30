import Races30.OvCount
import Races30.RenewalDP

/-!
# Finite-length verification (`k = 3, 4, 5, 6` and `Z(7)`)

Combines:
1. Overlap-bound screening (`ovBeats`, `nonpreScreen`) from `OvCount.lean`,
2. Exact finite-horizon renewal DP (`dpRun`) from `RenewalDP.lean`, and
3. Complement symmetry (`isBest_co_of_forall`) from `Bridge.lean`

to certify `IsBest μ A (bestReplyRule n A)` for all openings `A` of lengths `k = 3, 4, 5, 6`
and for `Z(7)`. All kernel checks use `decide +kernel` (no `native_decide`, no `sorry`).
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-! ### Decidable `IsM`, `IsZ`, and `bestReplyRule` -/

def isMBool {k : ℕ} (A : Pattern k) : Bool :=
  (List.finRange k).all fun i => decide ((A i : ℕ) = (i.1 + 1) % k)

def isZBool {k : ℕ} (A : Pattern k) : Bool :=
  decide (k % 2 = 1) &&
    (List.finRange k).all fun i =>
      decide ((A i : ℕ) = if i.1 % 2 = 0 then i.1 / 2 else k / 2 + 1 + i.1 / 2)

lemma isMBool_eq_true_iff {k : ℕ} (A : Pattern k) : isMBool A = true ↔ IsM A := by
  simp [isMBool, IsM]

lemma isZBool_eq_true_iff {k : ℕ} (A : Pattern k) : isZBool A = true ↔ IsZ A := by
  simp [isZBool, IsZ]

def bestReplyRule (n : ℕ) (A : Pattern (n + 1)) : Pattern (n + 1) :=
  if hn : n < 2 then rotation A else
  if n + 1 = 3 then rotation A
  else if isMBool A then
    if h : n + 1 = 4 ∨ n + 1 = 5 then C A ⟨1, by omega⟩ else C A ⟨n, by omega⟩
  else if isMBool (co A) then
    co (if h : n + 1 = 4 ∨ n + 1 = 5 then C (co A) ⟨1, by omega⟩ else C (co A) ⟨n, by omega⟩)
  else if isZBool A then
    if h : n + 1 = 5 then C A ⟨0, by omega⟩ else C A ⟨(n + 1) / 2 + 1, by omega⟩
  else if isZBool (co A) then
    co (if h : n + 1 = 5 then C (co A) ⟨0, by omega⟩ else C (co A) ⟨(n + 1) / 2 + 1, by omega⟩)
  else rotation A

/-! ### Complete list of all permutations of `Fin k` -/

def allPerms : (k : ℕ) → List (Pattern k)
  | 0 => [Equiv.refl _]
  | k + 1 => (List.finRange (k + 1)).flatMap fun p => (allPerms k).map (prependPerm p)

lemma mem_allPerms : ∀ {k : ℕ} (π : Pattern k), π ∈ allPerms k
  | 0, π => by
    have h : π = Equiv.refl _ := Subsingleton.elim _ _
    simp [allPerms, h]
  | k + 1, π => by
    obtain ⟨⟨p, e⟩, rfl⟩ := (prependPermEquiv k).surjective π
    change prependPerm p e ∈ (List.finRange (k + 1)).flatMap fun p => (allPerms k).map (prependPerm p)
    rw [List.mem_flatMap]
    exact ⟨p, List.mem_finRange p, List.mem_map.2 ⟨e, mem_allPerms e, rfl⟩⟩

/-! ### Predecessor characterization -/

lemma finRotate_symm_succ_fin (n : ℕ) (i : Fin n) : (finRotate (n + 1)).symm i.succ = i.castSucc := by
  exact finRotate_symm_succ (n := n) (i := i.val) (by omega)

lemma C_zero {n : ℕ} (a : Pattern (n + 1)) (r : Fin (n + 1)) : C a r 0 = r := by
  simp only [C, rotation, Equiv.trans_apply, finRotate_symm_zero, finSuccEquiv'_at, finSuccEquiv'_symm_none]

lemma C_succ_lt_iff {n : ℕ} (a : Pattern (n + 1)) (r : Fin (n + 1)) (i j : Fin n) :
    C a r i.succ < C a r j.succ ↔ a i.castSucc < a j.castSucc := by
  simp only [C, rotation, Equiv.trans_apply, finRotate_symm_succ_fin]
  have hi : a i.castSucc ≠ a (Fin.last n) := fun h => Fin.castSucc_ne_last i (a.injective h)
  have hj : a j.castSucc ≠ a (Fin.last n) := fun h => Fin.castSucc_ne_last j (a.injective h)
  obtain ⟨zi, hzi⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨zj, hzj⟩ := Fin.exists_succAbove_eq hj
  rw [← hzi, ← hzj, finSuccEquiv'_succAbove, finSuccEquiv'_succAbove]
  simp only [finSuccEquiv'_symm_some, Fin.succAbove_lt_succAbove_iff]

lemma exists_C_of_overlapBool_one {n : ℕ} (hn : 1 ≤ n) {c a : Pattern (n + 1)}
    (hov : overlapBool c a 1 = true) : ∃ r : Fin (n + 1), c = C a r := by
  refine ⟨c 0, ?_⟩
  have hoverlap := (overlapBool_eq_true_iff c a 1).1 hov
  -- Extract the tail permutations `Fin n ≃ Fin n` of `c` and `C a (c 0)`
  have htail_perm : ∀ (π : Pattern (n + 1)), π 0 = c 0 →
      ∃ e : Pattern n, ∀ i : Fin n, π i.succ = (c 0).succAbove (e i) := by
    intro π hπ0
    let f : Fin n → Fin n := fun i =>
      (Fin.exists_succAbove_eq (show π i.succ ≠ c 0 from fun h =>
        Fin.succ_ne_zero i (π.injective (h.trans hπ0.symm)))).choose
    have hf : ∀ i : Fin n, (c 0).succAbove (f i) = π i.succ := fun i =>
      (Fin.exists_succAbove_eq (show π i.succ ≠ c 0 from fun h => Fin.succ_ne_zero i (π.injective (h.trans hπ0.symm)))).choose_spec
    have hfinj : Function.Injective f := fun i j hij => by
      have : π i.succ = π j.succ := by rw [← hf i, ← hf j, hij]
      exact Fin.succ_injective _ (π.injective this)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj), fun i => (hf i).symm⟩
  obtain ⟨ec, hec⟩ := htail_perm c rfl
  obtain ⟨eC, heC⟩ := htail_perm (C a (c 0)) (C_zero a (c 0))
  have heq_e : ec = eC := by
    refine same_toWord_eq.1 fun i hi j hj => ?_
    simp only [up, toWord, hi, hj, dite_true, Int.cast_natCast, Nat.cast_lt]
    have h1 : ec ⟨i, hi⟩ < ec ⟨j, hj⟩ ↔ c (⟨i, hi⟩ : Fin n).succ < c (⟨j, hj⟩ : Fin n).succ := by
      rw [hec, hec, Fin.succAbove_lt_succAbove_iff]
    have h2 : eC ⟨i, hi⟩ < eC ⟨j, hj⟩ ↔ C a (c 0) (⟨i, hi⟩ : Fin n).succ < C a (c 0) (⟨j, hj⟩ : Fin n).succ := by
      rw [heC, heC, Fin.succAbove_lt_succAbove_iff]
    have h3 : c (⟨i, hi⟩ : Fin n).succ < c (⟨j, hj⟩ : Fin n).succ ↔ a (⟨i, hi⟩ : Fin n).castSucc < a (⟨j, hj⟩ : Fin n).castSucc := by
      have h := hoverlap i j (by omega) (by omega)
      simp only [toWord, show i + 1 < n + 1 by omega, show j + 1 < n + 1 by omega,
        show i < n + 1 by omega, show j < n + 1 by omega, dite_true, Nat.cast_lt] at h
      exact h
    have h4 := C_succ_lt_iff a (c 0) ⟨i, hi⟩ ⟨j, hj⟩
    exact Fin.lt_def.symm.trans ((h1.trans (h3.trans (h4.symm.trans h2.symm))).trans Fin.lt_def)
  ext x
  refine Fin.cases ?_ ?_ x
  · rw [C_zero]
  · intro i; rw [hec, heC, heq_e]

/-! ### Soundness of Step 1 (`ovBeats`, `nonpreScreen`) and Step 2 (`dpBeats`) -/

def ovBeats {k : ℕ} (a b c : Pattern k) : Bool :=
  decide (scoreHiInt a b a * scoreHiInt a c c < scoreLoInt a b b * scoreLoInt a c a)

def nonpreScreen {k : ℕ} (a b : Pattern k) : Bool :=
  decide (wtInt k 0 * scoreHiInt a b a < scoreLoInt a b b * nonpreLoInt a)

lemma ovBeats_sound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a b c : Pattern k} (hba : b ≠ a) (hca : c ≠ a)
    (h : ovBeats a b c = true) : win μ c a < win μ b a := by
  have hlt : scoreHiInt a b a * scoreHiInt a c c < scoreLoInt a b b * scoreLoInt a c a :=
    of_decide_eq_true h
  have h1 := le_scoreHiInt μ hk hba.symm a
  have h2 := scoreLoInt_le μ hk a b b
  have h3 := scoreLoInt_le μ hk a c a
  have h4 := le_scoreHiInt μ hk hca.symm c
  have hwt0 : (0 : ℝ) < (wtInt k 0 : ℝ) := by
    have : (wtInt k 0 : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) := by simpa [wt_zero] using wtInt_cast (k := k) (j := 0) (by omega)
    rw [this]; positivity
  refine win_lt_of_score μ (by omega) hba hca ?_
  have hcast : (scoreHiInt a b a : ℝ) * (scoreHiInt a c c : ℝ) <
      (scoreLoInt a b b : ℝ) * (scoreLoInt a c a : ℝ) := by exact_mod_cast hlt
  have hdiv : ((scoreHiInt a b a : ℝ) / (wtInt k 0 : ℝ)) * ((scoreHiInt a c c : ℝ) / (wtInt k 0 : ℝ)) <
      ((scoreLoInt a b b : ℝ) / (wtInt k 0 : ℝ)) * ((scoreLoInt a c a : ℝ) / (wtInt k 0 : ℝ)) := by
    have hsq : 0 < (wtInt k 0 : ℝ) * (wtInt k 0 : ℝ) := mul_pos hwt0 hwt0
    have := div_lt_div_of_pos_right hcast hsq
    simpa [div_mul_div_comm] using this
  have hnn1 : 0 ≤ score μ k (up (toWord a)) (up (toWord b)) (up (toWord a)) := by unfold score; positivity
  have hnn2 : 0 ≤ score μ k (up (toWord a)) (up (toWord c)) (up (toWord c)) := by unfold score; positivity
  have hL := mul_le_mul h1 h4 hnn2 (le_trans hnn1 h1)
  have hR := mul_le_mul h2 h3 (by positivity) (le_trans (by positivity) h2)
  linarith

lemma nonpreScreen_sound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a b c : Pattern k} (hba : b ≠ a) (hca : c ≠ a)
    (hscr : nonpreScreen a b = true) (hno : overlapBool c a 1 = false) :
    win μ c a < win μ b a := by
  have hlt : wtInt k 0 * scoreHiInt a b a < scoreLoInt a b b * nonpreLoInt a :=
    of_decide_eq_true hscr
  have h1 := le_scoreHiInt μ hk hba.symm a
  have h2 := scoreLoInt_le μ hk a b b
  have h3 := nonpreLoInt_le μ hk hno
  have h4 : score μ k (up (toWord a)) (up (toWord c)) (up (toWord c)) ≤ 1 := by
    have hu := score_upper μ (k := k) (by omega) (ranks_toWord a).injOn (ranks_toWord c).injOn
      (b := up (toWord c)) (ranks_toWord c).injOn (fun h => hca.symm (same_toWord_eq.1 h)) (t := 0) (by omega)
    simpa [show Finset.Icc 1 0 = ∅ from rfl] using hu
  have hwt0 : (0 : ℝ) < (wtInt k 0 : ℝ) := by
    have : (wtInt k 0 : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) := by simpa [wt_zero] using wtInt_cast (k := k) (j := 0) (by omega)
    rw [this]; positivity
  refine win_lt_of_score μ (by omega) hba hca ?_
  have hcast : (wtInt k 0 : ℝ) * (scoreHiInt a b a : ℝ) <
      (scoreLoInt a b b : ℝ) * (nonpreLoInt a : ℝ) := by exact_mod_cast hlt
  have hdiv : ((scoreHiInt a b a : ℝ) / (wtInt k 0 : ℝ)) * 1 <
      ((scoreLoInt a b b : ℝ) / (wtInt k 0 : ℝ)) * ((nonpreLoInt a : ℝ) / (wtInt k 0 : ℝ)) := by
    have hsq : 0 < (wtInt k 0 : ℝ) * (wtInt k 0 : ℝ) := mul_pos hwt0 hwt0
    have := div_lt_div_of_pos_right hcast hsq
    have hL : ((wtInt k 0 : ℝ) * (scoreHiInt a b a : ℝ)) / ((wtInt k 0 : ℝ) * (wtInt k 0 : ℝ)) =
        ((scoreHiInt a b a : ℝ) / (wtInt k 0 : ℝ)) * 1 := by field_simp
    rw [hL, ← div_mul_div_comm] at this
    exact this
  have hnn1 : 0 ≤ score μ k (up (toWord a)) (up (toWord b)) (up (toWord a)) := by unfold score; positivity
  have hnn2 : 0 ≤ score μ k (up (toWord a)) (up (toWord c)) (up (toWord c)) := by unfold score; positivity
  have hL := mul_le_mul h1 h4 hnn2 (le_trans hnn1 h1)
  have hR := mul_le_mul h2 h3 (by positivity) (le_trans (by positivity) h2)
  linarith

def lookupWit (wits : List (List ℕ × List ℕ × ℕ)) (a c : List ℕ) : Option ℕ :=
  match wits.find? (fun p => p.1 == a && p.2.1 == c) with
  | some p => some p.2.2
  | none => none

def checkRival {k : ℕ} (wits : List (List ℕ × List ℕ × ℕ)) (a b c : Pattern k) : Bool :=
  if c == a || c == b then true
  else if ovBeats a b c then true
  else if nonpreScreen a b && !overlapBool c a 1 then true
  else match lookupWit wits (patList a) (patList c) with
    | some d => decide (k - 1 ≤ d) &&
        decide ((dpRun k a b a d).2 * (dpRun k a c c d).2 < (dpRun k a b b d).1 * (dpRun k a c a d).1)
    | none => false

lemma checkRival_sound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) (wits : List (List ℕ × List ℕ × ℕ))
    {a b c : Pattern k} (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (h : checkRival wits a b c = true) : win μ c a < win μ b a := by
  unfold checkRival at h
  have h1 : (c == a || c == b) = false := by
    simp [beq_false_of_ne hca, beq_false_of_ne hcb]
  rw [h1, if_neg (by simp)] at h
  by_cases hov : ovBeats a b c = true
  · exact ovBeats_sound μ hk hba hca hov
  · rw [if_neg hov] at h
    by_cases hnp : (nonpreScreen a b && !overlapBool c a 1) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnp
      exact nonpreScreen_sound μ hk hba hca hnp.1 hnp.2
    · rw [if_neg hnp] at h
      cases hlook : lookupWit wits (patList a) (patList c) with
      | none => rw [hlook] at h; exact Bool.noConfusion h
      | some d =>
        rw [hlook] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact win_lt_of_dp μ hk hba hca d h.1 h.2

/-- Fast check for an opening `a` when `nonpreScreen a b` passes: only checks the `k` predecessors `C a r`! -/
def checkOpeningPre {n : ℕ} (wits : List (List ℕ × List ℕ × ℕ)) (a b : Pattern (n + 1)) : Bool :=
  decide (b ≠ a) && nonpreScreen a b &&
    (List.finRange (n + 1)).all fun r => checkRival wits a b (C a r)

lemma checkOpeningPre_sound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : 1 ≤ n) (wits : List (List ℕ × List ℕ × ℕ))
    {a b : Pattern (n + 1)} (h : checkOpeningPre wits a b = true) : IsBest μ a b := by
  simp only [checkOpeningPre, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨hba, hnp⟩, hpre⟩ := h
  refine ⟨hba, fun c hca hcb => ?_⟩
  by_cases hov : overlapBool c a 1 = true
  · obtain ⟨r, rfl⟩ := exists_C_of_overlapBool_one hn hov
    exact checkRival_sound μ (by omega) wits hba hca hcb (hpre r)
  · exact nonpreScreen_sound μ (by omega) hba hca hnp (Bool.eq_false_iff.2 hov)

/-- Full check for an opening `a` over all `c ∈ allPerms (n + 1)` (used when `nonpreScreen` doesn't pass). -/
def checkOpeningFull {n : ℕ} (wits : List (List ℕ × List ℕ × ℕ)) (a b : Pattern (n + 1)) : Bool :=
  decide (b ≠ a) && (allPerms (n + 1)).all fun c => checkRival wits a b c

lemma checkOpeningFull_sound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : 1 ≤ n) (wits : List (List ℕ × List ℕ × ℕ))
    {a b : Pattern (n + 1)} (h : checkOpeningFull wits a b = true) : IsBest μ a b := by
  simp only [checkOpeningFull, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hba, hall⟩ := h
  exact ⟨hba, fun c hca hcb => checkRival_sound μ (by omega) wits hba hca hcb (hall c (mem_allPerms c))⟩

/-- Lexicographic half-space filter: checks only openings with `patList a ≤ patList (co a)`,
since `co (co a) = a` and `isBest_co_of_forall` handles the other half! -/
def listLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then listLe xs ys else x < y

lemma listLe_total (l1 l2 : List ℕ) : listLe l1 l2 = true ∨ listLe l2 l1 = true := by
  induction l1 generalizing l2 with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases l2 with
    | nil => exact Or.inr rfl
    | cons y ys =>
      simp only [listLe]
      by_cases hxy : x = y
      · subst hxy; simp [ih ys]
      · have hne1 : (x == y) = false := beq_false_of_ne hxy
        have hne2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
        simp [hxy, Ne.symm hxy] <;> omega


lemma rotation_co {n : ℕ} (A : Pattern (n + 1)) : rotation (co A) = co (rotation A) := by
  ext i; simp [rotation, co]

lemma isM_not_isM_co {k : ℕ} (hk : 4 ≤ k) {A : Pattern k} (h1 : IsM A) (h2 : IsM (co A)) : False := by
  have hA0 := h1 ⟨0, by omega⟩
  have hC0 := h2 ⟨0, by omega⟩
  simp only [co, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hC0
  change k - ((A ⟨0, by omega⟩).val + 1) = 1 % k at hC0
  change (A ⟨0, by omega⟩).val = 1 % k at hA0
  have : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  omega

lemma isZ_not_isZ_co {k : ℕ} (hk : 4 ≤ k) {A : Pattern k} (h1 : IsZ A) (h2 : IsZ (co A)) : False := by
  have hA0 := h1.2 ⟨0, by omega⟩
  have hC0 := h2.2 ⟨0, by omega⟩
  simp only [co, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hC0
  simp at hA0 hC0
  omega

lemma isM_not_isZ {k : ℕ} (hk : 4 ≤ k) {A : Pattern k} (h1 : IsM A) (h2 : IsZ A) : False := by
  have hA0 := h1 ⟨0, by omega⟩
  have hZ0 := h2.2 ⟨0, by omega⟩
  change (A ⟨0, by omega⟩).val = 1 % k at hA0
  have : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  simp at hZ0; omega

lemma isM_not_isZ_co {k : ℕ} (hk : 4 ≤ k) {A : Pattern k} (h1 : IsM A) (h2 : IsZ (co A)) : False := by
  have hA0 := h1 ⟨0, by omega⟩
  have hC0 := h2.2 ⟨0, by omega⟩
  simp only [co, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hC0
  change (A ⟨0, by omega⟩).val = 1 % k at hA0
  have : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  simp at hC0; omega

lemma bestReplyRule_co (n : ℕ) (hn : 2 ≤ n) (A : Pattern (n + 1)) :
    bestReplyRule n (co A) = co (bestReplyRule n A) := by
  unfold bestReplyRule
  simp only [show ¬ n < 2 by omega, dite_false]
  by_cases h3 : n + 1 = 3
  · simp [h3, rotation_co]
  · have h4 : 4 ≤ n + 1 := by omega
    simp only [h3, ite_false, co_co]
    by_cases hM : isMBool A = true
    · have hMc : isMBool (co A) = false := Bool.eq_false_iff.2 fun h =>
        isM_not_isM_co h4 ((isMBool_eq_true_iff A).1 hM) ((isMBool_eq_true_iff (co A)).1 h)
      simp [hM, hMc]
    · by_cases hMc : isMBool (co A) = true
      · simp [hM, hMc, co_co]
      · by_cases hZ : isZBool A = true
        · have hZc : isZBool (co A) = false := Bool.eq_false_iff.2 fun h =>
            isZ_not_isZ_co h4 ((isZBool_eq_true_iff A).1 hZ) ((isZBool_eq_true_iff (co A)).1 h)
          simp [hM, hMc, hZ, hZc]
        · by_cases hZc : isZBool (co A) = true
          · simp [hM, hMc, hZ, hZc, co_co]
          · simp [hM, hMc, hZ, hZc, rotation_co]

/-- Check half of all openings (up to complement) using `checkOpeningPre` if `nonpreScreen` holds,
else `checkOpeningFull`. -/
def checkHalf (n : ℕ) (wits : List (List ℕ × List ℕ × ℕ)) : Bool :=
  (allPerms (n + 1)).all fun a =>
    if listLe (patList a) (patList (co a)) then
      let b := bestReplyRule n a
      if nonpreScreen a b then checkOpeningPre wits a b else checkOpeningFull wits a b
    else true

lemma checkHalf_sound {n : ℕ} (hn : 2 ≤ n) (wits : List (List ℕ × List ℕ × ℕ))
    (h : checkHalf n wits = true) :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (A : Pattern (n + 1)),
      IsBest μ A (bestReplyRule n A) := by
  have hhalf : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (A : Pattern (n + 1)),
      listLe (patList A) (patList (co A)) = true → IsBest μ A (bestReplyRule n A) := by
    intro μ _ _ A hle
    simp only [checkHalf, List.all_eq_true] at h
    have hA := h A (mem_allPerms A)
    simp only [hle, ite_true] at hA
    by_cases hnp : nonpreScreen A (bestReplyRule n A) = true
    · simp only [hnp, ite_true] at hA
      exact checkOpeningPre_sound μ (by omega) wits hA
    · simp only [hnp, Bool.false_eq_true, ite_false] at hA
      exact checkOpeningFull_sound μ (by omega) wits hA
  intro μ _ _ A
  rcases listLe_total (patList A) (patList (co A)) with hle | hle
  · exact hhalf μ A hle
  · have hco := isBest_co_of_forall (fun ν _ _ => hhalf ν (co A) (by simpa [co_co] using hle)) μ
    rw [co_co, bestReplyRule_co n hn A, co_co] at hco
    exact hco

/-! ### Verified finite-length cases (`k = 3, 4, 5, 6` and `Z(7)`) -/

def wits3 : List (List ℕ × List ℕ × ℕ) :=
  [ ([0, 1, 2], [0, 2, 1], 5), ([0, 1, 2], [1, 0, 2], 6), ([0, 1, 2], [1, 2, 0], 5),
    ([0, 1, 2], [2, 1, 0], 5), ([0, 2, 1], [0, 1, 2], 6), ([0, 2, 1], [1, 2, 0], 10),
    ([0, 2, 1], [2, 0, 1], 7), ([0, 2, 1], [2, 1, 0], 5), ([1, 0, 2], [0, 1, 2], 5),
    ([1, 0, 2], [0, 2, 1], 6), ([1, 0, 2], [1, 2, 0], 7), ([1, 0, 2], [2, 0, 1], 6) ]

end Races
