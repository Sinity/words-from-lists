import Races30.Kernel
import Races30.Renewal
import Races30.Bridge

/-!
# Soundness of the finite-horizon renewal DP (`dpRun`)

1. Connects `allAcc` and `anyAcc` (at depth `d ≥ k - 1`) to exact permutation counts on
   `Equiv.Perm (Fin (k + d))`:
     `(law μ).real (allAcc ...) = (#(univ.filter (allAccPerm ...)) : ℝ) / (k + d)!`
     `(law μ).real (anyAcc ...) = (#(univ.filter (anyAccPerm ...)) : ℝ) / (k + d)!`
2. Defines `dpRun k a b v d : ℕ × ℕ` (returning `(full, maybe)` via the exact state-merging
   prefix DP of Section 7, Step 2) and proves by induction on `d` using `Equiv.Perm.decomposeFin`
   that `full ≤ #(univ.filter (allAccPerm ...))` and `#(univ.filter (anyAccPerm ...)) ≤ maybe`.
3. Combines with `score_renewal_sandwich` (`Renewal.lean`) to give:
     `(full : ℝ) * k! / (k + d)! ≤ score μ k a b v ≤ (maybe : ℝ) * k! / (k + d)!`.
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- Standardization of a list of distinct natural numbers to ranks `0..l-1`. -/
def stdList (u : List ℕ) : List ℕ :=
  u.map fun x => (u.filter (· < x)).length

/-- Whether positions `[t, t + k)` of `π : Equiv.Perm (Fin n)` form pattern `P`. -/
def formsAt {n : ℕ} (k : ℕ) (P : Pattern k) (t : ℕ) (π : Equiv.Perm (Fin n)) (ht : t + k ≤ n) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      decide (π ⟨t + i.1, by omega⟩ < π ⟨t + j.1, by omega⟩ ↔ P i < P j)

lemma formsAt_eq_true_iff {n : ℕ} (k : ℕ) (P : Pattern k) (t : ℕ) (π : Equiv.Perm (Fin n))
    (ht : t + k ≤ n) :
    formsAt k P t π ht = true ↔ shift t (up (toWord π)) ∈ typ k (up (toWord P)) := by
  simp only [formsAt, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    typ, mem_ofPred_eq, Same, shift, up, toWord]
  constructor
  · intro h i hi j hj
    have h1 := h ⟨i, hi⟩ ⟨j, hj⟩
    simp only [show t + i < n by omega, show t + j < n by omega, hi, hj, dite_true,
      Int.cast_natCast, Nat.cast_lt]
    exact h1
  · intro h i j
    have h1 := h i.1 i.2 j.1 j.2
    simp only [show t + i.1 < n by omega, show t + j.1 < n by omega, i.2, j.2, dite_true,
      Int.cast_natCast, Nat.cast_lt] at h1
    exact h1

/-- Whether positions `[t, t + k)` of `π` form `a` or `b`. -/
def hitAt {n : ℕ} (k : ℕ) (a b : Pattern k) (t : ℕ) (π : Equiv.Perm (Fin n)) (ht : t + k ≤ n) : Bool :=
  formsAt k a t π ht || formsAt k b t π ht

lemma hitAt_eq_true_iff {n : ℕ} (k : ℕ) (a b : Pattern k) (t : ℕ) (π : Equiv.Perm (Fin n))
    (ht : t + k ≤ n) :
    hitAt k a b t π ht = true ↔
      shift t (up (toWord π)) ∈ hit k (up (toWord a)) (up (toWord b)) := by
  simp only [hitAt, Bool.or_eq_true, formsAt_eq_true_iff, hit, mem_union]

/-- Greedy scan acceptance on a permutation `π : Equiv.Perm (Fin n)`: starting at position `t`,
does the scan accept position `d`? -/
def accPermAt {n : ℕ} (k : ℕ) (hk : 0 < k) (a b : Pattern k) (π : Equiv.Perm (Fin n))
    (d : ℕ) (hd : d + k ≤ n) (t : ℕ) : Bool :=
  if htd : t < d then
    if hitAt k a b t π (by omega) then
      if htk : t + k ≤ d then accPermAt k hk a b π d hd (t + k) else false
    else accPermAt k hk a b π d hd (t + 1)
  else decide (t = d)
termination_by d - t

lemma accPermAt_eq_true_iff {n : ℕ} (k : ℕ) (hk : 0 < k) (a b : Pattern k)
    (π : Equiv.Perm (Fin n)) (d : ℕ) (hd : d + k ≤ n) :
    ∀ t ≤ d, (accPermAt k hk a b π d hd t = true ↔
      acc (hit k (up (toWord a)) (up (toWord b))) k hk (d - t) (shift t (up (toWord π)))) := by
  intro t ht
  induction hdiff : d - t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    rw [accPermAt]
    by_cases htd : t < d
    · simp only [htd, dite_true]
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', acc_succ]
      by_cases hhit : hitAt k a b t π (by omega) = true
      · simp only [hhit, ite_true]
        have hmem : shift t (up (toWord π)) ∈ hit k (up (toWord a)) (up (toWord b)) :=
          (hitAt_eq_true_iff k a b t π (by omega)).1 hhit
        simp only [hmem, ite_true]
        by_cases htk : t + k ≤ d
        · simp only [htk, dite_true, show k ≤ m' + 1 by omega, true_and, shift_shift]
          have hrec := ih (d - (t + k)) (by omega) (t + k) htk rfl
          rwa [show m' + 1 - k = d - (t + k) by omega]
        · simp only [htk, dite_false, show ¬ k ≤ m' + 1 by omega, false_and, Bool.false_eq_true]
      · simp only [hhit]
        have hnmem : shift t (up (toWord π)) ∉ hit k (up (toWord a)) (up (toWord b)) := fun h =>
          hhit ((hitAt_eq_true_iff k a b t π (by omega)).2 h)
        simp only [hnmem, ite_false, shift_shift]
        have hrec := ih (d - (t + 1)) (by omega) (t + 1) (by omega) rfl
        rwa [show m' = d - (t + 1) by omega]
    · have hteq : t = d := by omega
      have hm0 : m = 0 := by omega
      subst hteq hm0
      simp [acc_zero]

/-- `acc` depends only on the relative order of the first `d + k` entries. -/
lemma acc_of_same {k : ℕ} (hk : 0 < k) (a b : Pattern k) {x y : ℕ → ℝ} :
    ∀ d, Same (d + k) x y →
      (acc (hit k (up (toWord a)) (up (toWord b))) k hk d x ↔
       acc (hit k (up (toWord a)) (up (toWord b))) k hk d y) := by
  intro d
  induction d using Nat.strong_induction_on generalizing x y with
  | _ d ih =>
    intro hsame
    cases d with
    | zero => simp [acc_zero]
    | succ d =>
      rw [acc_succ, acc_succ]
      have hhit : (x ∈ hit k (up (toWord a)) (up (toWord b))) ↔
          (y ∈ hit k (up (toWord a)) (up (toWord b))) := by
        have h1 : Same k x y := fun i hi j hj => hsame i (by omega) j (by omega)
        simp only [hit, mem_union, typ, mem_ofPred_eq]
        exact or_congr ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩
          ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩
      rw [hhit]
      split_ifs with hx
      · refine and_congr_right fun hkd => ?_
        refine ih (d + 1 - k) (by omega) fun i hi j hj => ?_
        simpa [shift] using hsame (k + i) (by omega) (k + j) (by omega)
      · refine ih d (by omega) fun i hi j hj => ?_
        simpa [shift] using hsame (1 + i) (by omega) (1 + j) (by omega)

/-- For any `n` and `P : Equiv.Perm (Fin n) → Bool`, the measure of streams whose first `n`
observations have the order of some `π` with `P π = true` equals `#{π | P π = true} / n!`. -/
lemma measureReal_of_permPred (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (P : Equiv.Perm (Fin n) → Bool) :
    (law μ).real {x | ∃ π : Equiv.Perm (Fin n), P π = true ∧ Same n x (up (toWord π))} =
      (((Finset.univ.filter fun π : Equiv.Perm (Fin n) => P π = true).card : ℕ) : ℝ) / (n ! : ℝ) := by
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => P π = true
  have hU : {x | ∃ π : Equiv.Perm (Fin n), P π = true ∧ Same n x (up (toWord π))} =
      ⋃ π ∈ S, {x | Same n x (up (toWord π))} := by
    ext x; simp [S]
  rw [hU, Measure.real]
  have hdisj : Set.PairwiseDisjoint (S : Set (Equiv.Perm (Fin n))) (fun π => {x | Same n x (up (toWord π))}) := by
    intro π₁ _ π₂ _ hne
    refine Set.disjoint_left.2 fun x h1 h2 => hne (same_toWord_eq.1 (h1.symm.trans h2))
  have hmeas : ∀ π ∈ S, MeasurableSet {x | Same n x (up (toWord π))} := fun π _ => measurable_same n _
  rw [measure_biUnion_finset hdisj hmeas]
  have hterm : ∀ π ∈ S, law μ {x | Same n x (up (toWord π))} = (n ! : ℝ≥0∞)⁻¹ :=
    fun π _ => prob_same μ (ranks_toWord π).injOn
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Every injective stream `x` on `[0, n)` has a unique `π : Equiv.Perm (Fin n)` with
`Same n x (up (toWord π))`. -/
lemma exists_perm_same {n : ℕ} {x : ℕ → ℝ} (hx : InjOn x (Iio n)) :
    ∃ π : Equiv.Perm (Fin n), Same n x (up (toWord π)) := by
  classical
  let f : Fin n → Fin n := fun i =>
    ⟨((Finset.range n).filter fun j => x j < x i.1).card, by
      have : ((Finset.range n).filter fun j => x j < x i.1) ⊂ Finset.range n :=
        ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_range.2 i.2))).2⟩
      simpa using Finset.card_lt_card this⟩
  have hf_lt : ∀ i j : Fin n, x i.1 < x j.1 ↔ f i < f j := by
    intro i j
    constructor
    · intro hlt
      show ((Finset.range n).filter fun t => x t < x i.1).card <
           ((Finset.range n).filter fun t => x t < x j.1).card
      refine Finset.card_lt_card ⟨fun t ht => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.trans hlt⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_range.2 i.2, hlt⟩))).2⟩
    · intro hlt
      by_contra hge
      have hle : ((Finset.range n).filter fun t => x t < x j.1).card ≤
          ((Finset.range n).filter fun t => x t < x i.1).card :=
        Finset.card_le_card fun t ht => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 ht).1, lt_of_lt_of_le (Finset.mem_filter.1 ht).2 (not_lt.1 hge)⟩
      exact not_lt_of_ge hle hlt
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne_x : x i.1 ≠ x j.1 := fun h => hne (Fin.ext (hx i.2 j.2 h))
    rcases lt_or_gt_of_ne hne_x with h | h
    · exact ne_of_lt ((hf_lt i j).1 h) hij
    · exact ne_of_gt ((hf_lt j i).1 h) hij
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  refine ⟨π, fun i hi j hj => ?_⟩
  simp only [up, toWord, hi, hj, dite_true, Int.cast_natCast, Nat.cast_lt]
  exact hf_lt ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Prepending an element to a permutation -/

@[simp] lemma prependPerm_zero {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    prependPerm p e 0 = p := by
  simp [prependPerm]

@[simp] lemma prependPerm_succ {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    prependPerm p e i.succ = p.succAbove (e i) := by
  simp [prependPerm]

lemma prependPerm_val_succ {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (prependPerm p e i.succ).1 = bump p.1 (e i).1 := by
  rw [prependPerm_succ]
  unfold Fin.succAbove bump
  by_cases h : (e i).1 < p.1
  · have h' : (e i).castSucc < p := Fin.lt_def.2 h
    simp [h, h']
  · have h' : ¬ (e i).castSucc < p := fun hc => h (Fin.lt_def.1 hc)
    simp [h, h']

lemma prependPerm_injective (n : ℕ) :
    Function.Injective (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) => prependPerm pe.1 pe.2) := by
  rintro ⟨p1, e1⟩ ⟨p2, e2⟩ h
  have hp : p1 = p2 := by
    have := congrArg (fun f => f 0) h
    simpa using this
  subst hp
  exact Prod.ext rfl (by
    ext i
    have := congrArg (fun f => f i.succ) h
    simp only [prependPerm_succ] at this
    exact congrArg Fin.val (Fin.succAbove_right_injective this))

noncomputable def prependPermEquiv (n : ℕ) : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun pe => prependPerm pe.1 pe.2)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨prependPerm_injective n, by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

lemma formsAt_prependPerm {k n : ℕ} (v : Pattern k) (t : ℕ) (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (ht : t + k ≤ n) :
    formsAt k v (t + 1) (prependPerm p e) (by omega) = formsAt k v t e ht := by
  simp only [formsAt]
  congr 1; ext i; congr 1; ext j
  have h1 : (⟨t + 1 + i.1, by omega⟩ : Fin (n + 1)) = (⟨t + i.1, by omega⟩ : Fin n).succ := by
    ext; dsimp; omega
  have h2 : (⟨t + 1 + j.1, by omega⟩ : Fin (n + 1)) = (⟨t + j.1, by omega⟩ : Fin n).succ := by
    ext; dsimp; omega
  rw [h1, h2, prependPerm_succ, prependPerm_succ]
  simp only [Fin.succAbove_lt_succAbove_iff]

lemma hitAt_prependPerm_succ {k n : ℕ} (a b : Pattern k) (t : ℕ) (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (ht : t + k ≤ n) :
    hitAt k a b (t + 1) (prependPerm p e) (by omega) = hitAt k a b t e ht := by
  rw [hitAt, hitAt, formsAt_prependPerm, formsAt_prependPerm]

lemma accPermAt_prependPerm_succ {k d : ℕ} (hk : 0 < k) (a b : Pattern k)
    (p : Fin (k + d + 1)) (e : Equiv.Perm (Fin (k + d))) :
    ∀ t ≤ d, accPermAt k hk a b (prependPerm p e) (d + 1) (by omega) (t + 1) =
      accPermAt k hk a b e d (by omega) t := by
  intro t ht
  induction hdiff : d - t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    conv_lhs => rw [accPermAt]
    conv_rhs => rw [accPermAt]
    by_cases htd : t < d
    · simp only [show t + 1 < d + 1 by omega, htd, dite_true]
      rw [hitAt_prependPerm_succ a b t p e (by omega)]
      by_cases hhit : hitAt k a b t e (by omega) = true
      · simp only [hhit, ite_true]
        by_cases htk : t + k ≤ d
        · simp only [show t + 1 + k ≤ d + 1 by omega, htk, dite_true]
          have hrec := ih (d - (t + k)) (by omega) (t + k) htk rfl
          simpa [show t + 1 + k = t + k + 1 by omega] using hrec
        · simp only [show ¬ t + 1 + k ≤ d + 1 by omega, htk, dite_false]
      · simp only [hhit, Bool.false_eq_true, ite_false]
        exact ih (d - (t + 1)) (by omega) (t + 1) (by omega) rfl
    · simp only [show ¬ t + 1 < d + 1 by omega, htd, dite_false]
      have hteq : t = d := by omega
      subst hteq; simp

/-! ### Standardization and proper suffix trimming on `List ℕ` -/

lemma bump_lt_bump {x y z : ℕ} : bump x y < bump x z ↔ y < z := by
  unfold bump; split_ifs <;> omega

lemma stList_length (w : List ℕ) : (stList w).length = w.length := by
  simp [stList]

lemma patList_length {k : ℕ} (pat : Pattern k) : (patList pat).length = k := by
  simp [patList]

lemma stList_getElem (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (stList w)[i]'(by rw [stList_length]; exact hi) = w.countP fun y => decide (y < w[i]) := by
  simp [stList]

lemma countP_lt_eq_of_order_iso {w1 w2 : List ℕ} (hlen : w1.length = w2.length)
    (hord : ∀ i j (hi : i < w1.length) (hj : j < w1.length),
      w1[i] < w1[j] ↔ w2[i]'(hlen ▸ hi) < w2[j]'(hlen ▸ hj)) :
    stList w1 = stList w2 := by
  refine List.ext_getElem (by simp [stList, hlen]) fun i hi1 hi2 => ?_
  rw [stList_length] at hi1
  rw [stList_getElem w1 i hi1, stList_getElem w2 i (hlen ▸ hi1)]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hcard : ∀ (w : List ℕ) (x : ℕ),
      (w.filter fun y => decide (y < x)).length =
      ((Finset.range w.length).filter fun j => ∃ hj : j < w.length, w[j] < x).card := by
    intro w x
    induction w with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      have hsplit : (Finset.range (l.length + 1)).filter (fun j => ∃ hj : j < l.length + 1, (a :: l)[j] < x) =
          (if a < x then {0} else ∅) ∪
          ((Finset.range l.length).filter (fun j => ∃ hj : j < l.length, l[j] < x)).image Nat.succ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases j with
        | zero =>
          split_ifs with hax
          · simp [hax]
          · simp [hax]
        | succ j =>
          split_ifs with hax
          · simp only [Finset.mem_singleton, Nat.succ_ne_zero, false_or, Nat.succ_lt_succ_iff,
              List.getElem_cons_succ, Nat.succ.injEq, exists_eq_right]
          · simp only [Finset.notMem_empty, false_or, Nat.succ_lt_succ_iff,
              List.getElem_cons_succ, Nat.succ.injEq, exists_eq_right]
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
      · by_cases hax : a < x <;> simp [ih, hax, add_comm]
      · by_cases hax : a < x <;> simp [hax]
  rw [hcard, hcard]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, hlen]
  constructor
  · rintro ⟨hj, _, hlt⟩
    exact ⟨hj, hj, (hord j i (hlen ▸ hj) hi1).1 hlt⟩
  · rintro ⟨hj, _, hlt⟩
    exact ⟨hj, hlen ▸ hj, (hord j i (hlen ▸ hj) hi1).2 hlt⟩

lemma stList_eq_iff_order_iso {w1 w2 : List ℕ} (h1 : w1.Nodup) (h2 : w2.Nodup)
    (hlen : w1.length = w2.length) :
    stList w1 = stList w2 ↔
      ∀ i j (hi : i < w1.length) (hj : j < w1.length),
        w1[i] < w1[j] ↔ w2[i]'(hlen ▸ hi) < w2[j]'(hlen ▸ hj) := by
  constructor
  · intro heq i j hi hj
    have hlt_iff : ∀ (w : List ℕ) (hw : w.Nodup) (p q : ℕ) (hp : p < w.length) (hq : q < w.length),
        w[p] < w[q] ↔ (stList w)[p]'(by rw [stList_length]; exact hp) < (stList w)[q]'(by rw [stList_length]; exact hq) := by
      intro w hw p q hp hq
      rw [stList_getElem w p hp, stList_getElem w q hq]
      have hsub : ∀ a b : ℕ, a < b →
          (w.countP fun y => decide (y < a)) ≤ (w.countP fun y => decide (y < b)) := fun a b hab =>
        List.countP_mono_left fun y _ hy => decide_eq_true ((of_decide_eq_true hy).trans hab)
      constructor
      · intro hlt
        have hmem : w[p] ∈ w := List.getElem_mem hp
        have h1' : (w.filter fun y => decide (y < w[p])).length < (w.filter fun y => decide (y < w[q])).length := by
          have hs : (w.filter fun y => decide (y < w[p])).toFinset ⊂ (w.filter fun y => decide (y < w[q])).toFinset := by
            refine ⟨fun y hy => ?_, fun h => ?_⟩
            · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy ⊢
              exact ⟨hy.1, hy.2.trans hlt⟩
            · have hm : w[p] ∈ (w.filter fun y => decide (y < w[q])).toFinset := by
                simp [List.mem_toFinset, List.mem_filter, hmem, hlt]
              have := h hm
              simp at this
          have hnd1 : (w.filter fun y => decide (y < w[p])).Nodup := hw.filter _
          have hnd2 : (w.filter fun y => decide (y < w[q])).Nodup := hw.filter _
          rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
          exact Finset.card_lt_card hs
        simpa only [List.countP_eq_length_filter] using h1'
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.1 hge) with heq' | hgt
        · rw [heq'] at hlt; exact lt_irrefl _ hlt
        · exact not_lt_of_ge (hsub _ _ hgt) hlt
    rw [hlt_iff w1 h1 i j hi hj, hlt_iff w2 h2 i j (hlen ▸ hi) (hlen ▸ hj)]
    simp only [heq]
  · exact countP_lt_eq_of_order_iso hlen

lemma stList_patList {k : ℕ} (pat : Pattern k) : stList (patList pat) = patList pat := by
  refine List.ext_getElem (by simp [stList, patList]) fun i hi1 hi2 => ?_
  rw [stList_length, patList_length] at hi1
  rw [stList_getElem _ i (by rw [patList_length]; exact hi1)]
  have hget : (patList pat)[i]'(by rw [patList_length]; exact hi1) = (pat ⟨i, hi1⟩).1 := by
    simp [patList]
  rw [hget]
  rw [patList, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange k).filter (fun x : Fin k => decide ((pat x).1 < (pat ⟨i, hi1⟩).1))).Nodup :=
    (List.nodup_finRange k).filter _
  change ((List.finRange k).filter (fun x : Fin k => decide ((pat x).1 < (pat ⟨i, hi1⟩).1))).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.finRange k).filter (fun x : Fin k => decide ((pat x).1 < (pat ⟨i, hi1⟩).1))).toFinset =
      (Finset.univ : Finset (Fin k)).filter (fun x => pat x < pat ⟨i, hi1⟩) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ]
    exact Fin.lt_def.symm
  rw [hset]
  have hbij : ((Finset.univ : Finset (Fin k)).filter (fun x => pat x < pat ⟨i, hi1⟩)).card =
      ((Finset.univ : Finset (Fin k)).filter (fun y => y < pat ⟨i, hi1⟩)).card := by
    refine Finset.card_bij (fun x _ => pat x) (fun x hx => by simp_all)
      (fun x1 _ x2 _ h => pat.injective h) (fun y hy => ⟨pat.symm y, by simp_all, by simp⟩)
  rw [hbij]
  have hcard : ((Finset.univ : Finset (Fin k)).filter (fun y => y < pat ⟨i, hi1⟩)).card = (pat ⟨i, hi1⟩).1 := by
    refine (Finset.card_bij (fun y _ => y.1)
      (fun y hy => Finset.mem_range.2 (Fin.lt_def.1 (Finset.mem_filter.1 hy).2))
      (fun y1 _ y2 _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.1 hm) (pat ⟨i, hi1⟩).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (Finset.mem_range.1 hm)⟩, rfl⟩)).trans
      (Finset.card_range _)
  exact hcard

lemma patList_nodup {k : ℕ} (pat : Pattern k) : (patList pat).Nodup := by
  rw [patList, List.nodup_map_iff_inj_on (List.nodup_finRange k)]
  intro i _ j _ h
  exact pat.injective (Fin.ext h)

lemma stList_eq_patList_iff {k : ℕ} (pat : Pattern k) {w : List ℕ} (hnd : w.Nodup) (hlen : w.length = k) :
    stList w = patList pat ↔
      ∀ i j : Fin k, w[i.1]'(hlen ▸ i.2) < w[j.1]'(hlen ▸ j.2) ↔ pat i < pat j := by
  rw [← stList_patList pat, stList_eq_iff_order_iso hnd (patList_nodup pat) (by rw [hlen, patList_length])]
  constructor
  · intro h i j
    have := h i.1 j.1 (hlen ▸ i.2) (hlen ▸ j.2)
    simp only [patList, List.getElem_map, List.getElem_finRange, Fin.lt_def] at this
    exact this
  · intro h i j hi hj
    have := h ⟨i, hlen ▸ hi⟩ ⟨j, hlen ▸ hj⟩
    simp only [patList, List.getElem_map, List.getElem_finRange, Fin.lt_def]
    exact this

lemma trimProperAux_spec {k : ℕ} (a b : Pattern k) (w : List ℕ) :
    ∀ m ≤ w.length,
      (∃ l ≤ m, trimProperAux a b w m = w.take l ∧
        (l = 0 ∨ isProperSuffix a b (w.take l) = true) ∧
        ∀ l', l < l' → l' ≤ m → isProperSuffix a b (w.take l') = false) := by
  intro m hm
  induction m with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    unfold trimProperAux
    by_cases h : isProperSuffix a b (w.take (m + 1)) = true
    · simp only [h, ite_true]
      exact ⟨m + 1, le_rfl, rfl, Or.inr h, fun _ h1 h2 => by omega⟩
    · simp only [h, Bool.false_eq_true, ite_false]
      obtain ⟨l, hl, heq, hok, hmax⟩ := ih (by omega)
      refine ⟨l, by omega, heq, hok, fun l' h1 h2 => ?_⟩
      by_cases h' : l' = m + 1
      · subst h'; exact Bool.eq_false_iff.2 h
      · exact hmax l' h1 (by omega)

lemma trimProper_prefix {k : ℕ} (a b : Pattern k) (w : List ℕ) :
    ∃ l ≤ min w.length (k - 1),
      trimProper a b w = w.take l ∧
      (l = 0 ∨ isProperSuffix a b (w.take l) = true) ∧
      ∀ l', l < l' → l' ≤ min w.length (k - 1) → isProperSuffix a b (w.take l') = false :=
  trimProperAux_spec a b w (min w.length (k - 1)) (Nat.min_le_left _ _)

lemma isProperSuffix_tail_of_isProperSuffix {k : ℕ} (a b : Pattern k) {t : List ℕ} (hnd : t.Nodup)
    (ht : isProperSuffix a b t = true) (h2 : 2 ≤ t.length) :
    isProperSuffix a b t.tail = true := by
  simp only [isProperSuffix, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ht ⊢
  obtain ⟨⟨hpos, hlt⟩, hor⟩ := ht
  have htl : t.tail.length = t.length - 1 := List.length_tail
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hdrop : ∀ pat : Pattern k,
      stList t = stList ((patList pat).drop (k - t.length)) →
      stList t.tail = stList ((patList pat).drop (k - t.tail.length)) := by
    intro pat heq
    have hdlen : ((patList pat).drop (k - t.length)).length = t.length := by
      simp [patList_length]; omega
    have hnd2 : ((patList pat).drop (k - t.length)).Nodup := (patList_nodup pat).drop
    have hiso := (stList_eq_iff_order_iso hnd hnd2 hdlen.symm).1 heq
    have htail_eq : ((patList pat).drop (k - t.length)).tail = (patList pat).drop (k - t.tail.length) := by
      rw [List.tail_drop, htl, show k - t.length + 1 = k - (t.length - 1) by omega]
    rw [← htail_eq]
    refine countP_lt_eq_of_order_iso (by rw [List.length_tail, List.length_tail, hdlen]) fun i j hi hj => ?_
    have hi' : i + 1 < t.length := by rw [List.length_tail] at hi; omega
    have hj' : j + 1 < t.length := by rw [List.length_tail] at hj; omega
    simp only [List.getElem_tail]
    exact hiso (i + 1) (j + 1) hi' hj'
  rcases hor with ha | hb
  · exact Or.inl (hdrop a ha)
  · exact Or.inr (hdrop b hb)

lemma isProperSuffix_tail_of_pat {k : ℕ} (hk : 2 ≤ k) (a b : Pattern k) {w : List ℕ}
    (hnd : w.Nodup) (hlen : w.length = k)
    (hpat : stList w = patList a ∨ stList w = patList b) :
    isProperSuffix a b w.tail = true := by
  simp only [isProperSuffix, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  have htl : w.tail.length = k - 1 := by simp [hlen]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hdrop : ∀ pat : Pattern k, stList w = patList pat →
      stList w.tail = stList ((patList pat).drop (k - w.tail.length)) := by
    intro pat heq
    have hiso := (stList_eq_patList_iff pat hnd hlen).1 heq
    rw [htl, show k - (k - 1) = 1 by omega]
    refine countP_lt_eq_of_order_iso (by simp [patList_length, hlen]) fun i j hi hj => ?_
    have hi' : i + 1 < k := by rw [List.length_tail, hlen] at hi; omega
    have hj' : j + 1 < k := by rw [List.length_tail, hlen] at hj; omega
    have := hiso ⟨i + 1, hi'⟩ ⟨j + 1, hj'⟩
    simp only [List.getElem_tail, List.getElem_drop, patList, List.getElem_map, List.getElem_finRange,
      Fin.lt_def]
    simpa [add_comm] using this
  rcases hpat with ha | hb
  · exact Or.inl (hdrop a ha)
  · exact Or.inr (hdrop b hb)

lemma hit_trim_iff {k : ℕ} (hk : 2 ≤ k) (a b : Pattern k) {x : ℕ} {tail : List ℕ}
    (hnd : (x :: tail).Nodup) (hlen : k - 1 ≤ tail.length) :
    let w' := x :: trimProper a b tail
    (w'.length == k && (stList w' == patList a || stList w' == patList b)) =
      (stList ((x :: tail).take k) == patList a || stList ((x :: tail).take k) == patList b) := by
  dsimp only
  obtain ⟨l, hl, heq, hok, hmax⟩ := trimProper_prefix a b tail
  have hmin : min tail.length (k - 1) = k - 1 := Nat.min_eq_right hlen
  rw [hmin] at hl hmax
  rw [heq]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.length_cons, List.length_take]
  constructor
  · rintro ⟨hlk, hor⟩
    have hl_eq : l = k - 1 := by omega
    subst hl_eq
    have htake : x :: tail.take (k - 1) = (x :: tail).take k := by
      cases k with
      | zero => omega
      | succ k' => simp
    rwa [← htake]
  · intro hor
    have htake_len : ((x :: tail).take k).length = k := by simp; omega
    have htake_nd : ((x :: tail).take k).Nodup := hnd.take
    have hps := isProperSuffix_tail_of_pat hk a b htake_nd htake_len hor
    have htail_eq : ((x :: tail).take k).tail = tail.take (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp
    rw [htail_eq] at hps
    have hl_eq : l = k - 1 := by
      by_contra hne
      have := hmax (k - 1) (by omega) le_rfl
      rw [hps] at this; exact Bool.noConfusion this
    subst hl_eq
    refine ⟨by omega, ?_⟩
    have htake : x :: tail.take (k - 1) = (x :: tail).take k := by
      cases k with
      | zero => omega
      | succ k' => simp
    rwa [htake]

lemma trimProper_cons_trimProper {k : ℕ} (a b : Pattern k) {x : ℕ} {tail : List ℕ}
    (hnd : (x :: tail).Nodup) :
    trimProper a b (x :: trimProper a b tail) = trimProper a b (x :: tail) := by
  obtain ⟨l1, hl1, heq1, _, hmax1⟩ := trimProper_prefix a b tail
  obtain ⟨l2, hl2, heq2, hok2, hmax2⟩ := trimProper_prefix a b (x :: trimProper a b tail)
  obtain ⟨l3, hl3, heq3, hok3, hmax3⟩ := trimProper_prefix a b (x :: tail)
  rw [heq2, heq3]
  have htake_eq : ∀ m ≤ l1 + 1, (x :: trimProper a b tail).take m = (x :: tail).take m := by
    intro m hm
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [List.take_succ_cons, heq1, List.take_take, Nat.min_eq_left (by omega : m' ≤ l1)]
  have hl2_le : l2 ≤ l1 + 1 := by
    have : (x :: trimProper a b tail).length = l1 + 1 := by simp [heq1]; omega
    omega
  have hl3_le : l3 ≤ l1 + 1 := by
    rcases hok3 with rfl | hps3
    · omega
    · by_cases h2 : 2 ≤ l3
      · have hlen3 : ((x :: tail).take l3).length = l3 := by
          simp only [List.length_take, List.length_cons]
          have : l3 ≤ min (tail.length + 1) (k - 1) := by simpa using hl3
          omega
        have hps_tail := isProperSuffix_tail_of_isProperSuffix a b hnd.take hps3 (by omega)
        have hteq : ((x :: tail).take l3).tail = tail.take (l3 - 1) := by
          cases l3 with
          | zero => omega
          | succ m => simp
        rw [hteq] at hps_tail
        by_contra hgt
        have hle_min : l3 - 1 ≤ min tail.length (k - 1) := by
          have : l3 ≤ min (tail.length + 1) (k - 1) := by simpa using hl3
          omega
        have := hmax1 (l3 - 1) (by omega) hle_min
        rw [hps_tail] at this; exact Bool.noConfusion this
      · omega
  have hl2_eq_l3 : l2 = l3 := by
    rcases lt_trichotomy l2 l3 with hlt | heq | hgt
    · rcases hok3 with rfl | hps3
      · omega
      · have hle2 : l3 ≤ min (x :: trimProper a b tail).length (k - 1) := by
          have : (x :: trimProper a b tail).length = l1 + 1 := by simp [heq1]; omega
          have : l3 ≤ min (tail.length + 1) (k - 1) := by simpa using hl3
          omega
        have := hmax2 l3 hlt hle2
        rw [htake_eq l3 hl3_le, hps3] at this; exact Bool.noConfusion this
    · exact heq
    · rcases hok2 with rfl | hps2
      · omega
      · have hle3 : l2 ≤ min (x :: tail).length (k - 1) := by
          have hlen1 : (x :: trimProper a b tail).length = l1 + 1 := by simp [heq1]; omega
          have hle2' : l2 ≤ min (l1 + 1) (k - 1) := by simpa [hlen1] using hl2
          have hlen_x : (x :: tail).length = tail.length + 1 := rfl
          omega
        have := hmax3 l2 hgt hle3
        rw [← htake_eq l2 hl2_le, hps2] at this; exact Bool.noConfusion this
  rw [hl2_eq_l3, htake_eq l3 hl3_le]

/-! ### Computable state-merging renewal DP -/

def sumOfKey (ls : LiveState) (l : List (LiveState × ℕ)) : ℕ :=
  ((l.filter fun p => p.1 == ls).map Prod.snd).sum

lemma sumOfKey_cons (ls : LiveState) (x : LiveState × ℕ) (l : List (LiveState × ℕ)) :
    sumOfKey ls (x :: l) = (if x.1 == ls then x.2 else 0) + sumOfKey ls l := by
  by_cases h : x.1 = ls <;> simp [sumOfKey, List.filter_cons, h]

lemma sumOfKey_addWeight (ls : LiveState) (x : LiveState × ℕ) (l : List (LiveState × ℕ)) :
    sumOfKey ls (addWeight x l) = sumOfKey ls (x :: l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [addWeight]
    split
    · next h =>
        have e := eq_of_beq h
        simp only [sumOfKey_cons, e]
        split <;> omega
    · rw [sumOfKey_cons, ih, sumOfKey_cons, sumOfKey_cons, sumOfKey_cons]
      omega

lemma sumOfKey_dedupSum (ls : LiveState) (l : List (LiveState × ℕ)) :
    sumOfKey ls (dedupSum l) = sumOfKey ls l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change sumOfKey ls (addWeight x (dedupSum xs)) = _
    rw [sumOfKey_addWeight, sumOfKey_cons, ih, sumOfKey_cons]

/-! ### Soundness of `dpRun` -/

def maskOfPermAux {k d : ℕ} (hk : 0 < k) (a b : Pattern k) (π : Equiv.Perm (Fin (k + d))) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let rest := maskOfPermAux hk a b π m
    if h : m ≤ d then
      if accPermAt k hk a b π d (by omega) m then rest ||| (1 <<< m) else rest
    else rest

def maskOfPerm {k d : ℕ} (hk : 0 < k) (a b : Pattern k) (π : Equiv.Perm (Fin (k + d))) : ℕ :=
  maskOfPermAux hk a b π k

lemma maskOfPerm_testBit {k d : ℕ} (hk : 0 < k) (a b : Pattern k)
    (π : Equiv.Perm (Fin (k + d))) (r : ℕ) :
    (maskOfPerm hk a b π).testBit r =
      if h : r < k then
        if h2 : r ≤ d then accPermAt k hk a b π d (by omega) r else false
      else false := by
  have haux : ∀ m, (maskOfPermAux hk a b π m).testBit r =
      if h : r < m then
        if h2 : r ≤ d then accPermAt k hk a b π d (by omega) r else false
      else false := by
    intro m
    induction m with
    | zero => simp [maskOfPermAux]
    | succ m ih =>
      unfold maskOfPermAux
      dsimp only
      have h1bit : (1 <<< m).testBit r = decide (r = m) := by
        rw [Nat.testBit_shiftLeft]
        by_cases hrm : r = m
        · subst hrm; simp
        · by_cases hge : m ≤ r
          · have hne : r - m ≠ 0 := by omega
            have h0 : (1 : ℕ).testBit (r - m) = false := by
              cases hsub : r - m with
              | zero => omega
              | succ _ => simp [Nat.testBit_succ]
            simp [hge, hrm, h0]
          · simp [hge, hrm]
      by_cases hmd : m ≤ d
      · simp only [hmd, dite_true]
        by_cases hacc : accPermAt k hk a b π d (by omega) m = true
        · simp only [hacc, ite_true, Nat.testBit_or, ih, h1bit]
          by_cases hrm : r = m
          · subst hrm; simp [hmd, hacc]
          · by_cases hlt : r < m
            · simp [hlt, show r < m + 1 by omega, hrm]
            · simp [hlt, show ¬ r < m + 1 by omega, hrm]
        · simp only [hacc, Bool.false_eq_true, ite_false, ih]
          by_cases hrm : r = m
          · subst hrm
            have hf : accPermAt k hk a b π d (by omega) r = false := Bool.eq_false_iff.2 hacc
            simp [hmd, hf]
          · by_cases hlt : r < m
            · simp [hlt, show r < m + 1 by omega]
            · simp [hlt, show ¬ r < m + 1 by omega]
      · simp only [hmd, dite_false, ih]
        by_cases hrm : r = m
        · subst hrm; simp [hmd]
        · by_cases hlt : r < m
          · simp [hlt, show r < m + 1 by omega]
          · simp [hlt, show ¬ r < m + 1 by omega]
  exact haux k

lemma maskOfPerm_eq_fullMask_iff {k d : ℕ} (hk : 0 < k) (a b : Pattern k)
    (π : Equiv.Perm (Fin (k + d))) :
    maskOfPerm hk a b π = dpFullMask k ↔
      ∀ r < k, ∃ h : r ≤ d, accPermAt k hk a b π d (by omega) r = true := by
  have hfm : dpFullMask k = 2 ^ k - 1 := by simp [dpFullMask, Nat.shiftLeft_eq]
  rw [hfm]
  constructor
  · intro heq r hr
    have hbit := maskOfPerm_testBit hk a b π r
    rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hr] at hbit
    simp only [hr, dite_true] at hbit
    by_cases h2 : r ≤ d
    · simp only [h2, dite_true] at hbit; exact ⟨h2, hbit.symm⟩
    · simp only [h2, dite_false] at hbit; exact Bool.noConfusion hbit
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro r
    rw [maskOfPerm_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < k
    · obtain ⟨h2, hacc⟩ := hall r hr
      simp [hr, h2, hacc]
    · simp [hr]

lemma maskOfPerm_eq_zero_iff {k d : ℕ} (hk : 0 < k) (a b : Pattern k)
    (π : Equiv.Perm (Fin (k + d))) :
    maskOfPerm hk a b π = 0 ↔
      ∀ r < k, ∀ h : r ≤ d, accPermAt k hk a b π d (by omega) r = false := by
  constructor
  · intro heq r hr h2
    have hbit := maskOfPerm_testBit hk a b π r
    rw [heq, Nat.zero_testBit] at hbit
    simp only [hr, h2, dite_true] at hbit
    exact hbit.symm
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro r
    rw [maskOfPerm_testBit, Nat.zero_testBit]
    by_cases hr : r < k
    · simp only [hr, dite_true]
      by_cases h2 : r ≤ d
      · simp [h2, hall r hr h2]
      · simp [h2]
    · simp [hr]

def permList {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => (π i).1

lemma permList_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (permList π).length = n := by
  simp [permList]

lemma permList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (permList π).Nodup := by
  rw [permList, List.nodup_map_iff_inj_on (List.nodup_finRange n)]
  intro i _ j _ h; exact π.injective (Fin.ext h)

lemma permList_prependPerm {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    permList (prependPerm p e) = p.1 :: (permList e).map (bump p.1) := by
  refine List.ext_getElem (by simp [permList]) fun i hi1 hi2 => ?_
  cases i with
  | zero => simp [permList]
  | succ i =>
    have hi : i < n := by simp [permList] at hi1; omega
    simp only [permList, List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.val_mk]
    exact prependPerm_val_succ p e ⟨i, hi⟩

lemma trimProper_map_bump {k : ℕ} (a b : Pattern k) (x : ℕ) (w : List ℕ) (hnd : w.Nodup) :
    trimProper a b (w.map (bump x)) = (trimProper a b w).map (bump x) := by
  have hst_bump : ∀ l : List ℕ, stList (l.map (bump x)) = stList l := fun l =>
    countP_lt_eq_of_order_iso (by simp) fun i j hi hj => by
      simp only [List.getElem_map]; exact bump_lt_bump
  have his_bump : ∀ l : List ℕ, isProperSuffix a b (l.map (bump x)) = isProperSuffix a b l := by
    intro l; simp [isProperSuffix, hst_bump]
  have haux : ∀ m, trimProperAux a b (w.map (bump x)) m = (trimProperAux a b w m).map (bump x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [trimProperAux, ← List.map_take, his_bump]
      split_ifs <;> simp [ih]
  simp only [trimProper, List.length_map]
  exact haux _

def stateOfPerm {k d : ℕ} (hk : 0 < k) (a b : Pattern k) (π : Equiv.Perm (Fin (k + d))) : DPState :=
  let m := maskOfPerm hk a b π
  if m = dpFullMask k then .full
  else if m = 0 then .dead
  else .live (trimProper a b (permList π)) m

lemma stepDPState_stateOfPerm {k d : ℕ} (hk : 2 ≤ k) (a b : Pattern k)
    (p : Fin (k + d + 1)) (e : Equiv.Perm (Fin (k + d))) :
    stepDPState k a b (stateOfPerm (d := d) (by omega : 0 < k) a b e) p.1 =
      stateOfPerm (d := d + 1) (by omega : 0 < k) a b (prependPerm p e) := by
  have hk0 : 0 < k := by omega
  have hhit_eq : hitAt k a b 0 (prependPerm p e) (by omega) =
      (stList ((permList (prependPerm p e)).take k) == patList a ||
       stList ((permList (prependPerm p e)).take k) == patList b) := by
    apply Bool.eq_iff_iff.2
    simp only [hitAt, formsAt, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange, true_implies]
    have hnd : ((permList (prependPerm p e)).take k).Nodup := (permList_nodup _).take
    have hlen : ((permList (prependPerm p e)).take k).length = k := by simp [permList_length]; omega
    rw [stList_eq_patList_iff a hnd hlen, stList_eq_patList_iff b hnd hlen]
    have hget : ∀ i : Fin k, ((permList (prependPerm p e)).take k)[i.1]'(by rw [hlen]; exact i.2) =
        (prependPerm p e ⟨0 + i.1, by omega⟩).1 := fun i => by
      simp [permList]
    simp only [hget, Fin.lt_def]
  have hfm : dpFullMask k = 2 ^ k - 1 := by simp [dpFullMask, Nat.shiftLeft_eq]
  have hmask_step : maskOfPerm (d := d + 1) hk0 a b (prependPerm p e) =
      (((maskOfPerm (d := d) hk0 a b e <<< 1) &&& dpFullMask k) |||
       (if hitAt k a b 0 (prependPerm p e) (by omega) then
          (maskOfPerm (d := d) hk0 a b e >>> (k - 1)) &&& 1
        else maskOfPerm (d := d) hk0 a b e &&& 1)) := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [maskOfPerm_testBit, hfm]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [hk0, dite_true, Nat.zero_le, Nat.not_lt_zero, false_and, false_or, decide_eq_true hk0,
        Nat.zero_add, Nat.testBit_one_zero, Bool.and_true]
      rw [accPermAt]
      simp only [show 0 < d + 1 by omega, dite_true]
      by_cases hhit : hitAt k a b 0 (prependPerm p e) (by omega) = true
      · simp only [hhit, ite_true, show ¬ (0 ≥ 1) by omega, decide_false, Bool.false_and, Bool.false_or]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_one_zero,
          Bool.and_true, show k - 1 + 0 = k - 1 from Nat.add_zero _, maskOfPerm_testBit]
        simp only [show k - 1 < k by omega, dite_true]
        by_cases hkd : 0 + k ≤ d + 1
        · simp only [hkd, dite_true, show k - 1 ≤ d by omega]
          have hrec := accPermAt_prependPerm_succ hk0 a b p e (k - 1) (by omega)
          simpa [show k - 1 + 1 = 0 + k by omega] using hrec
        · simp only [hkd, dite_false, show ¬ k - 1 ≤ d by omega]
      · simp only [hhit, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true]
        rw [maskOfPerm_testBit]
        simp only [hk0, dite_true, Nat.zero_le]
        exact accPermAt_prependPerm_succ hk0 a b p e 0 (Nat.zero_le d)
    · have hr_ge1 : 1 ≤ r := by omega
      have h1 : (if hitAt k a b 0 (prependPerm p e) (by omega) = true then
            (maskOfPerm (d := d) hk0 a b e >>> (k - 1) &&& 1)
          else (maskOfPerm (d := d) hk0 a b e &&& 1)).testBit r = false := by
        have h10 : (1 : ℕ).testBit r = false := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.testBit_succ]
        split_ifs <;> rw [Nat.testBit_and, h10, Bool.and_false]
      rw [h1, Bool.or_false]
      by_cases hrk : r < k
      · simp only [hrk, dite_true, hr_ge1, decide_true, Bool.true_and, Bool.and_true]
        rw [maskOfPerm_testBit]
        simp only [show r - 1 < k by omega, dite_true]
        by_cases hrd : r ≤ d + 1
        · simp only [hrd, dite_true, show r - 1 ≤ d by omega]
          have hrec := accPermAt_prependPerm_succ hk0 a b p e (r - 1) (by omega)
          simpa [show r - 1 + 1 = r by omega] using hrec
        · simp [hrd, show ¬ r - 1 ≤ d by omega]
      · simp [hrk]
  by_cases hfull : maskOfPerm (d := d) hk0 a b e = dpFullMask k
  · -- `e` was `.full`: all `k` bits set → `prependPerm p e` also has all `k` bits set!
    have hfull' : maskOfPerm (d := d + 1) hk0 a b (prependPerm p e) = dpFullMask k := by
      rw [hmask_step, hfull, hfm]
      apply Nat.eq_of_testBit_eq
      intro r
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one]
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hhit : hitAt k a b 0 (prependPerm p e) (by omega) = true
        · simp [hhit, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, show k - 1 < k by omega, hk0]
        · simp [hhit, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hk0]
      · have h10 : (1 : ℕ).testBit r = false := by
          cases r with | zero => omega | succ _ => simp [Nat.testBit_succ]
        have hright : (if hitAt k a b 0 (prependPerm p e) (by omega) = true then
              (2 ^ k - 1) >>> (k - 1) &&& 1 else (2 ^ k - 1) &&& 1).testBit r = false := by
          split_ifs <;> rw [Nat.testBit_and, h10, Bool.and_false]
        rw [hright, Bool.or_false]
        by_cases hrk : r < k
        · simp [hrk, show 1 ≤ r by omega, show r - 1 < k by omega]
        · simp [hrk]
    simp [stateOfPerm, stepDPState, hfull, hfull']
  · by_cases hzero : maskOfPerm (d := d) hk0 a b e = 0
    · -- `e` was `.dead`: all `k` bits 0 → `prependPerm p e` also has all `k` bits 0!
      have hzero' : maskOfPerm (d := d + 1) hk0 a b (prependPerm p e) = 0 := by
        rw [hmask_step, hzero]
        split_ifs <;> simp
      have hne : dpFullMask k ≠ 0 := by
        have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        simp [dpFullMask, Nat.shiftLeft_eq]; omega
      simp [stateOfPerm, stepDPState, hfull, hzero, hzero', hne.symm]
    · -- `e` was `.live`: exact match with `stepDPState`!
      simp only [stateOfPerm, hfull, hzero, ite_false, stepDPState]
      have hbump_trim : (trimProper a b (permList e)).map (bump p.1) =
          trimProper a b ((permList e).map (bump p.1)) :=
        (trimProper_map_bump a b p.1 (permList e) (permList_nodup e)).symm
      have hhit_match :
          ((p.1 :: (trimProper a b (permList e)).map (bump p.1)).length == k &&
            (stList (p.1 :: (trimProper a b (permList e)).map (bump p.1)) == patList a ||
             stList (p.1 :: (trimProper a b (permList e)).map (bump p.1)) == patList b)) =
          hitAt k a b 0 (prependPerm p e) (by omega) := by
        rw [hbump_trim, hhit_eq, permList_prependPerm]
        exact hit_trim_iff hk a b (permList_prependPerm p e ▸ permList_nodup (prependPerm p e))
          (by simp [permList_length]; omega)
      rw [hhit_match, ← hmask_step]
      by_cases hfull' : maskOfPerm (d := d + 1) hk0 a b (prependPerm p e) = dpFullMask k
      · simp [hfull']
      · by_cases hzero' : maskOfPerm (d := d + 1) hk0 a b (prependPerm p e) = 0
        · simp [hfull', hzero']
        · simp only [beq_iff_eq, hfull', hzero', ite_false, DPState.live.injEq, and_true]
          rw [hbump_trim, permList_prependPerm]
          exact trimProper_cons_trimProper a b (permList_prependPerm p e ▸ permList_nodup (prependPerm p e))

/-- Semantic invariant of the DP table `(full, states)` at depth `d`:
`full` counts permutations ending in `v` with state `.full`, and `sumOfKey ls states` counts
permutations ending in `v` with state `.live ls.1 ls.2`. -/
def DPTableInv {k : ℕ} (hk : 0 < k) (a b v : Pattern k) (d : ℕ)
    (tbl : ℕ × List (LiveState × ℕ)) : Prop :=
  tbl.1 = (Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
    formsAt k v d π (by omega) = true ∧ stateOfPerm hk a b π = .full).card ∧
  ∀ ls : LiveState, sumOfKey ls tbl.2 =
    (Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
      formsAt k v d π (by omega) = true ∧ stateOfPerm hk a b π = .live ls.1 ls.2).card

lemma list_map_mul_sum_eq_finset_sum (L : List (LiveState × ℕ)) (f : LiveState → ℕ)
    (keys : Finset LiveState) (hkeys : ∀ p ∈ L, p.1 ∈ keys) :
    (L.map fun p => p.2 * f p.1).sum = ∑ ls ∈ keys, sumOfKey ls L * f ls := by
  induction L with
  | nil => simp [sumOfKey]
  | cons p ps ih =>
    rcases p with ⟨ls0, z⟩
    have hls0 : ls0 ∈ keys := hkeys (ls0, z) List.mem_cons_self
    have hrest : ∀ q ∈ ps, q.1 ∈ keys := fun q hq => hkeys q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, ih hrest]
    have hsplit : ∀ ls ∈ keys, sumOfKey ls ((ls0, z) :: ps) * f ls =
        (if ls0 = ls then z * f ls else 0) + sumOfKey ls ps * f ls := by
      intro ls _
      simp only [sumOfKey, List.filter_cons]
      by_cases h : ls0 = ls
      · subst h; simp [add_mul]
      · have hne : (ls0 == ls) = false := beq_false_of_ne h
        simp [h, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsingle : (∑ ls ∈ keys, if ls0 = ls then z * f ls else 0) = z * f ls0 := by
      rw [Finset.sum_ite_eq keys ls0 (fun ls => z * f ls), if_pos hls0]
    rw [hsingle]

lemma countP_range_eq_card_fin (n : ℕ) (P : ℕ → Bool) :
    (List.range n).countP P = (Finset.univ.filter fun p : Fin n => P p.1 = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range n).filter P).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x hx => ⟨x, by simp at hx; exact hx.1⟩)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.mem_filter.1 (List.mem_toFinset.1 hx)).2⟩)
    (fun x1 _ x2 _ h => congrArg Fin.val h)
    (fun p hp => ⟨p.1, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 p.2, (Finset.mem_filter.1 hp).2⟩), by ext; rfl⟩)

lemma dpStepTable_inv {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) (d : ℕ)
    (tbl : ℕ × List (LiveState × ℕ)) (hinv : DPTableInv (by omega : 0 < k) a b v d tbl) :
    DPTableInv (by omega : 0 < k) a b v (d + 1) (dpStepTable k a b (k + d) tbl.1 tbl.2) := by
  classical
  have hk0 : 0 < k := by omega
  let n := k + d
  have hinner : ∀ (u : List ℕ) (m z : ℕ) (acc : ℕ × List (LiveState × ℕ)) (L : List ℕ),
      let res := L.foldl (fun (acc2 : ℕ × List (LiveState × ℕ)) x =>
        match stepDPState k a b (.live u m) x with
        | .full => (acc2.1 + z, acc2.2)
        | .dead => acc2
        | .live u' m' => (acc2.1, ((u', m'), z) :: acc2.2)) acc
      res.1 = acc.1 + z * (L.countP fun x => decide (stepDPState k a b (.live u m) x = .full)) ∧
      ∀ ls : LiveState, sumOfKey ls res.2 = sumOfKey ls acc.2 +
        z * (L.countP fun x => decide (stepDPState k a b (.live u m) x = .live ls.1 ls.2)) := by
    intro u m z acc L
    induction L generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.countP_cons]
      cases hst : stepDPState k a b (.live u m) x with
      | full =>
        obtain ⟨h1, h2⟩ := ih (acc.1 + z, acc.2)
        refine ⟨by rw [h1]; simp; ring, fun ls => by rw [h2 ls]; simp⟩
      | dead =>
        obtain ⟨h1, h2⟩ := ih acc
        refine ⟨by rw [h1]; simp, fun ls => by rw [h2 ls]; simp⟩
      | live u' m' =>
        obtain ⟨h1, h2⟩ := ih (acc.1, ((u', m'), z) :: acc.2)
        refine ⟨by rw [h1]; simp, fun ls => ?_⟩
        rw [h2 ls]
        simp only [sumOfKey, List.filter_cons]
        by_cases heq : ((u', m') == ls) = true
        · have heq' : (u', m') = ls := eq_of_beq heq
          subst heq'; simp [heq]; ring
        · have hne : ¬ (DPState.live u' m' = DPState.live ls.1 ls.2) := by
            intro h; injection h with h1' h2'
            have : (u', m') = ls := Prod.ext h1' h2'
            simp [this] at heq
          simp [heq, hne]
  have houter : ∀ (L : List (LiveState × ℕ)) (acc : ℕ × List (LiveState × ℕ)),
      let res := L.foldl (fun (acc1 : ℕ × List (LiveState × ℕ)) ((u, m), z) =>
        (List.range (n + 1)).foldl (fun (acc2 : ℕ × List (LiveState × ℕ)) x =>
          match stepDPState k a b (.live u m) x with
          | .full => (acc2.1 + z, acc2.2)
          | .dead => acc2
          | .live u' m' => (acc2.1, ((u', m'), z) :: acc2.2)) acc1) acc
      res.1 = acc.1 + (L.map fun ((u, m), z) =>
        z * ((List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live u m) x = .full))).sum ∧
      ∀ ls : LiveState, sumOfKey ls res.2 = sumOfKey ls acc.2 + (L.map fun ((u, m), z) =>
        z * ((List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live u m) x = .live ls.1 ls.2))).sum := by
    intro L acc
    induction L generalizing acc with
    | nil => simp
    | cons p ps ih =>
      rcases p with ⟨⟨u, m⟩, z⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨hi1, hi2⟩ := hinner u m z acc (List.range (n + 1))
      obtain ⟨ho1, ho2⟩ := ih _
      dsimp only at hi1 hi2 ho1 ho2 ⊢
      exact ⟨by rw [ho1, hi1]; omega, fun ls => by rw [ho2 ls, hi2 ls]; omega⟩
  have hcard_step : ∀ target : DPState,
      (Finset.univ.filter fun π : Equiv.Perm (Fin (k + (d + 1))) =>
        formsAt k v (d + 1) π (by omega) = true ∧ stateOfPerm hk0 a b π = target).card =
      ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun e => formsAt k v d e (by omega) = true),
        (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = target).card := by
    intro target
    have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin (k + (d + 1))) =>
        formsAt k v (d + 1) π (by omega) = true ∧ stateOfPerm (d := d + 1) hk0 a b π = target).card =
      (Finset.univ.filter fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
        formsAt k v d pe.2 (by omega) = true ∧
        stepDPState k a b (stateOfPerm (d := d) hk0 a b pe.2) pe.1.1 = target).card := by
      refine Finset.card_bij (fun π _ => (prependPermEquiv n).symm π)
        (fun π hπ => ?_) (fun π1 _ π2 _ h => (prependPermEquiv n).symm.injective h) (fun pe hpe => ?_)
      · obtain ⟨_, hpat, hst⟩ := Finset.mem_filter.1 hπ
        set pe := (prependPermEquiv n).symm π
        have hπ_eq : π = prependPerm pe.1 pe.2 := ((prependPermEquiv n).apply_symm_apply π).symm
        rw [hπ_eq, formsAt_prependPerm v d pe.1 pe.2 (by omega)] at hpat
        rw [hπ_eq, ← stepDPState_stateOfPerm hk a b] at hst
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpat, hst⟩
      · obtain ⟨_, hpat, hst⟩ := Finset.mem_filter.1 hpe
        refine ⟨prependPerm pe.1 pe.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
          (prependPermEquiv n).symm_apply_apply pe⟩
        · rwa [formsAt_prependPerm v d pe.1 pe.2 (by omega)]
        · rwa [← stepDPState_stateOfPerm hk a b]
    rw [hbij]
    have hprod : (Finset.univ.filter fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
        formsAt k v d pe.2 (by omega) = true ∧
        stepDPState k a b (stateOfPerm hk0 a b pe.2) pe.1.1 = target).card =
      ∑ e : Equiv.Perm (Fin n),
        (Finset.univ.filter fun p : Fin (n + 1) =>
          formsAt k v d e (by omega) = true ∧
          stepDPState k a b (stateOfPerm hk0 a b e) p.1 = target).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun pe _ => ⟨pe.2, pe.1⟩) (fun pe hpe => by simp_all)
        (fun pe1 _ pe2 _ h => by
          rcases pe1 with ⟨p1, e1⟩; rcases pe2 with ⟨p2, e2⟩
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.2 h.1)
        (fun s hs => ⟨(s.2, s.1), by simp_all, rfl⟩)
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => formsAt k v d e (by omega) = true)]
    have hzero : ∑ e ∈ Finset.univ.filter (fun e => ¬ formsAt k v d e (show d + k ≤ k + d by omega) = true),
        (Finset.univ.filter fun p : Fin (n + 1) =>
          formsAt k v d e (show d + k ≤ k + d by omega) = true ∧
          stepDPState k a b (stateOfPerm hk0 a b e) p.1 = target).card = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hne := (Finset.mem_filter.1 he).2
      simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    have hpat := (Finset.mem_filter.1 he).2
    simp [hpat]
  have hlive_sum : ∀ f : LiveState → ℕ,
      (tbl.2.map fun p => p.2 * f p.1).sum =
      ∑ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun e => formsAt k v d e (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2),
        match stateOfPerm hk0 a b e with
        | .live u m => f (u, m)
        | _ => 0 := by
    intro f
    let S_live := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun e => formsAt k v d e (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2)
    let liveKey (e : Equiv.Perm (Fin n)) : LiveState :=
      match stateOfPerm hk0 a b e with | .live u m => (u, m) | _ => ([], 0)
    let keys : Finset LiveState := (tbl.2.map Prod.fst).toFinset ∪ S_live.image liveKey
    rw [list_map_mul_sum_eq_finset_sum tbl.2 f keys (fun p hp => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hp)))]
    have hterm : ∀ ls ∈ keys, sumOfKey ls tbl.2 * f ls =
        ∑ e ∈ S_live.filter (fun e => liveKey e = ls),
          match stateOfPerm hk0 a b e with | .live u m => f (u, m) | _ => 0 := by
      intro ls _
      rw [hinv.2 ls]
      have hset : S_live.filter (fun e => liveKey e = ls) =
          Finset.univ.filter (fun e : Equiv.Perm (Fin n) =>
            formsAt k v d e (by omega) = true ∧ stateOfPerm hk0 a b e = .live ls.1 ls.2) := by
        ext e
        simp only [S_live, liveKey, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hst : stateOfPerm hk0 a b e with
        | full => simp
        | dead => simp
        | live u m =>
          simp only [DPState.live.injEq]
          constructor
          · rintro ⟨⟨hp, _⟩, rfl⟩; exact ⟨hp, rfl, rfl⟩
          · rintro ⟨hp, rfl, rfl⟩; exact ⟨⟨hp, ⟨ls, rfl, rfl⟩⟩, rfl⟩
      rw [hset]
      have hconst : ∀ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin n) =>
          formsAt k v d e (by omega) = true ∧ stateOfPerm hk0 a b e = .live ls.1 ls.2),
          (match stateOfPerm hk0 a b e with | .live u m => f (u, m) | _ => 0) = f ls := by
        intro e he
        rw [(Finset.mem_filter.1 he).2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) _
  obtain ⟨ho1, ho2⟩ := houter tbl.2 (tbl.1 * (n + 1), [])
  simp only [dpStepTable]
  constructor
  · -- `.full` count
    dsimp only
    erw [ho1, hcard_step .full, hinv.1]
    let f : LiveState → ℕ := fun ls => (List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live ls.1 ls.2) x = .full)
    have hmap_eq : (tbl.2.map fun ((u, m), z) => z * ((List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live u m) x = .full))).sum =
        (tbl.2.map fun p => p.2 * f p.1).sum := rfl
    rw [hmap_eq, hlive_sum f]
    let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun e => formsAt k v d e (by omega) = true)
    have hpart : ∑ e ∈ S, (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .full).card =
        (∑ e ∈ S.filter (fun e => stateOfPerm hk0 a b e = .full), (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .full).card) +
        (∑ e ∈ S.filter (fun e => ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2), (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .full).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun e => stateOfPerm hk0 a b e = .full)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun e => ¬ stateOfPerm hk0 a b e = .full)
        (fun e => ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2)]
      have hdead : ∑ e ∈ (S.filter fun e => ¬ stateOfPerm hk0 a b e = .full).filter
          (fun e => ¬ ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2),
          (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .full).card = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
        have hnf := (Finset.mem_filter.1 h1).2
        cases hst : stateOfPerm hk0 a b e with
        | full => exact absurd hst hnf
        | live u m => exact absurd ⟨(u, m), hst⟩ h2
        | dead => simp [stepDPState]
      rw [hdead, add_zero]
      refine Finset.sum_congr (by
        ext e; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, ls, hst⟩
          exact ⟨⟨h1, fun hf => by rw [hf] at hst; exact DPState.noConfusion hst⟩, ls, hst⟩) (fun _ _ => rfl)
    rw [hpart]
    congr 1
    · have hfull_set : S.filter (fun e => stateOfPerm hk0 a b e = .full) =
          Finset.univ.filter (fun e : Equiv.Perm (Fin n) => formsAt k v d e (by omega) = true ∧ stateOfPerm hk0 a b e = .full) := by
        ext e; simp [S]
      rw [hfull_set]
      have hconst : ∀ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin n) => formsAt k v d e (by omega) = true ∧ stateOfPerm hk0 a b e = .full),
          (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .full).card = n + 1 := by
        intro e he; rw [(Finset.mem_filter.1 he).2.2]; simp [stepDPState]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · have hlive_set : S.filter (fun e => ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2) =
          Finset.univ.filter (fun e : Equiv.Perm (Fin n) => formsAt k v d e (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b e = .live ls.1 ls.2) := by
        ext e; simp [S]
      rw [hlive_set]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_, _, ls, hst⟩ := Finset.mem_filter.1 he
      rw [hst]
      simpa [f] using countP_range_eq_card_fin (n + 1) (fun x => decide (stepDPState k a b (.live ls.1 ls.2) x = .full))
  · -- `.live ls.1 ls.2` count
    intro ls
    dsimp only
    erw [sumOfKey_dedupSum, ho2 ls, hcard_step (.live ls.1 ls.2)]
    simp only [sumOfKey, List.filter_nil, List.map_nil, List.sum_nil, zero_add]
    let f : LiveState → ℕ := fun ls' => (List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live ls'.1 ls'.2) x = .live ls.1 ls.2)
    have hmap_eq : (tbl.2.map fun ((u, m), z) => z * ((List.range (n + 1)).countP fun x => decide (stepDPState k a b (.live u m) x = .live ls.1 ls.2))).sum =
        (tbl.2.map fun p => p.2 * f p.1).sum := rfl
    rw [hmap_eq, hlive_sum f]
    let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun e => formsAt k v d e (by omega) = true)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun e => ∃ ls' : LiveState, stateOfPerm hk0 a b e = .live ls'.1 ls'.2)]
    have hnonlive : ∑ e ∈ S.filter (fun e => ¬ ∃ ls' : LiveState, stateOfPerm hk0 a b e = .live ls'.1 ls'.2),
        (Finset.univ.filter fun p : Fin (n + 1) => stepDPState k a b (stateOfPerm hk0 a b e) p.1 = .live ls.1 ls.2).card = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnl := (Finset.mem_filter.1 he).2
      cases hst : stateOfPerm hk0 a b e with
      | full => simp [stepDPState]
      | dead => simp [stepDPState]
      | live u m => exact absurd ⟨(u, m), hst⟩ hnl
    rw [hnonlive, add_zero]
    have hlive_set : S.filter (fun e => ∃ ls' : LiveState, stateOfPerm hk0 a b e = .live ls'.1 ls'.2) =
        Finset.univ.filter (fun e : Equiv.Perm (Fin n) => formsAt k v d e (by omega) = true ∧ ∃ ls' : LiveState, stateOfPerm hk0 a b e = .live ls'.1 ls'.2) := by
      ext e; simp [S]
    rw [hlive_set]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨_, _, ls', hst⟩ := Finset.mem_filter.1 he
    rw [hst]
    simpa [f] using countP_range_eq_card_fin (n + 1) (fun x => decide (stepDPState k a b (.live ls'.1 ls'.2) x = .live ls.1 ls.2))

lemma dpRunAux_inv {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) :
    ∀ (steps d : ℕ) (tbl : ℕ × List (LiveState × ℕ)),
      DPTableInv (by omega : 0 < k) a b v d tbl →
      DPTableInv (by omega : 0 < k) a b v (d + steps) (dpRunAux k a b (k + d) steps tbl) := by
  intro steps
  induction steps with
  | zero => intro d tbl h; simpa [dpRunAux] using h
  | succ steps ih =>
    intro d tbl h
    have hstep := dpStepTable_inv hk a b v d tbl h
    have hrec := ih (d + 1) _ hstep
    simpa [dpRunAux, Nat.add_assoc, Nat.add_comm 1 steps] using hrec

lemma dpInit_inv {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) :
    DPTableInv (by omega : 0 < k) a b v 0
      (if 1 == dpFullMask k then (1, []) else (0, [((trimProper a b (patList v), 1), 1)])) := by
  have hk0 : 0 < k := by omega
  have hfm_ne : (1 == dpFullMask k) = false := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hne : 1 ≠ dpFullMask k := by simp [dpFullMask, Nat.shiftLeft_eq]; omega
    exact beq_false_of_ne hne
  rw [if_neg (by simp [hfm_ne])]
  have hpat_iff : ∀ π : Equiv.Perm (Fin (k + 0)), formsAt k v 0 π (by omega) = true ↔ π = v := by
    intro π
    simp only [formsAt, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
      Nat.zero_add, Fin.eta]
    constructor
    · intro h
      have hsame : Same k (up (toWord (π : Pattern k))) (up (toWord v)) := by
        intro i hi j hj
        simp only [up, toWord, hi, hj, show i < k + 0 by omega, show j < k + 0 by omega, dite_true]
        exact_mod_cast (Fin.lt_def.symm.trans ((h ⟨i, hi⟩ ⟨j, hj⟩).trans Fin.lt_def))
      exact same_toWord_eq.1 hsame
    · rintro rfl i j; rfl
  have hmask_v : maskOfPerm (d := 0) hk0 a b (v : Equiv.Perm (Fin (k + 0))) = 1 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [maskOfPerm_testBit]
    cases r with
    | zero =>
      simp only [hk0, dite_true, Nat.zero_le, Nat.testBit_one_zero]
      rw [accPermAt]; simp
    | succ r' =>
      have : ¬ r' + 1 ≤ 0 := by omega
      simp [this, Nat.testBit_succ]
  have hst_v : stateOfPerm (d := 0) hk0 a b (v : Equiv.Perm (Fin (k + 0))) = .live (trimProper a b (patList v)) 1 := by
    unfold stateOfPerm
    rw [hmask_v]
    have hne1 : 1 ≠ dpFullMask k := by
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk)
      simp [dpFullMask, Nat.shiftLeft_eq]; omega
    simp [hne1, permList, patList]
  constructor
  · dsimp only
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ ⟨hp, hst⟩
    have hv := (hpat_iff π).1 hp
    rw [hv, hst_v] at hst; exact DPState.noConfusion hst
  · intro ls
    dsimp only
    simp only [sumOfKey, List.filter_cons, List.filter_nil]
    by_cases hls : ((trimProper a b (patList v), 1) == ls) = true
    · have hls' : (trimProper a b (patList v), 1) = ls := eq_of_beq hls
      subst hls'
      simp only [hls, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      symm
      rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hp, _⟩; exact (hpat_iff π).1 hp
      · intro h; rw [h]; exact ⟨(hpat_iff v).2 rfl, hst_v⟩
    · simp only [hls, Bool.false_eq_true, ite_false, List.map_nil, List.sum_nil]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ ⟨hp, hst⟩
      have hv := (hpat_iff π).1 hp
      rw [hv, hst_v] at hst
      injection hst with h1 h2
      have : (trimProper a b (patList v), 1) = ls := Prod.ext h1 h2
      simp [this] at hls

lemma dpRun_counts {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) (d : ℕ) (hd : k - 1 ≤ d) :
    let hk0 : 0 < k := by omega
    (dpRun k a b v d).1 =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
        formsAt k v d π (by omega) = true ∧
        ∀ r < k, accPermAt k hk0 a b π d (by omega) r = true).card ∧
    (dpRun k a b v d).2 =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
        formsAt k v d π (by omega) = true ∧
        ∃ r < k, accPermAt k hk0 a b π d (by omega) r = true).card := by
  classical
  have hk0 : 0 < k := by omega
  have hinv := dpRunAux_inv hk a b v d 0 _ (dpInit_inv hk a b v)
  simp only [Nat.add_zero, Nat.zero_add] at hinv
  set tbl := dpRunAux k a b k d (if 1 == dpFullMask k then (1, []) else (0, [((trimProper a b (patList v), 1), 1)]))
  have hdp1 : (dpRun k a b v d).1 = tbl.1 := rfl
  have hdp2 : (dpRun k a b v d).2 = tbl.1 + (tbl.2.map Prod.snd).sum := rfl
  rw [hdp1, hdp2]
  constructor
  · rw [hinv.1]
    congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    unfold stateOfPerm; dsimp only
    split_ifs with h1 h2
    · simp only [true_iff]
      intro r hr
      exact ((maskOfPerm_eq_fullMask_iff hk0 a b π).1 h1 r hr).2
    · simp only [false_iff, not_forall, not_imp, Bool.not_eq_true]
      exact ⟨0, hk0, (maskOfPerm_eq_zero_iff hk0 a b π).1 h2 0 hk0 (Nat.zero_le d)⟩
    · simp only [false_iff]
      intro hall
      exact h1 ((maskOfPerm_eq_fullMask_iff hk0 a b π).2 fun r hr => ⟨by omega, hall r hr⟩)
  · have hsum_snd : (tbl.2.map Prod.snd).sum =
        (Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
          formsAt k v d π (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b π = DPState.live ls.1 ls.2).card := by
      have h1 := list_map_mul_sum_eq_finset_sum tbl.2 (fun _ => 1)
        ((tbl.2.map Prod.fst).toFinset ∪ ((Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
          formsAt k v d π (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b π = DPState.live ls.1 ls.2).image
          (fun π => match stateOfPerm hk0 a b π with | DPState.live u m => (u, m) | _ => ([], 0))))
        (fun p hp => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hp)))
      simp only [mul_one] at h1
      rw [h1]
      let S_live := Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) =>
        formsAt k v d π (by omega) = true ∧ ∃ ls : LiveState, stateOfPerm hk0 a b π = DPState.live ls.1 ls.2
      let liveKey (π : Equiv.Perm (Fin (k + d))) : LiveState :=
        match stateOfPerm hk0 a b π with | DPState.live u m => (u, m) | _ => ([], 0)
      let keys := (tbl.2.map Prod.fst).toFinset ∪ S_live.image liveKey
      have hterm : ∀ ls ∈ keys, sumOfKey ls tbl.2 = (S_live.filter fun π => liveKey π = ls).card := by
        intro ls _
        rw [hinv.2 ls]
        congr 1; ext π
        simp only [S_live, liveKey, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hst : stateOfPerm hk0 a b π with
        | full => simp
        | dead => simp
        | live u m =>
          simp only [DPState.live.injEq]
          constructor
          · rintro ⟨hp, rfl, rfl⟩; exact ⟨⟨hp, ⟨ls, rfl, rfl⟩⟩, rfl⟩
          · rintro ⟨⟨hp, _⟩, rfl⟩; exact ⟨hp, rfl, rfl⟩
      rw [Finset.sum_congr rfl hterm]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter S_live keys liveKey
      have hsub : S_live.filter (fun π => liveKey π ∈ keys) = S_live :=
        Finset.filter_true_of_mem fun π hπ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hπ)
      rw [hsub] at hfib
      exact hfib
    rw [hinv.1, hsum_snd, ← Finset.card_union_of_disjoint]
    · congr 1; ext π
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hp, hfull⟩ | ⟨hp, ls, hlive⟩)
        · refine ⟨hp, 0, hk0, ?_⟩
          unfold stateOfPerm at hfull; dsimp only at hfull
          split_ifs at hfull with h1
          exact ((maskOfPerm_eq_fullMask_iff hk0 a b π).1 h1 0 hk0).2
        · refine ⟨hp, ?_⟩
          unfold stateOfPerm at hlive; dsimp only at hlive
          split_ifs at hlive with h1 h2
          by_contra hnone
          push_neg at hnone
          exact h2 ((maskOfPerm_eq_zero_iff hk0 a b π).2 fun r hr _ => Bool.eq_false_iff.2 (hnone r hr))
      · rintro ⟨hp, r, hr, hacc⟩
        unfold stateOfPerm; dsimp only
        split_ifs with h1 h2
        · exact Or.inl ⟨hp, rfl⟩
        · exfalso
          have := (maskOfPerm_eq_zero_iff hk0 a b π).1 h2 r hr (by omega)
          rw [hacc] at this; exact Bool.noConfusion this
        · exact Or.inr ⟨hp, (trimProper a b (permList π), maskOfPerm hk0 a b π), rfl⟩
    · refine Finset.disjoint_left.2 fun π h1 h2 => ?_
      obtain ⟨_, _, hfull⟩ := Finset.mem_filter.1 h1
      obtain ⟨_, _, ls, hlive⟩ := Finset.mem_filter.1 h2
      rw [hfull] at hlive; exact DPState.noConfusion hlive

/-- Renewal DP sandwich theorem for `score`:
`(dpRun k a b v d).1 * k! / (k + d)! ≤ score μ k a b v ≤ (dpRun k a b v d).2 * k! / (k + d)!`. -/
theorem score_renewal_dp_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) (d : ℕ) (hd : k - 1 ≤ d) :
    ((dpRun k a b v d).1 : ℝ) * (k ! : ℝ) / ((k + d)! : ℝ) ≤
      score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) ∧
    score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) ≤
      ((dpRun k a b v d).2 : ℝ) * (k ! : ℝ) / ((k + d)! : ℝ) := by
  have hk0 : 0 < k := by omega
  obtain ⟨hlo, hhi⟩ := score_renewal_sandwich μ (k := k) hk0
    (a := up (toWord a)) (b := up (toWord b)) (v := up (toWord v)) (ranks_toWord a).injOn (d := d) hd
  obtain ⟨hcnt1, hcnt2⟩ := dpRun_counts hk a b v d hd
  let P_all : Equiv.Perm (Fin (k + d)) → Bool := fun π =>
    formsAt k v d π (by omega) && (List.finRange k).all fun r => accPermAt k hk0 a b π d (by omega) r.1
  let P_any : Equiv.Perm (Fin (k + d)) → Bool := fun π =>
    formsAt k v d π (by omega) && (List.finRange k).any fun r => accPermAt k hk0 a b π d (by omega) r.1
  have hmeas_eq : ∀ (E : Set (ℕ → ℝ)) (P : Equiv.Perm (Fin (k + d)) → Bool),
      (∀ x, InjOn x (Iio (k + d)) → (x ∈ E ↔ ∃ π : Equiv.Perm (Fin (k + d)), P π = true ∧ Same (k + d) x (up (toWord π)))) →
      (law μ).real E = (((Finset.univ.filter fun π : Equiv.Perm (Fin (k + d)) => P π = true).card : ℕ) : ℝ) / ((k + d)! : ℝ) := by
    intro E P hiff
    rw [← measureReal_of_permPred μ (k + d) P]
    have hdiff : law μ (symmDiff E {x | ∃ π : Equiv.Perm (Fin (k + d)), P π = true ∧ Same (k + d) x (up (toWord π))}) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (no_ties μ)
      intro hinj
      have := hiff x hinj.injOn
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (this.1 h1)
      · exact h2 (this.2 h1)
    exact MeasureTheory.measureReal_congr (MeasureTheory.ae_eq_set.2 (by
      simpa [symmDiff_def, measure_union_null_iff] using hdiff))
  have hall_eq : (law μ).real (allAcc (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) k hk0 d) =
      ((dpRun k a b v d).1 : ℝ) / ((k + d)! : ℝ) := by
    rw [hmeas_eq _ P_all]
    · congr 2
      rw [hcnt1]; congr 1; ext π
      simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
      exact and_congr_right fun _ => ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.1 r.2⟩
    · intro x hxin
      constructor
      · intro hx
        obtain ⟨π, hsame⟩ := exists_perm_same hxin
        refine ⟨π, ?_, hsame⟩
        simp only [P_all, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · rw [formsAt_eq_true_iff]
          intro i hi j hj
          have h1 := hsame (d + i) (by omega) (d + j) (by omega)
          have h2 := hx.1 i hi j hj
          simpa [shift] using h1.symm.trans h2
        · intro r
          rw [accPermAt_eq_true_iff k hk0 a b π d (by omega) r.1 (by omega)]
          have hsame_r : Same (d - r.1 + k) (shift r.1 x) (shift r.1 (up (toWord π))) :=
            fun i hi j hj => by simpa [shift] using hsame (r.1 + i) (by omega) (r.1 + j) (by omega)
          exact (acc_of_same hk0 a b (d - r.1) hsame_r).1 (hx.2 r.1 r.2)
      · rintro ⟨π, hP, hsame⟩
        simp only [P_all, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hP
        constructor
        · have hv := (formsAt_eq_true_iff k v d π (by omega)).1 hP.1
          intro i hi j hj
          have h1 := hsame (d + i) (by omega) (d + j) (by omega)
          have h2 := hv i hi j hj
          simpa [shift] using h1.trans h2
        · intro r hr
          have hacc := (accPermAt_eq_true_iff k hk0 a b π d (by omega) r (by omega)).1 (hP.2 ⟨r, hr⟩)
          have hsame_r : Same (d - r + k) (shift r x) (shift r (up (toWord π))) :=
            fun i hi j hj => by simpa [shift] using hsame (r + i) (by omega) (r + j) (by omega)
          exact (acc_of_same hk0 a b (d - r) hsame_r).2 hacc
  have hany_eq : (law μ).real (anyAcc (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) k hk0 d) =
      ((dpRun k a b v d).2 : ℝ) / ((k + d)! : ℝ) := by
    rw [hmeas_eq _ P_any]
    · congr 2
      rw [hcnt2]; congr 1; ext π
      simp only [P_any, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
      exact and_congr_right fun _ => ⟨fun ⟨r, hr⟩ => ⟨r.1, r.2, hr⟩, fun ⟨r, hr, hacc⟩ => ⟨⟨r, hr⟩, hacc⟩⟩
    · intro x hxin
      constructor
      · intro hx
        obtain ⟨π, hsame⟩ := exists_perm_same hxin
        refine ⟨π, ?_, hsame⟩
        simp only [P_any, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rw [formsAt_eq_true_iff]
          intro i hi j hj
          have h1 := hsame (d + i) (by omega) (d + j) (by omega)
          have h2 := hx.1 i hi j hj
          simpa [shift] using h1.symm.trans h2
        · obtain ⟨r, hr, hacc⟩ := hx.2
          refine ⟨⟨r, hr⟩, ?_⟩
          rw [accPermAt_eq_true_iff k hk0 a b π d (by omega) r (by omega)]
          have hsame_r : Same (d - r + k) (shift r x) (shift r (up (toWord π))) :=
            fun i hi j hj => by simpa [shift] using hsame (r + i) (by omega) (r + j) (by omega)
          exact (acc_of_same hk0 a b (d - r) hsame_r).1 hacc
      · rintro ⟨π, hP, hsame⟩
        simp only [P_any, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and] at hP
        constructor
        · have hv := (formsAt_eq_true_iff k v d π (by omega)).1 hP.1
          intro i hi j hj
          have h1 := hsame (d + i) (by omega) (d + j) (by omega)
          have h2 := hv i hi j hj
          simpa [shift] using h1.trans h2
        · obtain ⟨r, hacc⟩ := hP.2
          have hacc' := (accPermAt_eq_true_iff k hk0 a b π d (by omega) r.1 (by omega)).1 hacc
          have hsame_r : Same (d - r.1 + k) (shift r.1 x) (shift r.1 (up (toWord π))) :=
            fun i hi j hj => by simpa [shift] using hsame (r.1 + i) (by omega) (r.1 + j) (by omega)
          exact ⟨r.1, r.2, (acc_of_same hk0 a b (d - r.1) hsame_r).2 hacc'⟩
  rw [hall_eq] at hlo
  rw [hany_eq] at hhi
  constructor <;> linarith [show (k ! : ℝ) * (((dpRun k a b v d).1 : ℝ) / ((k + d)! : ℝ)) =
      ((dpRun k a b v d).1 : ℝ) * (k ! : ℝ) / ((k + d)! : ℝ) by ring,
    show (k ! : ℝ) * (((dpRun k a b v d).2 : ℝ) / ((k + d)! : ℝ)) =
      ((dpRun k a b v d).2 : ℝ) * (k ! : ℝ) / ((k + d)! : ℝ) by ring]

/-- Each race can use its own depth. Its factorial scale occurs on both sides. -/
theorem win_lt_of_two_depths (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a b c : Pattern k} (hba : b ≠ a) (hca : c ≠ a) (d e : ℕ) (hd : k - 1 ≤ d) (he : k - 1 ≤ e)
    (h : (dpRun k a b a d).2 * (dpRun k a c c e).2 < (dpRun k a b b d).1 * (dpRun k a c a e).1) :
    win μ c a < win μ b a := by
  have h1 := score_renewal_dp_bounds μ hk a b a d hd
  have h2 := score_renewal_dp_bounds μ hk a b b d hd
  have h3 := score_renewal_dp_bounds μ hk a c a e he
  have h4 := score_renewal_dp_bounds μ hk a c c e he
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) / ((k + d)! : ℝ) := by positivity
  refine win_lt_of_score μ (by omega) hba hca ?_
  have hcast : ((dpRun k a b a d).2 : ℝ) * ((dpRun k a c c e).2 : ℝ) <
      ((dpRun k a b b d).1 : ℝ) * ((dpRun k a c a e).1 : ℝ) := by exact_mod_cast h
  have he_pos : (0 : ℝ) < (k ! : ℝ) / ((k + e)! : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_right hcast (mul_pos hfac_pos he_pos)
  have hnn1 : 0 ≤ score μ k (up (toWord a)) (up (toWord b)) (up (toWord a)) := by unfold score; positivity
  have hnn2 : 0 ≤ score μ k (up (toWord a)) (up (toWord c)) (up (toWord c)) := by unfold score; positivity
  have hnn3 : 0 ≤ ((dpRun k a b b d).1 : ℝ) * (k ! : ℝ) / ((k + d)! : ℝ) := by positivity
  have hnn4 : 0 ≤ ((dpRun k a c a e).1 : ℝ) * (k ! : ℝ) / ((k + e)! : ℝ) := by positivity
  have hL := mul_le_mul h1.2 h4.2 hnn2 (le_trans hnn1 h1.2)
  have hR := mul_le_mul h2.1 h3.1 hnn4 (le_trans hnn3 h2.1)
  refine hL.trans_lt (lt_of_lt_of_le ?_ hR)
  convert hmul using 1 <;> ring

theorem win_lt_of_dp (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a b c : Pattern k} (hba : b ≠ a) (hca : c ≠ a) (d : ℕ) (hd : k - 1 ≤ d)
    (h : (dpRun k a b a d).2 * (dpRun k a c c d).2 < (dpRun k a b b d).1 * (dpRun k a c a d).1) :
    win μ c a < win μ b a := by
  exact win_lt_of_two_depths μ hk hba hca d d hd hd h

end Races
