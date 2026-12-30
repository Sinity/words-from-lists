import Races30.Bridge
import Races30.Count

/-!
# Computable overlap counts (`gaps` formula) and Step 1 score bounds

For two patterns `u, v : Pattern k` and a shift `1 ≤ j < k`:
- `ovCount u v j : ℕ` computes the exact number of `(k+j)`-permutations whose first `k` entries
  have order `u` and last `k` entries have order `v`, using the `gaps` product of binomial
  coefficients.
- `ov_le_ovCount` proves `ov μ k j (toWord u) (toWord v) ≤ ovCount u v j * wt k j` using
  `Count.prob_le`.
- `ovCount_one_le` proves `ovCount u v 1 * wt k 1 ≤ ov μ k 1 (toWord u) (toWord v)` (exact at
  shift 1, where `ovCount u v 1 ∈ {0, 1, 2}`).
- Together with `score_lower` and `score_upper` (at `t = 1`), this gives pure-integer lower and
  upper bounds on `score` for Step 1 screening, plus the fast non-predecessor bound.
-/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- Check if the suffix of `u` starting at `j` has the same relative order as the prefix of `v`
of length `k - j`. -/
def overlapBool {k : ℕ} (u v : Pattern k) (j : ℕ) : Bool :=
  (List.finRange k).all fun p =>
    (List.finRange k).all fun q =>
      if h1 : p.1 + j < k then
        if h2 : q.1 + j < k then
          decide (u ⟨p.1 + j, h1⟩ < u ⟨q.1 + j, h2⟩ ↔ v p < v q)
        else true
      else true

lemma overlapBool_eq_true_iff {k : ℕ} (u v : Pattern k) (j : ℕ) :
    overlapBool u v j = true ↔ Penney.overlap (toWord u) (toWord v) k j := by
  simp only [overlapBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h p q hp hq
    have h1 := h ⟨p, by omega⟩ ⟨q, by omega⟩
    simp only [hp, hq, dite_true, decide_eq_true_eq] at h1
    simp only [toWord, hp, hq, show p < k by omega, show q < k by omega, dite_true, Nat.cast_lt]
    exact h1
  · intro h p q
    split_ifs with h1 h2
    · simp only [decide_eq_true_eq]
      have := h p.1 q.1 h1 h2
      simp only [toWord, h1, h2, p.2, q.2, dite_true, Nat.cast_lt] at this
      exact this
    · rfl
    · rfl

/-- Gap index of `x` among the shared entries `u[j..k)`: how many shared entries are `< x`. -/
def gapOf {k : ℕ} (u : Pattern k) (j : ℕ) (x : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun i => j ≤ i.1 ∧ u i < x).card

/-- Gap index of `y` among the shared entries `v[0..k-j)`: how many shared entries are `< y`. -/
def gapOfRight {k : ℕ} (v : Pattern k) (j : ℕ) (y : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun i => i.1 + j < k ∧ v i < y).card

/-- Number of left-only entries `u[0..j)` falling in gap `r`. -/
def leftGapCount {k : ℕ} (u : Pattern k) (j r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun i => i.1 < j ∧ gapOf u j (u i) = r).card

/-- Number of right-only entries `v[k-j..k)` falling in gap `r`. -/
def rightGapCount {k : ℕ} (v : Pattern k) (j r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun i => k - j ≤ i.1 ∧ gapOfRight v j (v i) = r).card

/-- Exact overlap count `N_j(u, v)` via the `gaps` product of binomial coefficients. -/
def ovCount {k : ℕ} (u v : Pattern k) (j : ℕ) : ℕ :=
  if overlapBool u v j then
    ∏ r ∈ Finset.range (k - j + 1),
      (leftGapCount u j r + rightGapCount v j r).choose (leftGapCount u j r)
  else 0

/-- For any `x ∈ lap k j (up (toWord u)) (up (toWord v))` injective on `[0, k + j)`,
the relative order of `x` on `{0, ..., k + j - 1}` is uniquely determined by, for each gap
`r ∈ {0, ..., k - j}`, the subset of positions in gap `r` occupied by `{0, ..., j - 1}`
(vs `{k, ..., k + j - 1}`). -/
theorem ov_le_ovCount (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k j : ℕ} (hj : j ≤ k) (u v : Pattern k) :
    ov μ k j (toWord u) (toWord v) ≤ (ovCount u v j : ℝ) * wt k j := by
  by_cases hov : overlapBool u v j = true
  · have hoverlap : Penney.overlap (toWord u) (toWord v) k j := (overlapBool_eq_true_iff u v j).1 hov
    refine ov_le_of μ ?_
    -- Encode each `x ∈ lap k j (up (toWord u)) (up (toWord v))` by the family of Finsets
    -- `r ↦ {i ∈ Ico 0 j | gapOf u j (u i) = r}`'s ranks inside gap `r`!
    -- Specifically: for each `i < j`, record the count of `q ∈ [k, k + j)` in the same gap with `x q < x i`.
    -- Even simpler: for each gap `r`, record the Finset `code x r : Finset (Fin (a_r + b_r))` of cardinality `a_r`
    -- consisting of the ranks (among all `a_r + b_r` elements of gap `r`) of the left-only elements!
    let a (r : ℕ) : ℕ := leftGapCount u j r
    let b (r : ℕ) : ℕ := rightGapCount v j r
    let L (r : ℕ) : Finset ℕ := (Finset.range j).filter fun i =>
      ∃ hi : i < k, gapOf u j (u ⟨i, hi⟩) = r
    let R (r : ℕ) : Finset ℕ := (Finset.Ico k (k + j)).filter fun i =>
      ∃ hi : i - j < k, gapOfRight v j (v ⟨i - j, hi⟩) = r
    have hL_card : ∀ r, (L r).card = a r := fun r => by
      refine Finset.card_bij (fun i hi => ⟨i, by have := (Finset.mem_filter.1 hi).2; exact this.1⟩)
        (fun i hi => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun p hp => ?_)
      · obtain ⟨hi1, hi2, hgap⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi1, hgap⟩
      · obtain ⟨_, hp1, hgap⟩ := Finset.mem_filter.1 hp
        exact ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp1, p.2, hgap⟩, rfl⟩
    have hR_card : ∀ r, (R r).card = b r := fun r => by
      refine Finset.card_bij (fun i hi => ⟨i - j, by have := (Finset.mem_filter.1 hi).2; exact this.1⟩)
        (fun i hi => ?_) (fun i1 hi1 i2 hi2 h => by
          have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi1).1).1
          have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hi2).1).1
          have h' : i1 - j = i2 - j := congrArg Fin.val h
          omega) (fun p hp => ?_)
      · obtain ⟨hi1, hi2, hgap⟩ := Finset.mem_filter.1 hi
        have h1 := (Finset.mem_Ico.1 hi1).1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hgap⟩
        show k - j ≤ i - j; omega
      · obtain ⟨_, hp1, hgap⟩ := Finset.mem_filter.1 hp
        exact ⟨p.1 + j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩,
          by omega, by simpa [Nat.add_sub_cancel] using hgap⟩, by ext; simp⟩
    -- Define the finite codomain of subsets of size `a r` in `Fin (a r + b r)` for each `r < k - j + 1`
    let γ := ∀ r : Fin (k - j + 1), Finset (Fin (a r.1 + b r.1))
    let S : Finset γ := Fintype.piFinset fun r => (Finset.univ : Finset (Fin (a r.1 + b r.1))).powersetCard (a r.1)
    have hS_card : S.card = ovCount u v j := by
      dsimp only [S]
      rw [Fintype.card_piFinset]
      simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ovCount, hov, ite_true, a, b]
      exact Fin.prod_univ_eq_prod_range (fun r => (leftGapCount u j r + rightGapCount v j r).choose (leftGapCount u j r)) _
    -- For a stream `x`, define `code x r` = image of `L r` under rank in `L r ∪ R r`
    let code (x : ℕ → ℝ) : γ := fun r =>
      (Finset.univ : Finset (Fin (a r.1 + b r.1))).filter fun t =>
        ∃ p ∈ L r.1, ((L r.1 ∪ R r.1).filter fun q => x q < x p).card = t.1
    rw [← hS_card]
    refine prob_le μ (lap k j (up (toWord u)) (up (toWord v))) code S (fun x hx hinj => ?_) (fun x hx y hy hxi hyi hcode => ?_)
    · -- Prove `code x ∈ S`, i.e., `(code x r).card = a r`
      refine Fintype.mem_piFinset.2 fun r => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
      have hdisj : Disjoint (L r.1) (R r.1) := Finset.disjoint_left.2 fun i h1 h2 => by
        have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1
        omega
      have hU_card : (L r.1 ∪ R r.1).card = a r.1 + b r.1 := by
        rw [Finset.card_union_of_disjoint hdisj, hL_card, hR_card]
      have hrk_lt : ∀ p ∈ L r.1, ((L r.1 ∪ R r.1).filter fun q => x q < x p).card < a r.1 + b r.1 := by
        intro p hp
        rw [← hU_card]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := (Finset.mem_filter.1 (hsub (Finset.mem_union_left _ hp))).2
        exact lt_irrefl _ this
      have hrk_inj : ∀ p₁ ∈ L r.1, ∀ p₂ ∈ L r.1,
          ((L r.1 ∪ R r.1).filter fun q => x q < x p₁).card =
          ((L r.1 ∪ R r.1).filter fun q => x q < x p₂).card → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁_lt : p₁ < k + j := by have := Finset.mem_range.1 (Finset.mem_filter.1 hp₁).1; omega
        have hp₂_lt : p₂ < k + j := by have := Finset.mem_range.1 (Finset.mem_filter.1 hp₂).1; omega
        by_contra hne
        have hne_x : x p₁ ≠ x p₂ := fun h => hne (hinj hp₁_lt hp₂_lt h)
        rcases lt_or_gt_of_ne hne_x with hlt | hlt
        · have hsub : ((L r.1 ∪ R r.1).filter fun q => x q < x p₁) ⊂
              ((L r.1 ∪ R r.1).filter fun q => x q < x p₂) :=
            ⟨fun q hq => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans hlt⟩,
             fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hp₁, hlt⟩))).2⟩
          exact ne_of_lt (Finset.card_lt_card hsub) heq
        · have hsub : ((L r.1 ∪ R r.1).filter fun q => x q < x p₂) ⊂
              ((L r.1 ∪ R r.1).filter fun q => x q < x p₁) :=
            ⟨fun q hq => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans hlt⟩,
             fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hp₂, hlt⟩))).2⟩
          exact ne_of_gt (Finset.card_lt_card hsub) heq
      trans (L r.1).card
      · symm
        refine Finset.card_bij
          (fun p hp => ⟨((L r.1 ∪ R r.1).filter fun q => x q < x p).card, hrk_lt p hp⟩)
          (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, rfl⟩)
          (fun p₁ hp₁ p₂ hp₂ h => hrk_inj p₁ hp₁ p₂ hp₂ (congrArg Fin.val h))
          (fun t ht => by
            obtain ⟨_, p, hp, htp⟩ := Finset.mem_filter.1 ht
            exact ⟨p, hp, Fin.ext htp⟩)
      · exact hL_card r.1
    · -- Prove `Same (k + j) x y` from `code x = code y`
      -- Helper: any element in `L r` is `<` any element in `L r'` (or `R r'`) if `r < r'`,
      -- and for two elements in `L r ∪ R r`, their order is determined by `u` (within `L r`),
      -- `v` (within `R r`), and `code x r` (between `L r` and `R r`)!
      have hsame_left : ∀ p q, p < k → q < k → (x p < x q ↔ y p < y q) := fun p q hp hq =>
        (hx.1 p hp q hq).trans (hy.1 p hp q hq).symm
      have hsame_right : ∀ p q, j ≤ p → p < k + j → j ≤ q → q < k + j → (x p < x q ↔ y p < y q) := by
        intro p q hp1 hp2 hq1 hq2
        have hx' := hx.2 (p - j) (by omega) (q - j) (by omega)
        have hy' := hy.2 (p - j) (by omega) (q - j) (by omega)
        simp only [shift, show j + (p - j) = p by omega, show j + (q - j) = q by omega] at hx' hy'
        exact hx'.trans hy'.symm
      -- Key: for any `p < k + j`, its gap index `g p` among the shared entries `[j, k)` is the SAME in `x` and `y`!
      -- Wait: `x p` vs `x s` for `s ∈ [j, k)` is already determined by `hsame_left` (if `p < k`) or `hsame_right` (if `j ≤ p`)!
      have hshared_lt : ∀ (p s : ℕ), p < k + j → j ≤ s → s < k → (x p < x s ↔ y p < y s) := by
        intro p s hp hs1 hs2
        by_cases hpk : p < k
        · exact hsame_left p s hpk hs2
        · exact hsame_right p s (by omega) hp hs1 (by omega)
      have hshared_gt : ∀ (p s : ℕ), p < k + j → j ≤ s → s < k → (x s < x p ↔ y s < y p) := by
        intro p s hp hs1 hs2
        by_cases hpk : p < k
        · exact hsame_left s p hs2 hpk
        · exact hsame_right s p hs1 (by omega) (by omega) hp
      -- Define the gap `gx p` of any `p < k + j`: number of shared `s ∈ [j, k)` with `x s < x p`
      have hgap_L : ∀ (p : ℕ) (hp : p < j),
          ((Finset.Ico j k).filter fun s => x s < x p).card = gapOf u j (u ⟨p, by omega⟩) := by
        intro p hp
        refine Finset.card_bij (fun s hs => ⟨s, (Finset.mem_Ico.1 (Finset.mem_filter.1 hs).1).2⟩)
          (fun s hs => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun i hi => ?_)
        · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
          have hs_ico := Finset.mem_Ico.1 hs1
          have := (hx.1 s hs_ico.2 p (by omega)).1 hs2
          simp only [up, toWord, hs_ico.2, show p < k by omega, dite_true, Int.cast_natCast, Nat.cast_lt] at this
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_ico.1, this⟩
        · obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.1 hi
          have hxs : x i.1 < x p := (hx.1 i.1 i.2 p (by omega)).2 (by
            simp only [up, toWord, i.2, show p < k by omega, dite_true, Int.cast_natCast, Nat.cast_lt]; exact hi2)
          exact ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hi1, i.2⟩, hxs⟩, rfl⟩
      have hgap_R : ∀ (q : ℕ) (hq1 : k ≤ q) (hq2 : q < k + j),
          ((Finset.Ico j k).filter fun s => x s < x q).card = gapOfRight v j (v ⟨q - j, by omega⟩) := by
        intro q hq1 hq2
        refine Finset.card_bij (fun s hs => ⟨s - j, by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hs).1).2; omega⟩)
          (fun s hs => ?_) (fun s1 hs1 s2 hs2 h => by
            have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hs1).1).1
            have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hs2).1).1
            have := congrArg Fin.val h; dsimp only at this; omega) (fun i hi => ?_)
        · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
          have hs_ico := Finset.mem_Ico.1 hs1
          have hx' := hx.2 (s - j) (by omega) (q - j) (by omega)
          simp only [shift, show j + (s - j) = s by omega, show j + (q - j) = q by omega,
            up, toWord, show s - j < k by omega, show q - j < k by omega, dite_true,
            Int.cast_natCast, Nat.cast_lt] at hx'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, hx'.1 hs2⟩
        · obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.1 hi
          have hx' := hx.2 i.1 i.2 (q - j) (by omega)
          simp only [shift, show j + (q - j) = q by omega,
            up, toWord, i.2, show q - j < k by omega, dite_true,
            Int.cast_natCast, Nat.cast_lt] at hx'
          have hxs : x (j + i.1) < x q := hx'.2 hi2
          exact ⟨j + i.1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hxs⟩, by ext; simp⟩
      -- Cross comparison: `p < j` and `k ≤ q < k + j`
      have hcross : ∀ p q, p < j → k ≤ q → q < k + j → (x p < x q ↔ y p < y q) := by
        intro p q hpj hqk hq
        have hp1 : p < k := by omega
        have hp : p < k + j := by omega
        set rp := gapOf u j (u ⟨p, hp1⟩)
        set rq := gapOfRight v j (v ⟨q - j, by omega⟩)
        have hrp_lt : rp < k - j + 1 := by
          have hle : rp ≤ (Finset.Ico j k).card := by
            have h1 : ((Finset.Ico j k).filter fun s => x s < x p).card = rp := hgap_L p hpj
            rw [← h1]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          rw [Nat.card_Ico] at hle; omega
        by_cases hreq : rp = rq
        · let r : Fin (k - j + 1) := ⟨rp, hrp_lt⟩
          have hpL : p ∈ L r.1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hpj, hp1, rfl⟩
          have hqR : q ∈ R r.1 := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hqk, hq⟩, by omega, hreq.symm⟩
          have hcode_r : code x r = code y r := congrFun hcode r
          have hrank_U : ∀ z : ℕ → ℝ, InjOn z (Iio (k + j)) →
              (∀ a ∈ L r.1, ∀ b ∈ L r.1, z a < z b ↔ x a < x b) →
              code z r = code x r →
              ((L r.1 ∪ R r.1).filter fun w => z w < z p).card =
              ((L r.1 ∪ R r.1).filter fun w => x w < x p).card := by
            intro z hzinj hordL hcz
            have hcount : ∀ f : ℕ → ℝ, InjOn f (Iio (k + j)) →
                (∀ a ∈ L r.1, ∀ b ∈ L r.1, f a < f b ↔ x a < x b) →
                ((code f r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => f w < f p).card).card =
                ((L r.1).filter fun a => x a < x p).card := by
              intro f hfinj hford
              have hdisj' : Disjoint (L r.1) (R r.1) := Finset.disjoint_left.2 fun i h1 h2 => by
                have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
                have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1; omega
              have hU_card : (L r.1 ∪ R r.1).card = a r.1 + b r.1 := by
                rw [Finset.card_union_of_disjoint hdisj', hL_card, hR_card]
              symm
              refine Finset.card_bij
                (fun a' ha' => ⟨((L r.1 ∪ R r.1).filter fun w => f w < f a').card, by
                  rw [← hU_card]
                  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
                  have hmem : a' ∈ L r.1 ∪ R r.1 := Finset.mem_union_left _ (Finset.mem_filter.1 ha').1
                  exact lt_irrefl _ (Finset.mem_filter.1 (h hmem)).2⟩)
                (fun a' ha' => ?_) (fun a1 ha1 a2 ha2 heq => ?_) (fun t ht => ?_)
              · obtain ⟨haL, hxa⟩ := Finset.mem_filter.1 ha'
                have hfa : f a' < f p := (hford a' haL p hpL).2 hxa
                refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a', haL, rfl⟩, ?_⟩
                dsimp only
                refine Finset.card_lt_card ⟨fun w hw => Finset.mem_filter.2
                    ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans hfa⟩,
                  fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ haL, hfa⟩))).2⟩
              · have h1 := (Finset.mem_filter.1 ha1).1
                have h2 := (Finset.mem_filter.1 ha2).1
                have h1_lt : a1 < k + j := by have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1; omega
                have h2_lt : a2 < k + j := by have := Finset.mem_range.1 (Finset.mem_filter.1 h2).1; omega
                by_contra hne
                rcases lt_or_gt_of_ne (fun h => hne (hfinj h1_lt h2_lt h)) with hlt | hlt
                · have hsub : ((L r.1 ∪ R r.1).filter fun w => f w < f a1) ⊂
                      ((L r.1 ∪ R r.1).filter fun w => f w < f a2) :=
                    ⟨fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans hlt⟩,
                     fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h1, hlt⟩))).2⟩
                  exact ne_of_lt (Finset.card_lt_card hsub) (congrArg Fin.val heq)
                · have hsub : ((L r.1 ∪ R r.1).filter fun w => f w < f a2) ⊂
                      ((L r.1 ∪ R r.1).filter fun w => f w < f a1) :=
                    ⟨fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans hlt⟩,
                     fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h2, hlt⟩))).2⟩
                  exact ne_of_gt (Finset.card_lt_card hsub) (congrArg Fin.val heq)
              · obtain ⟨htc, htlt⟩ := Finset.mem_filter.1 ht
                obtain ⟨_, a', haL, hteq⟩ := Finset.mem_filter.1 htc
                refine ⟨a', Finset.mem_filter.2 ⟨haL, ?_⟩, Fin.ext hteq⟩
                rw [← hford a' haL p hpL]
                by_contra hge
                rw [not_lt] at hge
                have hle : ((L r.1 ∪ R r.1).filter fun w => f w < f p).card ≤
                    ((L r.1 ∪ R r.1).filter fun w => f w < f a').card :=
                  Finset.card_le_card fun w hw => Finset.mem_filter.2
                    ⟨(Finset.mem_filter.1 hw).1, lt_of_lt_of_le (Finset.mem_filter.1 hw).2 hge⟩
                omega
            have hc1 := hcount z hzinj hordL
            have hc2 := hcount x hxi (fun _ _ _ _ => Iff.rfl)
            rw [hcz] at hc1
            have hce : ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => z w < z p).card).card =
                ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => x w < x p).card).card :=
              hc1.trans hc2.symm
            have hdisj' : Disjoint (L r.1) (R r.1) := Finset.disjoint_left.2 fun i h1 h2 => by
              have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
              have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1; omega
            have hU_card : (L r.1 ∪ R r.1).card = a r.1 + b r.1 := by
              rw [Finset.card_union_of_disjoint hdisj', hL_card, hR_card]
            have hmem_z : (⟨((L r.1 ∪ R r.1).filter fun w => z w < z p).card, by
                rw [← hU_card]
                refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
                exact lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_union_left _ hpL))).2⟩ :
                Fin (a r.1 + b r.1)) ∈ code x r := by
              rw [← hcz]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hpL, rfl⟩
            have hmem_x : (⟨((L r.1 ∪ R r.1).filter fun w => x w < x p).card, by
                rw [← hU_card]
                refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
                exact lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_union_left _ hpL))).2⟩ :
                Fin (a r.1 + b r.1)) ∈ code x r :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hpL, rfl⟩
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have hsub : ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => z w < z p).card) ⊂
                  ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => x w < x p).card) :=
                ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.trans hlt⟩,
                 fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hmem_z, hlt⟩))).2⟩
              exact ne_of_lt (Finset.card_lt_card hsub) hce
            · have hsub : ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => x w < x p).card) ⊂
                  ((code x r).filter fun t => t.1 < ((L r.1 ∪ R r.1).filter fun w => z w < z p).card) :=
                ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.trans hlt⟩,
                 fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hmem_x, hlt⟩))).2⟩
              exact ne_of_gt (Finset.card_lt_card hsub) hce
          have heq_U := hrank_U y hyi (fun a ha b hb => (hsame_left a b
            (by have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1; omega)
            (by have := Finset.mem_range.1 (Finset.mem_filter.1 hb).1; omega)).symm) hcode_r.symm
          have hdisj' : Disjoint (L r.1) (R r.1) := Finset.disjoint_left.2 fun i h1 h2 => by
            have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
            have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1).1; omega
          have hsplit_x : ((L r.1 ∪ R r.1).filter fun w => x w < x p).card =
              ((L r.1).filter fun w => x w < x p).card + ((R r.1).filter fun w => x w < x p).card := by
            rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          have hsplit_y : ((L r.1 ∪ R r.1).filter fun w => y w < y p).card =
              ((L r.1).filter fun w => y w < y p).card + ((R r.1).filter fun w => y w < y p).card := by
            rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          have hL_eq : ((L r.1).filter fun w => y w < y p).card = ((L r.1).filter fun w => x w < x p).card := by
            congr 1; ext w; simp only [Finset.mem_filter]
            refine and_congr_right fun hw => (hsame_left w p (by have := Finset.mem_range.1 (Finset.mem_filter.1 hw).1; omega) hp1).symm
          have hR_eq : ((R r.1).filter fun w => y w < y p).card = ((R r.1).filter fun w => x w < x p).card := by
            omega
          have hiff_f : ∀ f : ℕ → ℝ, InjOn f (Iio (k + j)) →
              (f p < f q ↔ ((R r.1).filter fun w => f w < f p).card ≤ ((R r.1).filter fun w => f w < f q).card) := by
            intro f hfinj
            constructor
            · intro hlt
              exact Finset.card_le_card fun w hw => Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans hlt⟩
            · intro hle
              by_contra hge
              have hlt : f q < f p := lt_of_le_of_ne (not_lt.1 hge) (fun h => by
                have := hfinj hq hp h; omega)
              have hsub : ((R r.1).filter fun w => f w < f q) ⊂ ((R r.1).filter fun w => f w < f p) :=
                ⟨fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.trans hlt⟩,
                 fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hqR, hlt⟩))).2⟩
              exact not_lt_of_ge hle (Finset.card_lt_card hsub)
          have hRq_eq : ((R r.1).filter fun w => y w < y q).card = ((R r.1).filter fun w => x w < x q).card := by
            congr 1; ext w; simp only [Finset.mem_filter]
            refine and_congr_right fun hw =>
              (hsame_right w q (by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hw).1).1; omega)
                (by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hw).1).2; omega) (by omega) hq).symm
          rw [hiff_f x hxi, hiff_f y hyi, hR_eq, hRq_eq]
        · have hgx_p : ((Finset.Ico j k).filter fun s => x s < x p).card = rp := hgap_L p hpj
          have hgx_q : ((Finset.Ico j k).filter fun s => x s < x q).card = rq := hgap_R q hqk hq
          have hgy_p : ((Finset.Ico j k).filter fun s => y s < y p).card = rp := by
            rw [← hgx_p]; congr 1; ext s; simp only [Finset.mem_filter]
            exact and_congr_right fun hs => (hshared_gt p s hp (Finset.mem_Ico.1 hs).1 (Finset.mem_Ico.1 hs).2).symm
          have hgy_q : ((Finset.Ico j k).filter fun s => y s < y q).card = rq := by
            rw [← hgx_q]; congr 1; ext s; simp only [Finset.mem_filter]
            exact and_congr_right fun hs => (hshared_gt q s hq (Finset.mem_Ico.1 hs).1 (Finset.mem_Ico.1 hs).2).symm
          rcases lt_or_gt_of_ne hreq with hlt | hlt
          · have hxpq : x p < x q := by
              by_contra hge
              have hle : ((Finset.Ico j k).filter fun s => x s < x q).card ≤
                  ((Finset.Ico j k).filter fun s => x s < x p).card :=
                Finset.card_le_card fun s hs => Finset.mem_filter.2
                  ⟨(Finset.mem_filter.1 hs).1, lt_of_lt_of_le (Finset.mem_filter.1 hs).2 (not_lt.1 hge)⟩
              omega
            have hypq : y p < y q := by
              by_contra hge
              have hle : ((Finset.Ico j k).filter fun s => y s < y q).card ≤
                  ((Finset.Ico j k).filter fun s => y s < y p).card :=
                Finset.card_le_card fun s hs => Finset.mem_filter.2
                  ⟨(Finset.mem_filter.1 hs).1, lt_of_lt_of_le (Finset.mem_filter.1 hs).2 (not_lt.1 hge)⟩
              omega
            exact iff_of_true hxpq hypq
          · have hxqp : ¬ x p < x q := fun h => by
              have hle : ((Finset.Ico j k).filter fun s => x s < x p).card ≤
                  ((Finset.Ico j k).filter fun s => x s < x q).card :=
                Finset.card_le_card fun s hs => Finset.mem_filter.2
                  ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans h⟩
              omega
            have hyqp : ¬ y p < y q := fun h => by
              have hle : ((Finset.Ico j k).filter fun s => y s < y p).card ≤
                  ((Finset.Ico j k).filter fun s => y s < y q).card :=
                Finset.card_le_card fun s hs => Finset.mem_filter.2
                  ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans h⟩
              omega
            exact iff_of_false hxqp hyqp
      -- Now prove `x p < x q ↔ y p < y q` for all `p, q < k + j`
      intro p hp q hq
      by_cases hp1 : p < k
      · by_cases hq1 : q < k
        · exact hsame_left p q hp1 hq1
        · by_cases hp2 : j ≤ p
          · exact hsame_right p q hp2 hp (by omega) hq
          · exact hcross p q (by omega) (by omega) hq
      · by_cases hq1 : q < j
        · have hne : p ≠ q := by omega
          have hxne : x p ≠ x q := fun h => hne (hxi hp hq h)
          have hyne : y p ≠ y q := fun h => hne (hyi hp hq h)
          have hrev := hcross q p hq1 (by omega) hp
          constructor
          · intro hlt
            exact lt_of_le_of_ne (not_lt.1 (fun h => not_lt_of_gt hlt (hrev.2 h))) hyne
          · intro hlt
            exact lt_of_le_of_ne (not_lt.1 (fun h => not_lt_of_gt hlt (hrev.1 h))) hxne
        · exact hsame_right p q (by omega) hp (by omega) hq
  · rw [ov_zero μ (fun h => hov ((overlapBool_eq_true_iff u v j).2 h))]
    simp [ovCount, hov]

/-- Exact shift-1 lower bound: `(ovCount u v 1 : ℝ) * wt k 1 ≤ ov μ k 1 (toWord u) (toWord v)`. -/
theorem ovCount_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) (u v : Pattern k) :
    (ovCount u v 1 : ℝ) * wt k 1 ≤ ov μ k 1 (toWord u) (toWord v) := by
  by_cases hov : overlapBool u v 1 = true
  · have hoverlap : Penney.overlap (toWord u) (toWord v) k 1 := (overlapBool_eq_true_iff u v 1).1 hov
    let ru := gapOf u 1 (u ⟨0, by omega⟩)
    let rv := gapOfRight v 1 (v ⟨k - 1, by omega⟩)
    have hL1 : ∀ r, leftGapCount u 1 r = if r = ru then 1 else 0 := fun r => by
      unfold leftGapCount
      by_cases hr : r = ru
      · subst hr
        have : (Finset.univ.filter fun i : Fin k => i.1 < 1 ∧ gapOf u 1 (u i) = ru) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, _⟩; exact Fin.ext (by dsimp only; omega)
          · rintro rfl; exact ⟨by dsimp only; omega, rfl⟩
        rw [this]; simp
      · have : (Finset.univ.filter fun i : Fin k => i.1 < 1 ∧ gapOf u 1 (u i) = r) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hi, hgap⟩
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0] at hgap; exact hr hgap.symm
        rw [this]; simp [hr]
    have hR1 : ∀ r, rightGapCount v 1 r = if r = rv then 1 else 0 := fun r => by
      unfold rightGapCount
      by_cases hr : r = rv
      · subst hr
        have : (Finset.univ.filter fun i : Fin k => k - 1 ≤ i.1 ∧ gapOfRight v 1 (v i) = rv) = {⟨k - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, _⟩; exact Fin.ext (by have := i.2; dsimp only; omega)
          · rintro rfl; exact ⟨le_rfl, rfl⟩
        rw [this]; simp
      · have : (Finset.univ.filter fun i : Fin k => k - 1 ≤ i.1 ∧ gapOfRight v 1 (v i) = r) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hi, hgap⟩
          have hik : i = ⟨k - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp only; omega)
          rw [hik] at hgap; exact hr hgap.symm
        rw [this]; simp [hr]
    have hru_lt : ru < k - 1 + 1 := by
      have : ru ≤ ((Finset.univ : Finset (Fin k)).filter fun i => 1 ≤ i.1).card :=
        Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
      have hcard : ((Finset.univ : Finset (Fin k)).filter fun i => 1 ≤ i.1).card ≤ k - 1 := by
        have h1 : ((Finset.univ : Finset (Fin k)).filter fun i => 1 ≤ i.1) ⊆ Finset.univ.erase ⟨0, by omega⟩ := by
          intro i hi
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
          have h0 : i.1 = 0 := congrArg Fin.val h
          have h1' : 1 ≤ i.1 := (Finset.mem_filter.1 hi).2
          omega
        have := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
        exact this
      omega
    have hterm : ∀ r, (leftGapCount u 1 r + rightGapCount v 1 r).choose (leftGapCount u 1 r) =
        if r = ru ∧ r = rv then 2 else 1 := fun r => by
      rw [hL1 r, hR1 r]
      split_ifs <;> first | omega | decide | rfl | exact absurd (by tauto) (by tauto)
    have hov_eq : ovCount u v 1 = if ru = rv then 2 else 1 := by
      simp only [ovCount, hov, ite_true, hterm]
      by_cases heq : ru = rv
      · simp only [heq, ite_true]
        rw [← Finset.mul_prod_erase (Finset.range (k - 1 + 1)) (fun x => if x = rv ∧ x = rv then 2 else 1)
          (Finset.mem_range.2 (heq ▸ hru_lt))]
        simp only [and_self, ite_true]
        have h1 : ∏ x ∈ (Finset.range (k - 1 + 1)).erase rv, (if x = rv then 2 else 1) = 1 :=
          Finset.prod_eq_one fun x hx => by
            have := Finset.ne_of_mem_erase hx
            simp [this]
        rw [h1, mul_one]
      · simp only [heq, ite_false]
        refine Finset.prod_eq_one fun x _ => ?_
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) heq
        · rfl
    let shRank (i : ℕ) : ℤ :=
      if hi : i < k then ((gapOf u 1 (u ⟨i, hi⟩) : ℕ) : ℤ) else 0
    let wFun (c0 ck : ℤ) : ℕ → ℝ := fun i =>
      if i = 0 then (3 * (ru : ℤ) + c0 : ℝ)
      else if i < k then (3 * shRank i + 2 : ℝ)
      else (3 * (rv : ℤ) + ck : ℝ)
    have hsh_mono : ∀ p q, 1 ≤ p → p < k → 1 ≤ q → q < k →
        (shRank p < shRank q ↔ toWord u p < toWord u q) := by
      intro p q hp1 hpk hq1 hqk
      simp only [shRank, hpk, hqk, dite_true, Nat.cast_lt, toWord]
      constructor
      · intro hlt
        by_contra hge
        have hle : u ⟨q, hqk⟩ ≤ u ⟨p, hpk⟩ := by
          have : ¬ (u ⟨p, hpk⟩ : ℕ) < (u ⟨q, hqk⟩ : ℕ) := by exact_mod_cast hge
          exact Fin.le_def.2 (not_lt.1 this)
        have : gapOf u 1 (u ⟨q, hqk⟩) ≤ gapOf u 1 (u ⟨p, hpk⟩) :=
          Finset.card_le_card fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, lt_of_lt_of_le (Finset.mem_filter.1 hi).2.2 hle⟩
        omega
      · intro hlt
        have hlt' : u ⟨p, hpk⟩ < u ⟨q, hqk⟩ := Fin.lt_def.2 (by exact_mod_cast hlt)
        refine Finset.card_lt_card ⟨fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2.trans hlt'⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1, hlt'⟩))).2.2⟩
    have hsh_eq_rv : ∀ p, 1 ≤ p → (hpk : p < k) →
        (gapOf u 1 (u ⟨p, hpk⟩) < rv ↔ toWord v (p - 1) < toWord v (k - 1)) := by
      intro p hp1 hpk
      have hgap_eq : gapOf u 1 (u ⟨p, hpk⟩) = gapOfRight v 1 (v ⟨p - 1, by omega⟩) := by
        refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by omega⟩) (fun i hi => ?_)
          (fun i1 hi1 i2 hi2 h => by
            have h1 := (Finset.mem_filter.1 hi1).2.1; have h2 := (Finset.mem_filter.1 hi2).2.1
            have h' : i1.1 - 1 = i2.1 - 1 := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j hj => ?_)
        · obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.1 hi
          have hov' := hoverlap (i.1 - 1) (p - 1) (by omega) (by omega)
          simp only [show i.1 - 1 + 1 = i.1 by omega, show p - 1 + 1 = p by omega,
            toWord, i.2, hpk, show i.1 - 1 < k by omega, show p - 1 < k by omega,
            dite_true, Nat.cast_lt] at hov'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by show i.1 - 1 + 1 < k; omega, Fin.lt_def.2 (hov'.1 hi2)⟩
        · obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.1 hj
          have hov' := hoverlap j.1 (p - 1) (by omega) (by omega)
          simp only [show p - 1 + 1 = p by omega, toWord, show j.1 + 1 < k by omega, hpk,
            j.2, show p - 1 < k by omega, dite_true, Nat.cast_lt] at hov'
          exact ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by show 1 ≤ j.1 + 1; omega, Fin.lt_def.2 (hov'.2 hj2)⟩,
            by ext; simp⟩
      rw [hgap_eq]
      simp only [rv, toWord, show p - 1 < k by omega, show k - 1 < k by omega, dite_true, Nat.cast_lt]
      constructor
      · intro hlt
        by_contra hge
        have hle : v ⟨k - 1, by omega⟩ ≤ v ⟨p - 1, by omega⟩ := Fin.le_def.2 (not_lt.1 hge)
        have : gapOfRight v 1 (v ⟨k - 1, by omega⟩) ≤ gapOfRight v 1 (v ⟨p - 1, by omega⟩) :=
          Finset.card_le_card fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, lt_of_lt_of_le (Finset.mem_filter.1 hi).2.2 hle⟩
        omega
      · intro hlt
        have hlt' : v ⟨p - 1, by omega⟩ < v ⟨k - 1, by omega⟩ := Fin.lt_def.2 hlt
        refine Finset.card_lt_card ⟨fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2.trans hlt'⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, by show p - 1 + 1 < k; omega, hlt'⟩))).2.2⟩
    have hsh_lt_ru : ∀ p, 1 ≤ p → (hpk : p < k) →
        (gapOf u 1 (u ⟨p, hpk⟩) < ru ↔ toWord u p < toWord u 0) := by
      intro p hp1 hpk
      simp only [ru, toWord, hpk, show 0 < k by omega, dite_true, Nat.cast_lt]
      constructor
      · intro hlt
        by_contra hge
        have hle : u ⟨0, by omega⟩ ≤ u ⟨p, hpk⟩ := Fin.le_def.2 (not_lt.1 hge)
        have : gapOf u 1 (u ⟨0, by omega⟩) ≤ gapOf u 1 (u ⟨p, hpk⟩) :=
          Finset.card_le_card fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, lt_of_lt_of_le (Finset.mem_filter.1 hi).2.2 hle⟩
        omega
      · intro hlt
        have hlt' : u ⟨p, hpk⟩ < u ⟨0, by omega⟩ := Fin.lt_def.2 hlt
        refine Finset.card_lt_card ⟨fun i hi => Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2.trans hlt'⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1, hlt'⟩))).2.2⟩
    have hw_ok : ∀ (c0 ck : ℤ), (c0 = 0 ∧ ck = 1) ∨ (c0 = 1 ∧ ck = 0) →
        InjOn (wFun c0 ck) (Iio (k + 1)) ∧ wFun c0 ck ∈ lap k 1 (up (toWord u)) (up (toWord v)) := by
      intro c0 ck hcc
      have hsh_inj : ∀ p q, 1 ≤ p → p < k → 1 ≤ q → q < k → shRank p = shRank q → p = q := by
        intro p q hp1 hpk hq1 hqk heq
        by_contra hne
        have hne_u : toWord u p ≠ toWord u q := fun h => hne ((ranks_toWord u).inj p hpk q hqk h)
        rcases lt_or_gt_of_ne hne_u with h | h
        · exact ne_of_lt ((hsh_mono p q hp1 hpk hq1 hqk).2 h) heq
        · exact ne_of_gt ((hsh_mono q p hq1 hqk hp1 hpk).2 h) heq
      constructor
      · intro p hp q hq heq
        have hp' : p < k + 1 := hp; have hq' : q < k + 1 := hq
        simp only [wFun] at heq
        rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
          · omega
          · by_cases hqk : q < k
            · simp only [hp0, ite_true, hq0, ite_false, hqk] at heq
              have : (3 * (ru : ℤ) + 0 : ℤ) = 3 * shRank q + 2 := by exact_mod_cast heq
              omega
            · simp only [hp0, ite_true, hq0, ite_false, hqk] at heq
              have : (3 * (ru : ℤ) + 0 : ℤ) = 3 * (rv : ℤ) + 1 := by exact_mod_cast heq
              omega
          · by_cases hpk : p < k
            · simp only [hp0, ite_false, hpk, ite_true, hq0] at heq
              have : 3 * shRank p + 2 = (3 * (ru : ℤ) + 0 : ℤ) := by exact_mod_cast heq
              omega
            · simp only [hp0, ite_false, hpk, hq0, ite_true] at heq
              have : (3 * (rv : ℤ) + 1 : ℤ) = 3 * (ru : ℤ) + 0 := by exact_mod_cast heq
              omega
          · by_cases hpk : p < k <;> by_cases hqk : q < k
            · simp only [hp0, hq0, ite_false, hpk, hqk, ite_true] at heq
              have : 3 * shRank p + 2 = 3 * shRank q + 2 := by exact_mod_cast heq
              exact hsh_inj p q (by omega) hpk (by omega) hqk (by omega)
            · simp only [hp0, hq0, ite_false, hpk, ite_true, hqk] at heq
              have : 3 * shRank p + 2 = 3 * (rv : ℤ) + 1 := by exact_mod_cast heq
              omega
            · simp only [hp0, hq0, ite_false, hpk, hqk, ite_true] at heq
              have : 3 * (rv : ℤ) + 1 = 3 * shRank q + 2 := by exact_mod_cast heq
              omega
            · omega
        · by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
          · omega
          · by_cases hqk : q < k
            · simp only [hp0, ite_true, hq0, ite_false, hqk] at heq
              have : (3 * (ru : ℤ) + 1 : ℤ) = 3 * shRank q + 2 := by exact_mod_cast heq
              omega
            · simp only [hp0, ite_true, hq0, ite_false, hqk] at heq
              have : (3 * (ru : ℤ) + 1 : ℤ) = 3 * (rv : ℤ) + 0 := by exact_mod_cast heq
              omega
          · by_cases hpk : p < k
            · simp only [hp0, ite_false, hpk, ite_true, hq0] at heq
              have : 3 * shRank p + 2 = (3 * (ru : ℤ) + 1 : ℤ) := by exact_mod_cast heq
              omega
            · simp only [hp0, ite_false, hpk, hq0, ite_true] at heq
              have : (3 * (rv : ℤ) + 0 : ℤ) = 3 * (ru : ℤ) + 1 := by exact_mod_cast heq
              omega
          · by_cases hpk : p < k <;> by_cases hqk : q < k
            · simp only [hp0, hq0, ite_false, hpk, hqk, ite_true] at heq
              have : 3 * shRank p + 2 = 3 * shRank q + 2 := by exact_mod_cast heq
              exact hsh_inj p q (by omega) hpk (by omega) hqk (by omega)
            · simp only [hp0, hq0, ite_false, hpk, ite_true, hqk] at heq
              have : 3 * shRank p + 2 = 3 * (rv : ℤ) + 0 := by exact_mod_cast heq
              omega
            · simp only [hp0, hq0, ite_false, hpk, hqk, ite_true] at heq
              have : 3 * (rv : ℤ) + 0 = 3 * shRank q + 2 := by exact_mod_cast heq
              omega
            · omega
      · constructor
        · intro p hp q hq
          simp only [wFun, hp, hq, ite_true, up, Int.cast_lt]
          by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
          · subst hp0; subst hq0; simp
          · subst hp0
            simp only [ite_true, hq0, ite_false]
            have h1 := hsh_lt_ru q (by omega) hq
            have hne_u : toWord u 0 ≠ toWord u q := fun h => hq0 ((ranks_toWord u).inj 0 (by omega) q hq h).symm
            have : (3 * (ru : ℤ) + c0 : ℝ) < 3 * shRank q + 2 ↔ ru ≤ gapOf u 1 (u ⟨q, hq⟩) := by
              simp only [shRank, hq, dite_true]
              exact_mod_cast (show (3 * (ru : ℤ) + c0 : ℤ) < 3 * ((gapOf u 1 (u ⟨q, hq⟩) : ℕ) : ℤ) + 2 ↔ ru ≤ gapOf u 1 (u ⟨q, hq⟩) by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
            rw [this]
            constructor
            · intro hle
              by_contra hge; exact not_lt_of_ge hle (h1.2 (lt_of_le_of_ne (not_lt.1 hge) hne_u.symm))
            · intro hlt
              by_contra hlt'; exact not_lt_of_gt hlt (h1.1 (not_le.1 hlt'))
          · subst hq0
            simp only [hp0, ite_false, ite_true]
            have h1 := hsh_lt_ru p (by omega) hp
            have : (3 * shRank p + 2 : ℝ) < 3 * (ru : ℤ) + c0 ↔ gapOf u 1 (u ⟨p, hp⟩) < ru := by
              simp only [shRank, hp, dite_true]
              exact_mod_cast (show 3 * ((gapOf u 1 (u ⟨p, hp⟩) : ℕ) : ℤ) + 2 < 3 * (ru : ℤ) + c0 ↔ gapOf u 1 (u ⟨p, hp⟩) < ru by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
            rw [this, h1]
          · simp only [hp0, hq0, ite_false]
            have : (3 * shRank p + 2 : ℝ) < 3 * shRank q + 2 ↔ shRank p < shRank q := by
              exact_mod_cast (show 3 * shRank p + 2 < 3 * shRank q + 2 ↔ shRank p < shRank q by omega)
            rw [this, hsh_mono p q (by omega) hp (by omega) hq]
        · intro p hp q hq
          simp only [shift, wFun, up, Int.cast_lt]
          by_cases hp1 : 1 + p < k <;> by_cases hq1 : 1 + q < k
          · simp only [show 1 + p ≠ 0 by omega, show 1 + q ≠ 0 by omega, ite_false, hp1, hq1, ite_true]
            have : (3 * shRank (1 + p) + 2 : ℝ) < 3 * shRank (1 + q) + 2 ↔ shRank (1 + p) < shRank (1 + q) := by
              exact_mod_cast (show 3 * shRank (1 + p) + 2 < 3 * shRank (1 + q) + 2 ↔ shRank (1 + p) < shRank (1 + q) by omega)
            rw [this, hsh_mono (1 + p) (1 + q) (by omega) hp1 (by omega) hq1]
            have hov' := hoverlap p q (by omega) (by omega)
            rwa [add_comm p 1, add_comm q 1] at hov'
          · have hqk : q = k - 1 := by omega
            subst hqk
            simp only [show 1 + p ≠ 0 by omega, show 1 + (k - 1) ≠ 0 by omega, ite_false, hp1, ite_true, hq1]
            have h1 := hsh_eq_rv (1 + p) (by omega) hp1
            rw [show 1 + p - 1 = p by omega] at h1
            have : (3 * shRank (1 + p) + 2 : ℝ) < 3 * (rv : ℤ) + ck ↔ gapOf u 1 (u ⟨1 + p, hp1⟩) < rv := by
              simp only [shRank, hp1, dite_true]
              exact_mod_cast (show 3 * ((gapOf u 1 (u ⟨1 + p, hp1⟩) : ℕ) : ℤ) + 2 < 3 * (rv : ℤ) + ck ↔ gapOf u 1 (u ⟨1 + p, hp1⟩) < rv by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
            rw [this, h1]
          · have hpk : p = k - 1 := by omega
            subst hpk
            simp only [show 1 + (k - 1) ≠ 0 by omega, show 1 + q ≠ 0 by omega, ite_false, hp1, hq1, ite_true]
            have h1 := hsh_eq_rv (1 + q) (by omega) hq1
            rw [show 1 + q - 1 = q by omega] at h1
            have hne_v : toWord v (k - 1) ≠ toWord v q := fun h => by
              have := (ranks_toWord v).inj (k - 1) (by omega) q hq h; omega
            have : (3 * (rv : ℤ) + ck : ℝ) < 3 * shRank (1 + q) + 2 ↔ rv ≤ gapOf u 1 (u ⟨1 + q, hq1⟩) := by
              simp only [shRank, hq1, dite_true]
              exact_mod_cast (show 3 * (rv : ℤ) + ck < 3 * ((gapOf u 1 (u ⟨1 + q, hq1⟩) : ℕ) : ℤ) + 2 ↔ rv ≤ gapOf u 1 (u ⟨1 + q, hq1⟩) by rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
            rw [this]
            constructor
            · intro hle
              by_contra hge; exact not_lt_of_ge hle (h1.2 (lt_of_le_of_ne (not_lt.1 hge) hne_v.symm))
            · intro hlt
              by_contra hlt'; exact not_lt_of_gt hlt (h1.1 (not_le.1 hlt'))
          · have hpk : p = k - 1 := by omega
            have hqk : q = k - 1 := by omega
            subst hpk; subst hqk; simp
    have hlap_same : ∀ x y : ℕ → ℝ, Same (k + 1) x y →
        y ∈ lap k 1 (up (toWord u)) (up (toWord v)) → x ∈ lap k 1 (up (toWord u)) (up (toWord v)) := by
      intro x y hxy hy
      refine ⟨fun p hp q hq => (hxy p (by omega) q (by omega)).trans (hy.1 p hp q hq),
        fun p hp q hq => (hxy (1 + p) (by omega) (1 + q) (by omega)).trans (hy.2 p hp q hq)⟩
    rw [hov_eq]
    by_cases heq : ru = rv
    · simp only [heq, ite_true]
      have h1 := hw_ok 0 1 (Or.inl ⟨rfl, rfl⟩)
      have h2 := hw_ok 1 0 (Or.inr ⟨rfl, rfl⟩)
      let f : Fin 2 → ℕ → ℝ := fun i => if i = 0 then wFun 0 1 else wFun 1 0
      have hle := le_prob μ (n := k + 1) (lap k 1 (up (toWord u)) (up (toWord v))) f
        (fun i => by fin_cases i; exact h1.1; exact h2.1)
        (fun i x hx => hlap_same x (f i) hx (by fin_cases i; exact h1.2; exact h2.2))
        (fun i j hij hsame => by
          have h0k := hsame 0 (by omega) k (by omega)
          fin_cases i <;> fin_cases j
          · exact absurd hij (lt_irrefl _)
          · have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
            have h1' : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
            dsimp only [f, wFun] at h0k
            rw [if_pos h0, if_neg h1'] at h0k
            simp only [ite_true, show k ≠ 0 by omega, ite_false, lt_irrefl, heq] at h0k
            have hlt : (3 * (rv : ℤ) + (0 : ℤ) : ℝ) < 3 * (rv : ℤ) + (1 : ℤ) := by norm_num
            have := h0k.1 hlt
            linarith
          · exact absurd hij (by decide)
          · exact absurd hij (lt_irrefl _))
      unfold ov wt
      have : ((2 : ℕ) : ℝ) * ((k ! : ℝ) / ((k + 1)! : ℝ)) = (k ! : ℝ) * ((2 : ℕ) / ((k + 1)! : ℝ)) := by
        push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    · simp only [heq, ite_false]
      have h1 := hw_ok 0 1 (Or.inl ⟨rfl, rfl⟩)
      let f : Fin 1 → ℕ → ℝ := fun _ => wFun 0 1
      have hle := le_prob μ (n := k + 1) (lap k 1 (up (toWord u)) (up (toWord v))) f
        (fun _ => h1.1)
        (fun _ x hx => hlap_same x _ hx h1.2)
        (fun i j hij _ => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      unfold ov wt
      have : ((1 : ℕ) : ℝ) * ((k ! : ℝ) / ((k + 1)! : ℝ)) = (k ! : ℝ) * ((1 : ℕ) / ((k + 1)! : ℝ)) := by
        push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  · simp [ovCount, hov, ov_nonneg]

/-! ### Step 1 integer score bounds -/

/-- Common denominator `(2k)! / (k + j)!` for `j < k`. -/
def wtInt (k j : ℕ) : ℕ := (2 * k)! / (k + j)!

/-- Lower bound (numerator over `(2k)!/k!`) for `score μ k a b v` using `ovCount`. -/
def scoreLoInt {k : ℕ} (a b v : Pattern k) : ℕ :=
  wtInt k 0 - ∑ j ∈ Finset.Ico 1 k, wtInt k j * (ovCount a v j + ovCount b v j)

/-- Upper bound (numerator over `(2k)!/k!`) for `score μ k a b v` at `t = 1` (exact shift 1). -/
def scoreHiInt {k : ℕ} (a b v : Pattern k) : ℕ :=
  min (wtInt k 0) (wtInt k 0 - wtInt k 1 * (ovCount a v 1 + ovCount b v 1) + 2 * (wtInt k 0 / k !))

/-- Non-predecessor lower bound (numerator over `(2k)!/k!`) for `score μ k a c a` when `c` does
not overlap `a` at shift 1. -/
def nonpreLoInt {k : ℕ} (a : Pattern k) : ℕ :=
  wtInt k 0 - ∑ j ∈ Finset.Ico 1 k, wtInt k j * ovCount a a j -
    ∑ j ∈ Finset.Ico 2 k, wtInt k j * (2 * j).choose j

lemma wtInt_cast {k j : ℕ} (hj : j ≤ k) :
    (wtInt k j : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) * wt k j := by
  unfold wtInt wt
  have hdvd : (k + j)! ∣ (2 * k)! := Nat.factorial_dvd_factorial (by omega)
  rw [Nat.cast_div hdvd (by positivity)]
  have hne : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma scoreLoInt_le (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) (a b v : Pattern k) :
    (scoreLoInt a b v : ℝ) / ((wtInt k 0 : ℝ)) ≤ score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) := by
  have hlo := score_lower μ (k := k) (by omega) (ranks_toWord a).injOn (b := up (toWord b)) (v := up (toWord v)) (ranks_toWord v).injOn
  have hwt0 : (wtInt k 0 : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) := by
    simpa [wt_zero] using wtInt_cast (k := k) (j := 0) (by omega)
  have hwt0_pos : (0 : ℝ) < (wtInt k 0 : ℝ) := by rw [hwt0]; positivity
  rw [div_le_iff₀ hwt0_pos]
  have hsum : (∑ j ∈ Finset.Ico 1 k,
      (k ! : ℝ) * (law μ).real (near (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) j)) ≤
      (∑ j ∈ Finset.Ico 1 k, (wtInt k j * (ovCount a v j + ovCount b v j) : ℕ) : ℝ) / (wtInt k 0 : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_Ico.1 hj
    have h1 := near_le μ (k := k) (s := j) (a := toWord a) (b := toWord b) (v := toWord v)
    have h2 := ov_le_ovCount μ (by omega : j ≤ k) a v
    have h3 := ov_le_ovCount μ (by omega : j ≤ k) b v
    have hw := wtInt_cast (k := k) (j := j) (by omega)
    rw [← hwt0] at hw
    push_cast
    rw [hw]
    have : (wtInt k 0 : ℝ) * wt k j * ((ovCount a v j : ℝ) + (ovCount b v j : ℝ)) / (wtInt k 0 : ℝ) =
        ((ovCount a v j : ℝ) + (ovCount b v j : ℝ)) * wt k j := by field_simp
    linarith
  have hscore_nn : 0 ≤ score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) := by
    unfold score; positivity
  unfold scoreLoInt
  by_cases hsub : ∑ j ∈ Finset.Ico 1 k, wtInt k j * (ovCount a v j + ovCount b v j) ≤ wtInt k 0
  · rw [Nat.cast_sub hsub, Nat.cast_sum]
    have h1 : (wtInt k 0 : ℝ) - (∑ j ∈ Finset.Ico 1 k, ((wtInt k j * (ovCount a v j + ovCount b v j) : ℕ) : ℝ)) =
        (wtInt k 0 : ℝ) * (1 - (∑ j ∈ Finset.Ico 1 k, ((wtInt k j * (ovCount a v j + ovCount b v j) : ℕ) : ℝ)) / (wtInt k 0 : ℝ)) := by
      field_simp
    rw [h1]
    have h2 : 1 - (∑ j ∈ Finset.Ico 1 k, ((wtInt k j * (ovCount a v j + ovCount b v j) : ℕ) : ℝ)) / (wtInt k 0 : ℝ) ≤
        score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) := by
      linarith [hlo, hsum]
    linarith [mul_le_mul_of_nonneg_left h2 hwt0_pos.le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero]
    exact mul_nonneg hscore_nn hwt0_pos.le

lemma le_scoreHiInt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a b : Pattern k} (hab : a ≠ b) (v : Pattern k) :
    score μ k (up (toWord a)) (up (toWord b)) (up (toWord v)) ≤ (scoreHiInt a b v : ℝ) / (wtInt k 0 : ℝ) := by
  have hwt0 : (wtInt k 0 : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) := by
    simpa [wt_zero] using wtInt_cast (k := k) (j := 0) (by omega)
  have hwt0_pos : (0 : ℝ) < (wtInt k 0 : ℝ) := by rw [hwt0]; positivity
  rw [le_div_iff₀ hwt0_pos]
  unfold scoreHiInt
  rw [Nat.cast_min]
  refine le_min ?_ ?_
  · have h1 := score_upper μ (k := k) (by omega) (ranks_toWord a).injOn (ranks_toWord v).injOn
      (b := up (toWord b)) (ranks_toWord b).injOn (fun h => hab (same_toWord_eq.1 h)) (t := 0) (by omega)
    simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Nat.cast_zero, mul_zero,
      zero_div, sub_zero, add_zero] at h1
    nlinarith
  · have h1 := score_upper μ (k := k) (by omega) (ranks_toWord a).injOn (ranks_toWord v).injOn
      (b := up (toWord b)) (ranks_toWord b).injOn (fun h => hab (same_toWord_eq.1 h)) (t := 1) (by omega)
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one] at h1
    have hnear1 : (k ! : ℝ) * (law μ).real (near (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) 1) =
        ov μ k 1 (toWord a) (toWord v) + ov μ k 1 (toWord b) (toWord v) := by
      unfold ov
      rw [← mul_add]
      congr 1
      have heq : near (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) 1 =
          lap k 1 (up (toWord a)) (up (toWord v)) ∪ lap k 1 (up (toWord b)) (up (toWord v)) := by
        ext x
        simp only [near, hit, lap, mem_ofPred_eq, mem_union, mem_inter_iff]
        constructor
        · rintro ⟨ha | hb, _, hv⟩
          · exact Or.inl ⟨ha, hv⟩
          · exact Or.inr ⟨hb, hv⟩
        · rintro (⟨ha, hv⟩ | ⟨hb, hv⟩)
          · exact ⟨Or.inl ha, fun i hi1 hi2 => by omega, hv⟩
          · exact ⟨Or.inr hb, fun i hi1 hi2 => by omega, hv⟩
      have hdisj : Disjoint (lap k 1 (up (toWord a)) (up (toWord v)))
          (lap k 1 (up (toWord b)) (up (toWord v))) :=
        Set.disjoint_left.2 fun x hx1 hx2 => hab (same_toWord_eq.1 (hx1.1.symm.trans hx2.1))
      have hmlap : MeasurableSet (lap k 1 (up (toWord b)) (up (toWord v))) :=
        measurable_typ.inter (measurable_shift 1 measurable_typ)
      rw [heq, measureReal_union hdisj hmlap]
    have hov1a := ovCount_one_le μ hk a v
    have hov1b := ovCount_one_le μ hk b v
    have hwt1 := wtInt_cast (k := k) (j := 1) (by omega)
    rw [← hwt0] at hwt1
    have hdvd_k : k ! ∣ wtInt k 0 := by
      unfold wtInt
      have h1 : (2 * k)! = k ! * (k ! * (2 * k).choose k) := by
        have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rw [show 2 * k - k = k by omega] at this
        linarith
      rw [Nat.add_zero, h1, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
      exact dvd_mul_right _ _
    have hdiv_cast : ((wtInt k 0 / k ! : ℕ) : ℝ) = (wtInt k 0 : ℝ) / (k ! : ℝ) :=
      Nat.cast_div hdvd_k (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, hdiv_cast]
    have hsub_ge : (wtInt k 0 : ℝ) - (wtInt k 1 * (ovCount a v 1 + ovCount b v 1) : ℕ) ≤
        ((wtInt k 0 - wtInt k 1 * (ovCount a v 1 + ovCount b v 1) : ℕ) : ℝ) := by
      by_cases h : wtInt k 1 * (ovCount a v 1 + ovCount b v 1) ≤ wtInt k 0
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        have : (wtInt k 0 : ℝ) ≤ (wtInt k 1 * (ovCount a v 1 + ovCount b v 1) : ℕ) := by exact_mod_cast le_of_not_ge h
        linarith
    have hmul1 : (wtInt k 0 : ℝ) * (ov μ k 1 (toWord a) (toWord v) + ov μ k 1 (toWord b) (toWord v)) ≥
        (wtInt k 1 * (ovCount a v 1 + ovCount b v 1) : ℕ) := by
      push_cast
      rw [hwt1]
      nlinarith
    have hmul2 : (wtInt k 0 : ℝ) * (2 / (k ! : ℝ)) = 2 * ((wtInt k 0 : ℝ) / (k ! : ℝ)) := by ring
    have h1_mul := mul_le_mul_of_nonneg_left h1 hwt0_pos.le
    rw [hnear1] at h1_mul
    linarith

/-- Non-predecessor lower bound: if `overlapBool c a 1 = false`, then
`nonpreLoInt a / wtInt k 0 ≤ score μ k a c a`. -/
lemma nonpreLoInt_le (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (hk : 2 ≤ k) {a c : Pattern k} (hno : overlapBool c a 1 = false) :
    (nonpreLoInt a : ℝ) / (wtInt k 0 : ℝ) ≤ score μ k (up (toWord a)) (up (toWord c)) (up (toWord a)) := by
  have hlo := score_lower μ (k := k) (by omega) (ranks_toWord a).injOn (b := up (toWord c)) (v := up (toWord a)) (ranks_toWord a).injOn
  have hwt0 : (wtInt k 0 : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) := by
    simpa [wt_zero] using wtInt_cast (k := k) (j := 0) (by omega)
  have hwt0_pos : (0 : ℝ) < (wtInt k 0 : ℝ) := by rw [hwt0]; positivity
  rw [div_le_iff₀ hwt0_pos]
  have hov0 : ov μ k 1 (toWord c) (toWord a) = 0 :=
    ov_zero μ (fun h => by rw [(overlapBool_eq_true_iff c a 1).2 h] at hno; exact Bool.noConfusion hno)
  set S1 := ∑ j ∈ Finset.Ico 1 k, wtInt k j * ovCount a a j
  set S2 := ∑ j ∈ Finset.Ico 2 k, wtInt k j * (2 * j).choose j
  have hsum : (∑ j ∈ Finset.Ico 1 k,
      (k ! : ℝ) * (law μ).real (near (hit k (up (toWord a)) (up (toWord c))) (typ k (up (toWord a))) j)) ≤
      ((S1 : ℝ) + (S2 : ℝ)) / (wtInt k 0 : ℝ) := by
    have hsplit : ∑ j ∈ Finset.Ico 1 k,
        (k ! : ℝ) * (law μ).real (near (hit k (up (toWord a)) (up (toWord c))) (typ k (up (toWord a))) j) ≤
        (∑ j ∈ Finset.Ico 1 k, ov μ k j (toWord a) (toWord a)) +
        (∑ j ∈ Finset.Ico 1 k, ov μ k j (toWord c) (toWord a)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => near_le μ
    have h1 : ∑ j ∈ Finset.Ico 1 k, ov μ k j (toWord a) (toWord a) ≤ (S1 : ℝ) / (wtInt k 0 : ℝ) := by
      simp only [S1, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Ico.1 hj
      have hle := ov_le_ovCount μ (by omega : j ≤ k) a a
      have hw := wtInt_cast (k := k) (j := j) (by omega)
      rw [← hwt0] at hw
      push_cast; rw [hw]
      have : (wtInt k 0 : ℝ) * wt k j * (ovCount a a j : ℝ) / (wtInt k 0 : ℝ) = (ovCount a a j : ℝ) * wt k j := by
        field_simp
      linarith
    have h2 : ∑ j ∈ Finset.Ico 1 k, ov μ k j (toWord c) (toWord a) ≤ (S2 : ℝ) / (wtInt k 0 : ℝ) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k), hov0, zero_add]
      simp only [S2, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Ico.1 hj
      have hle := ov_le μ (k := k) (s := j) (u := toWord c) (v := toWord a) (by omega)
      have hw := wtInt_cast (k := k) (j := j) (by omega)
      rw [← hwt0] at hw
      push_cast; rw [hw]
      have : (wtInt k 0 : ℝ) * wt k j * ((2 * j).choose j : ℝ) / (wtInt k 0 : ℝ) = ((2 * j).choose j : ℝ) * wt k j := by
        field_simp
      linarith
    rw [add_div]
    linarith
  have hscore_nn : 0 ≤ score μ k (up (toWord a)) (up (toWord c)) (up (toWord a)) := by
    unfold score; positivity
  unfold nonpreLoInt
  change ((wtInt k 0 - S1 - S2 : ℕ) : ℝ) ≤ _
  have hsub_le : ((wtInt k 0 - S1 - S2 : ℕ) : ℝ) ≤ (wtInt k 0 : ℝ) *
      (1 - ((S1 : ℝ) + (S2 : ℝ)) / (wtInt k 0 : ℝ)) ∨ (wtInt k 0 - S1 - S2 : ℕ) = 0 := by
    by_cases h : S1 + S2 ≤ wtInt k 0
    · left
      rw [Nat.sub_sub, Nat.cast_sub h, Nat.cast_add]
      have : (wtInt k 0 : ℝ) * (1 - ((S1 : ℝ) + (S2 : ℝ)) / (wtInt k 0 : ℝ)) =
          (wtInt k 0 : ℝ) - ((S1 : ℝ) + (S2 : ℝ)) := by field_simp
      rw [this]
    · right; omega
  rcases hsub_le with h | h
  · have h2 : 1 - ((S1 : ℝ) + (S2 : ℝ)) / (wtInt k 0 : ℝ) ≤
        score μ k (up (toWord a)) (up (toWord c)) (up (toWord a)) := by
      linarith [hlo, hsum]
    have := mul_le_mul_of_nonneg_left h2 hwt0_pos.le
    linarith
  · rw [h, Nat.cast_zero]
    exact mul_nonneg hscore_nn hwt0_pos.le

end Races
