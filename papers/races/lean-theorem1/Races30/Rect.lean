import Races30.Insert

/-! Overlap bounds when the undetermined pairs lie in one or two rectangles. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap)

variable {k s : ℕ} {u v : ℕ → ℤ} {a b : ℕ → ℤ}

lemma lap_below {p q c : ℕ} (hs : s ≤ k) (hp : p < s) (hq : k ≤ q) (hq' : q < k + s) (c1 : s ≤ c) (c2 : c < k)
    (h1 : u p < u c) (h2 : v (c - s) < v (q - s)) : ∀ x ∈ lap k s (up u) (up v), x p < x q := fun x hx =>
  ((hx.1 p (by omega) c c2).mpr (by simpa [up] using h1)).trans
    ((lap_right hx c1 (by omega) (by omega) hq').mpr (by simpa [up] using h2))

lemma lap_above {p q c : ℕ} (hs : s ≤ k) (hp : p < s) (hq : k ≤ q) (hq' : q < k + s) (c1 : s ≤ c) (c2 : c < k)
    (h1 : u c < u p) (h2 : v (q - s) < v (c - s)) : ∀ x ∈ lap k s (up u) (up v), x q < x p := fun x hx =>
  ((lap_right hx (by omega) hq' c1 (by omega)).mpr (by simpa [up] using h2)).trans
    ((hx.1 c c2 p (by omega)).mpr (by simpa [up] using h1))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- Two rectangles for a subset `E` of an overlap. -/
theorem sub_choose2 (hs : s ≤ k) {E : Set (ℕ → ℝ)} (sub : E ⊆ lap k s (up u) (up v)) (X₁ Y₁ X₂ Y₂ : Finset ℕ)
    (hX₁ : ∀ p ∈ X₁, p < s) (hY₁ : ∀ q ∈ Y₁, k ≤ q ∧ q < k + s)
    (hX₂ : ∀ p ∈ X₂, p < s) (hY₂ : ∀ q ∈ Y₂, k ≤ q ∧ q < k + s)
    (det : ∀ p < s, ∀ q, k ≤ q → q < k + s → (p ∈ X₁ ∧ q ∈ Y₁) ∨ (p ∈ X₂ ∧ q ∈ Y₂) ∨
      (∀ x ∈ E, x p < x q) ∨ (∀ x ∈ E, x q < x p)) :
    k ! * (law μ).real E ≤
      ((X₁.card + Y₁.card).choose X₁.card * (X₂.card + Y₂.card).choose X₂.card : ℕ) * wt k s := by
  have same : ∀ x ∈ E, ∀ y ∈ E, (∀ i < s, ∀ j < s, (x i < x j ↔ y i < y j)) ∧
      (∀ i, k ≤ i → i < k + s → ∀ j, k ≤ j → j < k + s → (x i < x j ↔ y i < y j)) := by
    intro x hx y hy
    have hx := sub hx; have hy := sub hy
    refine ⟨fun i hi j hj => (hx.1 i (by omega) j (by omega)).trans (hy.1 i (by omega) j (by omega)).symm,
      fun i h1 h2 j h3 h4 => ?_⟩
    rw [lap_right hx (by omega) h2 (by omega) h4, lap_right hy (by omega) h2 (by omega) h4]
  have main := prob_le_mul μ (n := k + s) E X₁ Y₁ X₂ Y₂
    (by intro i hi
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp hi with h | h
        · have := hX₁ i h; omega
        · exact (hY₁ i h).2)
    (by intro i hi
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp hi with h | h
        · have := hX₂ i h; omega
        · exact (hY₂ i h).2)
    (Finset.disjoint_left.mpr fun i h1 h2 => by have := hX₁ i h1; have := hY₁ i h2; omega)
    (Finset.disjoint_left.mpr fun i h1 h2 => by have := hX₂ i h1; have := hY₂ i h2; omega)
    (fun x hx y hy _ _ i hi j hj n1 n2 n3 n4 => by
      by_cases c : i < k ∧ j < k
      · exact ((sub hx).1 i c.1 j c.2).trans ((sub hy).1 i c.1 j c.2).symm
      by_cases c' : s ≤ i ∧ s ≤ j
      · rw [lap_right (sub hx) c'.1 hi c'.2 hj, lap_right (sub hy) c'.1 hi c'.2 hj]
      by_cases is : i < s
      · rcases det i is j (by omega) hj with h | h | h | h
        · exact absurd h n1
        · exact absurd h n3
        · simp only [h x hx, h y hy]
        · simp only [(h x hx).le.not_gt, (h y hy).le.not_gt]
      · rcases det j (by omega) i (by omega) hi with h | h | h | h
        · exact absurd h.symm n2
        · exact absurd h.symm n4
        · simp only [(h x hx).le.not_gt, (h y hy).le.not_gt]
        · simp only [h x hx, h y hy])
    (fun x hx y hy _ _ => ⟨fun i hi j hj => (same x hx y hy).1 i (hX₁ i hi) j (hX₁ j hj),
      fun i hi j hj => (same x hx y hy).2 i (hY₁ i hi).1 (hY₁ i hi).2 j (hY₁ j hj).1 (hY₁ j hj).2⟩)
    (fun x hx y hy _ _ => ⟨fun i hi j hj => (same x hx y hy).1 i (hX₂ i hi) j (hX₂ j hj),
      fun i hi j hj => (same x hx y hy).2 i (hY₂ i hi).1 (hY₂ i hi).2 j (hY₂ j hj).1 (hY₂ j hj).2⟩)
  unfold wt
  calc _ ≤ (k ! : ℝ) * (((X₁.card + Y₁.card).choose X₁.card * (X₂.card + Y₂.card).choose X₂.card : ℕ) /
        (k + s)!) := by gcongr
    _ = _ := by ring

theorem sub_choose (hs : s ≤ k) {E : Set (ℕ → ℝ)} (sub : E ⊆ lap k s (up u) (up v)) (X Y : Finset ℕ)
    (hX : ∀ p ∈ X, p < s) (hY : ∀ q ∈ Y, k ≤ q ∧ q < k + s)
    (det : ∀ p < s, ∀ q, k ≤ q → q < k + s → (p ∈ X ∧ q ∈ Y) ∨
      (∀ x ∈ E, x p < x q) ∨ (∀ x ∈ E, x q < x p)) :
    k ! * (law μ).real E ≤ ((X.card + Y.card).choose X.card : ℕ) * wt k s := by
  have := sub_choose2 μ hs sub X Y ∅ ∅ hX hY (by simp) (by simp) (fun p hp q h1 h2 => by
    rcases det p hp q h1 h2 with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h)))
  simpa using this

/-- The proposed reply loses only through its last two shifts. -/
lemma loss_tail (hk : 7 ≤ k) (z1 : ∀ j, 0 < j → j + 2 < k → ¬ overlap a b k j)
    (z2 : ∀ j, 0 < j → j + 1 < k → ¬ overlap b b k j) :
    1 - (hw k (k - 2) + 2 * hw k (k - 1)) ≤ 1 - ∑ j ∈ Finset.Ico 1 k,
      (k ! : ℝ) * (law μ).real (near (hit k (up a) (up b)) (typ k (up b)) j) := by
  have nl : ∀ j, (k ! : ℝ) * (law μ).real (near (hit k (up a) (up b)) (typ k (up b)) j) ≤ ov μ k j a b + ov μ k j b b :=
    fun j => near_le μ
  have h0 : ∑ j ∈ Finset.Ico 1 (k - 2),
      (k ! : ℝ) * (law μ).real (near (hit k (up a) (up b)) (typ k (up b)) j) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => (nl j).trans ?_
    have := Finset.mem_Ico.mp hj
    rw [ov_zero μ (z1 j (by omega) (by omega)), ov_zero μ (z2 j (by omega) (by omega)), add_zero]
  have e : Finset.Ico 1 k = Finset.Ico 1 (k - 2 + 1 + 1) := by congr 1; omega
  rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
  have h1 := nl (k - 2)
  rw [ov_zero μ (z2 (k - 2) (by omega) (by omega))] at h1
  have h2 := nl (k - 2 + 1)
  rw [show k - 2 + 1 = k - 1 by omega] at h2 ⊢
  have b1 : ov μ k (k - 2) a b ≤ hw k (k - 2) := ov_le μ (by omega)
  have b2 : ov μ k (k - 1) a b ≤ hw k (k - 1) := ov_le μ (by omega)
  have b3 : ov μ k (k - 1) b b ≤ hw k (k - 1) := ov_le μ (by omega)
  linarith

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma hw_anti {m j : ℕ} (hm : m ≤ j) (h3 : 3 ≤ k + m) : hw k j ≤ hw k m := by
  induction j, hm using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    have := hw_ratio (k := k) (j := j) (m := m) hj (r := 1) (by
      have : (3 : ℝ) ≤ k + m := by exact_mod_cast h3
      linarith)
    linarith

end Races
