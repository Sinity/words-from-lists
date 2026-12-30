import Races30.Overlap
import Races30.Starts

/-! Patterns as integer words, and the normalized overlap numbers `N_s w_s`. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- An integer word as a stream. -/
def up (u : ℕ → ℤ) : ℕ → ℝ := fun i => u i

/-- The first `k` entries of `u` are the ranks `0, …, k-1` in some order. -/
structure Ranks (k : ℕ) (u : ℕ → ℤ) : Prop where
  nonneg : ∀ i < k, 0 ≤ u i
  lt : ∀ i < k, u i < k
  inj : ∀ i < k, ∀ j < k, u i = u j → i = j

variable {k s : ℕ} {u v a b c : ℕ → ℤ}

lemma Ranks.injOn (h : Ranks k u) : InjOn (up u) (Iio k) := fun i hi j hj e =>
  h.inj i hi j hj (by simpa [up] using e)

lemma Ranks.surj (h : Ranks k u) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < k) : ∃ i < k, u i = r := by
  classical
  have im : (Finset.range k).image u = Finset.Ico (0 : ℤ) k := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨h.nonneg i this, h.lt i this⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range, Int.card_Ico]
      · simp
      · intro i hi j hj e
        exact h.inj i (by simpa using hi) j (by simpa using hj) e
  have : r ∈ (Finset.range k).image u := by rw [im]; exact Finset.mem_Ico.mpr ⟨h0, h1⟩
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp this
  exact ⟨i, Finset.mem_range.mp hi, e⟩

lemma Ranks.rk (h : Ranks k u) {i : ℕ} (hi : i < k) : (Races.rk (Finset.range k) (up u) i : ℤ) = u i := by
  classical
  have e : ((Finset.range k).filter fun j => up u j < up u i).image u = Finset.Ico (0 : ℤ) (u i) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, up, Int.cast_lt]
    constructor
    · rintro ⟨j, ⟨hj, l⟩, rfl⟩; exact ⟨h.nonneg j hj, l⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨j, hj, rfl⟩ := h.surj h0 (h1.trans (h.lt i hi))
      exact ⟨j, ⟨hj, h1⟩, rfl⟩
  have c := congrArg Finset.card e
  rw [Finset.card_image_of_injOn, Int.card_Ico] at c
  · unfold Races.rk
    have := h.nonneg i hi
    rw [show (Finset.range k).filter (fun j => up u j < up u i) = _ from rfl]
    omega
  · intro p hp q hq e
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hp hq
    exact h.inj p hp.1 q hq.1 e

/-- Two words of ranks in the same order are equal. -/
lemma Ranks.eq_of_same (hu : Ranks k u) (hv : Ranks k v) (h : Same k (up u) (up v)) : ∀ i < k, u i = v i := by
  intro i hi
  rw [← hu.rk hi, ← hv.rk hi]
  congr 1
  classical
  unfold Races.rk
  congr 1
  exact Finset.filter_congr fun j hj => h j (Finset.mem_range.mp hj) i hi

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Given that a window forms `v`, the window `s` places earlier forms `u` with this probability. -/
noncomputable def ov (k s : ℕ) (u v : ℕ → ℤ) : ℝ := k ! * (law μ).real (lap k s (up u) (up v))

/-- The weight `w_s = k! / (k+s)!`. -/
noncomputable def wt (k s : ℕ) : ℝ := k ! / (k + s)!

lemma wt_pos (k s : ℕ) : 0 < wt k s := by unfold wt; positivity
lemma wt_zero (k : ℕ) : wt k 0 = 1 := by unfold wt; simp [Nat.factorial_ne_zero]
lemma wt_succ (k s : ℕ) : wt k s = wt k (s + 1) * (k + s + 1) := by
  unfold wt
  rw [← add_assoc, Nat.factorial_succ]
  have : ((k + s)! : ℝ) ≠ 0 := by positivity
  have : ((k : ℝ) + s + 1) ≠ 0 := by positivity
  push_cast; field_simp

lemma ov_nonneg : 0 ≤ ov μ k s u v := by unfold ov; positivity

/-- The shared entries have the same order in both windows. -/
lemma overlap_of_nonempty (h : (lap k s (up u) (up v)).Nonempty) : Penney.overlap u v k s := by
  intro i j hi hj
  simpa [up] using lap_shared h hi hj

lemma ov_zero (h : ¬ Penney.overlap u v k s) : ov μ k s u v = 0 := by
  rw [ov, lap_empty μ fun ne => h (overlap_of_nonempty ne), mul_zero]

lemma ov_le_of {N : ℕ} (h : (law μ).real (lap k s (up u) (up v)) ≤ (N : ℝ) / (k + s)!) :
    ov μ k s u v ≤ N * wt k s := by
  unfold ov wt
  calc _ ≤ (k ! : ℝ) * (N / (k + s)!) := by gcongr
    _ = _ := by ring

/-- What is lost to nearest hits at distance `s` is at most the sum of the two overlaps. -/
lemma near_le : k ! * (law μ).real (near (hit k (up a) (up b)) (typ k (up v)) s) ≤ ov μ k s a v + ov μ k s b v := by
  unfold ov
  rw [← mul_add]
  gcongr
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro x ⟨h, -, hv⟩
  exact h.imp (⟨·, hv⟩) (⟨·, hv⟩)

variable [NullSingletonClass μ]

lemma ov_le (hs : s ≤ k) : ov μ k s u v ≤ ((2 * s).choose s : ℕ) * wt k s := ov_le_of μ (lap_le μ hs)

lemma ov_half (hs : s ≤ k) (hu : Ranks k u) (hv : Ranks k v)
    (diff : ∃ i < s, ∀ j, k - s ≤ j → j < k → u i ≠ v j) :
    2 * ov μ k s u v ≤ ((2 * s).choose s : ℕ) * wt k s := by
  obtain ⟨i, hi, h⟩ := diff
  have := lap_half μ hs hu.injOn hv.injOn ⟨i, hi, fun j h1 h2 e => h j h1 h2 (by
    rw [← hu.rk (by omega : i < k), ← hv.rk h2, e])⟩
  unfold ov wt
  calc _ = (k ! : ℝ) * (2 * (law μ).real (lap k s (up u) (up v))) := by ring
    _ ≤ (k ! : ℝ) * (((2 * s).choose s : ℕ) / (k + s)!) := by gcongr
    _ = _ := by ring

end Races
