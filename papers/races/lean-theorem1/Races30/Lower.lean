import Races30.Words

/-! Lower bounds for direct overlaps from explicit orders, symmetry of the budgets, and geometric tails. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races

/-- The window of `f` that starts at `t` has the order of `v`. -/
def At (k : ℕ) (f v : ℕ → ℤ) (t : ℕ) : Prop := ∀ p < k, ∀ q < k, (f (t + p) < f (t + q) ↔ v p < v q)

variable {k s : ℕ} {a b v : ℕ → ℤ}

lemma shift_typ_iff {x : ℕ → ℝ} {f : ℕ → ℤ} {n t : ℕ} (h : Same n x (up f)) (ht : t + k ≤ n) :
    shift t x ∈ typ k (up v) ↔ At k f v t := by
  have e : ∀ p < k, ∀ q < k, (x (t + p) < x (t + q) ↔ f (t + p) < f (t + q)) := by
    intro p hp q hq
    simpa [up] using h (t + p) (by omega) (t + q) (by omega)
  constructor
  · intro g p hp q hq
    rw [← e p hp q hq]; simpa [up, shift] using g p hp q hq
  · intro g p hp q hq
    simpa [up, shift, e p hp q hq] using g p hp q hq

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- Different explicit orders give a lower bound for a direct overlap. -/
theorem le_near {c : ℕ} (f : Fin c → ℕ → ℤ)
    (inj : ∀ i, ∀ p < k + s, ∀ q < k + s, f i p = f i q → p = q)
    (h0 : ∀ i, At k (f i) a 0 ∨ At k (f i) b 0)
    (mid : ∀ i t, 0 < t → t < s → ¬ At k (f i) a t ∧ ¬ At k (f i) b t)
    (hv : ∀ i, At k (f i) v s)
    (ne : ∀ i j, i < j → ∃ p < k + s, ∃ q < k + s, f i p < f i q ∧ ¬ f j p < f j q) :
    c * wt k s ≤ k ! * (law μ).real (near (hit k (up a) (up b)) (typ k (up v)) s) := by
  have := le_prob μ (n := k + s) (near (hit k (up a) (up b)) (typ k (up v)) s) (fun i => up (f i))
    (fun i p hp q hq e => inj i p hp q hq (by simpa [up] using e))
    (fun i x hx => by
      have w : ∀ t, t + k ≤ k + s → ∀ v, (shift t x ∈ typ k (up v) ↔ At k (f i) v t) :=
        fun t ht v => shift_typ_iff hx ht
      have z : shift 0 x = x := by funext i; simp [shift]
      refine ⟨?_, fun t t0 ts h => ?_, (w s (by omega) v).mpr (hv i)⟩
      · exact (h0 i).imp (fun h => z ▸ (w 0 (by omega) a).mpr h) (fun h => z ▸ (w 0 (by omega) b).mpr h)
      · rcases h with h | h
        · exact (mid i t t0 ts).1 ((w t (by omega) a).mp h)
        · exact (mid i t t0 ts).2 ((w t (by omega) b).mp h))
    (fun i j l h => by
      obtain ⟨p, hp, q, hq, h1, h2⟩ := ne i j l
      exact h2 (by simpa [up] using (h p hp q hq).mp (by simpa [up] using h1)))
  calc (c : ℝ) * wt k s = k ! * (c / (k + s)!) := by unfold wt; ring
    _ ≤ _ := by gcongr

/-- A geometric tail. -/
lemma geom_tail (t : ℕ → ℝ) (r : ℝ) (m : ℕ) (h0 : ∀ j, 0 ≤ t j) (h : ∀ j, m ≤ j → t (j + 1) ≤ r * t j)
    (hr : r ≤ 1) (K : ℕ) : (1 - r) * ∑ j ∈ Finset.Ico m K, t j ≤ t m := by
  by_cases hK : m ≤ K
  · have : (1 - r) * ∑ j ∈ Finset.Ico m K, t j + t K ≤ t m := by
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [Finset.sum_Ico_succ_top hK, mul_add]
        have := h K hK
        linarith
    linarith [h0 K]
  · rw [Finset.Ico_eq_empty (by omega)]; simpa using h0 m

/-- `H_j w_j`. -/
noncomputable def hw (k j : ℕ) : ℝ := ((2 * j).choose j : ℕ) * wt k j

lemma hw_nonneg (k j : ℕ) : 0 ≤ hw k j := mul_nonneg (by positivity) (wt_pos k j).le

lemma hw_succ (k j : ℕ) : hw k (j + 1) * (k + j + 1) ≤ 4 * hw k j := by
  have c : ((2 * (j + 1)).choose (j + 1) : ℝ) ≤ 4 * ((2 * j).choose j : ℕ) := by
    have h := Nat.succ_mul_centralBinom_succ j
    simp only [Nat.centralBinom] at h
    have : (j + 1) * (2 * (j + 1)).choose (j + 1) ≤ (j + 1) * (4 * (2 * j).choose j) := by
      rw [h]; nlinarith [Nat.zero_le ((2 * j).choose j)]
    exact_mod_cast Nat.le_of_mul_le_mul_left this (by omega)
  unfold hw
  rw [wt_succ k j]
  have w := wt_pos k (j + 1)
  have : (0 : ℝ) < k + j + 1 := by positivity
  calc _ = ((2 * (j + 1)).choose (j + 1) : ℝ) * (wt k (j + 1) * (k + j + 1)) := by ring
    _ ≤ 4 * ((2 * j).choose j : ℕ) * (wt k (j + 1) * (k + j + 1)) := by gcongr
    _ = _ := by ring

lemma hw_ratio {k j m : ℕ} (hm : m ≤ j) {r : ℝ} (hr : 4 ≤ r * (k + m + 1)) : hw k (j + 1) ≤ r * hw k j := by
  have h := hw_succ k j
  have p : (0 : ℝ) < k + j + 1 := by positivity
  have n := hw_nonneg k j
  have mj : (m : ℝ) ≤ j := by exact_mod_cast hm
  have r0 : 0 ≤ r := by
    by_contra c
    have : r * ((k : ℝ) + m + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp c).le (by positivity)
    linarith
  have : 4 ≤ r * (k + j + 1) := by nlinarith
  refine le_of_mul_le_mul_right (h.trans ?_) p
  nlinarith

end Races
