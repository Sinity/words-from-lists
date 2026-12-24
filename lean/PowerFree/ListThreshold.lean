module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import PowerFree.ListGrowth

@[expose] public section

/-!
# Sums and words for the threshold of lists

* `sum_floor_le`: the sum in the condition for growth, for a rational exponent `1 + a/t`.
* `no_word`: there is no infinite word over `q` letters in which all exponents are below
  `q / (q-1)`. Any `q` consecutive letters would be different, so the word would have period `q`.
-/

namespace PowerFree

open Finset

theorem sum_floor_le {a t : ℕ} (ht : 1 ≤ t) {x : ℝ} (h0 : 0 ≤ x) (h1 : x^a < 1) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 ≤ p) :
    ∑ p ∈ s, x^(a*p/t) ≤ (∑ r ∈ range t, x^(a*r/t)) * (1/(1 - x^a)) - 1 := by
  have hr : ∀ M, ∑ p ∈ range (t*M), x^(a*p/t) =
      (∑ r ∈ range t, x^(a*r/t)) * ∑ j ∈ range M, (x^a)^j := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [show a*(t*M+i) = a*i + t*(a*M) by ring, Nat.add_mul_div_left _ _ (by omega), pow_add,
        pow_mul]
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  have h2 : insert 0 s ⊆ range (t*(M+1)) := by
    intro p hp
    rw [mem_range]
    have h3 := Nat.le_mul_of_pos_left (M+1) ht
    rcases mem_insert.mp hp with rfl | hp
    · omega
    · have := mem_range.mp (hM hp)
      omega
  have h3 := (sum_le_sum_of_subset_of_nonneg h2 fun p _ _ => pow_nonneg h0 (a*p/t)).trans
    (hr (M+1)).le
  rw [sum_insert fun h => absurd (hs 0 h) (by omega), Nat.mul_zero, Nat.zero_div, pow_zero] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (LargeLists.geom_le (pow_nonneg h0 a) h1 _)
    (sum_nonneg fun r _ => pow_nonneg h0 _))
  linarith

theorem no_word {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : β ≤ 1 + 1/(q-1)) {w : ℕ → ℕ} {A : Finset ℕ}
    (hA : #A = q) (hw : ∀ i, w i ∈ A)
    (h : ∀ n, ∀ v, v <:+: (List.range n).map w → ∀ p, 0 < p →
      (∀ i, i + p < v.length → v[i]? = v[i+p]?) → (v.length : ℝ) < β * p) : False := by
  have hq1 : (0:ℝ) < (q:ℝ) - 1 := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have e : (1:ℝ) + 1/(q-1) = q/(q-1) := by field_simp; ring
  -- A factor of length `m` and period `p` from position `i` on.
  have key : ∀ i m p, 0 < p → (∀ k, k + p < m → w (i+k) = w (i+k+p)) → m * (q-1) < q * p := by
    intro i m p hp hk
    have h2 := h (i+m) (((List.range (i+m)).map w).drop i) (List.drop_suffix _ _).isInfix p hp ?_
    · rw [List.length_drop, List.length_map, List.length_range, Nat.add_sub_cancel_left] at h2
      have h3 := h2.trans_le (mul_le_mul_of_nonneg_right hβ p.cast_nonneg)
      rw [e, div_mul_eq_mul_div, lt_div_iff₀ hq1] at h3
      have h4 : ((m * (q-1) : ℕ) : ℝ) < ((q * p : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
        exact h3
      exact_mod_cast h4
    · intro k hk'
      rw [List.length_drop, List.length_map, List.length_range, Nat.add_sub_cancel_left] at hk'
      rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_map, List.getElem?_map,
        List.getElem?_range (by omega), List.getElem?_range (by omega), Option.map_some,
        Option.map_some, hk k hk', Nat.add_assoc i k p]
  -- Equal letters have distance at least `q`.
  have far : ∀ i p, 0 < p → w i = w (i+p) → q ≤ p := by
    intro i p hp hi
    have h2 := key i (p+1) p hp fun k hk => by
      obtain rfl : k = 0 := by omega
      exact hi
    by_contra hlt
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ q)
    rw [Nat.add_sub_cancel_left] at h2
    nlinarith
  have per : ∀ i, w i = w (i+q) := by
    intro i
    obtain ⟨k, hk, l, hl, hne, hkl⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Icc i (i+q)) (t := A) (f := w) (by rw [hA, Nat.card_Icc]; omega) fun k _ => hw k
    rw [mem_Icc] at hk hl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := far k (l-k) (by omega) (by rw [Nat.add_sub_cancel' hlt.le]; exact hkl)
      obtain rfl : k = i := by omega
      rwa [show k + q = l by omega]
    · have := far l (k-l) (by omega) (by rw [Nat.add_sub_cancel' hlt.le]; exact hkl.symm)
      obtain rfl : l = i := by omega
      rw [show l + q = k by omega]
      exact hkl.symm
  have h2 := key 0 (q+2) q (by omega) fun k _ => per (0+k)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ q)
  rw [Nat.add_sub_cancel_left] at h2
  nlinarith

end PowerFree
