import Tangrams.Basic

/-! # The number of tangrams of given length and cut number (Lemma 4) -/

namespace Tangrams
open List
variable {α : Type*}

/-- All ways to divide a word into `p` nonempty pieces. -/
def splits : List α → ℕ → List (List (List α))
  | [], 0 => [[]]
  | _ :: _, 0 => []
  | Z, p + 1 => (range Z.length).flatMap fun j => (splits (Z.drop (j + 1)) p).map (Z.take (j + 1) :: ·)

theorem splits_succ (Z : List α) (p : ℕ) : splits Z (p + 1) =
    (range Z.length).flatMap fun j => (splits (Z.drop (j + 1)) p).map (Z.take (j + 1) :: ·) := by
  cases Z <;> rfl

theorem mem_splits : ∀ qs : List (List α), [] ∉ qs → qs ∈ splits qs.flatten qs.length
  | [], _ => by simp [splits]
  | z :: qs, h => by
    rw [mem_cons, not_or] at h
    have hz : 0 < z.length := length_pos_iff.mpr (Ne.symm h.1)
    rw [length_cons, splits_succ, mem_flatMap]
    refine ⟨z.length - 1, ?_, ?_⟩
    · rw [mem_range, flatten_cons, length_append]; omega
    · rw [Nat.sub_add_cancel hz, flatten_cons, drop_left, take_left]
      exact mem_map.mpr ⟨qs, mem_splits qs h.2, rfl⟩

theorem length_of_mem_splits {p : ℕ} : ∀ {Z : List α} {qs : List (List α)}, qs ∈ splits Z p → qs.length = p := by
  induction p with
  | zero =>
    intro Z qs h
    cases Z <;> simp_all [splits]
  | succ p ih =>
    intro Z qs h
    rw [splits_succ, mem_flatMap] at h
    obtain ⟨j, _, h⟩ := h
    obtain ⟨y, hy, rfl⟩ := mem_map.mp h
    rw [length_cons, ih hy]

theorem sum_choose (n p : ℕ) : ∑ i ∈ Finset.range n, i.choose p = n.choose (p + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem length_splits (p : ℕ) : ∀ Z : List α, (splits Z p).length ≤ Z.length.choose p := by
  induction p with
  | zero => intro Z; cases Z <;> simp [splits]
  | succ p ih =>
    intro Z
    rw [splits_succ, length_flatMap, ← sum_choose, ← Finset.sum_range_reflect]
    have : ((range Z.length).map fun j =>
        ((splits (Z.drop (j + 1)) p).map (Z.take (j + 1) :: ·)).length).sum =
        ∑ j ∈ Finset.range Z.length, (splits (Z.drop (j + 1)) p).length := by
      rw [Finset.sum_range]
      simp [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, Function.comp_def]
    rw [this]
    refine Finset.sum_le_sum fun j hj => (ih _).trans (le_of_eq ?_)
    rw [length_drop]
    congr 1
    have := Finset.mem_range.mp hj
    omega

/-- The words that arise if `Z` is cut into `p` pieces and these are put into another order. -/
def shuffled (Z : List α) (p : ℕ) : List (List α) :=
  (splits Z p).flatMap fun qs => qs.permutations.map flatten

theorem length_shuffled (Z : List α) (p : ℕ) : (shuffled Z p).length ≤ Z.length ^ p := by
  have h1 : (shuffled Z p).length = (splits Z p).length * p.factorial := by
    rw [shuffled, length_flatMap]
    have : (splits Z p).map (fun qs => (qs.permutations.map flatten).length) =
        (splits Z p).map fun _ => p.factorial :=
      map_congr_left fun qs hq => by
        rw [length_map, length_permutations, length_of_mem_splits hq]
    rw [this, map_const', sum_replicate, smul_eq_mul]
  rw [h1]
  refine (Nat.mul_le_mul_right _ (length_splits p Z)).trans ?_
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

theorem mem_shuffled {ps qs : List (List α)} (h : ps.Perm qs) (hn : [] ∉ ps) :
    ps.flatten ∈ shuffled qs.flatten qs.length := by
  rw [shuffled, mem_flatMap]
  exact ⟨qs, mem_splits qs (by rwa [← h.mem_iff]), mem_map.mpr ⟨ps, mem_permutations.mpr h, rfl⟩⟩

section
variable [Fintype α] [DecidableEq α]

/-- A finite set that contains all tangrams of length `m` and cut number at most `k`. -/
def tang (α : Type*) [Fintype α] [DecidableEq α] (m k : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin (m / 2) → α)).biUnion fun X =>
    (Finset.range (k + 2)).biUnion fun p => (shuffled (ofFn X ++ ofFn X) p).toFinset

omit [Fintype α] [DecidableEq α] in
theorem Cut.two_mul {w : List α} {k : ℕ} (h : Cut w k) :
    ∃ X : List α, ∃ p, p < k + 2 ∧ w.length = 2 * X.length ∧ w ∈ shuffled (X ++ X) p := by
  obtain ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨u.flatten, ps.length, by omega, ?_, ?_⟩
  · rw [← h1, h4.flatten.length_eq, flatten_append, ← h5, length_append]; ring
  · have := mem_shuffled h4 h2
    rwa [h1, flatten_append, ← h5, ← h4.length_eq] at this

theorem mem_tang {w : List α} {k : ℕ} (h : Cut w k) : w ∈ tang α w.length k := by
  obtain ⟨X, p, h1, h2, h3⟩ := h.two_mul
  have hm : w.length / 2 = X.length := by omega
  have : ∃ Y : Fin (w.length / 2) → α, ofFn Y = X := by
    rw [hm]; exact ⟨X.get, ofFn_get X⟩
  obtain ⟨Y, rfl⟩ := this
  simp only [tang, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, mem_toFinset]
  exact ⟨Y, p, h1, h3⟩

/-- **Lemma 4.** -/
theorem card_tang {m n : ℕ} (k : ℕ) (hm : m ≤ n) (hn : 2 ≤ n) :
    (tang α m k).card ≤ n ^ (k + 2) * Fintype.card α ^ (m / 2) := by
  refine Finset.card_biUnion_le.trans ?_
  have : ∀ X ∈ (Finset.univ : Finset (Fin (m / 2) → α)),
      ((Finset.range (k + 2)).biUnion fun p => (shuffled (ofFn X ++ ofFn X) p).toFinset).card ≤ n ^ (k + 2) := by
    intro X _
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ p ∈ Finset.range (k + 2), (shuffled (ofFn X ++ ofFn X) p).toFinset.card
        ≤ ∑ p ∈ Finset.range (k + 2), n ^ p := by
          refine Finset.sum_le_sum fun p _ => (toFinset_card_le _).trans ((length_shuffled _ _).trans ?_)
          refine Nat.pow_le_pow_left ?_ _
          rw [length_append, length_ofFn]; omega
      _ ≤ n ^ (k + 2) := (Nat.geomSum_lt hn fun p hp => Finset.mem_range.mp hp).le
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  rw [smul_eq_mul, mul_comm]
  simp

end

end Tangrams
