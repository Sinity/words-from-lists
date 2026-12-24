module

public import PowerFree.Basic

@[expose] public section

/-!
# Two periods never forbid the same letter

If `c` is positive and strictly increasing and `u` is good, then no letter `y` completes forbidden
powers of two different periods at the end of `u y` (Lemma 19 of the paper).
-/

namespace PowerFree

variable {α : Type} {c : ℕ → ℕ}

/-- For two periods `p < p'`, either the matches at distance `p' - p` form a power that ends `p`
places earlier, or a copy of the whole shorter power stands `p'` places earlier. -/
theorem not_two_powers (h1 : 1 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p < c (p+1)) {u : List α} {y : α}
    (hu : Good c u) {s s' p p' : ℕ} (h : Power c (u ++ [y]) s p) (h' : Power c (u ++ [y]) s' p')
    (he : s + p + c p = u.length + 1) (he' : s' + p' + c p' = u.length + 1) : ¬ p < p' := by
  intro hlt
  obtain ⟨hp, -, hm⟩ := h
  obtain ⟨-, -, hm'⟩ := h'
  have add_le : ∀ a i, 1 ≤ a → c a + i ≤ c (a+i) := by
    intro a i ha
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have := hc (a+i) (by omega)
      rw [← Nat.add_assoc a i 1]
      omega
  have hpos : 1 ≤ c p := by
    have := add_le 1 (p-1) le_rfl
    rw [Nat.add_sub_cancel' hp] at this
    omega
  have hcc : c p + (p'-p) ≤ c p' := by
    have := add_le p (p'-p) hp
    rwa [Nat.add_sub_cancel' hlt.le] at this
  have hget : ∀ i < u.length, u[i]? = (u ++ [y])[i]? := fun i hi =>
    (List.getElem?_append_left hi).symm
  rcases Nat.lt_or_ge p (p'-p) with hd | hd
  · -- The shorter power stands `p'` places earlier.
    refine hu (s-p') p ⟨hp, by omega, fun i hi => ?_⟩
    rw [hget _ (by omega), hget _ (by omega)]
    have a1 := hm' (s-p'+i-s') (by omega)
    have a2 := hm' (s-p'+p+i-s') (by omega)
    rw [show s' + (s-p'+i-s') = s-p'+i by omega,
      show s' + p' + (s-p'+i-s') = s+i by omega] at a1
    rw [show s' + (s-p'+p+i-s') = s-p'+p+i by omega,
      show s' + p' + (s-p'+p+i-s') = s+p+i by omega] at a2
    rw [a1, a2]
    exact hm i hi
  · -- The matches at distance `p' - p`.
    have hcd : c (p'-p) ≤ c p := by
      have := add_le (p'-p) (p-(p'-p)) (by omega)
      rw [Nat.add_sub_cancel' hd] at this
      omega
    refine hu (s + c p - c (p'-p) - (p'-p)) (p'-p) ⟨by omega, by omega, fun i hi => ?_⟩
    rw [hget _ (by omega), hget _ (by omega)]
    have a1 := hm (c p - c (p'-p) + i) (by omega)
    have a2 := hm' (s + p + (c p - c (p'-p) + i) - p' - s') (by omega)
    rw [show s' + p' + (s + p + (c p - c (p'-p) + i) - p' - s') =
        s + p + (c p - c (p'-p) + i) by omega, ← a1] at a2
    rw [show s + c p - c (p'-p) - (p'-p) + i =
        s' + (s + p + (c p - c (p'-p) + i) - p' - s') by omega, a2]
    congr 1
    omega

end PowerFree
