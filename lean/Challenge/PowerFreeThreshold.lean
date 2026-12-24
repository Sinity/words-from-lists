module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The statements of `Check/PowerFreeThreshold.lean` without proofs, for Comparator. -/

@[expose] public section

namespace Check

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Letters at distance `p` are equal. -/
def HasPeriod {α : Type} (v : List α) (p : ℕ) : Prop :=
  ∀ i, i + p < v.length → v[i]? = v[i+p]?

/-- `β`-free: every factor of period `p` is shorter than `β p`. -/
def ExponentFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) < β * p

/-- `β⁺`-free: every factor of period `p` has length at most `β p`. -/
def ExponentPlusFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) ≤ β * p

/-- Every factor of period `p` is shorter than `p + c p`. -/
def Good {α : Type} (c : ℕ → ℕ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → v.length < p + c p

/-- The word `w` is written around a circle, and all factors that are not longer than `w` have the
property `G`. -/
def Circular {α : Type} (G : List α → Prop) (w : List α) : Prop :=
  ∀ v, v <:+: w ++ w → v.length ≤ w.length → G v

/-- The infimum of the `β` such that from any lists of `q` letters, one for each position, one can
write an infinite `β`-free word. -/
noncomputable def listThreshold (q : ℕ) : ℝ :=
  sInf {β | ∀ L : ℕ → Finset ℕ, (∀ i, (L i).card = q) →
    ∃ w : ℕ → ℕ, (∀ i, w i ∈ L i) ∧ ∀ n, ExponentFree β ((List.range n).map w)}

/-- **Theorem 5.** -/
theorem listThreshold_bounds (q : ℕ) (hq : 2 ≤ q) :
    1 + 1/((q:ℝ) - 1) ≤ listThreshold q ∧ listThreshold q ≤ 1 + 1/(√q - 1)^2 := by
  sorry

/-- The threshold of lists is `1 + 1/q + O(q ^ (-3/2))`. -/
theorem listThreshold_near (q : ℕ) (hq : 4 ≤ q) : |listThreshold q - (1 + 1/q)| ≤ 8/(q * √q) := by
  sorry

/-- Lists of 6 letters allow an infinite word without exponents above `10/7`. -/
theorem threshold_six (α : Type) (choices : List α → Finset α) (h : ∀ u, (choices u).card = 6) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (10/7) ((List.range n).map w) := by
  sorry

/-- Lists of 20 letters allow an infinite word without exponents above `27/25`. -/
theorem threshold_twenty (α : Type) (choices : List α → Finset α)
    (h : ∀ u, (choices u).card = 20) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (27/25) ((List.range n).map w) := by
  sorry

/-- **Lemma 19.** Let `c` be positive and strictly increasing and `u` good. If the word `u y` ends
in a word of period `p` and length `p + c p` and in one of period `p'` and length `p' + c p'`, then
`p = p'`. -/
theorem single_cause (c : ℕ → ℕ) (h1 : 1 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p < c (p+1)) (α : Type)
    (u : List α) (hu : Good c u) (y : α) (p p' : ℕ) (hp : 0 < p) (hp' : 0 < p') (v v' : List α)
    (hv : v <:+ u ++ [y]) (hv' : v' <:+ u ++ [y]) (hl : v.length = p + c p)
    (hl' : v'.length = p' + c p') (h : HasPeriod v p) (h' : HasPeriod v' p') : p = p' := by
  sorry

/-- Equal lists: there are at most as many circular words with the property `G` as words. -/
theorem circular_le (q n : ℕ) (G : List (Fin q) → Prop) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Circular G w} ≤
      Set.ncard {w : List (Fin q) | w.length = n ∧ G w} := by
  sorry

end Check
