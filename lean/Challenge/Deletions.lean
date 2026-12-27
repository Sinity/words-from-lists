module

public import Mathlib

@[expose] public section

/-!
# Square-free words that survive deletions

A word survives `k` deletions if no square appears when at most `k` of its letters are deleted.
At every step a finite set of letters is offered, which may depend on the whole word written so
far, and the next letter must come from it. This file has the statements without proofs;
`Check/Deletions.lean` has the same definitions and statements with proofs.
-/

namespace CheckDeletions

/-- A word with no factor `u u`, `u` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Every word obtained from `w` by deleting at most `k` letters is square-free. -/
def Survives {α : Type} (k : ℕ) (w : List α) : Prop :=
  ∀ v : List α, v.Sublist w → w.length ≤ v.length + k → SquareFree v

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- The first `n` letters of a sequence. -/
def pre {α : Type} (f : ℕ → α) (n : ℕ) : List α := (List.range n).map f

/-- Equal blocks of length `m ≥ 1` start at distance greater than `d * m`. -/
def Apart {α : Type} (d : ℕ) (w : List α) : Prop :=
  ∀ i j m : ℕ, i < j → 0 < m → j + m ≤ w.length →
    (∀ n < m, w[i+n]? = w[j+n]?) → d * m < j - i

/-! ### One deletion -/

/-- Offers of five letters: one rule, fixed before the offers, writes an infinite sequence whose
prefixes all survive one deletion. -/
theorem five_letters (α : Type) :
    ∃ rule : List α → Finset α → Option α,
      ∀ choices : List α → Finset α, (∀ u, 5 ≤ (choices u).card) →
        ∃ f : ℕ → α, ∀ n,
          f n ∈ choices (pre f n) ∧ rule (pre f n) (choices (pre f n)) = some (f n) ∧
          Survives 1 (pre f n) := by
  sorry

/-- Offers of five letters leave at least `2^n` words of length `n` that survive one deletion. -/
theorem five_letters_count (α : Type) (choices : List α → Finset α)
    (size : ∀ u, 5 ≤ (choices u).card) (n : ℕ) :
    2^n ≤ Set.ncard {w ∈ paths choices n | Survives 1 w} := by
  sorry

/-! ### Many deletions -/

/-- For every `k` one rule, fixed before the offers, keeps at least `t` letters of every offer of
`k+t+13` letters. All words written with the kept letters survive `k` deletions, and there are at
least `(t+12-303/800)^n` of length `n`. -/
theorem many_deletions (α : Type) (k : ℕ) :
    ∃ keep : List α → Finset α → Finset α,
      ∀ t : ℕ, 1 ≤ t → ∀ choices : List α → Finset α, (∀ u, k+t+13 ≤ (choices u).card) →
        ∀ n : ℕ,
          ((t:ℚ)+12-303/800)^n ≤ Set.ncard (paths (fun u => keep u (choices u)) n) ∧
          ∀ w ∈ paths (fun u => keep u (choices u)) n,
            Survives k w ∧ keep w (choices w) ⊆ choices w ∧ t ≤ (keep w (choices w)).card := by
  sorry

/-- `k+2` letters are not enough, even if the same letters are offered each time: no word of
length `k+4` survives. -/
theorem few_letters (α : Type) (k : ℕ) (S : Finset α) (small : S.card ≤ k+2) (w : List α)
    (mem : ∀ a ∈ w, a ∈ S) (long : k+4 ≤ w.length) : ¬ Survives k w := by
  sorry

/-! ### Distance between equal blocks -/

/-- If equal blocks of length `m` start at distance greater than `(⌊3k/2⌋+1) m`, for every `m`,
then the word survives `k` deletions. -/
theorem apart (α : Type) (k : ℕ) (w : List α) (h : Apart (3*k/2+1) w) : Survives k w := by
  sorry

/-- For every `k` it is not enough to ask for distance at least `(⌊3k/2⌋+1) m`. -/
theorem apart_sharp (k : ℕ) : ∃ w : List ℕ, ¬ Survives k w ∧
    ∀ i j m : ℕ, i < j → 0 < m → j + m ≤ w.length →
      (∀ n < m, w[i+n]? = w[j+n]?) → (3*k/2+1) * m ≤ j - i := by
  sorry

/-- Offers of `⌊3k/2⌋+5` letters: one rule, fixed before the offers, writes an infinite sequence
whose prefixes all survive `k` deletions. -/
theorem few_deletions (α : Type) (k : ℕ) :
    ∃ rule : List α → Finset α → Option α,
      ∀ choices : List α → Finset α, (∀ u, 3*k/2+5 ≤ (choices u).card) →
        ∃ f : ℕ → α, ∀ n,
          f n ∈ choices (pre f n) ∧ rule (pre f n) (choices (pre f n)) = some (f n) ∧
          Survives k (pre f n) := by
  sorry

end CheckDeletions
