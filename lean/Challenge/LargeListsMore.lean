module

public import LargeLists.Basic

/-!
The further claims of the paper on large lists, without proofs, for Comparator. The definitions are
those of `LargeLists/Basic.lean`, which this file imports.
-/

@[expose] public section


/-!
# The numbers in the paper
-/

namespace LargeLists

open Finset

/-- Merging the letters 1 and 3 of `01230` gives more continuations by four letters. -/
theorem merging :
    (F ([0,1,2,3,0] : List (Fin 4)) 4 = 53 ∧ F ([0,1,2,1,0] : List (Fin 4)) 4 = 54) ∧
    (F ([0,1,2,3,0] : List (Fin 5)) 4 = 206 ∧ F ([0,1,2,1,0] : List (Fin 5)) 4 = 207) ∧
    F ([0,1,2,3,0] : List (Fin 6)) 4 = 547 ∧ F ([0,1,2,1,0] : List (Fin 6)) 4 = 548 := by
  sorry

/-- Figure 2: six letters, five more to come. -/
theorem figure :
    F ([0,1,2,3,4,5,0] : List (Fin 6)) 5 = 2639 ∧ F ([0,1,2,3,4,5,1] : List (Fin 6)) 5 = 2636 ∧
    F ([0,1,2,3,4,5,2] : List (Fin 6)) 5 = 2622 ∧ F ([0,1,2,3,4,5,3] : List (Fin 6)) 5 = 2552 ∧
    F ([0,1,2,3,4,5,4] : List (Fin 6)) 5 = 2200 ∧ F ([0,1,2,3,4,5,5] : List (Fin 6)) 5 = 0 ∧
    F ([1,2,3,4,5,0] : List (Fin 6)) 5 = 2640 := by
  sorry

/-- Each of four letters completes a square after `010201030102010`, of period 1, 2, 4, 8. -/
theorem four_periods : Good [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0] ∧
    ∀ t ∈ [(0, 1), (1, 2), (2, 4), (3, 8)],
      Sq ([0,1,0,2,0,1,0,3,0,1,0,2,0,1,0] ++ [t.1]) (16 - 2 * t.2) t.2 := by
  sorry

end LargeLists

/-!
# At most two letters

For `q ≤ 2` there are no square-free words of length four, and up to length three only equal
neighbours matter. So the main inequality holds here too.
-/

namespace LargeLists

open Finset

open scoped Classical

variable {α : Type}

/-- The main inequality for `q ≤ 2`. -/
theorem adaptive_few (q : ℕ) (hq : q ≤ 2) (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    F ([] : List (Fin q)) n ≤ countFrom choices [] n := by
  sorry

end LargeLists

/-!
# The number of continuations by twelve letters, for `q = 4`

`W 12 = 151152`, and there are `4 * 151152` square-free words of length 13 on four letters.
Renaming letters leaves four histories of length four, which the program counts.
-/

namespace LargeLists

open Finset

/-- Continuations of a single letter by twelve letters. -/
theorem twelve (y : Fin 4) : F [y] 12 = 151152 := by
  sorry

theorem thirteen : F ([] : List (Fin 4)) 13 = 4 * 151152 := by
  sorry

end LargeLists

/-!
# Two small counts for three letters

Changing one letter of the last list already gives more words: seven instead of six for
length two, and fourteen instead of twelve for length three. These are the examples in the
paper on lists of three letters.
-/

namespace LargeLists

open Finset

theorem two_lists : listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}] = 6 ∧
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 3}] = 7 := by
  sorry

theorem three_lists :
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}, {0, 1, 2}] = 12 ∧
    listCount ![({0, 1, 2} : Finset ℕ), {0, 1, 2}, {0, 1, 3}] = 14 := by
  sorry

/-- The number of square-free words of length 13 over three letters. -/
theorem ternary_thirteen : F ([] : List (Fin 3)) 13 = 342 := by
  sorry

end LargeLists

/-!
# The constant tree does not embed into every other tree

For every `q ≥ 3` there are lists of `q` letters such that no map preserves prefixes and sends
the square-free words over a fixed alphabet injectively to square-free words from the lists,
already for length six (`no_embedding`).

After a word `ab` the lists offer `q` letters without `a`. After every other word they offer its
first three letters again. So the word `010` must go to a word `abc` with three different letters.

* `010` has the `q - 2` children `010p`, and each of them has `q - 1` children. Below `abc` the
  letters `a`, `b` and `q - 3` others can follow, but `abcb` has at most `q - 2` children. So
  some `010p` goes to `abca`.
* `010p` has `q - 2` children `010px` with `x ≠ 0`, and each has `q - 1` children. But
  `abcab` and `abcac` have at most `q - 2` children, so only `q - 3` places are left below `abca`.
-/

namespace LargeLists

open Finset

variable {α : Type} {q n : ℕ} {choices : List α → Finset α} {f : List (Fin q) → List α}

/-- `f` maps the square-free words of length at most `n` over `q` letters injectively to
square-free words from the lists, and preserves length and prefixes. -/
structure Embedding (n : ℕ) (choices : List α → Finset α) (f : List (Fin q) → List α) : Prop where
  length : ∀ w, Good w → w.length ≤ n → (f w).length = w.length
  mem : ∀ w, Good w → w.length ≤ n → ∀ u a v, f w = u ++ a :: v → a ∈ choices u
  good : ∀ w, Good w → w.length ≤ n → Good (f w)
  pre : ∀ v w, Good w → w.length ≤ n → v <+: w → f v <+: f w
  inj : ∀ v w, Good v → Good w → v.length ≤ n → w.length ≤ n → f v = f w → v = w

/-- **For every `q ≥ 3` some lists of `q` letters admit no embedding of the constant tree**, if
the words have length at least six. -/
theorem no_embedding (hq : 3 ≤ q) (hn : 6 ≤ n) (α : Type) [Infinite α] :
    ∃ choices : List α → Finset α, (∀ u, (choices u).card = q) ∧
      ∀ f : List (Fin q) → List α, ¬ Embedding n choices f := by
  sorry

end LargeLists
