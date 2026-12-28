# Square-free words from large lists

> This paper is now part of [*Constant lists leave the fewest power-free words*](../lists/), which treats squares and higher powers together. This page, the PDF and the registered copies stay as they were.

[Paper (PDF)](square-free-large-lists.pdf) · [Statements and definitions with proofs](../../lean/Check/LargeLists.lean) · [Statements only](../../lean/Challenge/LargeLists.lean) · [Provenance](formalization.yaml)

[Hexagon 2612.06026](https://hexagonmath.org/2612.06026) · [Diderot](https://projectdiderot.com/papers/bc0f4e9c-521e-4098-82bb-c8727959b9c5) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000019&version=1)

A word is *square-free* if it has no two equal adjacent blocks. Suppose that at every step someone offers a list of *q* letters, which may depend on everything written so far, and the next letter must come from the list.

**Theorem.** For *q* ≥ 4, at least as many square-free words of length *n* can be written as over one fixed alphabet of *q* letters. Offering the same letters every time gives equality. For lists fixed in advance, equality holds only if all lists are equal (Theorem 2 of the paper). If letters are drawn at random and none ever has conditional probability above 1/*q*, the word is square-free with at least the probability that belongs to independent uniform letters from *q* letters (Theorem 3).

![Table with bars. After 012345 the new letter 6 leaves 2640 continuations by five letters; the old letters 0 to 5 leave 2639, 2636, 2622, 2552, 2200 and 0](figure.svg)

An example with lists of six letters. After `012345` one more letter is chosen, then five more follow. The table counts the square-free continuations over six letters. For the new letter `6` it keeps only the last six different letters, `123456`, as history. Each old letter leaves fewer words than the new one, by the deficit shown. The proof rests on this margin.

Rosenfeld conjectured the theorem for *q* = 3. That case is proved in [Square-free words from adaptive lists](../three-letters/), with a large finite certificate. For *q* ≥ 5 the proof here uses no certificate and no table; for *q* = 4 it uses a finite table of constants. For *q* ≤ 2 the inequality is easy, so it holds for every *q*.

## What Lean checks

The files in [`lean/Check`](../../lean/Check/) restate the definitions from scratch. Reading them is enough to know what has been proved. All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`.

**Five letters or more**, in [`Check/LargeLists.lean`](../../lean/Check/LargeLists.lean):

| Lean name | Statement |
|---|---|
| `Check.trees` | In a tree of depth *n* where every inner vertex has *q* ≥ 5 children with distinct letters, at least `wordCount q n` root-to-leaf paths are square-free. |
| `Check.fixed_lists` | The case of one list for each position. |
| `Check.constant` | Offering the same *q* letters everywhere gives exactly `wordCount q n`. |
| `Check.below`, `Check.below_eq` | The same comparison below a given word with at most *q* different letters, and equality if all letters written so far are always offered again. |
| `Check.trees_eq` | Equality for adaptive lists that always offer all letters written so far again. |

**Four letters, Theorem 2 and Theorem 3** ([more about these proofs](four-letters.md)):

| File | Statement |
|---|---|
| [`FourLists.lean`](../../lean/Check/FourLists.lean) | `Check.trees` and `Check.fixed_lists` for all *q* ≥ 4. |
| [`UniqueFour.lean`](../../lean/Check/UniqueFour.lean) | `CheckUnique.fixed_lists_unique`: Theorem 2 for all *q* ≥ 4. |
| [`RandomLetters.lean`](../../lean/Check/RandomLetters.lean) | `CheckSquareFree.square_free`: if *q* ≥ 4 and none of the first *n* letters ever has conditional probability above 1/*q*, whatever was written before with positive probability, the word of length *n* is square-free with probability at least T/*q*ⁿ, where T is the number of square-free words of length *n* over *q* letters.<br>`CheckSquareFree.square_free_eq`: if the letters are independent and *n* ≥ 2, equality holds if and only if all are uniform on one set of *q* letters. |

**The price of the first change.** If the lists are constant at first and then *r* of the letters are replaced, there are at least 1 + *r*/(*q*(*q* − 1)) times as many words. [This page](first-change.md) has the proof, which is not in the paper, and the Lean statement.

Section 6 of the paper lists which lemma is which Lean theorem, and what is not in Lean (a few numbers and examples).

In the folder [`lean`](../../lean/):

```sh
lake exe cache get
lake build Check.LargeLists Check.UniqueFour Check.RandomLetters   # prints the axiom reports
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator/large-lists.json               # Challenge/LargeLists.lean against Check/LargeLists.lean
lake comparator --config comparator/four-letters.json              # the same for the second table
```

Comparator accepted the six statements for five or more letters with Lean's own kernel and with the independent checker NanoDa (24 December 2026, five minutes, 7.6 GiB). [`comparator/four-letters.json`](../../lean/comparator/four-letters.json) does the same for the five statements in the second table; see [this page](four-letters.md). In the repository this paper had before, a third checker, con-ron, had accepted the six statements too. Lean and Mathlib are pinned at 4.37.1, and all of this ran on our own machine.

## Scripts

No Lean proof uses these. They compute the numbers in the text, in exact arithmetic, with plain Python 3.

- `computations/large-lists/section1_numbers.py`: the comparisons in Section 1 (words with merged letters; 96 and 115 continuations).
- `computations/large-lists/embedding.py`: the exact search for injections of small depth (Section 1; the paper has a proof for every *q* ≥ 3).
- `computations/large-lists/figure_numbers.py`: the numbers in Figure 2, and the squares and dead words used as examples.
- `computations/large-lists/check_constants.py`: the constants in Sections 3 to 5, and the payment rule on random squares for *q* = 5 and 6.
- `computations/large-lists/four-letters/q4relaxed.py`: checks the constants for *q* = 4 in `q4relaxed.json` (Section 7; 40 seconds, 415 MB, ends with `ALL OK`). The written proof for *q* = 4 uses this program; the Lean proof does not.

## Contributions

Sinity directed the project. Claude Opus 5.6 agents (Anthropic) found the arguments, formalized the theorems and wrote the paper. The idea of fees on fresh letters comes from the paper on *q* = 3. Gemini 4 Neon (Google) audited two earlier written proofs, not the present text. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
