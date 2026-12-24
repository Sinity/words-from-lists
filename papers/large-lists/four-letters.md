# Four letters, equality for fixed lists, and random letters

These proofs are part of the Lean project in [`lean`](../../lean/).

| Files | Content |
|---|---|
| [`FourLists`](../../lean/FourLists/), stated in [`Check/FourLists.lean`](../../lean/Check/FourLists.lean) | Theorem 1 of the [paper](square-free-large-lists.pdf) for all *q* ≥ 4: `Check.trees` and `Check.fixed_lists`. |
| [`UniqueLists`](../../lean/UniqueLists/), stated in [`Check/UniqueLists.lean`](../../lean/Check/UniqueLists.lean) | Theorem 2 follows from Theorem 1, for every *q* ≥ 4: `Check.fixed_lists_of_trees`. |
| [`Check/UniqueFour.lean`](../../lean/Check/UniqueFour.lean) | Theorem 2 for all *q* ≥ 4: `CheckUnique.fixed_lists_unique`. It joins the two above. |
| [`RandomLetters`](../../lean/RandomLetters/), stated in [`Check/RandomLetters.lean`](../../lean/Check/RandomLetters.lean) | Theorem 3 for all *q* ≥ 4: `CheckSquareFree.square_free` and, for equality, `CheckSquareFree.square_free_eq`. |

Comparator compared the first, third and fourth of these files with the statements without proofs in [`Challenge/FourLetters.lean`](../../lean/Challenge/FourLetters.lean), which needs only Mathlib (for Theorem 2 through [`Check/FourLetters.lean`](../../lean/Check/FourLetters.lean), which repeats it with the definitions of the first file), and accepted all five theorems with Lean's own kernel and with the independent checker NanoDa (24 December 2026, on our own machine, 38 minutes, 8.4 GiB):

    lake comparator --config comparator/four-letters.json

## Four letters

Section 7 of the paper has the written proof. The Lean proof has the same steps, and its constants come from the same certificate, [`q4relaxed.json`](../../computations/large-lists/four-letters/q4relaxed.json). W(k) is the number of square-free words of k+1 letters with a fixed first letter, and F(w, k) the number of square-free continuations of w by k letters.

1. **Payment** (`Weights`, `Payers`, `Split`). Every word with a square whose parent is square-free is paid for by earlier edges that write a new letter, with weights that add up to 1.
2. **Tables for every length** (`Kills` to `Tables`). Bounds for F(w, k)/W(k) for a finite set of words w, and 0.3797 ≤ W(k−1)/W(k) ≤ 0.3845 for k > 10. `tables_sound` is the induction.
3. **Old against new letter** (`Exchange`, `ExchangeStep`, `ExchangeAll`). An old letter never has more continuations than a new one.
4. **Fees** (`FeeBound`, `FeeRow`, `FeeCtx`) and **gaps** (`GapStep`, `LongGaps`, `LongStep`, `GapAll`), by the type of the word before the edge.
5. **Assembly** (`Main`).

The tables in `Data/`, `FeeData/`, `GapData/` and `Split/` were written by the `generate.py` in the same folder, from the two files in [`computations/large-lists/four-letters`](../../computations/large-lists/four-letters/). The kernel makes all calculations with them itself (`decide +kernel`), so neither the scripts nor the certificate are trusted. To write the tables again, in this order, in the folder `lean`:

    C=../computations/large-lists/four-letters
    python3 FourLists/Split/generate.py $C/q4relaxed.json
    python3 FourLists/Data/generate.py $C
    python3 FourLists/FeeData/generate.py $C
    python3 FourLists/GapData/generate.py $C
