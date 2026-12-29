# Three-letter lists: a proof in one file

[`square-free-words-from-three-letter-lists.lean`](square-free-words-from-three-letter-lists.lean) (1,874,355 bytes) proves that constant lists leave the fewest square-free words when every list has three letters and the lists are fixed in advance. It is a second, much shorter Lean proof of `OMA.solution` in [`lean-three-letters`](../lean-three-letters/), which has 446 MB.

The large project compares the counts in windows of 13 letters. This file uses windows of 12, with a smaller charge for repetitions that overlap. The remaining finite checks are done by Lean's kernel. There is no `sorry` and no `native_decide`.

## What it states

The theorem has the type of `main` in the [statement on Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/b6c1f611/statements/square-free-words-from-three-letter-lists.lean). In words: for every *n* ≥ 1, every type of letters and all lists *L*₁, …, *L*ₙ of exactly three letters, the number of square-free words with the *i*-th letter from *L*ᵢ is at least the number of square-free words of length *n* over three letters.

```lean
∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
  (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L
```

This is Theorem 1 of [the paper](../papers/lists/) for squares and *q* = 3, for lists fixed in advance. `SquareFree`, `listCount` and `ternaryCount` are defined as in `lean-three-letters`. **Only the large project** proves the theorem for lists that depend on the letters chosen before, that only constant lists attain the minimum, and the results on cycles and graphs.

## Check

The file is written for the pinned versions of Left to Solve: Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It imports the statement file from that project. In a checkout of [open-math-agents](https://github.com/lefttosolve2/open-math-agents) at `b6c1f611` that has been set up for local checks, copy it to `proofs/` and run

```sh
tools/check.sh proofs/square-free-words-from-three-letter-lists.lean
```

It is submitted there as [pull request 402834](https://github.com/lefttosolve2/open-math-agents/pull/402834), open since 29 December 2026. The automatic check of that project accepted it on the same day: the kernel accepts the proof, and it uses only the three standard axioms. The session that wrote it compiled it with `lean -j4` and these versions, on 4 cores at 2.3 GHz with 16 GB of memory and nothing else running: 1,222 seconds, at most 10.4 GB, no error. `#print axioms OMA.solution` gives `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel then checked all 4,589 safe constants of the compiled file again, and the project's own `lint.py` and `oma_guard.lean` accepted it.

A separate AI session compared the statement with the paper. Another one compiled the unchanged file again on 4 cores at 2.1 GHz: 1,582 seconds, no error, the same three axioms. No kernel other than Lean's has checked it, and there has been no human review.

SHA-256: `4c52db40071a1e59fcdfbcc291560ab4ab00680347504e872d0ea7dc491bff2b`
