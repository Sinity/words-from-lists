# Square-free words that survive deletions

> This paper is now part of [*Deleting and restoring letters in square-free words*](../edits/), as Theorems 1 to 3. This page and the PDF stay as they were.

[Paper (PDF)](words-with-deletions.pdf) · [Statements and definitions with proofs](../../lean/Check/Deletions.lean) · [Statements only](../../lean/Challenge/Deletions.lean)

A word is *square-free* if no block stands twice in a row. `abcab` is square-free, but if its `c` is deleted, the square `abab` remains. A word *survives k deletions* if no square appears when at most *k* of its letters are deleted.

At every step someone offers a finite set of letters, which may depend on everything written so far, and the next letter must be one of them. How many letters must every offer have, so that one can write for ever and every word on the way survives *k* deletions?

| Deletions | Letters in every offer | Result |
|---|---|---|
| *k* = 1 | 5 | enough; at least 2ⁿ words of length *n* |
| *k* ≥ 0 | *k* + *t* + 13, with *t* ≥ 1 | enough; *t* choices stay open at every step |
| *k* ≥ 0 | ⌊3*k*/2⌋ + 5 | enough; the better bound for 2 ≤ *k* ≤ 17 |
| *k* ≥ 0 | *k* + 2 | not enough, already for words of length *k* + 4 |

In the first three rows the letters are chosen by one rule, fixed before the offers are known. So the smallest sufficient size lies between *k* + 3 and *k* + 14.

The paper also shows how far apart equal blocks must be. If two equal blocks of length *m* always start at distance greater than (⌊3*k*/2⌋ + 1)*m*, the word survives *k* deletions, and "greater than" cannot be replaced by "at least".

Words that survive one deletion were introduced by Dębski, Grytczuk and Pawlik ([arXiv:2209.08507](https://arxiv.org/abs/2209.08507)), who call them steady. They prove that sets of seven letters suffice if one set is given for each place, and conjecture that four suffice. That is still open.

## What Lean checks

[`Check/Deletions.lean`](../../lean/Check/Deletions.lean) states every definition from scratch. Reading that one file is enough to know what has been proved. The names are in the namespace `CheckDeletions`.

| Lean name | Statement |
|---|---|
| `five_letters`, `five_letters_count` | Theorem 1: five letters for one deletion, one rule, and at least 2ⁿ words |
| `many_deletions` | Theorem 2: *k* + *t* + 13 letters, with at least (*t* + 12 − 303/800)ⁿ words |
| `few_letters` | Theorem 3: over *k* + 2 letters no word of length *k* + 4 survives |
| `apart`, `apart_sharp` | Theorem 4: distance between equal blocks, and that it cannot be smaller |
| `few_deletions` | Theorem 5: ⌊3*k*/2⌋ + 5 letters |

**Not in Lean:** Theorem 6, which gives words over ⌊3*k*/2⌋ + 3 fixed letters and uses Dejean's conjecture (proved, but not formalized here), and the remark that the length in Theorem 3 is best possible.

The proofs are in [`Deletions/`](../../lean/Deletions/) and [`OneDeletion/`](../../lean/OneDeletion/). They use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. The five-letter theorem uses a table of 1914 rows, which Lean's kernel checks in 240 blocks; the program that found the table does not have to be trusted.

In the folder [`lean`](../../lean/):

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Check.Deletions    # prints the axiom reports
```

`LEAN_NUM_THREADS=2` keeps Lake from checking all 24 parts of the table at once, which needs much memory.

Comparator accepted the seven statements against [`Challenge/Deletions.lean`](../../lean/Challenge/Deletions.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 34 minutes, 3.8 GiB):

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator/deletions.json
```

## Building the paper

```sh
cd papers/deletions
pdflatex words-with-deletions.tex
pdflatex words-with-deletions.tex   # again, for the page references
```

It needs TeX Live with the newpx and Source Sans Pro fonts. The style file `sinity-paper.sty` is included.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments and wrote most of the Lean proofs. Claude (Opus 5.6, Anthropic) completed the Lean proofs, wrote the paper and checked the arguments. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
