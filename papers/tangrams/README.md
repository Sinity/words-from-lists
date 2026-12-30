# Words that avoid tangrams

[Paper (PDF)](words-that-avoid-tangrams.pdf) · [LaTeX source](words-that-avoid-tangrams.tex) · [Programs](programs/) · [First edition](first-edition/words-that-avoid-tangrams.pdf)

A *tangram* is a word that can be cut into pieces which, put together in another order, form a square *XX* with a cut in the middle. For example `abba` needs two cuts: `ab|b|a` becomes `ab|a|b`. Let *t*(*k*) be the smallest number of letters with which one can form arbitrarily long words that contain no tangram with at most *k* cuts. Dębski, Grytczuk, Pawlik, Przybyło and Śleszyńska-Nowak ([arXiv:2407.03819](https://arxiv.org/abs/2407.03819)) introduced this number, showed that it is of the order log *k*, and asked whether *t*(*k*) ≤ log₂ *k* + *C*.

**Theorem 1.** No. We have *t*(*k*) = ⌈log *k* + log log *k* − log log log *k* + 1 + o(1)⌉, with logarithms to base 2.

**Theorem 2** gives bounds for a given *k*. They lie between *S* − 4 and *S* + 9 if log *k* ≥ 2^56, with *S* = log *k* + log log *k* − log log log *k*.

**Theorem 3** (computer-assisted). 5 ≤ *t*(6) ≤ *t*(7) ≤ *t*(8) ≤ 6.

**Theorem 4** (computer-assisted). On four letters six cuts settle everything. A word that avoids all tangrams with at most six cuts avoids every tangram, and it has at most 15 letters. Six cannot be replaced by five.

The paper takes a lower bound for the number of Hamiltonian cycles of the cube from [*Counting Hamilton cycles in the hypercube up to a bounded additive term*](https://sinity.github.io/math/preprints/hypercube/hamilton-cubes.pdf), a preprint of this project without human review. The formula in Theorem 1 does not depend on it, since an older bound of Knuth is enough. The preprint gives a sharper constant for the related number *K*(*q*). Theorem 3 uses Dejean's conjecture for nine letters, proved by Moulin-Ollagnier. The value *t*(5) = 5 was reported by Zixuan He and by Nazeeh Abdul-Hadi. For five cuts He already used the method of Theorem 3, and the greatest length 31 and the number of 16 longest words in Theorem 4(b) are due to He.

This is the second edition. It replaces the [first edition](first-edition/words-that-avoid-tangrams.pdf) and the working paper [*The cost of avoiding tangrams to bounded additive error*](explicit-bounds.pdf) ([source](explicit-bounds.tex)), which is now Theorem 2. No statement was withdrawn.

## What Lean checks

The [standalone Theorem 1 package](lean/) proves the growth estimate for *K* and the formula for *t*. From that directory run `lake exe cache get` and `lake build Tangrams`. Lake fetches the pinned hypercube proofs automatically. The comparator results below refer to the separate package in the repository root.

[`Check/Tangrams.lean`](../../lean/Check/Tangrams.lean) has the definitions and four statements; the proofs are in [`Tangrams.lean`](../../lean/Tangrams.lean) and [`TangramSix`](../../lean/TangramSix/). It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `CheckTangrams.problem_one` | There is no constant *C* with *t*(*k*) ≤ log *k* + *C* for all *k* ≥ 1. |
| `CheckTangrams.finite_gap` | For every *C* and all large *k*: if one word of length 2^*q* on *q* letters contains no tangram with at most *k* cuts, then *q* > log *k* + *C*. |
| `CheckTangrams.finite_lead` | The same with *q* > log *k* + log log *k* − log log log *k* − ε, for every ε > 0. |
| `CheckTangrams.four_letters` | Every word of length 16 on at most four letters contains a tangram with at most 6 cuts. So *t*(*k*) ≥ 5 for *k* ≥ 6. |

For `four_letters` the program [`certificate.py`](../../computations/tangrams/certificate.py) writes a tree with a division for each of 11337 words, and Lean's kernel checks it.

```sh
cd lean
lake exe cache get
lake build Check.Tangrams       # prints the axiom reports
```

Comparator accepted the four statements against [`Challenge/Tangrams.lean`](../../lean/Challenge/Tangrams.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 14 minutes, 4.5 GiB); the configuration is [`comparator/tangrams.json`](../../lean/comparator/tangrams.json).

### Sharpness on four letters

The [supplement](../../lean/TangramSix/Sharp.lean) proves `Tangram.Four.sharp` with the same definition of avoidance. The word 010201030102010 avoids tangrams for every cut budget. Every nonempty factor has some letter with odd multiplicity. Together with `four_letters`, this proves that the maximum length on four letters is 15 whenever k ≥ 6. The count of 238 longest words up to renaming is computational.

Run `lake build TangramSix.Sharp` from the Lean directory. The kernel checked the example with only the three axioms above. The earlier Comparator run covers the original four statements. AI systems developed and checked this supplement under Sinity’s direction.

### Four letters

[`FourLetters.lean`](programs/lean/FourLetters.lean) comes with the second edition. It proves Theorem 4(a) without the number 238, as `FourLetters.cheap`, `avoids_iff` and `longest`, and part of Lemma 1 as `tangram_iff`. It needs only Lean itself. Comparator has not been run on it.

## What is not in Lean

Theorem 1, whose lower bound is larger by 1 than `finite_lead`, Theorem 2, the upper bound in Theorem 3, and Theorem 4(b) have written proofs, the last two with finite checks.

A separate AI session of the same model family read the whole paper and repeated its programs. No human mathematical review is claimed, and there is no claim of priority.

## The programs

```sh
papers/tangrams/programs/replay.sh                      # about 80 seconds, Python 3.10 or later and g++
lean papers/tangrams/programs/lean/FourLetters.lean     # 70 seconds, Lean 4.37.1 without Mathlib
```

The programs of the first edition are also in [`computations/tangrams`](../../computations/tangrams/). To build the paper, run `pdflatex words-that-avoid-tangrams.tex` three times in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents found the arguments and wrote most of the programs and most of the Lean proofs. Anthropic Claude wrote the first edition and the Lean proof of *t*(6) ≥ 5, joined the papers, and added Theorem 4(b), `merged.py` and `FourLetters.lean`.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
