# Words that avoid tangrams

[Paper (PDF)](words-that-avoid-tangrams.pdf) · [Programs](../../computations/tangrams/)

A *tangram* is a word that can be cut into pieces which, put together in another order, form a square *XX* with a cut in the middle. For example `abba` needs two cuts: `ab|b|a` becomes `ab|a|b`. Let *t*(*k*) be the smallest number of letters with which one can form arbitrarily long words that contain no tangram with at most *k* cuts. Dębski, Grytczuk, Pawlik, Przybyło and Śleszyńska-Nowak ([arXiv:2407.03819](https://arxiv.org/abs/2407.03819)) introduced this number, showed that it is of the order log *k*, and asked whether *t*(*k*) ≤ log₂ *k* + *C*.

**Theorem 1.** No. We have *t*(*k*) = ⌈log *k* + log log *k* − log log log *k* + 1 + o(1)⌉, with logarithms to base 2.

**Theorem 2** (computer-assisted). 5 ≤ *t*(6) ≤ *t*(7) ≤ *t*(8) ≤ 6.

**Lean** has checked that *t*(6) ≥ 5, and a lower bound for *t*(*k*) that is weaker than Theorem 1 and answers the question (below). Theorem 1 and the upper bound in Theorem 2 have written proofs. The proof of Theorem 1 uses a lower bound of Feder and Subi for the number of Hamiltonian cycles of the cube. Theorem 2 has a written proof and two finite checks, and uses Dejean's conjecture for nine letters, proved by Moulin-Ollagnier. The value *t*(5) = 5 was reported by Zixuan He and by Nazeeh Abdul-Hadi; for five cuts He already used the method of Theorem 2.

## What Lean checks

[`Check/Tangrams.lean`](../../lean/Check/Tangrams.lean) has the definitions and four statements; the proofs are in [`Tangrams.lean`](../../lean/Tangrams.lean) and [`TangramSix`](../../lean/TangramSix/). It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `CheckTangrams.problem_one` | There is no constant *C* with *t*(*k*) ≤ log *k* + *C* for all *k* ≥ 1. |
| `CheckTangrams.finite_gap` | For every *C* and all large *k*: if one word of length 2^*q* on *q* letters contains no tangram with at most *k* cuts, then *q* > log *k* + *C*. |
| `CheckTangrams.finite_lead` | The same with *q* > log *k* + log log *k* − log log log *k* − ε, for every ε > 0. |
| `CheckTangrams.four_letters` | Every word of length 16 on at most four letters contains a tangram with at most 6 cuts. So *t*(*k*) ≥ 5 for *k* ≥ 6. |

Theorem 1 is stronger than this by 1 on the lower side; that step and all upper bounds are not in Lean. For `four_letters` the program [`certificate.py`](../../computations/tangrams/certificate.py) writes a tree with a division for each of 11337 words, and Lean's kernel checks it.

```sh
cd lean
lake exe cache get
lake build Check.Tangrams       # prints the axiom reports
```

Comparator accepted the four statements against [`Challenge/Tangrams.lean`](../../lean/Challenge/Tangrams.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 14 minutes, 4.5 GiB); the configuration is [`comparator/tangrams.json`](../../lean/comparator/tangrams.json).

### Sharpness on four letters

The [supplement](../../lean/TangramSix/Sharp.lean) proves `Tangram.Four.sharp` with the same definition of avoidance. The word 010201030102010 avoids tangrams for every cut budget. Every nonempty factor has some letter with odd multiplicity. Together with `four_letters`, this proves that the maximum length on four letters is 15 whenever k ≥ 6. The count of 238 extremizers up to renaming is computational.

Run `lake build TangramSix.Sharp` from the Lean directory. The kernel checked the example with only the three axioms above. The earlier Comparator run covers the original four statements. AI systems developed and checked this supplement under Sinity’s direction.

## An explicit bound

The formula in Theorem 1 holds for *k* → ∞ and says nothing about a given *k*. The earlier working paper [*The cost of avoiding tangrams to bounded additive error*](explicit-bounds.pdf) ([source](explicit-bounds.tex)) has written proofs that *t*(*k*) lies between *S* − 4 and *S* + 9 with *S* = log *k* + log log *k* − log log log *k*, if log *k* ≥ 2^56.

## The programs

```sh
python3 computations/tangrams/check.py    # 2 seconds: nine code words of length 200 on six letters, eight cuts
python3 computations/tangrams/lower.py    # 10 seconds: four letters, six cuts, no word of length 16
```

They need Python 3 only. To build the paper, run `pdflatex words-that-avoid-tangrams.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments and wrote the programs and most of the Lean proofs. Claude (Opus 5.6, Anthropic) wrote the paper and the Lean proof of *t*(6) ≥ 5, simplified Section 2 with the theorem of Feder and Subi, and checked the proofs. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
