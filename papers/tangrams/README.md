# Words that avoid tangrams

[Paper (PDF)](words-that-avoid-tangrams.pdf) · [Programs](../../computations/tangrams/)

A *tangram* is a word that can be cut into pieces which, put together in another order, form a square *XX* with a cut in the middle. For example `abba` needs two cuts: `ab|b|a` becomes `ab|a|b`. Let *t*(*k*) be the smallest number of letters with which one can form arbitrarily long words that contain no tangram with at most *k* cuts. Dębski, Grytczuk, Pawlik, Przybyło and Śleszyńska-Nowak ([arXiv:2407.03819](https://arxiv.org/abs/2407.03819)) introduced this number, showed that it is of the order log *k*, and asked whether *t*(*k*) ≤ log₂ *k* + *C*.

**Theorem 1.** No. We have *t*(*k*) = ⌈log *k* + log log *k* − log log log *k* + 1 + o(1)⌉, with logarithms to base 2.

**Theorem 2** (computer-assisted). 5 ≤ *t*(6) ≤ *t*(7) ≤ *t*(8) ≤ 6.

**Lean** has checked a weaker lower bound that answers the question (below). Theorems 1 and 2 themselves have written proofs. The proof of Theorem 1 it uses a lower bound of Feder and Subi for the number of Hamiltonian cycles of the cube. Theorem 2 has a written proof and two finite checks, and uses Dejean's conjecture for nine letters, proved by Moulin-Ollagnier. The value *t*(5) = 5 was reported by Zixuan He and by Nazeeh Abdul-Hadi; for five cuts He already used the method of Theorem 2.

## What Lean checks

[`Check/Tangrams.lean`](../../lean/Check/Tangrams.lean) has the definitions and three statements; the proof is in [`Tangrams.lean`](../../lean/Tangrams.lean). It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `CheckTangrams.problem_one` | There is no constant *C* with *t*(*k*) ≤ log *k* + *C* for all *k* ≥ 1. |
| `CheckTangrams.finite_gap` | For every *C* and all large *k*: if one word of length 2^*q* on *q* letters contains no tangram with at most *k* cuts, then *q* > log *k* + *C*. |
| `CheckTangrams.finite_lead` | The same with *q* > log *k* + log log *k* − log log log *k* − ε, for every ε > 0. |

Theorem 1 is stronger than this by 1 on the lower side; that step and all upper bounds are not in Lean.

```sh
cd lean
lake exe cache get
lake build Check.Tangrams       # prints the axiom reports
```

Comparator accepted the three statements against [`Challenge/Tangrams.lean`](../../lean/Challenge/Tangrams.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 17 minutes, 4.1 GiB); the configuration is [`comparator/tangrams.json`](../../lean/comparator/tangrams.json).

## An explicit bound

The formula in Theorem 1 holds for *k* → ∞ and says nothing about a given *k*. The earlier working paper [*The cost of avoiding tangrams to bounded additive error*](explicit-bounds.pdf) ([source](explicit-bounds.tex)) has written proofs that *t*(*k*) lies between *S* − 4 and *S* + 9 with *S* = log *k* + log log *k* − log log log *k*, if log *k* ≥ 2^56.

## The programs

```sh
python3 computations/tangrams/check.py    # 2 seconds: nine code words of length 200 on six letters, eight cuts
python3 computations/tangrams/lower.py    # 10 seconds: four letters, six cuts, no word of length 16
```

They need Python 3 only. To build the paper, run `pdflatex words-that-avoid-tangrams.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments and wrote the programs and the Lean proof. Claude (Opus 5.6, Anthropic) wrote the paper, simplified Section 2 with the theorem of Feder and Subi, and checked the proofs. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
