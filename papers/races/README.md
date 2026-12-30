# Races between order patterns

[Paper](races.pdf) · [LaTeX source](races.tex) · [Lean proofs of both theorems](lean-theorem1/) · [Earlier programs and Lean files](programs/)

Two players watch a stream of independent observations from one continuous distribution. Each has named an order pattern of the same length *k*, and the first pattern formed by the last *k* observations wins. The second player hears the first pattern before choosing.

* **The best reply.** For every opening pattern exactly one reply has the greatest chance of winning. For *k* = 3 it is the rotation, which moves the last entry to the front: 132 becomes 213. For *k* ≥ 4 it is again the rotation, except for two patterns of each even length and four of each odd length. For example, 2341 is best answered by 2134, not by 1234. This answers Problem 6.2 of [Elizalde and Lin](https://doi.org/10.46298/dmtcs.16361).
* **Every stopping time.** The rotation wins more often than the opening pattern even if we are told exactly when the race ended, provided it ran past the first window. This answers Question 7.1 of [Choudhury](https://arxiv.org/abs/2611.28063), who proved the advantage over the whole race. As *k* grows, the advantage is 1/(4*k*) + O(1/*k*²) for the exceptional patterns and at least 1/(2*k*) + O(1/*k*²) for all others.

The smallest advantage over the whole race, 1/(4*k*) to first order, is due to [Codex and Zakharov](https://isitsolved.com/journal/2611.00128/the-minimum-rotation-advantage-in-permutation-penney-games). Which reply is best at a given stopping time remains open.

This paper replaces [The best reply in the permutation Penney game](../best-reply/) and [Rotation at every stopping time in permutation Penney games](../rotation/). It contains the main results of both. New are the first-order advantage for every opening pattern and the comparison of the exceptional patterns with the others.

## What is verified

**Theorem 1 is formalized in full.** The project [`lean-theorem1`](lean-theorem1/) proves the unique best reply, the rotation criterion, every exceptional *M* and *Z* case, and the complement rule for every length at least three and every atomless probability law on the real line. An independent session compared the Lean declaration clause by clause with Theorem 1. The author build used Lean 4.37.1 and reported only `propext`, `Classical.choice` and `Quot.sound`.

**Theorem 2 and its corollary are now formalized.** See [the stopping-time proof](lean-theorem1/Races30/StopMain.lean) and [the corollary](lean-theorem1/Races30/StopCorollary.lean).

**Correction to the PDF, 30 December 2026.** In the paragraph immediately after Theorem 2 and in the corollary, “at every stopping time” means **at every stopping time n > k**. At the first window, n = k, both joint win probabilities are 1/k!, so the conditional advantage is zero. Theorem 2 itself states this distinction.

The earlier Lean supplement checks these parts.

* [`Rotation.lean`](programs/lean/Rotation.lean): the tie at time *k*, the strict advantage at time *k* + 1 for *k* ≥ 3 and at time *k* + 2 for *k* ≥ 11, and a criterion for each later time that keeps an inequality on overlap counts as a hypothesis.
* [`penney`](programs/lean/penney/): the reply is legal, the overlaps one step apart, the exclusions between overlaps, and the final inequalities from given bounds on the coefficients.

The PDF describes the older verification status. The new proof covers the probability model directly. It makes no claim about the correctness of the separate Python programs.

A second AI session read the whole paper, recomputed the coefficients, checked short lengths with a program of its own, and replayed the three programs and both Lean parts. No human has reviewed the paper.

## Checking the argument

The programs use only the standard library of Python. They passed with versions 3.13 and 3.14. From `programs`:

```sh
python3 -I stopping/check.py            # Theorem 2 for lengths 3 to 7 and the estimate from length 8
(cd reply && python3 -IB check.py)      # Theorem 1 for lengths 3 to 6 and the exceptional patterns up to 31
python3 -I overlaps.py                  # overlap lemmas and direct overlaps, from lists of all merged orders
```

`overlaps.py` tests Lemmas 1 and 2 for the race of each pattern with its rotation up to length 6. It tests the clause of Lemma 2(a) that no other pattern overlaps up to length 5, and the direct overlaps of Section 6 for lengths 7 to 13.

With Lean 4.37.1 on the path, `bash programs/lean/penney/replay.sh` checks the 48 theorems in `penney`. They need no Mathlib. For `Rotation.lean` run in `lean-three-letters`:

```sh
lake exe cache get
lake env bash ../papers/races/programs/lean/check.sh
```

The complete Theorem 1 project is self-contained after fetching the pinned Mathlib cache:

```sh
cd lean-theorem1
lake exe cache get
lake build Races30
```

Compile `races.tex` three times with pdfLaTeX. The source is self-contained.

## Authorship

Sinity directed the project. OpenAI Codex agents developed the two arguments, the programs, the first two manuscripts and the Lean files. Anthropic Claude merged them, stated the common lemmas once, and added the general first-order formula, the corollary and `overlaps.py`. No claim of priority is made. The repository’s Apache 2.0 licence applies, and the paper is also available under CC BY 4.0.
