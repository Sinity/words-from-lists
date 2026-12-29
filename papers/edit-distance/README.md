# Counting words at a given edit distance

**Sinity · 29 December 2026 · Research note**

[Paper (PDF)](edit-distance.pdf) · [LaTeX](edit-distance.tex) · [Lean](lean/EditDistance.lean) · [Program](programs/check.cpp)

The edit distance of two words is the least number of insertions, deletions and substitutions of single letters that lead from one to the other. Let *S* be the greatest number of words of length *L* over *M* letters that have distance *p* from one word of length *L*. [Rob Grey](https://mathoverflow.net/questions/28195) published a table of these numbers on MathOverflow in 2010 and asked for a formula.

- **Distance two.** There is an exact formula for the number of words at distance two from any given word. For at least three letters the maximum is

  $$\binom L2(M-1)^2+(M-1)(L-1)(L-2),$$

  attained exactly by the words in which any three consecutive letters are different. For two letters the best words consist of about √(*L*/2) alternating blocks of almost equal lengths. The maximum is 0, 1, 4, 9, 16, 27, 40, 56, 74, 95, … and grows like 3/2 *L*² − √2 *L*^(3/2).
- **Any fixed distance.** For large *L* the maximum is τ *L*^*p*/*p*! up to terms of lower order. Here τ is the constant term of the *p*-th power of (*M* − 1) + (*M* − 1)*t* + 1/*t*. For two letters these are the central trinomial coefficients 1, 3, 7, 19, … There are explicit bounds, for at least three letters τ (*L* − 4*p*² − 5*p*)^*p* ≤ *p*! *S* ≤ τ (*L* + 2*p*)^*p*.
- **Distance close to the length.** If *M*³(*L* − *p*) ≤ *L*, the maximum is

  $$\binom Lp(M-1)^p,$$

  attained exactly by the words that consist of one letter or of one letter followed by another one. For 2 ≤ *p* ≤ *L* and *L* ≥ 3 this number is exceeded as soon as *M*(*L* − *p*) + 2 > *L*. Whether it is right in the whole range *M*(*L* − *p*) + 2 ≤ *L* is open. It is in all cases that we computed.

The formulas for distance two are close to results of [Sala and Dolecek](https://doi.org/10.1109/ISIT.2013.6620761) (2013) and of [Bar-Lev, Etzion and Yaakobi](https://arxiv.org/abs/2206.07995) for one deletion and one insertion. The paper describes the exact relation.

## Proof status

| Statement | Support |
|---|---|
| Theorem 1, number of words at distance two | written proof and Lean, `Edit.number_two` |
| Theorem 2, maximum for distance two and at least three letters | written proof and Lean, `Edit.greatest_two` |
| Theorem 3, maximum for distance two and two letters | written proof and Lean, `Edit.greatest_two_binary` |
| Theorem 4, bounds and leading term for a fixed distance | written proof and Lean, `Edit.greatest_near`, `Edit.greatest_near_binary`, `Edit.growth`, `Edit.growth_binary` |
| Theorem 5, maximum for distances close to the length | written proof and Lean, `Edit.greatest_far` |
| Proposition 6, limit of this range | written proof and Lean, `Edit.greatest_far_limit` |

The Lean file uses only the core library. The replay record lists `propext`, `Classical.choice` and `Quot.sound` for these theorems and for `Edit.lev_least`, which says that the recursion for the distance gives the least number of edits. Only the asymptotic form of Theorem 3 and the comparison with one deletion and one insertion are not in Lean. The program reproduces the whole table in the question and checks the formulas for all short words. A separate AI session compared the formal statements with the text. There has been no human review and we make no priority claim.

## Reproduce

```sh
bash lean/check.sh                                                          # Lean 4.37.1, about half a minute
g++ -O2 -std=c++17 -o check programs/check.cpp && ./check                   # about ten seconds
```

To typeset the paper, run `pdflatex -no-shell-escape edit-distance.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
