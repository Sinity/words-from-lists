# Many internal extensions can lead to a finite nonchalant sequence

> This paper is now part of [*Deleting and restoring letters in square-free words*](../edits/), as Theorems 4 and 5. This page and the PDF stay as they were.

[Paper](nonchalant-seeds.pdf) · [LaTeX](nonchalant-seeds.tex) · [Lean](Endpoint.lean) · [Finite checks](check.py)

Start with `2012` and order the letters 0, 1, 2. At each step, insert a letter as far to the right as possible without creating two identical adjacent blocks. Choose the smallest legal letter there.

All three internal gaps work at the start. After one step all four internal gaps work. Yet after 21 steps there is no legal insertion anywhere. This refutes [Grytczuk, Kordulewski and Pawlik, Conjecture 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=9). The [empty-start question](https://lefttosolve.com/p/nonchalant-words-three-letters) remains open. Its fourth word is `0102`.

| Claim | Evidence |
| --- | --- |
| The first two words admit three and four internal extensions | `Seed.start_ok` |
| The prescribed steps reach the length-25 word and it has no extension | `Seed.reached`, `Seed.terminal_blocked` |
| The conjecture fails and the empty start is different | `Seed.refutation`, `Seed.different_start` |
| Every length from 1739 admits a terminating seed with linearly many choices | Written proof and finite checks |
| Every length from 3379 admits such a seed whose repairs can be made in any order | Written proof and finite checks |

The separate theorem `Nonchalant.infinite_of_pools` requires a supply of possible insertions along the trajectory. That hypothesis is unproved.

The longer examples adapt [Mol and Rampersad’s construction](https://arxiv.org/abs/2001.11763). Shortening certain blocks leaves independently repairable gaps. For the last row of the table every move must repair a block. All orders end at the same word.

## Reproduction

Run `python3 -I check.py` here to check the example and the finite hypotheses for the family. To build the PDF, run `pdflatex nonchalant-seeds.tex` three times with TeX Live 2025.

From the repository root, use the existing pinned project with Lean 4.37.1 and Mathlib 58f6e1abecd1.

```sh
cd lean-three-letters
lake exe cache get
lake env bash ../papers/nonchalant-seeds/check.sh
```

The definitions of square-freeness, a step and the trajectory come from [the statement by @winsid96](https://github.com/lefttosolve2/open-math-agents/blob/ba04a84533c780dc9fb7e2801480896467404622/statements/nonchalant-words-three-letters.lean) under Apache 2.0. The open theorem is omitted. AI systems developed the proofs, code and text under Sinity’s direction. No independent human review is claimed.

[Apache 2.0](../../LICENSE) covers the code. The text is also available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
