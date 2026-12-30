# Words from lists

A word is *square-free* if no block stands twice in a row: `0120` is square-free, `0101` is not. With two letters every long word contains a square. With three letters there are square-free words of every length, as Axel Thue proved in 1906.

Now suppose that at every step someone offers you a list of letters, which may depend on everything you have written so far, and your next letter must come from it. Which lists leave you the fewest square-free words? **Always the same letters.** The first paper here proves this for lists of three or more letters: for square-free words, for cube-free words and for all exponents above 2. Lean 4 has checked this theorem. Another paper asks how large the lists must be if the word has to stay square-free even after some of its letters are deleted.

![Two trees of words of length two. With the letters 0, 1, 2 at every step, six words are square-free. If 0, 1, 3 are offered after 2, seven are](papers/three-letters/figure.svg)

Words of length two; dashed branches end in a square. Left: always the letters 0, 1, 2. Right: after 2 the letters 0, 1, 3 are offered, which leaves one word more.

## Papers

| Paper | What it proves | In Lean | Published |
|---|---|---|---|
| [**Constant lists leave the fewest power-free words**](papers/lists/) ([PDF](papers/lists/lists.pdf)) | Whatever lists of *q* letters are offered, at least as many words without repetitions can be written as when the list never changes. Proved for squares, cubes and all exponents from 2 on for *q* ≥ 3, and for exponents above 3 with two letters. Also equality, random letters, and colourings of every cycle from lists of four colours. | The main theorem in all cases, and more: [what is verified](papers/lists/README.md#what-is-verified) | Research preprint. Replaces [three earlier papers](#earlier-papers-on-lists) and a note |
| [**Deleting and restoring letters in square-free words**](papers/edits/) ([PDF](papers/edits/edits.pdf)) | How many letters must be offered at every step, so that no square appears even after any *k* letters are deleted: five for *k* = 1, *k* + 14 for every *k*, and never as few as *k* + 2. Also words with many places that can be deleted freely, and the word `2012`, from which the rightmost insertion rule stops after 21 steps. | Deletions at any places: [`Check/Deletions`](lean/Check/Deletions.lean). The example `2012`: [`Endpoint`](papers/nonchalant-seeds/Endpoint.lean). Freely deletable places have written proofs with [finite checks](papers/edits/programs/) | Research preprint. Replaces [the paper on deletions](papers/deletions/) and [the one on insertions](papers/nonchalant-seeds/) |
| [**Words that avoid tangrams**](papers/tangrams/) ([PDF](papers/tangrams/words-that-avoid-tangrams.pdf)) | A different question about words: how many letters are needed to avoid every block that at most *k* cuts turn into a square *XX*. Asymptotically log *k* + log log *k* − log log log *k* + 1, rounded up; so log *k* + *C* is not enough. Also bounds for given *k*, and a complete answer on four letters. | *t*(6) ≥ 5, a weaker lower bound that answers the question ([`Check/Tangrams`](lean/Check/Tangrams.lean)), and [the case of four letters](papers/tangrams/programs/lean/FourLetters.lean) | Second edition |
| [**Races between order patterns**](papers/races/) ([PDF](papers/races/races.pdf)) | Two players wait for order patterns in a stream of random numbers. The paper finds the best reply to every pattern. Moving the last entry to the front wins more often than it loses at every stopping time after the first window. Answers Problem 6.2 of Elizalde and Lin and Choudhury’s Question 7.1. | [Theorem 1 in full](papers/races/lean-theorem1/): the unique best reply for every pattern. Theorem 2 has written proofs, [exact Python checks](papers/races/programs/) and [partial Lean checks](papers/races/README.md#what-is-verified). | Research preprint. Replaces [the best reply](papers/best-reply/) and [the rotation race](papers/rotation/) |
| [**What does a random word or permutation contain?**](papers/random-words/) ([PDF](papers/random-words/random-words.pdf)) | Five questions from MathOverflow: how the numbers of squares and cubes in a random word vary together, how many words over *n* letters contain no pair of neighbouring letters twice, how many longest increasing subsequences a random permutation has, how often the number of alternating sets that it keeps alternating is odd (in the limit 0.5805…, not ½), and how to count the 321-avoiding permutations that keep the parity of every position. | The covariances of the numbers of squares, cubes and higher powers, with sharp bounds: [`Powers`](papers/random-words/lean/Powers.lean). The number of words without a repeated pair, and the limit law for the missing pairs: [`Pairs`](papers/random-words/lean/Pairs.lean) and [the real limits](papers/random-words/lean/Limits.lean). The typical number of longest increasing subsequences: [`Longest`](papers/random-words/lean/Longest.lean). The other results have written proofs and [exact Python checks](papers/random-words/programs/) | Research preprint |
| [**Counting words at a given edit distance**](papers/edit-distance/) ([PDF](papers/edit-distance/edit-distance.pdf)) | How many words of the same length can be reached from a word of length *L* by exactly *p* edits and no fewer? A question on MathOverflow with a table for small *L*. For *p* = 2 there is an exact answer for every word. For each fixed *p* the leading term of the maximum is known, with explicit bounds, and for *p* close to *L* the exact maximum. | All theorems: [`EditDistance`](papers/edit-distance/lean/EditDistance.lean) | Research note |

Each folder in [`papers`](papers/) has the paper, and most have a page that explains the result, the proof and any Lean statements.

### Earlier papers on lists

The first paper joins these three. Their files, pages and registered copies stay as they were.

| Paper | What it proves | In Lean | Published |
|---|---|---|---|
| [**Square-free words from adaptive lists**](papers/three-letters/) ([PDF](papers/three-letters/square-free-lists.pdf)) | Lists of three letters: constant lists leave the fewest square-free words, and among lists fixed in advance only they do. Suggested by Matthieu Rosenfeld. A consequence: every cycle can be coloured without repetitions from any lists of four colours. | six theorems: [`lean-three-letters`](lean-three-letters/SquareFree.lean); three more on [graphs that are paths except for some vertices](lean-three-letters/CheckPathsDeleted.lean) | [Hexagon](https://hexagonmath.org/2612.05606), [Diderot](https://projectdiderot.com/papers/b168341c-4670-40c8-99f7-5d6ca5da1535), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000133&version=2) |
| [**Square-free words from large lists**](papers/large-lists/) ([PDF](papers/large-lists/square-free-large-lists.pdf)) | The same for lists of four or more letters, and for random letters. | Theorems 1 to 3: [`Check/LargeLists`](lean/Check/LargeLists.lean), [`FourLists`](lean/Check/FourLists.lean), [`UniqueFour`](lean/Check/UniqueFour.lean), [`RandomLetters`](lean/Check/RandomLetters.lean) | [Hexagon](https://hexagonmath.org/2612.06026), [Diderot](https://projectdiderot.com/papers/bc0f4e9c-521e-4098-82bb-c8727959b9c5), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000019&version=1) |
| [**Power-free words from lists**](papers/power-free/) ([PDF](papers/power-free/power-free-lists.pdf)) | The same for cubes and for every exponent above 2, for lists of three or more letters; with two letters for exponents above 3. Below exponent 2 it is false. | 51 theorems: [`Check/PowerFree`](lean/Check/PowerFree.lean) and four files beside it; its page lists what is not in Lean | [Hexagon](https://hexagonmath.org/2612.06314), [Diderot](https://projectdiderot.com/papers/ed498157-008e-40bb-b010-58fc57a5d281) |

## Checking the proofs

There are two Lean projects, because the proof for three letters is very large. That proof is here in two forms, as plain source and packed. For lists fixed in advance there is also a much shorter proof.

**[`lean`](lean/)**: lists of four and more letters, all powers, deletions, and tangrams (except the case of four letters, which is [one file](papers/tangrams/programs/lean/FourLetters.lean) without Mathlib). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake exe cache get      # Mathlib, already compiled
lake build
```

**[`lean-three-letters`](lean-three-letters/)**: about 425 MiB of Lean, mostly tables of integers whose properties the Lean kernel verifies. A full build takes several hours:

```sh
cd lean-three-letters
lake exe cache get
python3 build.py -j 2
```

**[`lean-three-letters-packed`](lean-three-letters-packed/)**: the same proof with its tables compressed, 17.5 MB in place of 446 MB. Lean decodes them while it reads the files. The theorems, modules and build order are the same, and `pack.py --check` compares every file with the original. A full build took 1 h 54 min on 4 cores with 16 GB of memory:

```sh
cd lean-three-letters-packed
lake exe cache get
python3 build.py -j 4
lake build
```

**[`lean-three-letters-single`](lean-three-letters-single/)**: a second proof in one file of 1.9 MB, only for three-letter lists that are fixed in advance. It is written for Lean 4.33.1 and compiled in 20 minutes on 4 cores, with at most 10.4 GB of memory. Left to Solve merged [pull request 402834](https://github.com/lefttosolve2/open-math-agents/pull/402834) on 29 December 2026 after the automatic check passed.

To get everything except these tables, about 5 MB:

```sh
git clone --filter=blob:none --no-checkout https://github.com/Sinity/words-from-lists
cd words-from-lists
git sparse-checkout set --no-cone '/*' '!/lean-three-letters/SquareFree/'
git checkout main
```

In `lean`, the files in [`Check`](lean/Check/) state each theorem from scratch, prove it from the files of the project and print the axioms used; [`Challenge`](lean/Challenge/) has statements without proofs for the tool Comparator, which accepted all of them with Lean's own kernel and with the independent checker NanoDa. All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` in a proof and no `native_decide`.

The programs in [`computations`](computations/) check numbers in the papers or explored small cases. The page of each paper says which of them its written proof uses. The Lean proofs use none.

## Before this repository

Each paper had a repository of its own until December 2026: `square-free-lists`, `square-free-large-lists` and `power-free-lists`. They stay readable, because the published papers link to them, and `square-free-lists` has the earlier versions of its paper. Their whole history is also part of this one.

## Contributions

Sinity directed the projects. OpenAI Codex and Anthropic Claude agents found the arguments and wrote the Lean proofs, the programs and the papers; the page of each paper says who did what, and names the sources. No human mathematical review is claimed.

The repository is licensed under [Apache-2.0](LICENSE). The papers are also available under CC BY 4.0. [NOTICE](NOTICE) names the material by others. To cite a paper, see [CITATION.cff](CITATION.cff).
