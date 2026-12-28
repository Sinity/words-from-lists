# Deleting and restoring letters in square-free words

[Paper (PDF)](edits.pdf) · [Source](edits.tex) · [Programs and new Lean files](programs/) · [Lean, deletions](../../lean/Check/Deletions.lean) · [Lean, insertions](../nonchalant-seeds/Endpoint.lean)

A word is *square-free* if no block stands twice in a row. `abcab` is square-free, but if its `c` is deleted, the square `abab` remains. A word *survives k deletions* if no square appears when any *k* of its letters, or fewer, are deleted.

- **Any places** (Theorem 1). At every step someone offers a set of letters, which may depend on the word so far. With *k* + 14 letters in every offer one can write for ever and survive *k* deletions. With *k* + 2 letters one cannot. For *k* = 1 five letters are enough.
- **Chosen places** (Theorem 4). Over three letters no word of length 5 survives an arbitrary deletion. Yet there are long words with many places that can be deleted in any combination.
- **Restoring letters** (Theorems 4 and 5). Insert letters one at a time, as far to the right as possible and there the smallest one, and never create a square. In the words of Theorem 4 this puts the deleted letters back and then stops. The first word `2012` stops after 21 steps, which refutes Conjecture 11 of [Grytczuk, Kordulewski and Pawlik](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf). Theorem 6 gives a condition under which the process cannot stop.

Open: whether four letters are enough for one deletion, and whether the process that starts from the empty word over three or four letters ever stops. Over five or more letters it never stops, by a theorem of [Hng and Rathke](https://arxiv.org/abs/2608.10591).

This paper replaces two earlier ones. Both stay where they are.

| Earlier paper | Now |
|---|---|
| [*Square-free words that survive deletions*](../deletions/) | Theorems 1 to 3 |
| [*Many internal extensions can lead to a finite nonchalant sequence*](../nonchalant-seeds/) | Theorems 4 and 5, Corollary 1 |

## What Lean proves

| Statement | Lean |
|---|---|
| Theorem 1 | `five_letters`, `five_letters_count`, `many_deletions`, `few_deletions`, `few_letters` in [`Check/Deletions.lean`](../../lean/Check/Deletions.lean) |
| Theorem 2 | `apart`, `apart_sharp` in the same file |
| Theorem 5 | `Seed.start_ok`, `reached`, `terminal_blocked`, `stops`, `refutation` in [`Endpoint.lean`](../nonchalant-seeds/Endpoint.lean) |
| No example is shorter than `2012` | `SeedStop.shortest` in [`programs/lean`](programs/lean/) |
| Theorem 6 | `Nonchalant.survives` for every first word, `infinite_of_pools` for the process that starts from the empty word, both in `Endpoint.lean` |

**Written proofs, not in Lean:** Theorem 3, Theorem 4 and Corollary 1. The last two rest on finite checks by [`blocks.py`](programs/blocks.py). The files in `programs/lean` prove some steps of them. All Lean theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

A separate AI session of the same model family read the whole paper, rebuilt these Lean files and ran the programs. No human mathematical review is claimed.

## Checking it

```sh
bash papers/edits/programs/replay.sh        # programs and new Lean files, 25 seconds, needs Lean 4.37.1 without Mathlib
cd lean && lake exe cache get && lake build Check.Deletions
lake env lean ../papers/nonchalant-seeds/Endpoint.lean
```

To build the paper, run `pdflatex edits.tex` three times in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents found most of the arguments and wrote most of the Lean proofs. Anthropic Claude completed the Lean proofs, joined the papers and added Theorem 4(a). The repository’s Apache 2.0 licence applies, and the paper is also available under CC BY 4.0.
