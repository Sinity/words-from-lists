# Constant lists leave the fewest power-free words

[Paper (PDF)](lists.pdf) · [LaTeX source](lists.tex) · [Programs](programs/) · Lean: [`lean`](../../lean/), [`lean-three-letters`](../../lean-three-letters/)

A word is *square-free* if no block stands twice in a row. Suppose that at every step someone offers *q* letters, possibly depending on everything written so far, and the next letter must be one of them. Which lists leave the fewest square-free words?

**The list that never changes.** For lists of at least three letters this holds for squares, for cubes and for all exponents from 2 on, for every length. With two letters it is proved for exponents above 3 (Theorem 1). The case of two letters and exponents from 2 to 3 is open. It contains cubes.

The paper joins three earlier papers and a note. What follows from the main theorem:

* **After a given word.** The constant list is also the worst from every point on, and a letter that was not used before is never worse for the writer than an old one (Theorem 2). A first change of the lists that does not depend on the word leaves more words by an explicit amount (Theorem 3).
* **Equality.** Among lists fixed in advance only constant lists reach the minimum (Theorem 4).
* **Random letters.** Among random sources in which no letter ever has probability above 1/*q*, the uniform source on *q* letters is the least likely to give a word without repetitions (Theorem 5).
* **Graphs.** Every cycle can be coloured without repetitions from any lists of four colours, and there are at least 4·*T*(*n* − 1) such colourings, where *T* counts the square-free words on three letters (Theorem 6). That one colouring exists also follows at once from Theorem 1.1 of [Rosenfeld (2026)](https://arxiv.org/abs/2611.26768).

| Earlier paper | Its files and registered copies stay |
|---|---|
| [Square-free words from adaptive lists](../three-letters/) | [Hexagon](https://hexagonmath.org/2612.05606), [Diderot](https://projectdiderot.com/papers/b168341c-4670-40c8-99f7-5d6ca5da1535), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000133&version=2) |
| [Square-free words from large lists](../large-lists/) | [Hexagon](https://hexagonmath.org/2612.06026), [Diderot](https://projectdiderot.com/papers/bc0f4e9c-521e-4098-82bb-c8727959b9c5), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000019&version=1) |
| [Power-free words from lists](../power-free/) | [Hexagon](https://hexagonmath.org/2612.06314), [Diderot](https://projectdiderot.com/papers/ed498157-008e-40bb-b010-58fc57a5d281) |
| [The price of the first change](../large-lists/first-change.md) | a note in this repository |

No statement has been withdrawn.

## What is verified

**In Lean:** Theorem 1 in all its cases, Theorem 4, Theorem 5 except for squares with *q* = 3, and the statement about cycles in Theorem 6. Theorem 1 is not one declaration but a family of them. Section 17 of the paper names every declaration.

**Written proofs only:** Theorem 2 in most cases, Theorem 3 for squares with *q* = 3 and for higher exponents, Theorem 5 for squares with *q* = 3, and Theorem 6 beyond squares and cycles. These proofs are short and use Theorem 1.

**New Lean files with less checking.** [`WindowConclusions.lean`](programs/lean/WindowConclusions.lean) and the two files that it needs belong to the project `lean-three-letters`. They prove Theorem 2(b) for squares and *q* = 3 if the given word has three letters, and a gain by the factor 31/28 in long words. Lean compiled them once. No second session rebuilt them or compared their statements with the text.

A separate AI session of the same model family read the whole paper, tested statements with programs of its own and rebuilt the files in [`lean/Check`](../../lean/Check/). It did not rebuild `lean-three-letters`. No human mathematical review is claimed, and there is no claim of priority.

## Reproduce

```sh
papers/lists/programs/replay.sh              # everything, about 25 minutes
papers/lists/programs/replay.sh new two      # single parts, see the top of the file
```

This needs Python 3.10 or later and g++. The [page of the programs](programs/README.md) says which written proofs need one of them. The Lean proofs use none. The [main page](../../README.md#checking-the-proofs) says how to build the Lean projects. To typeset the paper, run `pdflatex lists.tex` three times in this folder.

## Contributions

Sinity selected and directed the research. OpenAI Codex and Anthropic Claude agents found the arguments and wrote the Lean proofs, the programs and the text. The idea for two letters came from a run of Gemini 4 Neon. The end of the paper says who did what.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
