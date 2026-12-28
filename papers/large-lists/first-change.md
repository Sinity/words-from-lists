# The price of the first change

> This note is now Theorem 3 of [*Constant lists leave the fewest power-free words*](../lists/).

The [paper](square-free-large-lists.pdf) shows that among all lists of *q* letters constant lists leave the fewest square-free words. How many more words are there if the lists are constant for some time and then change?

**Theorem.** Let *q* ≥ 4 and 1 ≤ *s* < *n*. Before each of the first *s* letters the same list *B* is offered. The next list is *L*, whatever has been written so far, and *r* letters of *B* are missing in it. The lists after that are arbitrary and may depend on the word. All lists have *q* letters. Then the number of square-free words of length *n* is at least

> (1 + *r* / (*q*(*q* − 1))) · T,

where T is the number of square-free words of length *n* over *q* fixed letters. For every *q* and *r* there is equality for *n* = 2, so the factor cannot be larger.

It matters that *L* is the same after every word of length *s*. If the second list may depend on the first letter, it can keep that letter and replace all others, and for *n* = 2 this costs nothing.

## Proof

For a word *u* over *B* let *f*(*u*) be the number of square-free words of length *n* over *B* that begin with *u*.

1. *One branch.* Let *u* be a word of length *s* over *B*, *y* a letter of *B*, and *z* a letter that is equal to *y* or not in *B*. Whatever lists are offered after *uz*, at least *f*(*uy*) square-free words of length *n* begin with *uz*. To see this, take the lists that are always *B*, except that after *u* the letter *z* is offered in place of *y*, and after *uz* the given lists follow. By the theorem of the paper they leave at least T words, and compared with constant lists only this branch has changed.
2. *One word u.* Let *b* be the last letter of *u*. Then *f*(*ub*) = 0. So step 1 shows that each letter *z* of *L* outside *B* has at least as many continuations as the average of *f*(*uy*) over the *q* − 1 letters *y* ≠ *b* of *B*, which is *f*(*u*)/(*q* − 1). There are *r* such letters. Each letter *y* of *L* in *B* has at least *f*(*uy*).
3. *Sum over u.* The sum of all *f*(*u*) is T. For a fixed letter *y* the sum of *f*(*uy*) over all *u* is T/*q*, because the letters of *B* can be exchanged. So we get at least (*q* − *r*)T/*q* + *r*T/(*q* − 1) = T + *r*T/(*q*(*q* − 1)) words.

For *n* = 2 and *s* = 1 there are *q*² pairs of letters, of which *q* − *r* are squares, and T = *q*² − *q*. ∎

The proof uses only that constant lists leave the fewest words. So the statement also holds for *q* = 3, by the theorem in [Square-free words from adaptive lists](../three-letters/); there the smallest factor is 7/6. The case *q* = 3 of the statement here has not been checked in Lean.

## Lean

[`Check/FirstChange.lean`](../../lean/Check/FirstChange.lean) has the definitions and the two statements, [`LargeLists/Change.lean`](../../lean/LargeLists/Change.lean) the proof. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `CheckFirstChange.first_change` | The inequality, multiplied by *q*(*q* − 1), for all *q* ≥ 4. |
| `CheckFirstChange.first_change_sharp` | Equality for *n* = 2. |

```sh
cd lean
lake exe cache get
lake build Check.FirstChange       # prints the axiom reports; builds the proof for four letters first
```

Comparator accepted both statements against [`Challenge/FirstChange.lean`](../../lean/Challenge/FirstChange.lean), which needs only Mathlib, with Lean's own kernel and with the independent checker NanoDa (28 December 2026, 20 minutes, 5.6 GiB); the configuration is [`comparator/first-change.json`](../../lean/comparator/first-change.json).

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the argument. Claude (Opus 5.6, Anthropic) wrote the Lean proof and this page. No human mathematical review is claimed.
