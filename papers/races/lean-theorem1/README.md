# Lean proofs of Theorems 1 and 2

This pinned Lean 4.37.1 project proves `Races.bestReply`, the complete statement of Theorem 1 in [Races between order patterns](../races.pdf), for every atomless probability distribution on the real line.

The author build passed on 30 December 2026. `#print axioms Races.bestReply` reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, added axiom or `native_decide`.

An independent session compared `Statement.lean` clause by clause with paper Theorem 1. The statements match.

Run these commands from this directory.

```sh
lake exe cache get
lake build Races30
lake build Races30.StopMain Races30.StopCorollary
```

The files under `Races30/` include split finite certificates. They are checked directly by Lean's kernel; no generator or Python program is needed for the build.

## Theorem 2 and the corollary

For every opening pattern of length k ≥ 3 and every atomless real observation law, [every_stopping_time](Races30/StopMain.lean) proves equal joint win probabilities 1/k! at n = k and a strict rotation advantage at every n > k. For k ≥ 12 and every n > k, the conditioning event has positive probability and the conditional rotation win probability differs from

> 1/2 + (2 + σ − ε)/(4k)

by at most 20/k². Here σ marks the monotone patterns and ε marks M, odd-length Z and their complements. [Overall](Races30/StopOverall.lean) gives error at most 22/k² for the whole race. [Criterion and corollary](Races30/StopCorollary.lean) characterize when rotation is best for k ≥ 4 and give the two advantage bounds for k ≥ 12. Choosing M gives the minimum asymptotic as a consequence.

The [paper notes](../README.md#what-is-verified) correct the timing qualification in two sentences following the theorem. The author builds used only the three standard axioms in the [reports](stopping-axioms.txt). A separate AI session compared the declarations with the manuscript. Sinity directed the work. OpenAI Codex formalized the stopping-time results, building on the previous project and the general expansion credited to Anthropic Claude.
