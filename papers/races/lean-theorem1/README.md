# Lean proof of Theorem 1

This pinned Lean 4.37.1 project proves `Races.bestReply`, the complete statement of Theorem 1 in [Races between order patterns](../races.pdf), for every atomless probability distribution on the real line.

The author build passed as job 45897 on 30 December 2026. `#print axioms Races.bestReply` reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, added axiom or `native_decide`.

An independent session compared `Statement.lean` clause by clause with paper Theorem 1. The statements match. Theorem 2, the asymptotic corollary and the whole paper are outside this project's scope.

Compile from this directory:

```sh
lake exe cache get
lake build Races30
```

The 375 files under `Races30/` include split finite certificates. They are checked directly by Lean's kernel; no generator or Python program is needed for the build.
