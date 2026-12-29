# Lean 4 proof: Words that avoid tangrams (Theorem 1)

Complete, unconditional Lean 4.37.1 proof of Theorem 1 of `words-that-avoid-tangrams.tex`.

- **Statement:** `Tangrams.TheoremOne` and `Tangrams.WellDefined` in `Tangrams/Statement.lean` (Mathlib definitions only).
- **Main theorems:** `Tangrams.theorem_one`, `Tangrams.well_defined`, `Tangrams.K_growth`, `Tangrams.t_formula`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared against `words-that-avoid-tangrams.tex` by an independent AI session. No human mathematical review.
