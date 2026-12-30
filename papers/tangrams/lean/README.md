# Lean 4 proof: Words that avoid tangrams (Theorem 1)

Complete, unconditional Lean 4.37.1 proof of Theorem 1 of `words-that-avoid-tangrams.tex`.

- **Statement:** `Tangrams.TheoremOne` and `Tangrams.WellDefined` in `Tangrams/Statement.lean` (Mathlib definitions only).
- **Main theorems:** `Tangrams.theorem_one`, `Tangrams.well_defined`, `Tangrams.K_growth`, `Tangrams.t_formula`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared against `words-that-avoid-tangrams.tex` by an independent AI session. No human mathematical review.

## Shared dependency

Lake fetches [CubeCount and RegularPieces](https://github.com/Sinity/hamilton-cycles/tree/bb1a68a512fca46ec37f09c238255fd19cee53f9/cube-cycles/lean) at the exact revision in the manifest. The source is public under [Apache 2.0](https://github.com/Sinity/hamilton-cycles/blob/bb1a68a512fca46ec37f09c238255fd19cee53f9/LICENSE). The [RegularPieces license](RegularPieces/LICENSE) is retained here.

The [previous edition](https://github.com/Sinity/words-from-lists/tree/2559a5a197014d3468e5b01c5bce16b8bc8f6f6d/papers/tangrams/lean) included the same 18 Lean files locally. All 18 match byte for byte. The Tangrams sources and statements are unchanged. The full package built with the pinned dependency, and all four principal declarations retained the three standard axioms listed above. AI assistance was used for this packaging change.
