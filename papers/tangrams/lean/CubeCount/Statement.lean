import Mathlib

/-! # Statement

Everything the final theorems mention is defined here from Mathlib only. -/

namespace CubeCount

/-- The hypercube graph `Q_d`: 0/1 words of length `d`, adjacent when they differ in exactly one
coordinate. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The Hamilton cycles of `Q_d`, each given by its set of (undirected) edges. -/
def hamiltonCycles (d : ℕ) : Set (Finset (Sym2 (Fin d → Bool))) :=
  {E | ∃ (v : Fin d → Bool) (w : (cube d).Walk v v), w.IsHamiltonianCycle ∧ w.edges.toFinset = E}

/-- `H d` is the number of Hamilton cycles of `Q_d`, counted as edge sets. -/
noncomputable def H (d : ℕ) : ℕ := (hamiltonCycles d).ncard

end CubeCount
