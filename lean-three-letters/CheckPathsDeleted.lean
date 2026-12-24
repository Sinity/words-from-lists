module

public import PathsDeleted

/-!
# Nonrepetitive colourings of graphs that are paths except for some vertices

The statements use Mathlib only.
-/

@[expose] public section

namespace CheckPathsDeleted

open Finset
open scoped Classical

variable {V : Type*} {α : Type}

/-- The colouring `c` is nonrepetitive: on every path with `2 * t > 0` vertices `p 0, p 1, …` the
colours of the two halves differ somewhere. -/
def Nonrepetitive (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ (t : ℕ) (p : ℕ → V), 0 < t → Set.InjOn p (Set.Iio (2 * t)) →
    (∀ i, i + 1 < 2 * t → G.Adj (p i) (p (i + 1))) → ∃ i < t, c (p i) ≠ c (p (t + i))

/-- If deleting the `k` vertices of `S` leaves disjoint paths, then the graph has a nonrepetitive
colouring from any lists of `k + 3` colours. The paths are given as lists: every vertex outside `S`
is in one of them, no vertex occurs twice, and adjacent vertices outside `S` are neighbours in one
of the lists. -/
theorem exists_nonrepetitive (G : SimpleGraph V) (S : Finset V) (paths : List (List V))
    (nodup : paths.flatten.Nodup) (cover : ∀ v ∉ S, v ∈ paths.flatten)
    (adj : ∀ u ∉ S, ∀ v ∉ S, G.Adj u v → ∃ p ∈ paths, [u, v] <:+: p ∨ [v, u] <:+: p)
    (L : V → Finset α) (lists : ∀ v, #S + 3 ≤ #(L v)) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c :=
  PathsDeleted.exists_nonrepetitive G S paths nodup cover adj L lists

/-- Four colours are enough for a path with one more vertex `none`, joined to any of its
vertices. -/
theorem path_and_vertex {m : ℕ} (G : SimpleGraph (Option (Fin m)))
    (adj : ∀ i j : Fin m, G.Adj (some i) (some j) → j.val = i.val + 1 ∨ i.val = j.val + 1)
    (L : Option (Fin m) → Finset α) (lists : ∀ v, 4 ≤ #(L v)) :
    ∃ c : Option (Fin m) → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c :=
  PathsDeleted.path_and_vertex G adj L lists

/-- Four colours are enough for a cycle with one chord, from `a` to `b`. -/
theorem cycle_and_chord {n : ℕ} [NeZero n] (a b : ZMod n) (G : SimpleGraph (ZMod n))
    (adj : ∀ i j, G.Adj i j → j = i + 1 ∨ i = j + 1 ∨ s(i, j) = s(a, b))
    (L : ZMod n → Finset α) (lists : ∀ v, 4 ≤ #(L v)) :
    ∃ c : ZMod n → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c :=
  PathsDeleted.cycle_and_chord a b G adj L lists

end CheckPathsDeleted

#print axioms CheckPathsDeleted.exists_nonrepetitive
#print axioms CheckPathsDeleted.path_and_vertex
#print axioms CheckPathsDeleted.cycle_and_chord
