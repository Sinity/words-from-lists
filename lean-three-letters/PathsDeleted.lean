module

public import Cycles
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Nonrepetitive colourings of graphs that are paths except for some vertices

If deleting the vertices of a finite set `S` from a graph leaves disjoint paths, then lists of
`#S + 3` colours are enough for a nonrepetitive colouring. The vertices of `S` get different
colours, and these are deleted from all other lists. The theorem on lists of three letters colours
the paths, one after the other.
-/

@[expose] public section

namespace PathsDeleted

open Finset OMA.S_square_free_words_from_three_letter_lists
open scoped Classical

variable {V : Type*} {α : Type}

/-- On every path with `2 * t > 0` vertices `p 0, p 1, …` the colours of the two halves differ
somewhere. -/
def Nonrepetitive (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ (t : ℕ) (p : ℕ → V), 0 < t → Set.InjOn p (Set.Iio (2 * t)) →
    (∀ i, i + 1 < 2 * t → G.Adj (p i) (p (i + 1))) → ∃ i < t, c (p i) ≠ c (p (t + i))

/-- Different colours for the vertices of a finite set. -/
lemma exists_injOn (a : α) (L : V → Finset α) (S : Finset V) (hL : ∀ v ∈ S, #S ≤ #(L v)) :
    ∃ g : V → α, (∀ v ∈ S, g v ∈ L v) ∧ Set.InjOn g S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ a, by simp, by simp⟩
  | insert u S hu ih =>
    rw [card_insert_of_notMem hu] at hL
    obtain ⟨g, h1, h2⟩ := ih fun v hv ↦ (Nat.le_succ _).trans (hL v (mem_insert_of_mem hv))
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card
      (card_image_le.trans_lt (hL u (mem_insert_self u S)) : #(S.image g) < #(L u))
    have old {v : V} (hv : v ∈ S) : Function.update g u b v = g v :=
      Function.update_of_ne (fun h : v = u ↦ hu (h ▸ hv)) _ _
    have new {v : V} (hv : v ∈ S) : g v ≠ b := fun h ↦ hb' (h ▸ mem_image_of_mem g hv)
    refine ⟨Function.update g u b, fun v hv ↦ ?_, fun v hv w hw h ↦ ?_⟩
    · rcases mem_insert.mp hv with rfl | hv
      · rwa [Function.update_self]
      · rw [old hv]
        exact h1 v hv
    · rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv' <;>
        rcases mem_insert.mp (mem_coe.mp hw) with rfl | hw'
      · rfl
      · rw [Function.update_self, old hw'] at h
        exact absurd h.symm (new hw')
      · rw [Function.update_self, old hv'] at h
        exact absurd h (new hv')
      · rw [old hv', old hw'] at h
        exact h2 hv' hw' h

/-- A sequence of numbers with steps of size one that does not turn back. -/
lemma run {q : ℕ → ℕ} {n : ℕ} (step : ∀ i, i + 1 < n → q (i + 1) = q i + 1 ∨ q i = q (i + 1) + 1)
    (ne : ∀ i, i + 2 < n → q (i + 2) ≠ q i) :
    (∀ i < n, q i = q 0 + i) ∨ ∀ i < n, q i + i = q 0 := by
  by_cases h0 : 1 < n ∧ q 0 = q 1 + 1
  · refine .inr fun i hi ↦ ?_
    have down (i : ℕ) (hi : i + 1 < n) : q i = q (i + 1) + 1 := by
      induction i with
      | zero => exact h0.2
      | succ i ih =>
        have h1 := ih (by omega)
        have h2 := ne i hi
        have h3 : q (i + 2) = q (i + 1) + 1 ∨ q (i + 1) = q (i + 2) + 1 := step (i + 1) hi
        change q (i + 1) = q (i + 2) + 1
        omega
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := down i hi
      omega
  · refine .inl fun i hi ↦ ?_
    have up (i : ℕ) (hi : i + 1 < n) : q (i + 1) = q i + 1 := by
      induction i with
      | zero => exact (step 0 hi).resolve_right fun h ↦ h0 ⟨hi, h⟩
      | succ i ih =>
        have h1 := ih (by omega)
        have h2 := ne i hi
        have h3 : q (i + 2) = q (i + 1) + 1 ∨ q (i + 1) = q (i + 2) + 1 := step (i + 1) hi
        change q (i + 2) = q (i + 1) + 1
        omega
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := up i hi
      omega

/-- **The colouring.** The vertices outside `S` have different places `f v < m`, and adjacent ones
have neighbouring places. -/
theorem exists_colouring (G : SimpleGraph V) (S : Finset V) (L : V → Finset α)
    (hL : ∀ v, #S + 3 ≤ #(L v)) (f : V → ℕ) (m : ℕ) (lt : ∀ v ∉ S, f v < m)
    (inj : ∀ u ∉ S, ∀ v ∉ S, f u = f v → u = v)
    (adj : ∀ u ∉ S, ∀ v ∉ S, G.Adj u v → f v = f u + 1 ∨ f u = f v + 1) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, fun _ p ↦ isEmptyElim (p 0)⟩
  obtain ⟨a₀, -⟩ := card_pos.mp (show 0 < #(L v₀) by have := hL v₀; omega)
  obtain ⟨g, g1, g2⟩ := exists_injOn a₀ L S fun v _ ↦ (Nat.le_add_right _ 3).trans (hL v)
  let B := S.image g
  let R (i : ℕ) : Finset α := if h : ∃ v, v ∉ S ∧ f v = i then L h.choose \ B else L v₀
  have hR (i : ℕ) : 3 ≤ #(R i) := by
    by_cases h : ∃ v, v ∉ S ∧ f v = i
    · simp only [R, dite_eq_left h]
      have h1 := le_card_sdiff B (L h.choose)
      have h2 : #B ≤ #S := card_image_le
      have h3 := hL h.choose
      omega
    · simp only [R, dite_eq_right h]
      have := hL v₀
      omega
  obtain ⟨W, hW, hw⟩ := SquareFreeCycles.three_letters (m := m) (fun u ↦ R u.length)
    fun u _ ↦ hR u.length
  obtain ⟨w, hwW⟩ := card_pos.mp ((SquareFreeRigidity.ternaryCount_pos m).trans_le hW)
  obtain ⟨sq, mem⟩ := hw w hwW
  have word {v : V} (hv : v ∉ S) : w ⟨f v, lt v hv⟩ ∈ L v \ B := by
    have h1 : w ⟨f v, lt v hv⟩ ∈ R (f v) := by
      simpa [(lt v hv).le] using mem ⟨f v, lt v hv⟩
    have h : ∃ u, u ∉ S ∧ f u = f v := ⟨v, hv, rfl⟩
    simp only [R, dite_eq_left h] at h1
    rwa [inj _ h.choose_spec.1 v hv h.choose_spec.2] at h1
  let c (v : V) : α := if h : v ∈ S then g v else w ⟨f v, lt v h⟩
  have c_in {v : V} (hv : v ∈ S) : c v = g v := dite_eq_left hv
  have c_out {v : V} (hv : v ∉ S) {x : ℕ} (hx : x < m) (h : f v = x) : c v = w ⟨x, hx⟩ := by
    subst h
    exact dite_eq_right hv
  have once {s v : V} (hs : s ∈ S) (h : c v = c s) : v = s := by
    by_cases hv : v ∈ S
    · rw [c_in hv, c_in hs] at h
      exact g2 hv hs h
    · rw [c_out hv (lt v hv) rfl, c_in hs] at h
      exact absurd (h ▸ mem_image_of_mem g hs) (mem_sdiff.mp (word hv)).2
  refine ⟨c, fun v ↦ ?_, fun t p ht hp step ↦ ?_⟩
  · by_cases hv : v ∈ S
    · rw [c_in hv]
      exact g1 v hv
    · rw [c_out hv (lt v hv) rfl]
      exact (mem_sdiff.mp (word hv)).1
  by_contra! rep
  have eq_of {i j : ℕ} (hi : i < 2 * t) (hj : j < 2 * t) (h : p i = p j) : i = j := hp hi hj h
  have off (i : ℕ) (hi : i < 2 * t) : p i ∉ S := by
    intro hs
    rcases Nat.lt_or_ge i t with h | h
    · have := eq_of (by omega) hi (once hs (rep i h).symm)
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have := eq_of (by omega) hi (once hs (rep j (by omega)))
      omega
  rcases run (q := fun i ↦ f (p i)) (n := 2 * t)
    (fun i hi ↦ adj _ (off i (by omega)) _ (off (i + 1) hi) (step i hi))
    (fun i hi h ↦ by
      have := eq_of hi (by omega) (inj _ (off (i + 2) hi) _ (off i (by omega)) h)
      omega) with h | h
  · have h1 := lt _ (off (2 * t - 1) (by omega))
    have h2 := h (2 * t - 1) (by omega)
    obtain ⟨j, hj⟩ := sq (f (p 0)) t ht (by omega)
    have hjt := j.isLt
    have h3 := h j (by omega)
    have h4 := h (t + j) (by omega)
    refine hj ?_
    rw [← c_out (off j (by omega)) _ h3, ← c_out (off (t + j) (by omega)) _ (by omega)]
    exact rep j hjt
  · have h1 := lt _ (off 0 (by omega))
    have h2 := h (2 * t - 1) (by omega)
    obtain ⟨j, hj⟩ := sq (f (p (2 * t - 1))) t ht (by omega)
    have hjt := j.isLt
    have h3 := h (t + (t - 1 - j)) (by omega)
    have h4 := h (t - 1 - j) (by omega)
    refine hj ?_
    rw [← c_out (off (t + (t - 1 - j)) (by omega)) _ (by omega),
      ← c_out (off (t - 1 - j) (by omega)) _ (by omega)]
    exact (rep (t - 1 - j) (by omega)).symm

/-! ### Disjoint paths as lists -/

lemma idxOf_succ {l : List V} (hl : l.Nodup) {u v : V} (h : [u, v] <:+: l) :
    l.idxOf v = l.idxOf u + 1 := by
  obtain ⟨a, b, rfl⟩ := h
  rw [List.append_assoc, List.nodup_append] at hl
  obtain ⟨-, h1, h2⟩ := hl
  have hu : u ∉ a := fun h ↦ h2 u h u (by simp) rfl
  have hv : v ∉ a := fun h ↦ h2 v h v (by simp) rfl
  have huv : u ≠ v := by
    rintro rfl
    simp at h1
  rw [List.append_assoc, List.idxOf_append_of_notMem hu, List.idxOf_append_of_notMem hv]
  simp [List.idxOf_cons_ne _ huv]

/-- **The theorem.** The lists `paths` are the paths that are left without `S`: every other vertex
is in exactly one of them, once, and adjacent vertices are neighbours in one of them. -/
theorem exists_nonrepetitive (G : SimpleGraph V) (S : Finset V) (paths : List (List V))
    (nodup : paths.flatten.Nodup) (cover : ∀ v ∉ S, v ∈ paths.flatten)
    (adj : ∀ u ∉ S, ∀ v ∉ S, G.Adj u v → ∃ p ∈ paths, [u, v] <:+: p ∨ [v, u] <:+: p)
    (L : V → Finset α) (hL : ∀ v, #S + 3 ≤ #(L v)) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c := by
  refine exists_colouring G S L hL (fun v ↦ paths.flatten.idxOf v) paths.flatten.length
    (fun v hv ↦ List.idxOf_lt_length_of_mem (cover v hv))
    (fun u hu v _ h ↦ (List.idxOf_inj (cover u hu)).mp h) fun u hu v hv hA ↦ ?_
  obtain ⟨p, hp, h | h⟩ := adj u hu v hv hA
  · exact .inl (idxOf_succ nodup (h.trans (List.infix_of_mem_flatten hp)))
  · exact .inr (idxOf_succ nodup (h.trans (List.infix_of_mem_flatten hp)))

/-! ### Two examples -/

/-- A path with one more vertex, which may be joined to any vertices of the path. -/
theorem path_and_vertex {m : ℕ} (G : SimpleGraph (Option (Fin m)))
    (adj : ∀ i j : Fin m, G.Adj (some i) (some j) → j.val = i.val + 1 ∨ i.val = j.val + 1)
    (L : Option (Fin m) → Finset α) (hL : ∀ v, 4 ≤ #(L v)) :
    ∃ c : Option (Fin m) → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c := by
  have out {v : Option (Fin m)} (hv : v ∉ ({none} : Finset (Option (Fin m)))) : ∃ i, v = some i :=
    Option.ne_none_iff_exists'.mp fun h ↦ hv (mem_singleton.mpr h)
  refine exists_colouring G {none} L (by simpa using hL) (fun v ↦ v.elim 0 Fin.val) m
    (fun v hv ↦ ?_) (fun u hu v hv h ↦ ?_) fun u hu v hv hA ↦ ?_
  · obtain ⟨i, rfl⟩ := out hv
    exact i.isLt
  · obtain ⟨i, rfl⟩ := out hu
    obtain ⟨j, rfl⟩ := out hv
    exact congrArg some (Fin.ext h)
  · obtain ⟨i, rfl⟩ := out hu
    obtain ⟨j, rfl⟩ := out hv
    exact adj i j hA

/-- A cycle with one chord, from `a` to `b`. -/
theorem cycle_and_chord {n : ℕ} [NeZero n] (a b : ZMod n) (G : SimpleGraph (ZMod n))
    (adj : ∀ i j, G.Adj i j → j = i + 1 ∨ i = j + 1 ∨ s(i, j) = s(a, b))
    (L : ZMod n → Finset α) (hL : ∀ v, 4 ≤ #(L v)) :
    ∃ c : ZMod n → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive G c := by
  have next {u : ZMod n} (hu : u ≠ a) : (u + 1 - (a + 1)).val = (u - (a + 1)).val + 1 := by
    have h1 : u + 1 - (a + 1) = (((u - (a + 1)).val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    have h2 : (u - (a + 1)).val + 1 ≠ n := fun h2 ↦ by
      rw [h2, ZMod.natCast_self, add_sub_add_right_eq_sub] at h1
      exact hu (sub_eq_zero.mp h1)
    have h3 := ZMod.val_lt (u - (a + 1))
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine exists_colouring G {a} L (by simpa using hL) (fun v ↦ (v - (a + 1)).val) n
    (fun v _ ↦ ZMod.val_lt _) (fun u _ v _ h ↦ sub_left_injective (ZMod.val_injective n h))
    fun u hu v hv hA ↦ ?_
  rw [mem_singleton] at hu hv
  rcases adj u v hA with rfl | rfl | h
  · exact .inl (next hu)
  · exact .inr (next hv)
  · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
    exacts [absurd h hu, absurd h hv]

end PathsDeleted
