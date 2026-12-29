import Tangrams.Chunks
import CubeCount.Walks

/-! # Words from Hamilton cycles

`H p` cycles give `H p` different words with `2 ^ p - 1` letters without tangrams, and one cycle gives the
markers. -/

namespace Tangrams
open List CubeCount

variable {d : ℕ}

/-- The walk `f` with the letters `g` goes around a Hamilton cycle with the edges `E` again and again,
starting at the vertex 0. -/
structure Tour (E : Finset (Sym2 (Fin d → Bool))) (f : ℕ → Fin d → Bool) (g : ℕ → Fin d) : Prop where
  zero : f 0 = fun _ => false
  step : ∀ i, f (i + 1) = CubeCount.flip (g i) (f i)
  close : f (2 ^ d) = f 0
  far : ∀ i n, 0 < n → f (i + n) = f i → 2 ^ d ≤ n
  edges : ∀ e, e ∈ E ↔ ∃ i < 2 ^ d, s(f i, f (i + 1)) = e

theorem exists_tour {E : Finset (Sym2 (Fin d → Bool))} (h : E ∈ hamiltonCycles d) :
    ∃ f g, Tour E f g := by
  obtain ⟨v, w, hw, rfl⟩ := h
  let o : Fin d → Bool := fun _ => false
  have ho : o ∈ w.support := hw.mem_support o
  let c := w.rotate o ho
  have hc : c.IsHamiltonianCycle := (SimpleGraph.Walk.isHamiltonianCycle_rotate ho).mpr hw
  have hce : ∀ e, e ∈ c.edges ↔ e ∈ w.edges := fun e => (w.rotate_edges o ho).perm.mem_iff
  have hl : c.length = 2 ^ d := by rw [hc.length_eq]; simp
  have hN : 0 < 2 ^ d := by positivity
  let f : ℕ → Fin d → Bool := fun i => c.getVert (i % 2 ^ d)
  have hf : ∀ i, f (i + 1) = c.getVert (i % 2 ^ d + 1) := by
    intro i
    simp only [f]
    by_cases h : i % 2 ^ d + 1 < 2 ^ d
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h]
    · have h1 := Nat.mod_lt i hN
      have h2 : i % 2 ^ d + 1 = 2 ^ d := by omega
      have h3 : (i + 1) % 2 ^ d = 0 := by
        have := Nat.div_add_mod' i (2 ^ d)
        rw [show i + 1 = (i / 2 ^ d + 1) * 2 ^ d by rw [add_mul, one_mul]; omega]
        exact Nat.mul_mod_left _ _
      rw [h3, h2, SimpleGraph.Walk.getVert_zero, ← hl, SimpleGraph.Walk.getVert_length]
  have hadj : ∀ i, (cube d).Adj (f i) (f (i + 1)) := by
    intro i
    rw [hf]
    exact c.adj_getVert_succ (by rw [hl]; exact Nat.mod_lt i hN)
  refine ⟨f, fun i => dir _ _ (hadj i), ?_, fun i => (flip_dir (hadj i)).symm, ?_, ?_, ?_⟩
  · simp [f, o]
  · simp [f]
  · intro i n hn h
    have h1 := hc.isCycle.getVert_injOn' (by rw [Set.mem_Iio, hl]; have := Nat.mod_lt (i + n) hN; omega)
      (by rw [Set.mem_Iio, hl]; have := Nat.mod_lt i hN; omega) h
    have h2 : 2 ^ d ∣ n := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right i n)).mp h1.symm
      simpa using this
    exact Nat.le_of_dvd hn h2
  · intro e
    rw [mem_toFinset, ← hce]
    induction e using Sym2.ind with
    | _ x y =>
      rw [c.mk_mem_edges_iff_exists, hl]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [hf, show f i = c.getVert (i % 2 ^ d) from rfl, Nat.mod_eq_of_lt hi]

theorem parity {f : ℕ → Fin d → Bool} {g : ℕ → Fin d} (h : ∀ i, f (i + 1) = CubeCount.flip (g i) (f i))
    (n i : ℕ) (x : Fin d) : f (i + n) x = f i x ↔ (mk g i n).count x % 2 = 0 := by
  induction n generalizing i with
  | zero => simp [mk]
  | succ n ih =>
    have h1 := ih (i + 1)
    rw [show i + 1 + n = i + (n + 1) by ring, h] at h1
    rw [mk, count_cons]
    by_cases hx : g i = x
    · subst hx
      rw [flip_same] at h1
      simp only [beq_self_eq_true, ite_true]
      have h2 : f (i + (n + 1)) (g i) = f i (g i) ↔ ¬ f (i + (n + 1)) (g i) = !f i (g i) := by
        cases f (i + (n + 1)) (g i) <;> cases f i (g i) <;> simp
      rw [h2, h1]; omega
    · rw [flip_ne (Ne.symm hx)] at h1
      rw [h1]
      simp [hx]

/-- The letters of a tour: closed blocks are long. -/
theorem tour_far {E : Finset (Sym2 (Fin d → Bool))} {f : ℕ → Fin d → Bool} {g : ℕ → Fin d}
    (h : Tour E f g) (i n : ℕ) (hn : 0 < n) (he : EvenWord (mk g i n)) : 2 ^ d ≤ n :=
  h.far i n hn (funext fun x => (parity h.step n i x).mpr (he x))

theorem mk_inj {β : Type*} {g g' : ℕ → β} {n i : ℕ} (h : mk g i n = mk g' i n) :
    ∀ j < n, g (i + j) = g' (i + j) := by
  induction n generalizing i with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [mk, mk, cons.injEq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := ih h.2 j (by omega)
      rwa [show i + 1 + j = i + (j + 1) by ring] at this

/-- **`H p` words without tangrams.** -/
theorem cycle_words (p : ℕ) : ∃ P : Finset (List (Fin p)), P.card = H p ∧
    (∀ x ∈ P, x.length + 1 = 2 ^ p) ∧ ∀ x ∈ P, Free x := by
  classical
  have hfin : (hamiltonCycles p).Finite := Set.toFinite _
  choose F G hT using fun E (h : E ∈ hamiltonCycles p) => exists_tour h
  have hm : ∀ E : hfin.toFinset, E.1 ∈ hamiltonCycles p := fun E => by simpa using E.2
  have hN : 0 < 2 ^ p := by positivity
  refine ⟨hfin.toFinset.attach.image fun E => mk (G E.1 (hm E)) 0 (2 ^ p - 1), ?_, ?_, ?_⟩
  · refine (Finset.card_image_of_injective _ ?_).trans
      (by rw [Finset.card_attach, H, Set.ncard_eq_toFinset_card _ hfin])
    intro E E' h
    have h1 := hT E.1 (hm E)
    have h2 := hT E'.1 (hm E')
    have h3 := mk_inj h
    have h4 : ∀ i ≤ 2 ^ p, F E.1 (hm E) i = F E'.1 (hm E') i := by
      have : ∀ i < 2 ^ p, F E.1 (hm E) i = F E'.1 (hm E') i := by
        intro i
        induction i with
        | zero => intro _; rw [h1.zero, h2.zero]
        | succ i ih =>
          intro hi
          have := h3 i (by omega)
          rw [zero_add] at this
          rw [h1.step, h2.step, ih (by omega), this]
      intro i hi
      rcases hi.lt_or_eq with hi | rfl
      · exact this i hi
      · rw [h1.close, h2.close, this 0 hN]
    refine Subtype.ext (Finset.ext fun e => ?_)
    rw [h1.edges, h2.edges]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [h4 i hi.le, h4 (i + 1) hi]
  · intro x hx
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hx
    rw [length_mk]; omega
  · intro x hx a f z h hf he
    obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2⟩ := mk_block h
    rw [h1] at he
    have := tour_far (hT E.1 (hm E)) _ _ (length_pos_iff.mpr hf) he
    omega

/-- **The markers.** -/
theorem markers {a : ℕ} (h : 0 < H a) :
    ∃ g : ℕ → Fin a, ∀ i n, 0 < n → EvenWord (mk g i n) → 2 ^ a ≤ n := by
  have : (hamiltonCycles a).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    rw [H, h0, Set.ncard_empty] at h
    exact absurd h (lt_irrefl _)
  obtain ⟨E, hE⟩ := this
  obtain ⟨f, g, hT⟩ := exists_tour hE
  exact ⟨g, tour_far hT⟩

end Tangrams
