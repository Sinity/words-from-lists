import CubeCount.Join
import CubeCount.Walks

/-! # Hamilton cycles as cyclic permutations

`cyclic_edges`: the edges of a permutation along edges of a graph with a single cycle form a Hamilton
cycle in the sense of Mathlib. `exists_perm`: every Hamilton cycle comes from such a permutation. -/

namespace CubeCount
open Finset Equiv Equiv.Perm SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem exists_walk : ∀ (n : ℕ) (f : ℕ → V), (∀ k, Γ.Adj (f k) (f (k + 1))) →
    ∃ p : Γ.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i
  | 0, f, _ => ⟨Walk.nil, rfl, fun i hi => by rw [Nat.le_zero.mp hi]; rfl⟩
  | n + 1, f, hf => by
    obtain ⟨q, h1, h2⟩ := exists_walk n (fun k => f (k + 1)) fun k => hf (k + 1)
    refine ⟨Walk.cons (hf 0) q, by rw [Walk.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [Walk.getVert_cons_succ]; exact h2 i (by omega)

theorem cyclic_edges (h3 : 3 ≤ Fintype.card V) {τ : Perm V} (h1 : ∀ v, Γ.Adj v (τ v))
    (h2 : ∀ v w, τ.SameCycle v w) :
    ∃ (v : V) (p : Γ.Walk v v), p.IsHamiltonianCycle ∧ p.edges.toFinset = edges τ := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set N := Fintype.card V with hN
  -- the cycle has `N` steps
  have hmove : ∀ w, τ w ≠ w := fun w e => (h1 w).ne e.symm
  have hcyc : τ.IsCycle := ⟨v, hmove v, fun w _ => h2 v w⟩
  have hsupp : τ.supportFinset = univ := by ext w; simp [hmove w]
  have hord : orderOf τ = N := by rw [hcyc.orderOf, hsupp, card_univ]
  obtain ⟨p, p1, p2⟩ := exists_walk (Γ := Γ) N (fun k => (τ ^ k) v) fun k => by
    rw [pow_succ', Perm.mul_apply]; exact h1 _
  have e0 : (τ ^ 0) v = v := rfl
  have eN : (τ ^ N) v = v := by rw [← hord, pow_orderOf_eq_one]; rfl
  let q : Γ.Walk v v := p.copy e0 eN
  have q1 : q.length = N := by simp [q, p1]
  have q2 : ∀ i ≤ N, q.getVert i = (τ ^ i) v := fun i hi => by simp [q, p2 i hi]
  have hq : ¬q.Nil := fun h => by have := h.length_eq_zero; omega
  have q3 : ∀ w, ∃ k, k < N ∧ (τ ^ k) v = w := fun w => by
    obtain ⟨k, hk, h⟩ := (h2 v w).exists_pow_eq'
    exact ⟨k, hord ▸ hk, h⟩
  refine ⟨v, q, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Nat.card_eq_fintype_card]
    refine ⟨?_, h3⟩
    rw [Walk.isHamiltonian_iff_support_get_bijective]
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun w => ?_, ?_⟩
    · obtain ⟨k, hk, hw⟩ := q3 w
      have : w ∈ q.tail.support := by
        rcases k.eq_zero_or_pos with rfl | hk0
        · have := q.tail.end_mem_support
          rw [← hw]; exact this
        · have := q.tail.getVert_mem_support (k - 1)
          rw [Walk.getVert_tail, Nat.sub_add_cancel hk0, q2 k hk.le, hw] at this
          exact this
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp this
      exact ⟨i, hi⟩
    · have := q.length_tail_add_one hq
      rw [Fintype.card_fin, Walk.length_support, this, q1]
  · ext e
    induction e with | mk a b =>
    rw [List.mem_toFinset, Walk.mk_mem_edges_iff_exists, mem_edges, q1]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [q2 i hi.le, q2 (i + 1) hi, pow_succ', Perm.mul_apply, Sym2.eq_iff] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · have : ∀ a b, τ a = b → ∃ i < N, s(q.getVert i, q.getVert (i + 1)) = s(a, b) := by
        intro a b h
        obtain ⟨k, hk, ha⟩ := q3 a
        refine ⟨k, hk, ?_⟩
        rw [q2 k hk.le, q2 (k + 1) hk, pow_succ', Perm.mul_apply, ha, h]
      rintro (h | h)
      · exact this a b h
      · obtain ⟨i, hi, h⟩ := this b a h
        exact ⟨i, hi, by rw [h, Sym2.eq_swap]⟩

theorem exists_perm {v : V} {p : Γ.Walk v v} (hp : p.IsHamiltonianCycle) :
    ∃ τ : Perm V, (∀ w, Γ.Adj w (τ w)) ∧ edges τ = p.edges.toFinset := by
  set l := p.tail.support with hl
  have hnil := hp.isCycle.not_nil
  have nd : l.Nodup := hp.isHamiltonian_tail.isPath.support_nodup
  have len : l.length = p.length := by
    rw [hl, Walk.length_support, p.length_tail_add_one hnil]
  have get : ∀ i (h : i < l.length), l[i] = p.getVert (i + 1) := by
    intro i h
    rw [← Walk.getVert_tail]
    exact Walk.support_getElem_eq_getVert _ h
  have hmem : ∀ w, ∃ i, ∃ h : i < l.length, l[i] = w := fun w =>
    List.mem_iff_getElem.mp (hp.isHamiltonian_tail.mem_support w)
  -- one step
  have step : ∀ i, i < p.length → ∃ j < p.length, l.formPerm (p.getVert (i + 1)) =
      p.getVert (j + 1) ∧ p.getVert (i + 1) = p.getVert j := by
    intro i hi
    have hi' : i < l.length := by rw [len]; exact hi
    have h1 := List.formPerm_apply_getElem l nd i hi'
    rw [get, get] at h1
    refine ⟨(i + 1) % l.length, by rw [← len]; exact Nat.mod_lt _ (by omega), h1, ?_⟩
    by_cases h2 : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt h2]
    · have : i + 1 = p.length := by omega
      rw [this, len, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
  refine ⟨l.formPerm, fun w => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hmem w
    obtain ⟨j, hj, h1, h2⟩ := step i (by omega)
    rw [get, h1, h2]
    exact p.adj_getVert_succ hj
  · -- both sides have the same elements
    have sub : edges l.formPerm ⊆ p.edges.toFinset := by
      intro e he
      obtain ⟨w, _, rfl⟩ := mem_image.mp he
      obtain ⟨i, hi, rfl⟩ := hmem w
      obtain ⟨j, hj, h1, h2⟩ := step i (by omega)
      rw [List.mem_toFinset, get, h1, Walk.mk_mem_edges_iff_exists]
      exact ⟨j, hj, by rw [h2]⟩
    refine sub.antisymm fun e he => ?_
    induction e with | mk a b =>
    rw [List.mem_toFinset, Walk.mk_mem_edges_iff_exists] at he
    obtain ⟨j, hj, h⟩ := he
    rw [← h, mem_edges]
    left
    rcases j.eq_zero_or_pos with rfl | hj0
    · obtain ⟨m, hm⟩ : ∃ m, p.length = m + 1 := ⟨p.length - 1, by omega⟩
      have h1 := List.formPerm_apply_getElem l nd m (by omega)
      rw [get, get] at h1
      have : (m + 1) % l.length = 0 := by rw [len, hm, Nat.mod_self]
      rw [this, ← hm, Walk.getVert_length] at h1
      rw [Walk.getVert_zero]
      exact h1
    · have h1 := List.formPerm_apply_getElem l nd (j - 1) (by omega)
      rw [get, get] at h1
      rw [Nat.sub_add_cancel hj0, Nat.mod_eq_of_lt (by omega)] at h1
      exact h1

end CubeCount
