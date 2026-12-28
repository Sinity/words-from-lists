module

public import LargeLists.Few
public import LargeLists.Equal
public import LargeLists

@[expose] public section

/-!
# The price of a first change

All lists before place `s` are the same set `B` of `q` letters, the list at place `s ≥ 1` is `L`, and the
lists after it are arbitrary and may depend on the word. If `r` letters of `B` are missing in `L`, there
are at least `1 + r / (q (q - 1))` times as many square-free words as for constant lists (`price`). The
proof uses only that no lists of `q` letters leave fewer words than constant ones (`Least q`). For `s = 1`
and words of length 2 there is equality (`price_eq`).
-/

namespace LargeLists.Change

open Finset
open scoped Classical

variable {α : Type}

/-- Constant lists leave the fewest square-free words among all lists of `q` letters. -/
def Least (α : Type) (q : ℕ) : Prop :=
  ∀ (n : ℕ) (c : List α → Finset α), (∀ u, (c u).card = q) → wordCount q n ≤ countFrom c [] n

/-- The count depends only on the lists after extensions of `u`. -/
theorem congr {c d : List α → Finset α} (k : ℕ) (u : List α)
    (h : ∀ v, c (u ++ v) = d (u ++ v)) : countFrom c u k = countFrom d u k := by
  induction k generalizing u with
  | zero => simp [countFrom, continuations]
  | succ k ih =>
    have h0 := h []
    simp only [List.append_nil] at h0
    rw [countFrom_succ, countFrom_succ, h0]
    refine Finset.sum_congr rfl fun a _ => ih _ fun v => ?_
    simpa using h (a :: v)

/-- Replace the letter `y` after `u` by `z` and everything after `u z` by the lists `c`. -/
noncomputable def graft (B : Finset α) (c : List α → Finset α) (u : List α) (y z : α)
    (v : List α) : Finset α :=
  if v = u then insert z (B.erase y) else if (u ++ [z]) <+: v then c v else B

theorem graft_other {B : Finset α} {c : List α → Finset α} {u : List α} {y z : α} {p : List α}
    (h1 : ¬ p <+: u) (h2 : ¬ (u ++ [z]) <+: p) (h3 : ¬ p <+: u ++ [z]) (k : ℕ) :
    countFrom (graft B c u y z) p k = countFrom (fun _ => B) p k := by
  refine congr k p fun v => ?_
  have a : p ++ v ≠ u := fun e => h1 ⟨v, e⟩
  have b : ¬ (u ++ [z]) <+: p ++ v := fun e =>
    (List.prefix_or_prefix_of_prefix e (List.prefix_append p v)).elim h2 h3
  simp [graft, a, b]

theorem graft_count {B : Finset α} {c : List α → Finset α} {y z : α} (hy : y ∈ B)
    (hz : z ∉ B.erase y) (k : ℕ) (w p : List α) (hw : ∀ a ∈ w, a ∈ B) :
    countFrom (graft B c (p ++ w) y z) p (w.length + 1 + k) +
        countFrom (fun _ => B) (p ++ w ++ [y]) k =
      countFrom (fun _ => B) p (w.length + 1 + k) + countFrom c (p ++ w ++ [z]) k := by
  induction w generalizing p with
  | nil =>
    have e : ([] : List α).length + 1 + k = k + 1 := by simp [Nat.add_comm]
    rw [e, countFrom_succ, countFrom_succ]
    simp only [List.append_nil]
    have g : graft B c p y z p = insert z (B.erase y) := by simp [graft]
    rw [g, Finset.sum_insert hz, ← Finset.add_sum_erase B _ hy]
    have s1 : countFrom (graft B c p y z) (p ++ [z]) k = countFrom c (p ++ [z]) k := by
      refine congr k _ fun v => ?_
      have : p ++ [z] ++ v ≠ p := by simp
      simp [graft]
    have s2 : ∑ a ∈ B.erase y, countFrom (graft B c p y z) (p ++ [a]) k =
        ∑ a ∈ B.erase y, countFrom (fun _ => B) (p ++ [a]) k := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ne : a ≠ z := fun e => hz (e ▸ ha)
      refine graft_other ?_ ?_ ?_ k
      · intro h; have := h.length_le; simp at this
      · intro h; exact ne (by simpa using (h.eq_of_length (by simp)).symm)
      · intro h; exact ne (by simpa using h.eq_of_length (by simp))
    rw [s1, s2]
    omega
  | cons b w ih =>
    have hb : b ∈ B := hw b (by simp)
    have e : (b :: w).length + 1 + k = (w.length + 1 + k) + 1 := by simp; omega
    rw [e, countFrom_succ, countFrom_succ]
    have g : graft B c (p ++ b :: w) y z p = B := by
      have h1 : p ≠ p ++ b :: w := by simp
      have h2 : ¬ (p ++ b :: w ++ [z]) <+: p := by
        intro h; have := h.length_le; simp at this
      simp only [graft, h1, h2, ite_false]
    rw [g, ← Finset.add_sum_erase B _ hb, ← Finset.add_sum_erase B _ hb]
    have s : ∑ a ∈ B.erase b, countFrom (graft B c (p ++ b :: w) y z) (p ++ [a]) (w.length + 1 + k) =
        ∑ a ∈ B.erase b, countFrom (fun _ => B) (p ++ [a]) (w.length + 1 + k) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ne : a ≠ b := Finset.ne_of_mem_erase ha
      have key : ∀ t, ¬ p ++ [a] <+: p ++ b :: t := by
        intro t h
        rw [List.prefix_append_right_inj] at h
        exact ne (by simpa using h)
      refine graft_other (key w) ?_ ?_ _
      · intro h
        have l := h.length_le
        simp at l
      · have := key (w ++ [z]); simpa using this
    have i := ih (p ++ [b]) fun a ha => hw a (by simp [ha])
    simp only [List.append_assoc, List.singleton_append] at i ⊢
    rw [s]
    omega

section
variable {q : ℕ} {B : Finset α} {c : List α → Finset α}

/-- Below a letter `z` there are at least as many good words as below `y`, for constant lists, if `z`
is not in `B` or `z = y`. -/
theorem below (hq : Least α q) (hB : B.card = q) (hc : ∀ v, (c v).card = q) {y z : α} (hy : y ∈ B)
    (hz : z ∉ B.erase y) (k : ℕ) (u : List α) (hu : ∀ a ∈ u, a ∈ B) :
    countFrom (fun _ => B) (u ++ [y]) k ≤ countFrom c (u ++ [z]) k := by
  have h := graft_count (c := c) hy hz k u [] hu
  simp only [List.nil_append] at h
  have m : wordCount q (u.length + 1 + k) ≤ countFrom (graft B c u y z) [] (u.length + 1 + k) := by
    refine hq _ _ fun v => ?_
    unfold graft
    split_ifs
    · rw [Finset.card_insert_of_notMem hz, Finset.card_erase_of_mem hy, hB]
      have := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    · exact hc v
    · exact hB
  rw [← constant q _ B hB] at m
  omega

/-- The number of good words over `B` after `p` with the letter `y` after `j` more letters. -/
noncomputable def E (B : Finset α) (k : ℕ) (y : α) : ℕ → List α → ℕ
  | 0, p => countFrom (fun _ => B) (p ++ [y]) k
  | j+1, p => ∑ a ∈ B, E B k y j (p ++ [a])

theorem sum_E (B : Finset α) (k j : ℕ) (p : List α) :
    ∑ y ∈ B, E B k y j p = countFrom (fun _ => B) p (j + 1 + k) := by
  induction j generalizing p with
  | zero => rw [show 0 + 1 + k = k + 1 by omega, countFrom_succ]; rfl
  | succ j ih =>
    rw [show j + 1 + 1 + k = (j + 1 + k) + 1 by omega, countFrom_succ]
    simp only [E]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => ih _

theorem good_map {π : α ≃ α} {w : List α} : Good (w.map π) ↔ Good w := by
  rw [good_iff, good_iff]
  refine forall_congr' fun s => forall_congr' fun p => not_congr ?_
  unfold Sq
  simp only [List.length_map, List.getElem?_map]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  exact (Option.map_injective π.injective).eq_iff

theorem count_map (π : α ≃ α) (hπ : ∀ a, π a ∈ B ↔ a ∈ B) (k : ℕ) (u : List α) :
    countFrom (fun _ => B) (u.map π) k = countFrom (fun _ => B) u k := by
  induction k generalizing u with
  | zero => simp [countFrom, continuations, Finset.filter_singleton, good_map]
  | succ k ih =>
    rw [countFrom_succ, countFrom_succ]
    refine (Finset.sum_equiv π (fun a => (hπ a).symm) fun a _ => ?_).symm
    rw [← ih]; simp

theorem E_map (π : α ≃ α) (hπ : ∀ a, π a ∈ B ↔ a ∈ B) (k : ℕ) (y : α) (j : ℕ) (p : List α) :
    E B k (π y) j (p.map π) = E B k y j p := by
  induction j generalizing p with
  | zero => simpa [E] using count_map π hπ k (p ++ [y])
  | succ j ih =>
    simp only [E]
    refine (Finset.sum_equiv π (fun a => (hπ a).symm) fun a _ => ?_).symm
    rw [← ih]; simp

theorem E_eq {y y' : α} (hy : y ∈ B) (hy' : y' ∈ B) (k j : ℕ) : E B k y j [] = E B k y' j [] := by
  have hπ : ∀ a, Equiv.swap y y' a ∈ B ↔ a ∈ B := by
    intro a
    by_cases h1 : a = y
    · subst h1; simp [hy, hy']
    by_cases h2 : a = y'
    · subst h2; simp [hy, hy']
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simpa using (E_map (Equiv.swap y y') hπ k y j []).symm

theorem E_share (hB : B.card = q) (k j : ℕ) {y : α} (hy : y ∈ B) :
    q * E B k y j [] = countFrom (fun _ => B) [] (j + 1 + k) := by
  rw [← sum_E, Finset.sum_congr rfl fun a ha => E_eq ha hy k j, Finset.sum_const, hB, smul_eq_mul]

/-- One vertex: the letters of `L`, compared with the letters of `B`. -/
theorem vertex (hq : Least α q) (hB : B.card = q) {L : Finset α} (hc : ∀ v, (c v).card = q) (k : ℕ) (u : List α)
    (b : α) (hu : ∀ a ∈ u ++ [b], a ∈ B) :
    (q - 1) * ∑ y ∈ L ∩ B, countFrom (fun _ => B) (u ++ [b] ++ [y]) k +
        (L \ B).card * ∑ y ∈ B, countFrom (fun _ => B) (u ++ [b] ++ [y]) k ≤
      (q - 1) * ∑ z ∈ L, countFrom c (u ++ [b] ++ [z]) k := by
  have hb : b ∈ B := hu b (by simp)
  have zero : countFrom (fun _ => B) (u ++ [b] ++ [b]) k = 0 := by
    unfold countFrom
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ h
    exact h u [b] v (by simp) (by simp)
  have inside : ∑ y ∈ L ∩ B, countFrom (fun _ => B) (u ++ [b] ++ [y]) k ≤
      ∑ y ∈ L ∩ B, countFrom c (u ++ [b] ++ [y]) k :=
    Finset.sum_le_sum fun y hy => below hq hB hc (Finset.mem_inter.mp hy).2 (by simp) k _ hu
  have outside : ∀ z ∈ L \ B, ∑ y ∈ B, countFrom (fun _ => B) (u ++ [b] ++ [y]) k ≤
      (q - 1) * countFrom c (u ++ [b] ++ [z]) k := by
    intro z hz
    rw [← Finset.add_sum_erase B _ hb, zero, zero_add]
    calc _ ≤ ∑ _y ∈ B.erase b, countFrom c (u ++ [b] ++ [z]) k :=
          Finset.sum_le_sum fun y hy => below hq hB hc (Finset.mem_of_mem_erase hy)
            (fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_of_mem_erase h)) k _ hu
      _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem hb, hB, smul_eq_mul]
  have out := Finset.sum_le_sum outside
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at out
  rw [← Finset.sum_inter_add_sum_sdiff L B (fun z => countFrom c (u ++ [b] ++ [z]) k), Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ inside) out

theorem levels (hq : Least α q) (hB : B.card = q) {L : Finset α} (hc : ∀ v, (c v).card = q) (k s : ℕ)
    (first : ∀ v : List α, v.length < s → c v = B) (change : ∀ v : List α, v.length = s → c v = L)
    (j : ℕ) (p : List α) (hp : p.length + j = s) (hs : 1 ≤ s) (mem : ∀ a ∈ p, a ∈ B) :
    (q - 1) * ∑ y ∈ L ∩ B, E B k y j p + (L \ B).card * ∑ y ∈ B, E B k y j p ≤
      (q - 1) * countFrom c p (j + 1 + k) := by
  induction j generalizing p with
  | zero =>
    rw [show 0 + 1 + k = k + 1 by omega, countFrom_succ, change p (by omega)]
    obtain ⟨u, b, rfl⟩ : ∃ u b, p = u ++ [b] := by
      have : p ≠ [] := by rintro rfl; simp at hp; omega
      exact ⟨p.dropLast, p.getLast this, (List.dropLast_append_getLast this).symm⟩
    exact vertex hq hB hc k u b mem
  | succ j ih =>
    rw [show j + 1 + 1 + k = (j + 1 + k) + 1 by omega, countFrom_succ, first p (by omega)]
    simp only [E]
    rw [Finset.sum_comm, Finset.sum_comm (s := B) (t := B), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ih (p ++ [a]) (by simp; omega) ?_
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact mem x h
    · rw [List.mem_singleton.mp h]; exact ha

theorem price (h1 : 1 ≤ q) (hq : Least α q) (hB : B.card = q) {L : Finset α} (hc : ∀ v, (c v).card = q) (n s : ℕ)
    (hs : 1 ≤ s) (hn : s < n)
    (first : ∀ v : List α, v.length < s → c v = B) (change : ∀ v : List α, v.length = s → c v = L) :
    (q * (q - 1) + (B \ L).card) * wordCount q n ≤ q * (q - 1) * countFrom c [] n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = s + 1 + k := ⟨n - (s + 1), by omega⟩
  have h := levels hq hB (L := L) hc k s first change s [] (by simp) hs (by simp)
  have hL : L.card = q := by
    obtain ⟨x, _⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    rw [← change (List.replicate s x) (by simp)]; exact hc _
  have c1 : (L \ B).card = (B \ L).card := Finset.card_sdiff_comm (hL.trans hB.symm)
  have c2 : (L ∩ B).card + (B \ L).card = q := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hB]
  rw [sum_E, constant q _ B hB, c1] at h
  have sh : q * ∑ y ∈ L ∩ B, E B k y s [] = (L ∩ B).card * wordCount q (s + 1 + k) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun y hy =>
      (E_share hB k s (Finset.mem_inter.mp hy).2).trans (constant q _ B hB), Finset.sum_const, smul_eq_mul]
  set T := wordCount q (s + 1 + k)
  set r := (B \ L).card
  set N := countFrom c [] (s + 1 + k)
  set I := ∑ y ∈ L ∩ B, E B k y s []
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have h' := Nat.mul_le_mul_left (m + 1) h
  have c3 : ((L ∩ B).card : ℤ) = m + 1 - r := by omega
  zify at h' sh ⊢
  rw [c3] at sh
  linear_combination h' - (m : ℤ) * sh

theorem good_pair {a b : α} : Good [a, b] ↔ a ≠ b := by
  constructor
  · rintro h rfl
    exact h [] [a] [] (by simp) (by simp)
  · intro h x u y hu e
    have l := congrArg List.length e
    have := List.length_pos_iff.mpr hu
    simp only [List.length_cons, List.length_nil, List.length_append] at l
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 by omega)
    obtain rfl : x = [] := List.length_eq_zero_iff.mp (by simp at l; omega)
    simp only [List.nil_append, List.singleton_append, List.cons_append, List.cons.injEq] at e
    exact h (e.1.trans e.2.1.symm)

theorem two {L : Finset α} (h0 : c [] = B) (h1 : ∀ a, c [a] = L) :
    countFrom c [] 2 + (L ∩ B).card = B.card * L.card := by
  have one : ∀ a, countFrom c [a] 1 = (L.erase a).card := by
    intro a
    rw [show (1 : ℕ) = 0 + 1 from rfl, countFrom_succ, h1, Finset.card_eq_sum_ones,
      ← Finset.filter_ne' L a, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [countFrom, continuations, Finset.filter_singleton, List.append_nil, List.singleton_append,
      good_pair, ne_comm (a := b)]
    split_ifs <;> simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, countFrom_succ, h0, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [List.nil_append]
  rw [one]
  split_ifs with h
  · exact Finset.card_erase_add_one h
  · rw [Finset.erase_eq_of_notMem h, add_zero]

theorem price_eq (hB : B.card = q) {L : Finset α} (hL : L.card = q) (h0 : c [] = B) (h1 : ∀ a, c [a] = L) :
    (q * (q - 1) + (B \ L).card) * wordCount q 2 = q * (q - 1) * countFrom c [] 2 := by
  have e := two h0 h1
  have w := two (c := fun _ => B) (B := B) (L := B) rfl fun _ => rfl
  rw [constant q 2 B hB, Finset.inter_self, hB] at w
  have k := Finset.card_inter_add_card_sdiff B L
  rw [Finset.inter_comm, hB] at k
  rw [hB, hL] at e
  have w' : wordCount q 2 = q * (q - 1) := by rw [Nat.mul_sub_one]; omega
  have e' : countFrom c [] 2 = q * (q - 1) + (B \ L).card := by
    have : q ≤ q * q := Nat.le_mul_self q
    rw [Nat.mul_sub_one]; omega
  rw [w', e', Nat.mul_comm]

end
end LargeLists.Change
