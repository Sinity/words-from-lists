/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
The number of longest increasing subsequences of a random permutation.
-/

/-!
All but a fraction `2 ^ (-c √n)` of the permutations of `n` numbers have at least `2 ^ (c √n)` and at most `2 ^ (4 √n)` longest
increasing subsequences (`typical`). So the mean of the logarithm of their number and the logarithm of the mean have the order `√n`
(`means`).

Outline. A permutation and two increasing lists of `n` coordinates give a set of `n` points in a large grid. The increasing
subsequences are the chains in this set. In the longest chain that lies furthest to the lower right, a point is safe if an
additional point in a small square next to it changes neither the length of the longest chains nor this chain. Every such
additional point can replace the point of the chain. So `b` additional points give `2 ^ b` longest chains. A union bound over all
chains shows that most sets have many safe points. A double count of the pairs of a set and an additional point then shows that
few sets have only few nonempty small squares.
-/
namespace Longest

/-! ## Definitions -/

open Classical in
/-- The number of entries of a list with the property `P`. -/
noncomputable def num {α : Type} (L : List α) (P : α → Prop) : Nat := (L.filter fun a => decide (P a)).length

/-- All ways to insert `a` into a list. -/
def inserts {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (inserts a l).map (b :: ·)

/-- All orders of a list. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (orders l).flatMap (inserts a)

/-- All sublists of a list, one for each set of places. -/
def subseqs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subseqs l ++ (subseqs l).map (a :: ·)

/-- The permutations of `0, …, n - 1`. -/
def perms (n : Nat) : List (List Nat) := orders (List.range n)

/-- The list is increasing. -/
abbrev Inc (a : List Nat) : Prop := a.Pairwise (· < ·)

/-- `a` is a longest increasing subsequence of `p`. -/
def IsLis (p a : List Nat) : Prop := Inc a ∧ ∀ b, b.Sublist p → Inc b → b.length ≤ a.length

/-- The number of longest increasing subsequences. -/
noncomputable def M (p : List Nat) : Nat := num (subseqs p) (IsLis p)

/-! ## Counting -/

section Num
variable {α β γ ι : Type}

theorem num_nil (P : α → Prop) : num [] P = 0 := by simp [num]

theorem num_eq (L : List α) (P : α → Prop) [DecidablePred P] : num L P = (L.filter fun a => decide (P a)).length := by
  unfold num; congr; funext a; exact decide_eq_decide.2 Iff.rfl

theorem num_cons_pos {a : α} {L : List α} {P : α → Prop} (h : P a) : num (a :: L) P = num L P + 1 := by
  simp [num, h]

theorem num_cons_neg {a : α} {L : List α} {P : α → Prop} (h : ¬ P a) : num (a :: L) P = num L P := by
  simp [num, h]

theorem num_append (L L' : List α) (P : α → Prop) : num (L ++ L') P = num L P + num L' P := by
  simp [num]

theorem num_mono {P Q : α → Prop} : ∀ {L : List α}, (∀ a ∈ L, P a → Q a) → num L P ≤ num L Q
  | [], _ => by simp [num_nil]
  | a :: L, h => by
    have ih := num_mono (L := L) fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hp : P a
    · rw [num_cons_pos hp, num_cons_pos (h a List.mem_cons_self hp)]; omega
    · rw [num_cons_neg hp]
      by_cases hq : Q a
      · rw [num_cons_pos hq]; omega
      · rw [num_cons_neg hq]; exact ih

theorem num_congr {P Q : α → Prop} {L : List α} (h : ∀ a ∈ L, P a ↔ Q a) : num L P = num L Q :=
  Nat.le_antisymm (num_mono fun a ha => (h a ha).1) (num_mono fun a ha => (h a ha).2)

theorem num_le (L : List α) (P : α → Prop) : num L P ≤ L.length := List.length_filter_le _ _

theorem num_all {P : α → Prop} {L : List α} (h : ∀ a ∈ L, P a) : num L P = L.length := by
  rw [num, List.filter_eq_self.2]; intro a ha; simpa using h a ha

theorem num_none {P : α → Prop} {L : List α} (h : ∀ a ∈ L, ¬ P a) : num L P = 0 := by
  rw [num, List.filter_eq_nil_iff.2]; rfl
  intro a ha; simpa using h a ha

theorem num_pos {P : α → Prop} {L : List α} (h : 0 < num L P) : ∃ a ∈ L, P a := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter] at ha
  exact ⟨a, ha.1, by simpa using ha.2⟩

theorem num_or (L : List α) (P Q : α → Prop) : num L (fun a => P a ∨ Q a) ≤ num L P + num L Q := by
  induction L with
  | nil => simp [num_nil]
  | cons a L ih =>
    by_cases hp : P a
    · rw [num_cons_pos (P := fun a => P a ∨ Q a) (Or.inl hp), num_cons_pos hp]
      by_cases hq : Q a
      · rw [num_cons_pos hq]; omega
      · rw [num_cons_neg hq]; omega
    · rw [num_cons_neg hp]
      by_cases hq : Q a
      · rw [num_cons_pos (P := fun a => P a ∨ Q a) (Or.inr hq), num_cons_pos hq]; omega
      · rw [num_cons_neg (P := fun a => P a ∨ Q a) (fun h => h.elim hp hq), num_cons_neg hq]; exact ih

/-- The number of entries of `L` is the number with `P` plus the number without. -/
theorem num_not (L : List α) (P : α → Prop) : num L P + num L (fun a => ¬ P a) = L.length := by
  induction L with
  | nil => simp [num_nil]
  | cons a L ih =>
    by_cases hp : P a
    · rw [num_cons_pos hp, num_cons_neg (P := fun a => ¬ P a) (fun h => h hp), List.length_cons]; omega
    · rw [num_cons_neg hp, num_cons_pos (P := fun a => ¬ P a) hp, List.length_cons]; omega

theorem num_map (f : α → β) (L : List α) (P : β → Prop) : num (L.map f) P = num L (fun a => P (f a)) := by
  induction L with
  | nil => simp [num_nil]
  | cons a L ih =>
    rw [List.map_cons]
    by_cases hp : P (f a)
    · rw [num_cons_pos hp, num_cons_pos (P := fun a => P (f a)) hp, ih]
    · rw [num_cons_neg hp, num_cons_neg (P := fun a => P (f a)) hp, ih]

theorem num_flatMap (f : α → List β) (P : β → Prop) : ∀ L : List α, num (L.flatMap f) P = (L.map fun a => num (f a) P).sum
  | [] => by simp [num_nil]
  | a :: L => by rw [List.flatMap_cons, num_append, num_flatMap f P L, List.map_cons, List.sum_cons]

/-! ### Sums -/

theorem sum_mono {f g : ι → Nat} : ∀ {I : List ι}, (∀ i ∈ I, f i ≤ g i) → (I.map f).sum ≤ (I.map g).sum
  | [], _ => Nat.le_refl _
  | i :: I, h => by
    have h1 := h i List.mem_cons_self
    have h2 := sum_mono (I := I) fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_const (c : Nat) (I : List ι) : (I.map fun _ => c).sum = I.length * c := by
  induction I with
  | nil => simp
  | cons i I ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

theorem sum_le {f : ι → Nat} {I : List ι} {c : Nat} (h : ∀ i ∈ I, f i ≤ c) : (I.map f).sum ≤ I.length * c :=
  Nat.le_trans (sum_mono h) (Nat.le_of_eq (sum_const c I))

theorem sum_mul (f : ι → Nat) (c : Nat) (I : List ι) : (I.map fun i => f i * c).sum = (I.map f).sum * c := by
  induction I with
  | nil => simp
  | cons i I ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_add (f g : ι → Nat) (I : List ι) : (I.map fun i => f i + g i).sum = (I.map f).sum + (I.map g).sum := by
  induction I with
  | nil => simp
  | cons i I ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- A lower bound for a sum by the number of large terms. -/
theorem num_mul_le_sum {f : α → Nat} {P : α → Prop} {m : Nat} : ∀ {L : List α}, (∀ a ∈ L, P a → m ≤ f a) →
    num L P * m ≤ (L.map f).sum
  | [], _ => by simp [num_nil]
  | a :: L, h => by
    have ih := num_mul_le_sum (L := L) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons]
    by_cases hp : P a
    · have := h a List.mem_cons_self hp
      rw [num_cons_pos hp, Nat.succ_mul]; omega
    · rw [num_cons_neg hp]; omega

/-- An upper bound for a sum whose terms vanish outside of `P`. -/
theorem sum_le_num_mul {f : α → Nat} {P : α → Prop} {m : Nat} : ∀ {L : List α}, (∀ a ∈ L, P a → f a ≤ m) →
    (∀ a ∈ L, ¬ P a → f a = 0) → (L.map f).sum ≤ num L P * m
  | [], _, _ => by simp
  | a :: L, h, h' => by
    have ih := sum_le_num_mul (L := L) (fun b hb => h b (List.mem_cons_of_mem _ hb)) (fun b hb => h' b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons, List.sum_cons]
    by_cases hp : P a
    · have := h a List.mem_cons_self hp
      rw [num_cons_pos hp, Nat.succ_mul]; omega
    · rw [num_cons_neg hp, h' a List.mem_cons_self hp]; omega

theorem num_exists (I : List ι) (L : List α) (R : ι → α → Prop) :
    num L (fun a => ∃ i ∈ I, R i a) ≤ (I.map fun i => num L (R i)).sum := by
  induction I with
  | nil => rw [num_none]; exact Nat.zero_le _; simp
  | cons i I ih =>
    rw [List.map_cons, List.sum_cons]
    refine Nat.le_trans (num_mono (Q := fun a => R i a ∨ ∃ j ∈ I, R j a) fun a _ h => ?_)
      (Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ih _))
    obtain ⟨j, hj, hr⟩ := h
    rcases List.mem_cons.1 hj with rfl | hj
    · exact Or.inl hr
    · exact Or.inr ⟨j, hj, hr⟩

/-- Disjoint properties: the numbers add up. -/
theorem num_disjoint {L : List α} {R : ι → α → Prop} : ∀ {I : List ι}, I.Pairwise (fun i j => ∀ a, R i a → ¬ R j a) →
    (I.map fun i => num L (R i)).sum ≤ num L (fun a => ∃ i ∈ I, R i a)
  | [], _ => by simp
  | i :: I, h => by
    rw [List.pairwise_cons] at h
    have ih := num_disjoint (L := L) h.2
    rw [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
    clear ih
    induction L with
    | nil => simp [num_nil]
    | cons a L ihL =>
      by_cases h1 : R i a
      · have h2 : ¬ ∃ j ∈ I, R j a := fun ⟨j, hj, hr⟩ => h.1 j hj a h1 hr
        rw [num_cons_pos h1, num_cons_neg (P := fun a => ∃ j ∈ I, R j a) h2,
          num_cons_pos (P := fun a => ∃ j ∈ i :: I, R j a) ⟨i, List.mem_cons_self, h1⟩]
        omega
      · rw [num_cons_neg h1]
        by_cases h2 : ∃ j ∈ I, R j a
        · rw [num_cons_pos (P := fun a => ∃ j ∈ I, R j a) h2, num_cons_pos (P := fun a => ∃ j ∈ i :: I, R j a)
            (h2.elim fun j hj => ⟨j, List.mem_cons_of_mem _ hj.1, hj.2⟩)]
          omega
        · rw [num_cons_neg (P := fun a => ∃ j ∈ I, R j a) h2]
          refine Nat.le_trans ihL ?_
          have h3 : ¬ ∃ j ∈ i :: I, R j a := fun ⟨j, hj, hr⟩ => by
            rcases List.mem_cons.1 hj with rfl | hj
            · exact h1 hr
            · exact h2 ⟨j, hj, hr⟩
          rw [num_cons_neg (P := fun a => ∃ j ∈ i :: I, R j a) h3]
          exact Nat.le_refl _

/-- Exchange of the order of counting. -/
theorem num_comm (r : α → β → Prop) (B : List β) : ∀ A : List α,
    (A.map fun a => num B (r a)).sum = (B.map fun b => num A (fun a => r a b)).sum
  | [] => by
    have : (B.map fun b => num ([] : List α) (fun a => r a b)) = B.map fun _ => 0 := by simp [num_nil]
    rw [this, sum_const]; simp
  | a :: A => by
    rw [List.map_cons, List.sum_cons, num_comm r B A]
    clear num_comm
    induction B with
    | nil => simp [num_nil]
    | cons b B ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases h : r a b
      · rw [num_cons_pos h, num_cons_pos (P := fun a => r a b) h]; omega
      · rw [num_cons_neg h, num_cons_neg (P := fun a => r a b) h]; omega

/-! ### Injections -/

theorem nodup_map_on {f : α → β} : ∀ {L : List α}, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => by simp
  | a :: L, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 fun b hb c hc => hf b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact h.1 (hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

/-- Counting with an injective map. -/
theorem num_inj {L : List α} {L' : List β} {P : α → Prop} {P' : β → Prop} (hL : L.Nodup) (f : α → β)
    (h : ∀ a ∈ L, P a → f a ∈ L' ∧ P' (f a)) (hf : ∀ a ∈ L, ∀ b ∈ L, P a → P b → f a = f b → a = b) :
    num L P ≤ num L' P' := by
  classical
  unfold num
  rw [← List.length_map (f := f)]
  refine List.Nodup.length_le_of_subset (nodup_map_on (hL.sublist List.filter_sublist) fun a ha b hb => ?_) fun b hb => ?_
  · rw [List.mem_filter] at ha hb
    exact hf a ha.1 b hb.1 (by simpa using ha.2) (by simpa using hb.2)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_filter] at ha
    have h1 := h a ha.1 (by simpa using ha.2)
    rw [List.mem_filter]
    exact ⟨h1.1, by simpa using h1.2⟩

/-- Counting with a relation in place of a map. -/
theorem num_rel {L : List α} {L' : List β} {P : α → Prop} {P' : β → Prop} (hL : L.Nodup) (r : α → β → Prop)
    (h : ∀ a ∈ L, P a → ∃ b ∈ L', P' b ∧ r a b)
    (hf : ∀ a ∈ L, ∀ a' ∈ L, ∀ b, P a → P a' → r a b → r a' b → a = a') : num L P ≤ num L' P' := by
  classical
  by_cases hn : ∃ a ∈ L, P a
  · obtain ⟨a₀, ha₀, hp₀⟩ := hn
    obtain ⟨b₀, -, -⟩ := h a₀ ha₀ hp₀
    refine num_inj hL (fun a => if h' : ∃ b, b ∈ L' ∧ P' b ∧ r a b then h'.choose else b₀) (fun a ha hp => ?_)
      fun a ha a' ha' hp hp' he => ?_
    · obtain ⟨b, hb⟩ := h a ha hp
      have h' : ∃ b, b ∈ L' ∧ P' b ∧ r a b := ⟨b, hb⟩
      simp only [h', dite_eq_left]
      exact ⟨h'.choose_spec.1, h'.choose_spec.2.1⟩
    · obtain ⟨b, hb⟩ := h a ha hp
      obtain ⟨b', hb'⟩ := h a' ha' hp'
      have h1 : ∃ b, b ∈ L' ∧ P' b ∧ r a b := ⟨b, hb⟩
      have h2 : ∃ b, b ∈ L' ∧ P' b ∧ r a' b := ⟨b', hb'⟩
      simp only [h1, h2, dite_eq_left] at he
      exact hf a ha a' ha' _ hp hp' h1.choose_spec.2.2 (he ▸ h2.choose_spec.2.2)
  · rw [num_none fun a ha hp => hn ⟨a, ha, hp⟩]; exact Nat.zero_le _

/-- Double counting. Every `w` with `K` has at least `m` partners `q`, the pair is recovered from `f w q` and `q`, and every
`v` with `K'` has at most `M` partners. -/
theorem double_count {L : List α} {Q : List β} {L' : List γ} {K : α → Prop} {K' : γ → Prop} {R : α → β → Prop} {S : γ → β → Prop}
    (f : α → β → γ) {m M : Nat} (hL : L.Nodup) (h1 : ∀ w ∈ L, K w → m ≤ num Q (R w))
    (h2 : ∀ w ∈ L, ∀ q ∈ Q, K w → R w q → f w q ∈ L' ∧ K' (f w q) ∧ S (f w q) q)
    (h3 : ∀ w ∈ L, ∀ w' ∈ L, ∀ q ∈ Q, K w → K w' → R w q → R w' q → f w q = f w' q → w = w')
    (h4 : ∀ v ∈ L', K' v → num Q (S v) ≤ M) : num L K * m ≤ num L' K' * M := by
  calc num L K * m ≤ (L.map fun w => num Q (fun q => K w ∧ R w q)).sum :=
        num_mul_le_sum fun w hw hk => Nat.le_trans (h1 w hw hk) (num_mono fun q _ hr => ⟨hk, hr⟩)
    _ = (Q.map fun q => num L (fun w => K w ∧ R w q)).sum := num_comm (fun w q => K w ∧ R w q) Q L
    _ ≤ (Q.map fun q => num L' (fun v => K' v ∧ S v q)).sum := sum_mono fun q hq =>
        num_inj hL (fun w => f w q) (fun w hw h => h2 w hw q hq h.1 h.2) fun w hw w' hw' h h' => h3 w hw w' hw' q hq h.1 h'.1 h.2 h'.2
    _ = (L'.map fun v => num Q (fun q => K' v ∧ S v q)).sum := (num_comm (fun v q => K' v ∧ S v q) Q L').symm
    _ ≤ num L' K' * M := sum_le_num_mul (fun v hv hk => Nat.le_trans (num_mono fun q _ h => h.2) (h4 v hv hk))
        fun v _ hk => num_none fun q _ h => hk h.1

/-- Adding one more index. -/
theorem num_insert {L : List α} {P P' : α → Prop} {i : α} (hL : L.Nodup) (hi : i ∈ L) (hn : ¬ P i) (h : ∀ j ∈ L, P' j ↔ (P j ∨ j = i)) :
    num L P' = num L P + 1 := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    by_cases ha : a = i
    · subst ha
      rw [num_cons_pos ((h a List.mem_cons_self).2 (Or.inr rfl)), num_cons_neg hn]
      congr 1
      refine num_congr fun j hj => ?_
      rw [h j (List.mem_cons_of_mem _ hj)]
      exact ⟨fun h' => h'.elim id fun e => absurd (e ▸ hj) hL.1, Or.inl⟩
    · have ih' := ih hL.2 ((List.mem_cons.1 hi).resolve_left fun e => ha e.symm) fun j hj => h j (List.mem_cons_of_mem _ hj)
      have h1 := h a List.mem_cons_self
      by_cases hp : P a
      · rw [num_cons_pos (h1.2 (Or.inl hp)), num_cons_pos hp, ih']
      · rw [num_cons_neg fun h' => (h1.1 h').elim hp ha, num_cons_neg hp, ih']

/-- Losing one index. -/
theorem num_lose {L : List α} {P P' : α → Prop} {i : α} (hL : L.Nodup) (h : ∀ j ∈ L, P j → j ≠ i → P' j) : num L P ≤ num L P' + 1 := by
  induction L with
  | nil => simp [num_nil]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    by_cases ha : a = i
    · subst ha
      have h1 : num L P ≤ num L P' := num_mono fun j hj hp => h j (List.mem_cons_of_mem _ hj) hp fun e => hL.1 (e ▸ hj)
      have h2 : num (a :: L) P ≤ num L P + 1 := by
        by_cases hp : P a
        · rw [num_cons_pos hp]; omega
        · rw [num_cons_neg hp]; omega
      have h3 : num L P' ≤ num (a :: L) P' := by
        by_cases hp : P' a
        · rw [num_cons_pos hp]; omega
        · rw [num_cons_neg hp]; omega
      omega
    · have ih' := ih hL.2 fun j hj => h j (List.mem_cons_of_mem _ hj)
      by_cases hp : P a
      · rw [num_cons_pos hp, num_cons_pos (h a List.mem_cons_self hp ha)]; omega
      · rw [num_cons_neg hp]
        by_cases hq : P' a
        · rw [num_cons_pos hq]; omega
        · rw [num_cons_neg hq]; exact ih'

theorem num_range_succ (n : Nat) (P : Nat → Prop) : num (List.range (n + 1)) P = num (List.range n) P + num [n] P := by
  rw [List.range_succ, num_append]

/-- The number of integers in an interval. -/
theorem num_interval (a u : Nat) : ∀ N, a + u ≤ N → num (List.range N) (fun x => a ≤ x ∧ x < a + u) = u := by
  have h0 : ∀ N, N ≤ a → num (List.range N) (fun x => a ≤ x ∧ x < a + u) = 0 := fun N hN =>
    num_none fun x hx h => by have := List.mem_range.1 hx; omega
  have h1 : ∀ v, v ≤ u → num (List.range (a + v)) (fun x => a ≤ x ∧ x < a + u) = v := by
    intro v
    induction v with
    | zero => intro _; exact h0 a (Nat.le_refl _)
    | succ v ih =>
      intro hv
      rw [← Nat.add_assoc, num_range_succ, ih (by omega), num_cons_pos (P := fun x => a ≤ x ∧ x < a + u) (by omega), num_nil]
  intro N hN
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction w with
  | zero => exact h1 u (Nat.le_refl _)
  | succ w ih =>
    rw [← Nat.add_assoc, num_range_succ, ih (by omega), num_cons_neg (P := fun x => a ≤ x ∧ x < a + u) (by omega), num_nil, Nat.add_zero]

theorem num_interval_le (a u N : Nat) : num (List.range N) (fun x => a ≤ x ∧ x < a + u) ≤ u := by
  have h := num_interval a u (N + (a + u)) (by omega)
  refine Nat.le_trans ?_ (Nat.le_of_eq h)
  refine num_inj List.nodup_range id (fun x hx hp => ⟨?_, hp⟩) fun _ _ _ _ _ _ e => e
  have := List.mem_range.1 hx
  rw [List.mem_range]; show x < _; omega

end Num

/-! ## Sublists of a given length and binomial coefficients -/

/-- All sublists of length `k`. -/
def subs {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: l, k + 1 => (subs l k).map (a :: ·) ++ subs l (k + 1)

/-- Binomial coefficients. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

/-- Factorials. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

section Subs
variable {α : Type}

theorem subs_zero (l : List α) : subs l 0 = [[]] := by cases l <;> rfl

theorem ch_zero (n : Nat) : ch n 0 = 1 := by cases n <;> rfl

theorem length_subs : ∀ (l : List α) (k : Nat), (subs l k).length = ch l.length k
  | l, 0 => by rw [subs_zero, ch_zero]; rfl
  | [], k + 1 => rfl
  | a :: l, k + 1 => by
    rw [subs, List.length_append, List.length_map, length_subs l k, length_subs l (k + 1), List.length_cons, ch]

theorem mem_subs : ∀ {l : List α} {k : Nat} {w : List α}, w ∈ subs l k ↔ w.Sublist l ∧ w.length = k
  | l, 0, w => by
    rw [subs_zero, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist _, h⟩, fun h => h.2⟩
  | [], k + 1, w => by
    rw [subs, List.sublist_nil]
    exact ⟨fun h => absurd h List.not_mem_nil, fun h => by rw [h.1] at h; simp at h⟩
  | a :: l, k + 1, w => by
    rw [subs, List.mem_append, List.mem_map, mem_subs]
    constructor
    · rintro (⟨v, hv, rfl⟩ | h)
      · rw [mem_subs] at hv
        exact ⟨hv.1.cons_cons a, by rw [List.length_cons, hv.2]⟩
      · exact ⟨h.1.cons a, h.2⟩
    · rintro ⟨h, h'⟩
      cases h with
      | cons _ h => exact Or.inr ⟨h, h'⟩
      | cons_cons _ h =>
        rename_i v
        exact Or.inl ⟨v, mem_subs.2 ⟨h, by rw [List.length_cons] at h'; omega⟩, rfl⟩

theorem nodup_subs : ∀ {l : List α}, l.Nodup → ∀ k, (subs l k).Nodup
  | l, _, 0 => by rw [subs_zero]; simp
  | [], _, k + 1 => by simp [subs]
  | a :: l, h, k + 1 => by
    rw [List.nodup_cons] at h
    rw [subs, List.nodup_append]
    refine ⟨nodup_map_on (nodup_subs h.2 k) fun u _ v _ e => (List.cons.inj e).2, nodup_subs h.2 (k + 1), fun u hu v hv e => ?_⟩
    obtain ⟨u', _, rfl⟩ := List.mem_map.1 hu
    subst e
    exact h.1 ((mem_subs.1 hv).1.subset List.mem_cons_self)

/-- A sublist of a list without repetition is determined by its elements. -/
theorem eq_of_mem {l u v : List α} (h : l.Nodup) (hu : u.Sublist l) (hv : v.Sublist l) (he : ∀ a, a ∈ u ↔ a ∈ v) : u = v := by
  classical
  have key : ∀ {u : List α}, u.Sublist l → u = l.filter (fun a => decide (a ∈ u)) := by
    intro u hu
    have h1 := hu.filter (fun a => decide (a ∈ u))
    rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)] at h1
    refine h1.eq_of_length_le (List.Nodup.length_le_of_subset (h.sublist List.filter_sublist) fun a ha => ?_)
    simpa using (List.mem_filter.1 ha).2
  rw [key hu, key hv]
  congr 1
  funext a
  simp only [he a]

/-! ### Binomial coefficients -/

theorem ch_step (n : Nat) : ∀ k, ch n (k + 1) * (k + 1) + k * ch n k = n * ch n k := by
  induction n with
  | zero => intro k; cases k <;> simp [ch]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have h := ih 0
      simp only [ch_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, ch] at h ⊢
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [ch]
      grind

theorem ch_mono (k : Nat) {n m : Nat} (h : n ≤ m) : ch n k ≤ ch m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ih ?_
    cases k with
    | zero => simp [ch_zero]
    | succ k => rw [ch]; omega

theorem ch_le_two_pow : ∀ n k, ch n k ≤ 2 ^ n
  | n, 0 => by rw [ch_zero]; exact Nat.pow_pos (by omega)
  | 0, k + 1 => by simp [ch]
  | n + 1, k + 1 => by
    have h1 := ch_le_two_pow n k
    have h2 := ch_le_two_pow n (k + 1)
    rw [ch, Nat.pow_succ]; omega

theorem ch_pos : ∀ {n k : Nat}, k ≤ n → 0 < ch n k
  | n, 0, _ => by rw [ch_zero]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    have := ch_pos (n := n) (k := k) (by omega)
    rw [ch]; omega

theorem ch_of_lt : ∀ {n k : Nat}, n < k → ch n k = 0
  | n, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by rw [ch, ch_of_lt (by omega), ch_of_lt (by omega)]

theorem fac_pos : ∀ n, 0 < fac n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (by omega) (fac_pos n)

theorem ch_mul_fac (n : Nat) : ∀ k, ch n k * fac k ≤ n ^ k
  | 0 => by rw [ch_zero]; simp [fac]
  | k + 1 => by
    have h := ch_step n k
    have ih := ch_mul_fac n k
    calc ch n (k + 1) * fac (k + 1) = (ch n (k + 1) * (k + 1)) * fac k := by rw [fac, Nat.mul_assoc]
      _ ≤ (n * ch n k) * fac k := Nat.mul_le_mul_right _ (by omega)
      _ = n * (ch n k * fac k) := Nat.mul_assoc _ _ _
      _ ≤ n * n ^ k := Nat.mul_le_mul_left _ ih
      _ = n ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Lower bound for a binomial coefficient. -/
theorem ch_mul_fac_ge (d : Nat) : ∀ k n, d + k ≤ n → d ^ k ≤ ch n k * fac k
  | 0, n, _ => by rw [ch_zero]; simp [fac]
  | k + 1, n, h => by
    have h1 := ch_step n k
    have ih := ch_mul_fac_ge d k n (by omega)
    have h2 : d * ch n k ≤ ch n (k + 1) * (k + 1) := by
      have : (d + k) * ch n k ≤ n * ch n k := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this; omega
    calc d ^ (k + 1) = d * d ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ d * (ch n k * fac k) := Nat.mul_le_mul_left _ ih
      _ = (d * ch n k) * fac k := (Nat.mul_assoc _ _ _).symm
      _ ≤ (ch n (k + 1) * (k + 1)) * fac k := Nat.mul_le_mul_right _ h2
      _ = ch n (k + 1) * fac (k + 1) := by rw [fac, Nat.mul_assoc]

/-- Removing `k` of `n` elements costs at most a factor `2n / V` for each. -/
theorem ch_down {V n : Nat} (hV : 2 * n ≤ V) (m : Nat) : ∀ k, m + k ≤ n → ch V m * V ^ k ≤ (2 * n) ^ k * ch V (m + k)
  | 0, _ => by simp
  | k + 1, h => by
    have ih := ch_down hV m k (by omega)
    have h1 := ch_step V (m + k)
    have h2 : V * ch V (m + k) ≤ 2 * n * ch V (m + k + 1) := by
      have h3 : 2 * ((m + k) * ch V (m + k)) ≤ V * ch V (m + k) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h4 : ch V (m + k + 1) * (m + k + 1) ≤ ch V (m + k + 1) * n := Nat.mul_le_mul_left _ (by omega)
      have h5 : 2 * n * ch V (m + k + 1) = 2 * (ch V (m + k + 1) * n) := by rw [Nat.mul_assoc, Nat.mul_comm n]
      omega
    calc ch V m * V ^ (k + 1) = V * (ch V m * V ^ k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ V * ((2 * n) ^ k * ch V (m + k)) := Nat.mul_le_mul_left _ ih
      _ = (2 * n) ^ k * (V * ch V (m + k)) := Nat.mul_left_comm _ _ _
      _ ≤ (2 * n) ^ k * (2 * n * ch V (m + k + 1)) := Nat.mul_le_mul_left _ h2
      _ = (2 * n) ^ (k + 1) * ch V (m + k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc ((2 * n) ^ k)]

/-- Adding `r` elements. -/
theorem ch_up (V n : Nat) : ∀ r, ch V (n + r) * n ^ r ≤ V ^ r * ch V n
  | 0 => by simp
  | r + 1 => by
    have ih := ch_up V n r
    have h1 := ch_step V (n + r)
    have h2 : ch V (n + r + 1) * n ≤ V * ch V (n + r) := by
      have : ch V (n + r + 1) * n ≤ ch V (n + r + 1) * (n + r + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc ch V (n + (r + 1)) * n ^ (r + 1) = (ch V (n + r + 1) * n) * n ^ r := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm n]
      _ ≤ (V * ch V (n + r)) * n ^ r := Nat.mul_le_mul_right _ h2
      _ = V * (ch V (n + r) * n ^ r) := Nat.mul_assoc _ _ _
      _ ≤ V * (V ^ r * ch V n) := Nat.mul_le_mul_left _ ih
      _ = V ^ (r + 1) * ch V n := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm V]

/-- Choosing from a smaller set. -/
theorem ch_shrink {V' V : Nat} (h : V' ≤ V) : ∀ m, ch V' m * V ^ m ≤ V' ^ m * ch V m
  | 0 => by simp [ch_zero]
  | m + 1 => by
    have ih := ch_shrink h m
    have h1 := ch_step V' m
    have h2 := ch_step V m
    by_cases hm : m ≤ V'
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
      have h3 : ch (m + a) (m + 1) * (m + 1) = a * ch (m + a) m := by rw [Nat.add_mul] at h1; omega
      have h4 : ch (m + a + b) (m + 1) * (m + 1) = (a + b) * ch (m + a + b) m := by
        rw [Nat.add_assoc m, Nat.add_mul m] at h2; rw [Nat.add_assoc m]; omega
      have h5 : a * (m + a + b) ≤ (m + a) * (a + b) := by
        have : (m + a) * (a + b) = a * (m + a + b) + m * b := by grind
        omega
      refine Nat.le_of_mul_le_mul_right (c := m + 1) ?_ (by omega)
      calc ch (m + a) (m + 1) * (m + a + b) ^ (m + 1) * (m + 1)
          = (ch (m + a) (m + 1) * (m + 1)) * ((m + a + b) ^ m * (m + a + b)) := by rw [Nat.pow_succ]; exact Nat.mul_right_comm _ _ _
        _ = (a * (m + a + b)) * (ch (m + a) m * (m + a + b) ^ m) := by rw [h3]; ac_rfl
        _ ≤ ((m + a) * (a + b)) * ((m + a) ^ m * ch (m + a + b) m) := Nat.mul_le_mul h5 ih
        _ = (m + a) ^ (m + 1) * (ch (m + a + b) (m + 1) * (m + 1)) := by
          rw [h4, Nat.pow_succ]; ac_rfl
        _ = _ := (Nat.mul_assoc _ _ _).symm
    · rw [ch_of_lt (by omega)]; simp

end Subs

/-! ## Random subsets of a finite set -/

section Regions
variable {α : Type}

theorem num_mem_eq {w c : List α} (hw : w.Nodup) (hc : c.Nodup) (h : ∀ p ∈ c, p ∈ w) : num w (· ∈ c) = c.length := by
  refine Nat.le_antisymm ?_ ?_
  · rw [← num_all (L := c) (P := fun p => p ∈ c) fun _ h => h]
    exact num_inj hw id (fun p _ hp => ⟨hp, hp⟩) fun _ _ _ _ _ _ e => e
  · rw [← num_all (L := c) (P := fun p => p ∈ c) fun _ h => h]
    exact num_inj hc id (fun p hp _ => ⟨h p hp, hp⟩) fun _ _ _ _ _ _ e => e

variable [DecidableEq α]

/-- Subsets that contain a given set `c`: remove `c`. -/
theorem num_remove {l c : List α} (hl : l.Nodup) (hc : c.Nodup) {F F' : List α → Prop} (m : Nat)
    (h : ∀ w : List α, w.Sublist l → (∀ p ∈ c, p ∈ w) → F w → F' (w.filter fun p => decide (p ∉ c))) :
    num (subs l (m + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ F w) ≤ num (subs l m) F' := by
  refine num_inj (nodup_subs hl _) (fun w => w.filter fun p => decide (p ∉ c)) (fun w hw hp => ?_) fun w hw w' hw' hp hp' he => ?_
  · rw [mem_subs] at hw
    refine ⟨mem_subs.2 ⟨List.filter_sublist.trans hw.1, ?_⟩, h w hw.1 hp.1 hp.2⟩
    have h1 := num_not w (· ∈ c)
    rw [num_mem_eq (hl.sublist hw.1) hc hp.1, hw.2] at h1
    have h2 := num_eq w (fun p => p ∉ c)
    omega
  · refine eq_of_mem hl (mem_subs.1 hw).1 (mem_subs.1 hw').1 fun a => ?_
    by_cases ha : a ∈ c
    · exact ⟨fun _ => hp'.1 a ha, fun _ => hp.1 a ha⟩
    · have h1 : a ∈ w.filter (fun p => decide (p ∉ c)) ↔ a ∈ w'.filter (fun p => decide (p ∉ c)) := by
        have he' : w.filter (fun p => decide (p ∉ c)) = w'.filter (fun p => decide (p ∉ c)) := he
        rw [he']
      rw [List.mem_filter, List.mem_filter] at h1
      simpa [ha] using h1

/-- Subsets that contain a given element. -/
theorem num_erase {l : List α} (hl : l.Nodup) (a : α) {F F' : List α → Prop} (m : Nat)
    (h : ∀ w : List α, w.Sublist l → a ∈ w → F w → F' (w.filter fun p => decide (p ∉ [a]))) :
    num (subs l (m + 1)) (fun w => a ∈ w ∧ F w) ≤ num (subs l m) F' := by
  have := num_remove hl (c := [a]) (by simp) (F := F) (F' := F') m fun w hw hp => h w hw (hp a List.mem_cons_self)
  refine Nat.le_trans (num_mono fun w _ hw => ?_) this
  exact ⟨fun p hp => by rw [List.mem_singleton] at hp; exact hp ▸ hw.1, hw.2⟩

/-- Subsets that meet each of `t` disjoint small regions. -/
theorem num_hits {l : List α} (hl : l.Nodup) (A : Nat) : ∀ (Rs : List (α → Prop)), Rs.Pairwise (fun R R' => ∀ r, R r → ¬ R' r) →
    (∀ R ∈ Rs, num l R ≤ A) → ∀ m, num (subs l (m + Rs.length)) (fun w => ∀ R ∈ Rs, ∃ r ∈ w, R r) ≤ A ^ Rs.length * ch l.length m
  | [], _, _, m => by
    refine Nat.le_trans (num_le _ _) ?_
    rw [length_subs]; simp
  | R :: Rs, hd, hA, m => by
    classical
    rw [List.pairwise_cons] at hd
    have ih := num_hits hl A Rs hd.2 (fun R' hR => hA R' (List.mem_cons_of_mem _ hR)) m
    have h1 : num (subs l (m + (R :: Rs).length)) (fun w => ∀ R' ∈ R :: Rs, ∃ r ∈ w, R' r) ≤
        num (subs l (m + Rs.length + 1)) (fun w => ∃ a ∈ l.filter (fun a => decide (R a)), a ∈ w ∧ R a ∧ ∀ R' ∈ Rs, ∃ r ∈ w, R' r) := by
      rw [List.length_cons, ← Nat.add_assoc]
      refine num_mono fun w hw h => ?_
      obtain ⟨a, ha, hr⟩ := h R List.mem_cons_self
      exact ⟨a, List.mem_filter.2 ⟨(mem_subs.1 hw).1.subset ha, by simpa using hr⟩, ha, hr, fun R' hR => h R' (List.mem_cons_of_mem _ hR)⟩
    refine Nat.le_trans h1 (Nat.le_trans (num_exists _ _ _) (Nat.le_trans (sum_le (c := A ^ Rs.length * ch l.length m) fun a _ => ?_) ?_))
    · refine Nat.le_trans (num_erase hl a _ fun w _ _ h => ?_) ih
      intro R' hR
      obtain ⟨r, hr, hr'⟩ := h.2 R' hR
      refine ⟨r, List.mem_filter.2 ⟨hr, ?_⟩, hr'⟩
      have : r ≠ a := fun e => hd.1 R' hR a h.1 (e ▸ hr')
      simpa using this
    · have h2 : (l.filter (fun a => decide (R a))).length ≤ A := by
        rw [← num_eq]; exact hA R List.mem_cons_self
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (A ^ _) A, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h2

omit [DecidableEq α] in
/-- Subsets that avoid each of `t` disjoint large regions. -/
theorem num_avoids {l : List α} (hl : l.Nodup) (A : Nat) (Rs : List (α → Prop)) (hd : Rs.Pairwise (fun R R' => ∀ r, R r → ¬ R' r))
    (hA : ∀ R ∈ Rs, A ≤ num l R) : ∃ V, V + Rs.length * A ≤ l.length ∧
      ∀ m, num (subs l m) (fun w => ∀ R ∈ Rs, ∀ r ∈ w, ¬ R r) ≤ ch V m := by
  classical
  refine ⟨num l (fun r => ¬ ∃ R ∈ Rs, R r), ?_, fun m => ?_⟩
  · have h1 := num_not l (fun r => ∃ R ∈ Rs, R r)
    have h2 := num_disjoint (L := l) (R := fun (R : α → Prop) r => R r) hd
    have h3 : Rs.length * A ≤ (Rs.map fun R => num l R).sum := by
      have := num_mul_le_sum (L := Rs) (f := fun R => num l R) (P := fun _ => True) (m := A) fun R hR _ => hA R hR
      rwa [num_all fun _ _ => trivial] at this
    have h4 : (Rs.map fun R => num l R).sum ≤ num l (fun r => ∃ R ∈ Rs, R r) := h2
    omega
  · rw [num_eq l, ← length_subs, ← num_all (L := subs (l.filter (fun r => decide (¬ ∃ R ∈ Rs, R r))) m) (P := fun _ => True)
      fun _ _ => trivial]
    refine num_inj (nodup_subs hl m) id (fun w hw h => ⟨mem_subs.2 ⟨?_, (mem_subs.1 hw).2⟩, trivial⟩) fun _ _ _ _ _ _ e => e
    have h2 := (mem_subs.1 hw).1.filter (fun r => decide (¬ ∃ R ∈ Rs, R r))
    rwa [List.filter_eq_self.2] at h2
    intro r hr
    simpa using fun R hR => h R hR r hr

end Regions

/-! ## Chains of points -/

/-- A point of the plane. -/
abbrev Pt := Nat × Nat

/-- The order in the plane: both coordinates increase. -/
def Lt (p q : Pt) : Prop := p.1 < q.1 ∧ p.2 < q.2

theorem Lt.trans {p q r : Pt} (h : Lt p q) (h' : Lt q r) : Lt p r := ⟨Nat.lt_trans h.1 h'.1, Nat.lt_trans h.2 h'.2⟩
theorem Lt.irrefl (p : Pt) : ¬ Lt p p := fun h => Nat.lt_irrefl _ h.1
theorem Lt.ne {p q : Pt} (h : Lt p q) : p ≠ q := fun e => Lt.irrefl q (e ▸ h)

/-- The list `c` is an increasing chain in the set `w`. -/
def Chain (w c : List Pt) : Prop := c.Pairwise Lt ∧ ∀ p ∈ c, p ∈ w

/-- The entry with number `i`. -/
def pt (c : List Pt) (i : Nat) : Pt := c.getD i (0, 0)

theorem pt_mem {c : List Pt} {i : Nat} (h : i < c.length) : pt c i ∈ c := by
  rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem mem_pt {c : List Pt} {p : Pt} (h : p ∈ c) : ∃ i, i < c.length ∧ pt c i = p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

theorem pt_append_left {a : List Pt} (b : List Pt) {i : Nat} (h : i < a.length) : pt (a ++ b) i = pt a i := by
  rw [pt, pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pt_append_right {a : List Pt} (b : List Pt) {i : Nat} (h : a.length ≤ i) : pt (a ++ b) i = pt b (i - a.length) := by
  rw [pt, pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem pt_zero (a : Pt) (b : List Pt) : pt (a :: b) 0 = a := rfl
theorem pt_succ (a : Pt) (b : List Pt) (i : Nat) : pt (a :: b) (i + 1) = pt b i := by simp [pt]

theorem ext_pt {c d : List Pt} (h : c.length = d.length) (h' : ∀ i, i < c.length → pt c i = pt d i) : c = d := by
  refine List.ext_getElem h fun i hi hi' => ?_
  have := h' i hi
  rwa [pt, pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this

theorem pairwise_pt {c : List Pt} : c.Pairwise Lt ↔ ∀ i j, i < j → j < c.length → Lt (pt c i) (pt c j) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    have := h i j (by omega) hj hij
    rwa [pt, pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
  · intro h i j hi hj hij
    have := h i j hij hj
    rwa [pt, pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi] at this

theorem Chain.lt {w c : List Pt} (h : Chain w c) {i j : Nat} (hij : i < j) (hj : j < c.length) : Lt (pt c i) (pt c j) :=
  pairwise_pt.1 h.1 i j hij hj

theorem Chain.nodup {w c : List Pt} (h : Chain w c) : c.Nodup := h.1.imp Lt.ne

theorem Chain.length_le {w c : List Pt} (h : Chain w c) : c.length ≤ w.length :=
  h.nodup.length_le_of_subset fun p hp => h.2 p hp

theorem Chain.sub {w c d : List Pt} (h : Chain w c) (hd : d.Sublist c) : Chain w d :=
  ⟨h.1.sublist hd, fun p hp => h.2 p (hd.subset hp)⟩

theorem chain_mid {w a b : List Pt} {z : Pt} (ha : Chain w a) (hb : Chain w b) (hz : z ∈ w) (h : ∀ p ∈ a, Lt p z)
    (h' : ∀ p ∈ b, Lt z p) : Chain w (a ++ z :: b) := by
  constructor
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨ha.1, ⟨h', hb.1⟩, fun p hp q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h p hp
    · exact (h p hp).trans (h' q hq)
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ha.2 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hz
      · exact hb.2 p hp

/-- Two longest chains have no comparable points in the same place. -/
theorem not_comparable {w P c : List Pt} (hP : Chain w P) (hc : Chain w c) (hl : c.length = P.length)
    (hm : ∀ d, Chain w d → d.length ≤ P.length) {i : Nat} (hi : i < P.length) : ¬ Lt (pt P i) (pt c i) := by
  intro h
  have h1 := hm (P.take (i + 1) ++ pt c i :: c.drop (i + 1)) (chain_mid (hP.sub (List.take_sublist _ _)) (hc.sub (List.drop_sublist _ _))
    (hc.2 _ (pt_mem (by omega))) (fun p hp => ?_) fun p hp => ?_)
  · rw [List.length_append, List.length_take, List.length_cons, List.length_drop] at h1; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hp
    have hj' : j < P.length := by omega
    have e : P[j] = pt P j := by rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
    rw [e]
    rcases Nat.lt_or_ge j i with hji | hji
    · exact (hP.lt hji hi).trans h
    · have : j = i := by omega
      rw [this]; exact h
  · obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hp
    have e : c[i + 1 + j] = pt c (i + 1 + j) := by rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e]
    exact hc.lt (by omega) (by omega)

/-- In every place the point with the greater first and the smaller second coordinate. -/
def join (P c : List Pt) : List Pt := List.zipWith (fun p q => (max p.1 q.1, min p.2 q.2)) P c

theorem length_join {P c : List Pt} (h : c.length = P.length) : (join P c).length = P.length := by
  rw [join, List.length_zipWith]; omega

theorem pt_join {P c : List Pt} (h : c.length = P.length) {i : Nat} (hi : i < P.length) :
    pt (join P c) i = (max (pt P i).1 (pt c i).1, min (pt P i).2 (pt c i).2) := by
  have h1 : i < c.length := by omega
  simp [pt, join, List.getElem?_zipWith, hi, h1]

theorem chain_join {w P c : List Pt} (hP : Chain w P) (hc : Chain w c) (hl : c.length = P.length)
    (hm : ∀ d, Chain w d → d.length ≤ P.length) : Chain w (join P c) := by
  constructor
  · rw [pairwise_pt]
    intro i j hij hj
    rw [length_join hl] at hj
    rw [pt_join hl hj, pt_join hl (by omega)]
    have h1 := hP.lt hij hj
    have h2 := hc.lt hij (by omega)
    unfold Lt at *
    constructor
    · show max _ _ < max _ _; omega
    · show min _ _ < min _ _; omega
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_pt hp
    rw [length_join hl] at hi
    rw [pt_join hl hi]
    have h1 := not_comparable hP hc hl hm hi
    have h2 := not_comparable hc hP hl.symm (fun d hd => by rw [hl]; exact hm d hd) (i := i) (by omega)
    have h3 := hP.2 _ (pt_mem hi)
    have h4 := hc.2 _ (pt_mem (c := c) (i := i) (by omega))
    unfold Lt at h1 h2
    generalize pt P i = a at *
    generalize pt c i = b at *
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    simp only at *
    by_cases h5 : a₁ < b₁
    · have e1 : max a₁ b₁ = b₁ := by omega
      have e2 : min a₂ b₂ = b₂ := by omega
      rw [e1, e2]; exact h4
    · by_cases h6 : b₁ < a₁
      · have e1 : max a₁ b₁ = a₁ := by omega
        have e2 : min a₂ b₂ = a₂ := by omega
        rw [e1, e2]; exact h3
      · by_cases h7 : a₂ ≤ b₂
        · have e1 : max a₁ b₁ = a₁ := by omega
          have e2 : min a₂ b₂ = a₂ := by omega
          rw [e1, e2]; exact h3
        · have e1 : max a₁ b₁ = b₁ := by omega
          have e2 : min a₂ b₂ = b₂ := by omega
          rw [e1, e2]; exact h4

/-- `P` is a longest chain of `w`, and its points lie to the right of and below the points of all longest chains. -/
def Dom (w P : List Pt) : Prop := Chain w P ∧ (∀ c, Chain w c → c.length ≤ P.length) ∧
  ∀ c, Chain w c → c.length = P.length → ∀ i, i < P.length → (pt c i).1 ≤ (pt P i).1 ∧ (pt P i).2 ≤ (pt c i).2

theorem Dom.unique {w P P' : List Pt} (h : Dom w P) (h' : Dom w P') : P = P' := by
  have hl : P.length = P'.length := Nat.le_antisymm (h'.2.1 P h.1) (h.2.1 P' h'.1)
  refine ext_pt hl fun i hi => ?_
  have h1 := h.2.2 P' h'.1 hl.symm i hi
  have h2 := h'.2.2 P h.1 hl i (by omega)
  exact Prod.ext (by omega) (by omega)

theorem exists_max {Q : Nat → Prop} {b : Nat} (h : ∃ k, Q k) (hb : ∀ k, Q k → k ≤ b) : ∃ k, Q k ∧ ∀ j, Q j → j ≤ k := by
  induction b with
  | zero =>
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk, fun j hj => by have := hb j hj; omega⟩
  | succ b ih =>
    by_cases hq : Q (b + 1)
    · exact ⟨b + 1, hq, hb⟩
    · refine ih fun k hk => ?_
      have := hb k hk
      have : k ≠ b + 1 := fun e => hq (e ▸ hk)
      omega

/-- All lists of length `k` with entries in `w`. -/
def lists {α : Type} (w : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => w.flatMap fun a => (lists w k).map (a :: ·)

theorem mem_lists {α : Type} {w : List α} : ∀ {c : List α}, (∀ p ∈ c, p ∈ w) → c ∈ lists w c.length
  | [], _ => by simp [lists]
  | a :: c, h => by
    rw [List.length_cons, lists, List.mem_flatMap]
    exact ⟨a, h a List.mem_cons_self, List.mem_map.2 ⟨c, mem_lists fun p hp => h p (List.mem_cons_of_mem _ hp), rfl⟩⟩

theorem exists_dom (w : List Pt) : ∃ P, Dom w P := by
  obtain ⟨k, ⟨c₀, hc₀, hk₀⟩, hk⟩ := exists_max (Q := fun k => ∃ c, Chain w c ∧ c.length = k) (b := w.length)
    ⟨0, [], ⟨List.Pairwise.nil, by simp⟩, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hc.length_le)
  have hm : ∀ c, Chain w c → c.length ≤ k := fun c hc => hk _ ⟨c, hc, rfl⟩
  have key : ∀ C : List (List Pt), ∃ P, Chain w P ∧ P.length = k ∧ ∀ c ∈ C, Chain w c → c.length = k →
      ∀ i, i < k → (pt c i).1 ≤ (pt P i).1 ∧ (pt P i).2 ≤ (pt c i).2 := by
    intro C
    induction C with
    | nil => exact ⟨c₀, hc₀, hk₀, by simp⟩
    | cons d C ih =>
      obtain ⟨P, hP, hl, hd⟩ := ih
      by_cases h : Chain w d ∧ d.length = k
      · have hl' : d.length = P.length := by omega
        refine ⟨join P d, chain_join hP h.1 hl' (fun e he => by rw [hl]; exact hm e he), by rw [length_join hl', hl],
          fun c hc hc' hlc i hi => ?_⟩
        rw [pt_join hl' (by omega)]
        rcases List.mem_cons.1 hc with rfl | hc
        · constructor
          · show _ ≤ max _ _; omega
          · show min _ _ ≤ _; omega
        · have := hd c hc hc' hlc i hi
          constructor
          · show _ ≤ max _ _; omega
          · show min _ _ ≤ _; omega
      · refine ⟨P, hP, hl, fun c hc hc' hlc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd ⟨hc', hlc⟩ h
        · exact hd c hc hc' hlc
  obtain ⟨P, hP, hl, hd⟩ := key (lists w k)
  refine ⟨P, hP, fun c hc => by rw [hl]; exact hm c hc, fun c hc hlc i hi => ?_⟩
  exact hd c (by rw [← hl, ← hlc]; exact mem_lists hc.2) hc (by omega) i (by omega)

/-- An additional point `q` next to `pt P i` that does not change the chain `P`. -/
theorem Dom.stable {w w' P : List Pt} {q : Pt} {i : Nat} (hD : Dom w P) (hw : ∀ r, r ∈ w' ↔ r = q ∨ r ∈ w)
    (hi : i + 1 < P.length) (hq : q.1 ≤ (pt P i).1 ∧ (pt P i).2 ≤ q.2)
    (h1 : ∀ r ∈ w, Lt r q → ∃ z ∈ w, Lt r z ∧ Lt z (pt P (i + 1)))
    (h2 : ∀ r ∈ w, Lt q r → ∃ z ∈ w, Lt z r ∧ (0 < i → Lt (pt P (i - 1)) z)) : Dom w' P := by
  have hwc : ∀ {c}, Chain w' c → q ∉ c → Chain w c := fun {c} hc hn => ⟨hc.1, fun p hp =>
    ((hw p).1 (hc.2 p hp)).resolve_left fun e => hn (e ▸ hp)⟩
  have key : ∀ c, Chain w' c → c.length ≤ P.length ∧ (c.length = P.length →
      ∀ j, j < P.length → (pt c j).1 ≤ (pt P j).1 ∧ (pt P j).2 ≤ (pt c j).2) := by
    intro c hc
    by_cases hqc : q ∈ c
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hqc
      have hp := hc.1
      rw [List.pairwise_append, List.pairwise_cons] at hp
      obtain ⟨ha, ⟨hqb, hb⟩, hab⟩ := hp
      have haq : ∀ p ∈ a, Lt p q := fun p hp => hab p hp q List.mem_cons_self
      have hca : Chain w a := hwc ⟨ha, fun p hp => hc.2 p (List.mem_append_left _ hp)⟩ fun h => Lt.irrefl _ (haq q h)
      have hcb : Chain w b := hwc ⟨hb, fun p hp => hc.2 p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))⟩
        fun h => Lt.irrefl _ (hqb q h)
      have hz : ∃ z ∈ w, (∀ p ∈ a, Lt p z) ∧ Lt z (pt P (i + 1)) := by
        rcases List.eq_nil_or_concat a with rfl | ⟨a', r, rfl⟩
        · exact ⟨pt P i, hD.1.2 _ (pt_mem (by omega)), by simp, hD.1.lt (by omega) hi⟩
        · rw [List.concat_eq_append] at *
          obtain ⟨z, hz, hz1, hz2⟩ := h1 r (hca.2 r (by simp)) (haq r (by simp))
          refine ⟨z, hz, fun p hp => ?_, hz2⟩
          rw [List.pairwise_append] at ha
          rcases List.mem_append.1 hp with hp | hp
          · exact (ha.2.2 p hp r (by simp)).trans hz1
          · rw [List.mem_singleton] at hp; exact hp ▸ hz1
      have hz' : ∃ z ∈ w, (∀ p ∈ b, Lt z p) ∧ (0 < i → Lt (pt P (i - 1)) z) := by
        cases b with
        | nil => exact ⟨pt P i, hD.1.2 _ (pt_mem (by omega)), by simp, fun h0 => hD.1.lt (by omega) (by omega)⟩
        | cons r b' =>
          obtain ⟨z, hz, hz1, hz2⟩ := h2 r (hcb.2 r List.mem_cons_self) (hqb r List.mem_cons_self)
          refine ⟨z, hz, fun p hp => ?_, hz2⟩
          rw [List.pairwise_cons] at hb
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hz1
          · exact hz1.trans (hb.1 p hp)
      obtain ⟨z, hz, hz1, hz2⟩ := hz
      obtain ⟨z', hz', hz1', hz2'⟩ := hz'
      have hL : Chain w (a ++ z :: P.drop (i + 1)) := chain_mid hca (hD.1.sub (List.drop_sublist _ _)) hz hz1 fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hp
        have e : P[i + 1 + j] = pt P (i + 1 + j) := by rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [e]
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact hz2
        · exact hz2.trans (hD.1.lt (by omega) (by omega))
      have hR : Chain w (P.take i ++ z' :: b) := chain_mid (hD.1.sub (List.take_sublist _ _)) hcb hz' (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hp
        have e : P[j] = pt P j := by rw [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [e]
        have h3 := hz2' (by omega)
        rcases Nat.lt_or_ge j (i - 1) with h0 | h0
        · exact (hD.1.lt h0 (by omega)).trans h3
        · have : j = i - 1 := by omega
          rw [this]; exact h3) hz1'
      have hL1 := hD.2.1 _ hL
      have hR1 := hD.2.1 _ hR
      have hL2 := hD.2.2 _ hL
      have hR2 := hD.2.2 _ hR
      simp only [List.length_append, List.length_cons, List.length_take, List.length_drop] at hL1 hR1 hL2 hR2 ⊢
      refine ⟨by omega, fun he j hj => ?_⟩
      have hla : a.length = i := by omega
      have hlb : b.length = P.length - (i + 1) := by omega
      rcases Nat.lt_trichotomy j i with hji | rfl | hji
      · have := hL2 (by omega) j hj
        rw [pt_append_left _ (by omega)] at this
        rw [pt_append_left _ (by omega)]; exact this
      · rw [pt_append_right _ (by omega), hla, Nat.sub_self, pt_zero]; exact hq
      · have := hR2 (by omega) j hj
        have hlt : (P.take i).length = i := by rw [List.length_take]; omega
        obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
        rw [pt_append_right _ (by omega), hlt, Nat.add_sub_cancel_left, pt_succ] at this
        rw [pt_append_right _ (by omega), hla, Nat.add_sub_cancel_left, pt_succ]; exact this
    · exact ⟨hD.2.1 c (hwc hc hqc), hD.2.2 c (hwc hc hqc)⟩
  exact ⟨⟨hD.1.1, fun p hp => (hw p).2 (Or.inr (hD.1.2 p hp))⟩, fun c hc => (key c hc).1, fun c hc => (key c hc).2⟩

section

/-! ## Safe places -/

/-- The widths: `E` for the small squares, `D` for the gaps, `H` for the far distance, `N` for the side of the square. -/
structure Par where
  E : Nat
  D : Nat
  H : Nat
  N : Nat
  hE : 0 < E
  hED : E ≤ D
  hEH : E ≤ H

variable (u : Par)

/-- Both gaps next to the point with number `i` are large. -/
def Good (P : List Pt) (i : Nat) : Prop :=
  0 < i ∧ i + 1 < P.length ∧ (pt P (i - 1)).1 + u.D ≤ (pt P i).1 ∧ (pt P i).2 + u.D ≤ (pt P (i + 1)).2

/-- The small square to the upper left of the point with number `i`. -/
def Sq (P : List Pt) (i : Nat) (q : Pt) : Prop :=
  (pt P i).1 < q.1 + u.E ∧ q.1 < (pt P i).1 ∧ (pt P i).2 < q.2 ∧ q.2 < (pt P i).2 + u.E

/-- The four rectangles to the upper left of the point with number `i`. -/
def RA (P : List Pt) (i : Nat) (r : Pt) : Prop :=
  (pt P i).1 < r.1 + u.E ∧ r.1 ≤ (pt P i).1 ∧ (pt P i).2 < r.2 ∧ r.2 ≤ (pt P i).2 + u.H
def RB (P : List Pt) (i : Nat) (r : Pt) : Prop :=
  (pt P i).1 ≤ r.1 + u.H ∧ r.1 < (pt P i).1 ∧ (pt P i).2 ≤ r.2 ∧ r.2 < (pt P i).2 + u.E
def RC (P : List Pt) (i : Nat) (r : Pt) : Prop :=
  (pt P i).1 < r.1 + u.D ∧ r.1 + u.E ≤ (pt P i).1 ∧ (pt P i).2 < r.2 ∧ r.2 ≤ (pt P i).2 + u.H
def RD (P : List Pt) (i : Nat) (r : Pt) : Prop :=
  (pt P i).1 ≤ r.1 + u.H ∧ r.1 < (pt P i).1 ∧ (pt P i).2 + u.E ≤ r.2 ∧ r.2 < (pt P i).2 + u.D

/-- The point with number `i` is safe: an additional point in its small square does not change the chain. -/
def Safe (w P : List Pt) (i : Nat) : Prop :=
  Good u P i ∧ (∀ r ∈ w, ¬ RA u P i r) ∧ (∀ r ∈ w, ¬ RB u P i r) ∧
    ((pt P i).2 + u.H < u.N → ∃ r ∈ w, RC u P i r) ∧ (u.H ≤ (pt P i).1 → ∃ r ∈ w, RD u P i r)

variable {u}

theorem Safe.stable {w w' P : List Pt} {q : Pt} {i : Nat} (hD : Dom w P) (hs : Safe u w P i) (hq : Sq u P i q)
    (hN : ∀ r ∈ w, r.2 < u.N) (hw : ∀ r, r ∈ w' ↔ r = q ∨ r ∈ w) : Dom w' P := by
  obtain ⟨⟨hi0, hi, hg1, hg2⟩, hA, hB, hC, hR⟩ := hs
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  have hnext := hD.1.lt (i := i) (j := i + 1) (by omega) hi
  have hprev := hD.1.lt (i := i - 1) (j := i) (by omega) (by omega)
  have hE := u.hE
  have hED := u.hED
  refine hD.stable hw hi ⟨by omega, by omega⟩ (fun r hr hrq => ?_) fun r hr hrq => ?_
  · have hb := hB r hr
    unfold RB at hb
    unfold Lt at hrq hnext ⊢
    by_cases h : r.2 < (pt P i).2
    · exact ⟨pt P i, hD.1.2 _ (pt_mem (by omega)), ⟨by omega, h⟩, hnext⟩
    · obtain ⟨z, hz, hz'⟩ := hR (by omega)
      unfold RD at hz'
      exact ⟨z, hz, ⟨by omega, by omega⟩, by omega, by omega⟩
  · have ha := hA r hr
    have hrN := hN r hr
    unfold RA at ha
    unfold Lt at hrq hprev ⊢
    by_cases h : (pt P i).1 < r.1
    · exact ⟨pt P i, hD.1.2 _ (pt_mem (by omega)), ⟨h, by omega⟩, fun _ => hprev⟩
    · obtain ⟨z, hz, hz'⟩ := hC (by omega)
      unfold RC at hz'
      exact ⟨z, hz, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩

theorem good_sep {w P : List Pt} (hP : Chain w P) {i j : Nat} (hi : Good u P i) (hj : Good u P j) (h : i < j) :
    (pt P i).1 + u.D ≤ (pt P j).1 ∧ (pt P i).2 + u.D ≤ (pt P j).2 := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hi
  obtain ⟨hj0, hj1, hj2, hj3⟩ := hj
  have h1 : (pt P i).1 ≤ (pt P (j - 1)).1 := by
    rcases Nat.lt_or_ge i (j - 1) with h' | h'
    · exact Nat.le_of_lt (hP.lt h' (by omega)).1
    · have : i = j - 1 := by omega
      rw [this]; exact Nat.le_refl _
  have h2 : (pt P (i + 1)).2 ≤ (pt P j).2 := by
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · exact Nat.le_of_lt (hP.lt h' (by omega)).2
    · have : i + 1 = j := by omega
      rw [this]; exact Nat.le_refl _
  omega

theorem sq_unique {w P : List Pt} (hP : Chain w P) {i j : Nat} (hi : Good u P i) (hj : Good u P j) {q : Pt} (h : Sq u P i q)
    (h' : Sq u P j q) : i = j := by
  unfold Sq at h h'
  have hED := u.hED
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := good_sep hP hi hj hij; omega
  · exact hij
  · have := good_sep hP hj hi hij; omega

variable (u) in
/-- The number of good points with a nonempty small square. -/
noncomputable def bc (w P : List Pt) : Nat := num (List.range P.length) (fun i => Good u P i ∧ ∃ q ∈ w, Sq u P i q)

variable (u) in
/-- The number of safe points. -/
noncomputable def sc (w P : List Pt) : Nat := num (List.range P.length) (Safe u w P)

theorem Safe.empty {w P : List Pt} {i : Nat} (hs : Safe u w P i) {q : Pt} (hq : Sq u P i q) : q ∉ w := by
  intro h
  refine hs.2.1 q h ?_
  unfold Sq at hq
  unfold RA
  have := u.hEH
  omega

theorem Safe.bc {w w' P : List Pt} {q : Pt} {i : Nat} (hP : Chain w P) (hs : Safe u w P i) (hq : Sq u P i q)
    (hw : ∀ r, r ∈ w' ↔ r = q ∨ r ∈ w) : bc u w' P = bc u w P + 1 := by
  refine num_insert List.nodup_range (i := i) (List.mem_range.2 (by have := hs.1.2.1; omega)) (fun h => ?_) fun j _ => ?_
  · obtain ⟨q', hq', hs'⟩ := h.2
    exact hs.empty hs' hq'
  · constructor
    · rintro ⟨hj, q', hq', hs'⟩
      rcases (hw q').1 hq' with rfl | hq'
      · exact Or.inr (sq_unique hP hj hs.1 hs' hq)
      · exact Or.inl ⟨hj, q', hq', hs'⟩
    · rintro (⟨hj, q', hq', hs'⟩ | rfl)
      · exact ⟨hj, q', (hw q').2 (Or.inr hq'), hs'⟩
      · exact ⟨hs.1, q, (hw q).2 (Or.inl rfl), hq⟩

theorem Safe.sc {w w' P : List Pt} {q : Pt} {i : Nat} (hP : Chain w P) (hs : Safe u w P i) (hq : Sq u P i q)
    (hw : ∀ r, r ∈ w' ↔ r = q ∨ r ∈ w) : sc u w P ≤ sc u w' P + 1 := by
  refine num_lose List.nodup_range (i := i) fun j _ hj hji => ?_
  have hsub : ∀ r ∈ w, r ∈ w' := fun r hr => (hw r).2 (Or.inr hr)
  have hED := u.hED
  have hsep : (pt P i).1 + u.D ≤ (pt P j).1 ∧ (pt P i).2 + u.D ≤ (pt P j).2 ∨ (pt P j).1 + u.D ≤ (pt P i).1 ∧ (pt P j).2 + u.D ≤
    (pt P i).2 := by
    rcases Nat.lt_or_gt_of_ne hji with h | h
    · exact Or.inr (good_sep hP hj.1 hs.1 h)
    · exact Or.inl (good_sep hP hs.1 hj.1 h)
  unfold Sq at hq
  refine ⟨hj.1, fun r hr => ?_, fun r hr => ?_, fun h => ?_, fun h => ?_⟩
  · rcases (hw r).1 hr with rfl | hr
    · unfold RA; omega
    · exact hj.2.1 r hr
  · rcases (hw r).1 hr with rfl | hr
    · unfold RB; omega
    · exact hj.2.2.1 r hr
  · obtain ⟨r, hr, h'⟩ := hj.2.2.2.1 h
    exact ⟨r, hsub r hr, h'⟩
  · obtain ⟨r, hr, h'⟩ := hj.2.2.2.2 h
    exact ⟨r, hsub r hr, h'⟩

/-! ### Many longest chains -/

open Classical in
/-- All lists with the entries `pt P a, pt P (a + 1), …`, some of which are replaced by those of `q` in places with `J`. -/
noncomputable def choices (P : List Pt) (J : Nat → Prop) (q : Nat → Pt) : Nat → Nat → List (List Pt)
  | _, 0 => [[]]
  | a, n + 1 => (if J a then [pt P a, q a] else [pt P a]).flatMap fun x => (choices P J q (a + 1) n).map (x :: ·)

theorem length_choices (P : List Pt) (J : Nat → Prop) (q : Nat → Pt) : ∀ n a, (choices P J q a n).length = 2 ^ num (List.range' a n) J
  | 0, a => by simp [choices, num_nil]
  | n + 1, a => by
    have ih := length_choices P J q n (a + 1)
    rw [choices, List.range'_succ]
    by_cases h : J a
    · rw [ite_eq_left h, num_cons_pos h, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
      simp only [List.length_append, List.length_map, List.length_nil, ih, Nat.pow_succ]; omega
    · rw [ite_eq_right h, num_cons_neg h, List.flatMap_cons, List.flatMap_nil]
      simp only [List.length_append, List.length_map, List.length_nil, ih]; omega

theorem mem_choices {P : List Pt} {J : Nat → Prop} {q : Nat → Pt} : ∀ {n a : Nat} {c : List Pt}, c ∈ choices P J q a n →
    c.length = n ∧ ∀ j, j < n → pt c j = pt P (a + j) ∨ (J (a + j) ∧ pt c j = q (a + j))
  | 0, a, c, h => by
    rw [choices, List.mem_singleton] at h; subst h
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, a, c, h => by
    rw [choices, List.mem_flatMap] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    have ih := mem_choices hd
    refine ⟨by rw [List.length_cons, ih.1], fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [pt_zero, Nat.add_zero]
      by_cases hJ : J a
      · rw [ite_eq_left hJ, List.mem_cons, List.mem_singleton] at hx
        exact hx.imp id fun e => ⟨hJ, e⟩
      · rw [ite_eq_right hJ, List.mem_singleton] at hx
        exact Or.inl hx
    | succ j =>
      rw [pt_succ]
      have := ih.2 j (by omega)
      rwa [show a + (j + 1) = a + 1 + j by omega]

theorem nodup_choices {P : List Pt} {J : Nat → Prop} {q : Nat → Pt} (h : ∀ i, J i → pt P i ≠ q i) : ∀ n a, (choices P J q a n).Nodup
  | 0, a => by simp [choices]
  | n + 1, a => by
    have ih := nodup_choices h n (a + 1)
    have hm : ∀ x : Pt, ((choices P J q (a + 1) n).map (x :: ·)).Nodup := fun x => nodup_map_on ih fun c _ d _ e => (List.cons.inj e).2
    rw [choices]
    by_cases hJ : J a
    · rw [ite_eq_left hJ, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
      refine ⟨hm _, hm _, fun c hc d hd e => ?_⟩
      obtain ⟨c', _, rfl⟩ := List.mem_map.1 hc
      obtain ⟨d', _, rfl⟩ := List.mem_map.1 hd
      exact h a hJ (List.cons.inj e).1
    · rw [ite_eq_right hJ, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hm _

/-- A longest chain with `b` nonempty small squares gives `2 ^ b` longest chains. -/
theorem many_chains {w P : List Pt} (hP : Chain w P) : ∃ C : List (List Pt), C.Nodup ∧ C.length = 2 ^ bc u w P ∧
    ∀ c ∈ C, Chain w c ∧ c.length = P.length := by
  have hq : ∀ i, ∃ q : Pt, (Good u P i ∧ ∃ q ∈ w, Sq u P i q) → q ∈ w ∧ Sq u P i q := fun i => by
    by_cases h : ∃ q ∈ w, Sq u P i q
    · obtain ⟨q, h⟩ := h; exact ⟨q, fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h'.2 h⟩
  replace hq := Classical.skolem.1 hq
  obtain ⟨q, hq⟩ := hq
  refine ⟨choices P (fun i => Good u P i ∧ ∃ q ∈ w, Sq u P i q) q 0 P.length, nodup_choices (fun i h e => ?_) _ _, ?_, fun c hc => ?_⟩
  · have := (hq i h).2.2.1
    rw [← e] at this; exact Nat.lt_irrefl _ this
  · rw [length_choices, bc, List.range_eq_range']
  · obtain ⟨hl, hc⟩ := mem_choices hc
    simp only [Nat.zero_add] at hc
    refine ⟨⟨pairwise_pt.2 fun i j hij hj => ?_, fun p hp => ?_⟩, hl⟩
    · rw [hl] at hj
      have hE := u.hE
      have hED := u.hED
      have h1 : (pt c i).1 ≤ (pt P i).1 ∧ (pt P i).2 ≤ (pt c i).2 ∧ (pt c i).2 < (pt P (i + 1)).2 := by
        have hn := hP.lt (i := i) (j := i + 1) (by omega) (by omega)
        unfold Lt at hn
        rcases hc i (by omega) with e | ⟨hJ, e⟩
        · rw [e]; omega
        · have h2 := (hq i hJ).2
          have h3 := hJ.1.2.2.2
          unfold Sq at h2
          rw [e]; omega
      have h2 : (pt P (j - 1)).1 < (pt c j).1 ∧ (pt P j).2 ≤ (pt c j).2 := by
        have hn := hP.lt (i := j - 1) (j := j) (by omega) (by omega)
        unfold Lt at hn
        rcases hc j (by omega) with e | ⟨hJ, e⟩
        · rw [e]; omega
        · have h2 := (hq j hJ).2
          have h3 := hJ.1.2.2.1
          unfold Sq at h2
          rw [e]; omega
      have h3 : (pt P i).1 ≤ (pt P (j - 1)).1 := by
        rcases Nat.lt_or_ge i (j - 1) with h' | h'
        · exact Nat.le_of_lt (hP.lt h' (by omega)).1
        · have : i = j - 1 := by omega
          rw [this]; exact Nat.le_refl _
      have h4 : (pt P (i + 1)).2 ≤ (pt P j).2 := by
        rcases Nat.lt_or_ge (i + 1) j with h' | h'
        · exact Nat.le_of_lt (hP.lt h' (by omega)).2
        · have : i + 1 = j := by omega
          rw [this]; exact Nat.le_refl _
      exact ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := mem_pt hp
      rw [hl] at hi
      rcases hc i hi with e | ⟨hJ, e⟩
      · rw [e]; exact hP.2 _ (pt_mem hi)
      · rw [e]; exact (hq i hJ).1

end

section

/-! ## Adding points to a random set -/

/-- The square with side `N`. -/
def grid (N : Nat) : List Pt := (List.range N).flatMap fun x => (List.range N).map fun y => (x, y)

theorem mem_grid {N : Nat} {p : Pt} : p ∈ grid N ↔ p.1 < N ∧ p.2 < N := by
  rw [grid, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    exact ⟨List.mem_range.1 hx, List.mem_range.1 hy⟩
  · exact fun h => ⟨p.1, List.mem_range.2 h.1, List.mem_map.2 ⟨p.2, List.mem_range.2 h.2, rfl⟩⟩

theorem nodup_grid (N : Nat) : (grid N).Nodup := by
  rw [grid, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x _ => nodup_map_on List.nodup_range fun _ _ _ _ e => (Prod.mk.inj e).2, List.nodup_range.imp fun hab p hp q hq e => ?_⟩
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
  obtain ⟨y', _, rfl⟩ := List.mem_map.1 hq
  exact hab (Prod.mk.inj e).1

theorem num_grid (N : Nat) (P Q : Nat → Prop) : num (grid N) (fun r => P r.1 ∧ Q r.2) = num (List.range N) P * num (List.range N) Q := by
  rw [grid, num_flatMap]
  generalize hM : num (List.range N) Q = m
  have h : ∀ L : List Nat, (L.map fun x => num ((List.range N).map fun y => (x, y)) (fun r : Pt => P r.1 ∧ Q r.2)).sum = num L P * m := by
    intro L
    induction L with
    | nil => simp [num_nil]
    | cons x L ih =>
      rw [List.map_cons, List.sum_cons, ih, num_map]
      by_cases hp : P x
      · rw [num_cons_pos hp, Nat.succ_mul, ← hM, Nat.add_comm]
        congr 1
        exact num_congr fun y _ => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      · rw [num_cons_neg hp, num_none fun y _ h => hp h.1, Nat.zero_add]
  exact h _

theorem length_grid (N : Nat) : (grid N).length = N * N := by
  have h := num_grid N (fun _ => True) (fun _ => True)
  rw [num_all fun _ _ => ⟨trivial, trivial⟩, num_all fun _ _ => trivial, List.length_range] at h
  exact h

/-- The number of points in a rectangle inside of the square. -/
theorem num_rect {N a b x y : Nat} (hx : a + x ≤ N) (hy : b + y ≤ N) :
    num (grid N) (fun r => (a ≤ r.1 ∧ r.1 < a + x) ∧ b ≤ r.2 ∧ r.2 < b + y) = x * y := by
  rw [num_grid N (fun t => a ≤ t ∧ t < a + x) (fun t => b ≤ t ∧ t < b + y), num_interval a x N hx, num_interval b y N hy]

theorem num_rect_le (N a b x y : Nat) :
    num (grid N) (fun r => (a ≤ r.1 ∧ r.1 < a + x) ∧ b ≤ r.2 ∧ r.2 < b + y) ≤ x * y := by
  rw [num_grid N (fun t => a ≤ t ∧ t < a + x) (fun t => b ≤ t ∧ t < b + y)]
  exact Nat.mul_le_mul (num_interval_le a x N) (num_interval_le b y N)

variable (u : Par)

/-- The number of sets of `n` points with `b` nonempty small squares and at least `g` safe points. -/
noncomputable def Cnt (n b g : Nat) : Nat := num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ bc u w P = b ∧ g ≤ sc u w P)

/-- The set `w` with the additional point `q`. -/
def ins (N : Nat) (q : Pt) (w : List Pt) : List Pt := (grid N).filter fun p => decide (p = q ∨ p ∈ w)

variable {u}

theorem mem_ins {N : Nat} {q : Pt} {w : List Pt} (hq : q ∈ grid N) (hw : w.Sublist (grid N)) (r : Pt) : r ∈ ins N q w ↔ r = q ∨ r ∈ w := by
  rw [ins, List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | h
  · exact hq
  · exact hw.subset h

theorem length_ins {N : Nat} {q : Pt} {w : List Pt} (hq : q ∈ grid N) (hw : w.Sublist (grid N)) (hn : q ∉ w) :
    (ins N q w).length = w.length + 1 := by
  rw [ins, ← num_eq, num_insert (P := (· ∈ w)) (nodup_grid N) hq hn fun j _ => or_comm,
    num_mem_eq (nodup_grid N) ((nodup_grid N).sublist hw) fun p hp => hw.subset hp]

theorem chain_lt_grid {N : Nat} {w P : List Pt} (hw : w.Sublist (grid N)) (hP : Chain w P) {i : Nat} (hi : i < P.length) :
    (pt P i).1 < N ∧ (pt P i).2 < N := mem_grid.1 (hw.subset (hP.2 _ (pt_mem hi)))

/-- The small squares have `(E - 1) ^ 2` points. -/
theorem num_sq {w P : List Pt} (hw : w.Sublist (grid u.N)) (hP : Chain w P) {i : Nat} (hi : Good u P i) :
    num (grid u.N) (Sq u P i) = (u.E - 1) * (u.E - 1) := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hi
  have h1 := chain_lt_grid hw hP hi1
  have h2 := chain_lt_grid hw hP (i := i) (by omega)
  have hE := u.hE
  have hED := u.hED
  rw [← num_rect (N := u.N) (a := (pt P i).1 + 1 - u.E) (b := (pt P i).2 + 1) (x := u.E - 1) (y := u.E - 1) (by omega) (by omega)]
  refine num_congr fun r _ => ?_
  unfold Sq
  omega

theorem step (n b g : Nat) : Cnt u n b (g + 1) * ((g + 1) * ((u.E - 1) * (u.E - 1))) ≤ Cnt u (n + 1) (b + 1) g * (b + 1) := by
  have hN : ∀ {w : List Pt}, w.Sublist (grid u.N) → ∀ r ∈ w, r.2 < u.N := fun hw r hr => (mem_grid.1 (hw.subset hr)).2
  refine double_count (Q := grid u.N) (R := fun w q => ∃ P, Dom w P ∧ ∃ i ∈ List.range P.length, Safe u w P i ∧ Sq u P i q)
    (S := fun v q => ∃ P, Dom v P ∧ ∃ i ∈ List.range P.length, Good u P i ∧ (q ∈ v ∧ Sq u P i q) ∧ ∀ q' ∈ v, Sq u P i q' → q' = q)
    (fun w q => ins u.N q w) (nodup_subs (nodup_grid _) n) ?_ ?_ ?_ ?_
  · rintro w hw ⟨P, hP, -, hs⟩
    classical
    have hw' := (mem_subs.1 hw).1
    let I := (List.range P.length).filter (fun i => decide (Safe u w P i))
    have hI : ∀ i ∈ I, Safe u w P i := fun i hi => by simpa using (List.mem_filter.1 hi).2
    have h1 : I.Pairwise (fun i j => ∀ q, Sq u P i q → ¬ Sq u P j q) :=
      (List.nodup_range.sublist List.filter_sublist).imp_of_mem fun ha hb hab q hq hq' =>
        hab (sq_unique hP.1 (hI _ ha).1 (hI _ hb).1 hq hq')
    have h2 := num_disjoint (L := grid u.N) (R := fun i q => Sq u P i q) h1
    have h3 : I.length * ((u.E - 1) * (u.E - 1)) ≤ (I.map fun i => num (grid u.N) (Sq u P i)).sum := by
      have := num_mul_le_sum (L := I) (f := fun i => num (grid u.N) (Sq u P i)) (P := fun _ => True) fun i hi _ =>
        Nat.le_of_eq (num_sq hw' hP.1 (hI i hi).1).symm
      rwa [num_all fun _ _ => trivial] at this
    have h4 : g + 1 ≤ I.length := by rw [sc, num_eq] at hs; exact hs
    refine Nat.le_trans (Nat.mul_le_mul_right _ h4) (Nat.le_trans h3 (Nat.le_trans h2 (num_mono fun q _ h => ?_)))
    obtain ⟨i, hi, hq⟩ := h
    exact ⟨P, hP, i, (List.mem_filter.1 hi).1, hI i hi, hq⟩
  · rintro w hw q hq ⟨P, hP, hb, hs⟩ ⟨P', hP', i, hi, hsafe, hsq⟩
    obtain rfl := hP.unique hP'
    have hw' := mem_subs.1 hw
    have hm := mem_ins hq hw'.1
    have hn := hsafe.empty hsq
    have hD : Dom (ins u.N q w) P := hsafe.stable hP hsq (hN hw'.1) hm
    refine ⟨mem_subs.2 ⟨List.filter_sublist, by rw [length_ins hq hw'.1 hn, hw'.2]⟩, ⟨P, hD, by rw [hsafe.bc hP.1 hsq hm, hb], ?_⟩,
      P, hD, i, hi, hsafe.1, ⟨(hm q).2 (Or.inl rfl), hsq⟩, fun q' hq' hs' => ((hm q').1 hq').resolve_right (hsafe.empty hs')⟩
    have := hsafe.sc hP.1 hsq hm
    omega
  · rintro w hw w' hw' q hq - - ⟨P, _, i, _, hsafe, hsq⟩ ⟨P', _, i', _, hsafe', hsq'⟩ he
    have h1 := mem_subs.1 hw
    have h2 := mem_subs.1 hw'
    have hn := hsafe.empty hsq
    have hn' := hsafe'.empty hsq'
    refine eq_of_mem (nodup_grid _) h1.1 h2.1 fun a => ?_
    have he' : a ∈ ins u.N q w ↔ a ∈ ins u.N q w' := by
      have he2 : ins u.N q w = ins u.N q w' := he
      rw [he2]
    rw [mem_ins hq h1.1, mem_ins hq h2.1] at he'
    by_cases ha : a = q
    · subst ha; exact ⟨fun h => absurd h hn, fun h => absurd h hn'⟩
    · simpa [ha] using he'
  · rintro v hv ⟨P, hP, hb, -⟩
    rw [← hb]
    refine num_rel (nodup_grid _) (fun q i => (q ∈ v ∧ Sq u P i q) ∧ ∀ q' ∈ v, Sq u P i q' → q' = q) ?_ ?_
    · rintro q _ ⟨P', hP', i, hi, hg, hq, hu⟩
      obtain rfl := hP.unique hP'
      exact ⟨i, hi, ⟨hg, q, hq.1, hq.2⟩, hq, hu⟩
    · rintro q _ q' _ i - - ⟨hq, _⟩ ⟨_, hu'⟩
      exact hu' q hq.1 hq.2

theorem iterate (r : Nat) : ∀ n b g, Cnt u n b (g + r) * (g * ((u.E - 1) * (u.E - 1))) ^ r ≤ Cnt u (n + r) (b + r) g * (b + r) ^ r := by
  induction r with
  | zero => intro n b g; simp
  | succ r ih =>
    intro n b g
    have h1 := step (u := u) n b (g + r)
    have h2 := ih (n + 1) (b + 1) g
    generalize (u.E - 1) * (u.E - 1) = e at *
    calc Cnt u n b (g + (r + 1)) * (g * e) ^ (r + 1) = (Cnt u n b (g + r + 1) * (g * e)) * (g * e) ^ r := by
          rw [Nat.pow_succ]; show Cnt u n b (g + r + 1) * _ = _; ac_rfl
      _ ≤ (Cnt u n b (g + r + 1) * ((g + r + 1) * e)) * (g * e) ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ (Cnt u (n + 1) (b + 1) (g + r) * (b + 1)) * (g * e) ^ r := Nat.mul_le_mul_right _ h1
      _ = (Cnt u (n + 1) (b + 1) (g + r) * (g * e) ^ r) * (b + 1) := Nat.mul_right_comm _ _ _
      _ ≤ (Cnt u (n + 1 + r) (b + 1 + r) g * (b + 1 + r) ^ r) * (b + 1) := Nat.mul_le_mul_right _ h2
      _ ≤ (Cnt u (n + 1 + r) (b + 1 + r) g * (b + 1 + r) ^ r) * (b + 1 + r) := Nat.mul_le_mul_left _ (by omega)
      _ = Cnt u (n + (r + 1)) (b + (r + 1)) g * (b + (r + 1)) ^ (r + 1) := by
          rw [show n + 1 + r = n + (r + 1) by omega, show b + 1 + r = b + (r + 1) by omega, Nat.mul_assoc, ← Nat.pow_succ]

end

/-! ## Chains with defects -/

/-- A sorted list with entries from a sorted list is a sublist of it. -/
theorem sublist_of_sorted {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) : ∀ {l c : List α}, c.Pairwise r → l.Pairwise r →
    (∀ p ∈ c, p ∈ l) → c.Sublist l
  | [], c, _, _, h => by
    cases c with
    | nil => exact List.Sublist.refl _
    | cons a c => exact absurd (h a List.mem_cons_self) List.not_mem_nil
  | z :: l, [], _, _, _ => List.nil_sublist _
  | z :: l, a :: c, hc, hl, h => by
    have hirr : ∀ a, ¬ r a a := fun a h => hr a a h h
    rw [List.pairwise_cons] at hl
    by_cases e : a = z
    · subst e
      refine (sublist_of_sorted hr (List.pairwise_cons.1 hc).2 hl.2 fun p hp => ?_).cons_cons a
      refine (List.mem_cons.1 (h p (List.mem_cons_of_mem _ hp))).resolve_left fun e => ?_
      exact hirr a (e ▸ (List.pairwise_cons.1 hc).1 p hp)
    · refine (sublist_of_sorted hr hc hl.2 fun p hp => ?_).cons z
      refine (List.mem_cons.1 (h p hp)).resolve_left fun e' => ?_
      subst e'
      have h1 := (List.mem_cons.1 (h a List.mem_cons_self)).resolve_left e
      have h2 := (List.mem_cons.1 hp).resolve_left fun e' => e e'.symm
      exact hr a p ((List.pairwise_cons.1 hc).1 p h2) (hl.1 a h1)

theorem sublist_range {N : Nat} {c : List Nat} (hc : c.Pairwise (· < ·)) (h : ∀ p ∈ c, p < N) : c.Sublist (List.range N) :=
  sublist_of_sorted (fun _ _ h h' => Nat.lt_asymm h h') hc List.pairwise_lt_range fun p hp => List.mem_range.2 (h p hp)

/-- Increasing lists with `t` small gaps in given places. -/
theorem num_gaps (N D : Nat) : ∀ (J : List Nat), J.Pairwise (fun a b => b < a) → (∀ i ∈ J, 0 < i) → ∀ m,
    num (subs (List.range N) (m + J.length)) (fun Z => ∀ i ∈ J, i < Z.length ∧ Z.getD i 0 < Z.getD (i - 1) 0 + D) ≤ D ^ J.length * ch N m
  | [], _, _, m => by
    refine Nat.le_trans (num_le _ _) ?_
    rw [length_subs, List.length_range]; simp
  | i :: J, hJ, h0, m => by
    rw [List.pairwise_cons] at hJ
    have hi := h0 i List.mem_cons_self
    have ih := num_gaps N D J hJ.2 (fun j hj => h0 j (List.mem_cons_of_mem _ hj)) m
    have hinc : ∀ {Z : List Nat}, Z.Sublist (List.range N) → Z.Pairwise (· < ·) := fun h => List.pairwise_lt_range.sublist h
    refine Nat.le_trans (num_mono (Q := fun Z => ∃ d ∈ List.range D, (i < Z.length ∧ Z.getD i 0 = Z.getD (i - 1) 0 + d) ∧
      ∀ j ∈ J, j < Z.length ∧ Z.getD j 0 < Z.getD (j - 1) 0 + D) fun Z hZ h => ?_) (Nat.le_trans (num_exists _ _ _) ?_)
    · have h1 := h i List.mem_cons_self
      have h2 := List.pairwise_iff_getElem.1 (hinc (mem_subs.1 hZ).1) (i - 1) i (by omega) h1.1 (by omega)
      have h3 : Z.getD (i - 1) 0 < Z.getD i 0 := by
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1.1, List.getElem?_eq_getElem (by omega)]
      exact ⟨Z.getD i 0 - Z.getD (i - 1) 0, List.mem_range.2 (by omega), ⟨h1.1, by omega⟩, fun j hj => h j (List.mem_cons_of_mem _ hj)⟩
    · refine Nat.le_trans (sum_le (c := D ^ J.length * ch N m) fun d _ => ?_) ?_
      · refine Nat.le_trans (num_inj (nodup_subs List.nodup_range _) (fun Z => Z.eraseIdx i) (fun Z hZ h => ?_)
          fun Z hZ Z' hZ' h h' he => ?_) ih
        · rw [mem_subs] at hZ
          have hl : (Z.eraseIdx i).length = m + J.length := by
            rw [List.length_eraseIdx_of_lt h.1.1, hZ.2, List.length_cons]; omega
          refine ⟨mem_subs.2 ⟨(List.eraseIdx_sublist _ _).trans hZ.1, hl⟩, fun j hj => ?_⟩
          have hji := hJ.1 j hj
          have h1 := h.2 j hj
          have h2 := h.1.1
          have h3 := List.length_eraseIdx_of_lt h2
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx_of_lt hji,
            List.getElem?_eraseIdx_of_lt (by omega),
            ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
          exact ⟨by show j < (Z.eraseIdx i).length; omega, h1.2⟩
        · have he : Z.eraseIdx i = Z'.eraseIdx i := he
          have hlt : ∀ j, j < i → Z[j]? = Z'[j]? := fun j hj => by
            have := congrArg (fun l => l[j]?) he
            simpa only [List.getElem?_eraseIdx_of_lt hj] using this
          have hgt : ∀ j, i ≤ j → Z[j + 1]? = Z'[j + 1]? := fun j hj => by
            have := congrArg (fun l => l[j]?) he
            simpa only [List.getElem?_eraseIdx_of_ge hj] using this
          refine List.ext_getElem? fun j => ?_
          rcases Nat.lt_trichotomy j i with hj | rfl | hj
          · exact hlt j hj
          · have h1 := h.1.2
            have h2 := h'.1.2
            have h3 : Z.getD (j - 1) 0 = Z'.getD (j - 1) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hlt (j - 1) (by omega)]
            have h4 : Z.getD j 0 = Z'.getD j 0 := by rw [h1, h2, h3]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1.1,
              List.getElem?_eq_getElem h'.1.1] at h4
            rw [List.getElem?_eq_getElem h.1.1, List.getElem?_eq_getElem h'.1.1]
            exact congrArg some h4
          · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
            exact hgt k (by omega)
      · rw [List.length_range, List.length_cons, Nat.pow_succ, Nat.mul_comm (D ^ _) D, Nat.mul_assoc]
        exact Nat.le_refl _

/-! ### Regions that belong to a chain -/

/-- All of the points `c` are in the set, and each of the disjoint small regions contains a further point. -/
theorem hit_bound {N : Nat} {c : List Pt} (hc : c.Nodup) {I : List Nat} {R : Nat → Pt → Prop} {A : Nat}
    (hd : I.Pairwise (fun i j => ∀ r, R i r → ¬ R j r)) (hA : ∀ i ∈ I, num (grid N) (R i) ≤ A) (hR : ∀ i ∈ I, ∀ p ∈ c, ¬ R i p) (m : Nat) :
    num (subs (grid N) (m + I.length + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, ∃ r ∈ w, R i r) ≤ A ^ I.length * ch (N * N) m := by
  have h1 := num_hits (nodup_grid N) A (I.map R) (List.pairwise_map.2 hd) (fun S hS => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS; exact hA i hi) m
  rw [List.length_map, length_grid] at h1
  refine Nat.le_trans (num_remove (nodup_grid N) hc (F := fun w => ∀ i ∈ I, ∃ r ∈ w, R i r) _ fun w _ _ h S hS => ?_) h1
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS
  obtain ⟨r, hr, hr'⟩ := h i hi
  exact ⟨r, List.mem_filter.2 ⟨hr, decide_eq_true fun hc' => hR i hi r hc' hr'⟩, hr'⟩

/-- All of the points `c` are in the set, and each of the disjoint large regions is empty. -/
theorem avoid_bound {N : Nat} {I : List Nat} {R : Nat → Pt → Prop} {A : Nat}
    (hd : I.Pairwise (fun i j => ∀ r, R i r → ¬ R j r)) (hA : ∀ i ∈ I, A ≤ num (grid N) (R i)) :
    ∃ V, V + I.length * A ≤ N * N ∧ ∀ (c : List Pt), c.Nodup → ∀ m,
      num (subs (grid N) (m + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, ∀ r ∈ w, ¬ R i r) ≤ ch V m := by
  obtain ⟨V, hV, h1⟩ := num_avoids (nodup_grid N) A (I.map R) (List.pairwise_map.2 hd) (fun S hS => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS; exact hA i hi)
  rw [List.length_map, length_grid] at hV
  refine ⟨V, hV, fun c hc m => ?_⟩
  refine Nat.le_trans (num_remove (nodup_grid N) hc (F := fun w => ∀ i ∈ I, ∀ r ∈ w, ¬ R i r) _ fun w _ _ h S hS => ?_) (h1 m)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS
  exact fun r hr => h i hi r (List.mem_filter.1 hr).1

theorem contain_bound {N : Nat} {c : List Pt} (hc : c.Nodup) (m : Nat) :
    num (subs (grid N) (m + c.length)) (fun w => ∀ p ∈ c, p ∈ w) ≤ ch (N * N) m := by
  have := num_remove (nodup_grid N) hc (F := fun _ => True) (F' := fun _ => True) m fun _ _ _ _ => trivial
  refine Nat.le_trans (num_mono fun w _ h => ⟨h, trivial⟩) (Nat.le_trans this (Nat.le_trans (num_le _ _) ?_))
  rw [length_subs, length_grid]; exact Nat.le_refl _

section

variable (u : Par)

/-! ### The six defects -/

/-- The gap before the point with number `i` is large in the first coordinate. -/
def Gx (P : List Pt) (i : Nat) : Prop := 0 < i ∧ i < P.length ∧ (pt P (i - 1)).1 + u.D ≤ (pt P i).1
/-- The gap after it is large in the second coordinate. -/
def Gy (P : List Pt) (i : Nat) : Prop := i + 1 < P.length ∧ (pt P i).2 + u.D ≤ (pt P (i + 1)).2
/-- The gap before it is small in the first coordinate. -/
def DX (P : List Pt) (i : Nat) : Prop := 0 < i ∧ i < P.length ∧ (pt P i).1 < (pt P (i - 1)).1 + u.D
/-- The gap after it is small in the second coordinate. -/
def DY (P : List Pt) (i : Nat) : Prop := i + 1 < P.length ∧ (pt P (i + 1)).2 < (pt P i).2 + u.D
/-- The set `w` meets the region `RA`. -/
def DA (w P : List Pt) (i : Nat) : Prop := Gx u P i ∧ ∃ r ∈ w, RA u P i r
/-- The set `w` meets the region `RB`. -/
def DB (w P : List Pt) (i : Nat) : Prop := Gy u P i ∧ ∃ r ∈ w, RB u P i r
/-- The set `w` misses the region `RC`, which lies in the grid. -/
def DC (w P : List Pt) (i : Nat) : Prop := (Gx u P i ∧ (pt P i).2 + u.H < u.N) ∧ ∀ r ∈ w, ¬ RC u P i r
/-- The set `w` misses the region `RD`, which lies in the grid. -/
def DR (w P : List Pt) (i : Nat) : Prop := (Gy u P i ∧ u.H ≤ (pt P i).1) ∧ ∀ r ∈ w, ¬ RD u P i r

variable {u}

theorem safe_or (w P : List Pt) (i : Nat) (h0 : 0 < i) (h1 : i + 1 < P.length) :
    Safe u w P i ∨ DX u P i ∨ DY u P i ∨ DA u w P i ∨ DB u w P i ∨ DC u w P i ∨ DR u w P i := by
  by_cases hx : (pt P i).1 < (pt P (i - 1)).1 + u.D
  · exact Or.inr (Or.inl ⟨h0, by omega, hx⟩)
  by_cases hy : (pt P (i + 1)).2 < (pt P i).2 + u.D
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hy⟩))
  have gx : Gx u P i := ⟨h0, by omega, by omega⟩
  have gy : Gy u P i := ⟨h1, by omega⟩
  by_cases ha : ∃ r ∈ w, RA u P i r
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨gx, ha⟩)))
  by_cases hb : ∃ r ∈ w, RB u P i r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gy, hb⟩))))
  by_cases hc : (pt P i).2 + u.H < u.N ∧ ∀ r ∈ w, ¬ RC u P i r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨gx, hc.1⟩, hc.2⟩)))))
  by_cases hd : u.H ≤ (pt P i).1 ∧ ∀ r ∈ w, ¬ RD u P i r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨gy, hd.1⟩, hd.2⟩)))))
  refine Or.inl ⟨⟨h0, h1, gx.2.2, gy.2⟩, fun r hr h => ha ⟨r, hr, h⟩, fun r hr h => hb ⟨r, hr, h⟩, fun h => ?_, fun h => ?_⟩
  · exact Classical.byContradiction fun hn => hc ⟨h, fun r hr h' => hn ⟨r, hr, h'⟩⟩
  · exact Classical.byContradiction fun hn => hd ⟨h, fun r hr h' => hn ⟨r, hr, h'⟩⟩

theorem exists_sub {α : Type} {L : List α} {P : α → Prop} {t : Nat} (h : t ≤ num L P) : ∃ I ∈ subs L t, ∀ i ∈ I, P i := by
  classical
  rw [num_eq] at h
  refine ⟨(L.filter fun a => decide (P a)).take t, mem_subs.2 ⟨(List.take_sublist _ _).trans List.filter_sublist, ?_⟩, fun i hi => ?_⟩
  · rw [List.length_take]; omega
  · simpa using (List.mem_filter.1 ((List.take_sublist _ _).subset hi)).2

/-- If few points are safe, one of the defects occurs in many places. -/
theorem few_safe {w P : List Pt} {s : Nat} (h : sc u w P + 6 * s + 2 < P.length) :
    ∃ I ∈ subs (List.range P.length) (s + 1), (∀ i ∈ I, DX u P i) ∨ (∀ i ∈ I, DY u P i) ∨ (∀ i ∈ I, DA u w P i) ∨ (∀ i ∈ I, DB u w P i) ∨
      (∀ i ∈ I, DC u w P i) ∨ (∀ i ∈ I, DR u w P i) := by
  have key : ∀ Q : Nat → Prop, s + 1 ≤ num (List.range P.length) Q ∨ num (List.range P.length) Q ≤ s := fun Q => by omega
  have h0 := num_interval 1 (P.length - 2) P.length (by omega)
  have h1 : num (List.range P.length) (fun i => 1 ≤ i ∧ i < 1 + (P.length - 2)) ≤ sc u w P + (num (List.range P.length) (DX u P) +
      (num (List.range P.length) (DY u P) + (num (List.range P.length) (DA u w P) + (num (List.range P.length) (DB u w P) +
      (num (List.range P.length) (DC u w P) + num (List.range P.length) (DR u w P)))))) := by
    refine Nat.le_trans (num_mono fun i _ hi => safe_or (u := u) w P i (by omega) (by omega)) ?_
    refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
    refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
    refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
    refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
    refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
    exact num_or _ _ _
  rcases key (DX u P) with h2 | h2
  · obtain ⟨I, hI, h⟩ := exists_sub h2; exact ⟨I, hI, Or.inl h⟩
  rcases key (DY u P) with h3 | h3
  · obtain ⟨I, hI, h⟩ := exists_sub h3; exact ⟨I, hI, Or.inr (Or.inl h)⟩
  rcases key (DA u w P) with h4 | h4
  · obtain ⟨I, hI, h⟩ := exists_sub h4; exact ⟨I, hI, Or.inr (Or.inr (Or.inl h))⟩
  rcases key (DB u w P) with h5 | h5
  · obtain ⟨I, hI, h⟩ := exists_sub h5; exact ⟨I, hI, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  rcases key (DC u w P) with h6 | h6
  · obtain ⟨I, hI, h⟩ := exists_sub h6; exact ⟨I, hI, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  rcases key (DR u w P) with h7 | h7
  · obtain ⟨I, hI, h⟩ := exists_sub h7; exact ⟨I, hI, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  omega

/-! ### Bounds for a fixed chain and fixed places -/

section Fixed
variable {c : List Pt} (hc : Chain c c) {I : List Nat} (hI : I.Pairwise (· < ·))
include hc

theorem x_le {i j : Nat} (hij : i ≤ j) (hj : j < c.length) : (pt c i).1 ≤ (pt c j).1 := by
  rcases Nat.lt_or_ge i j with h | h
  · exact Nat.le_of_lt (hc.lt h hj).1
  · rw [show i = j by omega]; exact Nat.le_refl _

theorem y_le {i j : Nat} (hij : i ≤ j) (hj : j < c.length) : (pt c i).2 ≤ (pt c j).2 := by
  rcases Nat.lt_or_ge i j with h | h
  · exact Nat.le_of_lt (hc.lt h hj).2
  · rw [show i = j by omega]; exact Nat.le_refl _

/-- The points of the chain are not to the upper left of one of them. -/
theorem not_upper_left {i : Nat} (hi : i < c.length) {p : Pt} (hp : p ∈ c) : ¬ (p.1 ≤ (pt c i).1 ∧ (pt c i).2 < p.2) := by
  obtain ⟨j, hj, rfl⟩ := mem_pt hp
  intro h
  rcases Nat.lt_or_ge i j with hij | hij
  · have := (hc.lt hij hj).1; omega
  · have := y_le hc hij hi; omega

theorem not_upper_left' {i : Nat} (hi : i < c.length) {p : Pt} (hp : p ∈ c) : ¬ (p.1 < (pt c i).1 ∧ (pt c i).2 ≤ p.2) := by
  obtain ⟨j, hj, rfl⟩ := mem_pt hp
  intro h
  rcases Nat.lt_or_ge j i with hij | hij
  · have := (hc.lt hij hi).2; omega
  · have := x_le hc hij hj; omega

include hI

theorem bound_A (m : Nat) : num (subs (grid u.N) (m + I.length + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, DA u w c i) ≤
    (u.E * u.H) ^ I.length * ch (u.N * u.N) m := by
  by_cases hg : ∀ i ∈ I, Gx u c i
  · refine Nat.le_trans (num_mono fun w _ h => ⟨h.1, fun i hi => (h.2 i hi).2⟩) (hit_bound (R := RA u c) hc.nodup ?_ ?_ ?_ m)
    · refine hI.imp_of_mem fun {i j} _ hj hij r hr hr' => ?_
      have h1 := hg j hj
      have h2 := x_le hc (i := i) (j := j - 1) (by omega) (by have := h1.2.1; omega)
      have hED := u.hED
      unfold RA at hr hr'; unfold Gx at h1; omega
    · intro i _
      refine Nat.le_trans (num_mono fun r _ hr => ?_) (num_rect_le u.N ((pt c i).1 + 1 - u.E) ((pt c i).2 + 1) u.E u.H)
      unfold RA at hr; omega
    · intro i hi p hp hr
      refine not_upper_left hc (hg i hi).2.1 hp ?_
      unfold RA at hr; omega
  · rw [num_none fun w _ h => hg fun i hi => (h.2 i hi).1]; exact Nat.zero_le _

theorem bound_B (m : Nat) : num (subs (grid u.N) (m + I.length + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, DB u w c i) ≤
    (u.E * u.H) ^ I.length * ch (u.N * u.N) m := by
  by_cases hg : ∀ i ∈ I, Gy u c i
  · refine Nat.le_trans (num_mono fun w _ h => ⟨h.1, fun i hi => (h.2 i hi).2⟩) (hit_bound (R := RB u c) hc.nodup ?_ ?_ ?_ m)
    · refine hI.imp_of_mem fun {i j} hi hj hij r hr hr' => ?_
      have h1 := hg i hi
      have h3 := hg j hj
      have h2 := y_le hc (i := i + 1) (j := j) (by omega) (by have := h3.1; omega)
      have hED := u.hED
      unfold RB at hr hr'; unfold Gy at h1; omega
    · intro i _
      refine Nat.le_trans (num_mono fun r _ hr => ?_) (Nat.le_trans (num_rect_le u.N ((pt c i).1 - u.H) (pt c i).2 u.H u.E)
        (Nat.le_of_eq (Nat.mul_comm _ _)))
      unfold RB at hr; omega
    · intro i hi p hp hr
      have := (hg i hi).1
      refine not_upper_left' hc (i := i) (by omega) hp ?_
      unfold RB at hr; omega
  · rw [num_none fun w _ h => hg fun i hi => (h.2 i hi).1]; exact Nat.zero_le _

theorem bound_C (hN : ∀ p ∈ c, p.1 < u.N ∧ p.2 < u.N) (m : Nat) :
    num (subs (grid u.N) (m + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, DC u w c i) ≤
    ch (u.N * u.N - I.length * ((u.D - u.E) * u.H)) m := by
  by_cases hg : ∀ i ∈ I, Gx u c i ∧ (pt c i).2 + u.H < u.N
  · obtain ⟨V, hV, h⟩ := avoid_bound (N := u.N) (I := I) (R := RC u c) (A := (u.D - u.E) * u.H) (by
      refine hI.imp_of_mem fun {i j} _ hj hij r hr hr' => ?_
      have h1 := (hg j hj).1
      have h2 := x_le hc (i := i) (j := j - 1) (by omega) (by have := h1.2.1; omega)
      unfold RC at hr hr'; unfold Gx at h1; omega) (by
      intro i hi
      have h1 := hg i hi
      have h2 := hN _ (pt_mem (c := c) h1.1.2.1)
      have hED := u.hED
      unfold Gx at h1
      rw [← num_rect (N := u.N) (a := (pt c i).1 + 1 - u.D) (b := (pt c i).2 + 1) (x := u.D - u.E) (y := u.H) (by omega) (by omega)]
      refine num_mono fun r _ hr => ?_
      unfold RC; omega)
    refine Nat.le_trans (num_mono fun w _ h => ⟨h.1, fun i hi => (h.2 i hi).2⟩) (Nat.le_trans (h c hc.nodup m) (ch_mono m (by omega)))
  · rw [num_none fun w _ h => hg fun i hi => (h.2 i hi).1]; exact Nat.zero_le _

theorem bound_R (hN : ∀ p ∈ c, p.1 < u.N ∧ p.2 < u.N) (m : Nat) :
    num (subs (grid u.N) (m + c.length)) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, DR u w c i) ≤
    ch (u.N * u.N - I.length * ((u.D - u.E) * u.H)) m := by
  by_cases hg : ∀ i ∈ I, Gy u c i ∧ u.H ≤ (pt c i).1
  · obtain ⟨V, hV, h⟩ := avoid_bound (N := u.N) (I := I) (R := RD u c) (A := (u.D - u.E) * u.H) (by
      refine hI.imp_of_mem fun {i j} hi hj hij r hr hr' => ?_
      have h1 := (hg i hi).1
      have h3 := (hg j hj).1
      have h2 := y_le hc (i := i + 1) (j := j) (by omega) (by have := h3.1; omega)
      unfold RD at hr hr'; unfold Gy at h1; omega) (by
      intro i hi
      have h1 := hg i hi
      have h2 := hN _ (pt_mem (c := c) (i := i) (by have := h1.1.1; omega))
      have h3 := hN _ (pt_mem (c := c) h1.1.1)
      have hED := u.hED
      unfold Gy at h1
      rw [Nat.mul_comm, ← num_rect (N := u.N) (a := (pt c i).1 - u.H) (b := (pt c i).2 + u.E) (x := u.H) (y := u.D - u.E) (by omega)
        (by omega)]
      refine num_mono fun r _ hr => ?_
      unfold RD; omega)
    refine Nat.le_trans (num_mono fun w _ h => ⟨h.1, fun i hi => (h.2 i hi).2⟩) (Nat.le_trans (h c hc.nodup m) (ch_mono m (by omega)))
  · rw [num_none fun w _ h => hg fun i hi => (h.2 i hi).1]; exact Nat.zero_le _

end Fixed

end

section

/-! ### Sum over all chains -/

theorem union3 {α ι κ κ' : Type} {Ω : List α} {T : List ι} {A : List κ} {B : List κ'} {Q : α → Prop} {R : ι → κ → κ' → α → Prop} {c : Nat}
    (h : ∀ w ∈ Ω, Q w → ∃ i ∈ T, ∃ a ∈ A, ∃ b ∈ B, R i a b w) (hc : ∀ i ∈ T, ∀ a ∈ A, (B.map fun b => num Ω (R i a b)).sum ≤ c) :
    num Ω Q ≤ T.length * (A.length * c) := by
  refine Nat.le_trans (num_mono h) (Nat.le_trans (num_exists _ _ _) (sum_le fun i hi => ?_))
  refine Nat.le_trans (num_exists A Ω fun a w => ∃ b ∈ B, R i a b w) (sum_le fun a ha => ?_)
  exact Nat.le_trans (num_exists B Ω fun b w => R i a b w) (hc i hi a ha)

theorem pt_zip {a b : List Nat} (h : a.length = b.length) {i : Nat} (hi : i < a.length) : pt (a.zip b) i = (a.getD i 0, b.getD i 0) := by
  have h1 : (a.zip b)[i]? = some (a[i], b[i]'(by omega)) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)⟩
  rw [pt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem getD_lt {N k : Nat} {a : List Nat} (ha : a ∈ subs (List.range N) k) {i j : Nat} (hij : i < j)
    (hj : j < k) : a.getD i 0 < a.getD j 0 := by
  rw [mem_subs] at ha
  have := List.pairwise_iff_getElem.1 (List.pairwise_lt_range.sublist ha.1) i j (by omega) (by omega) hij
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]

theorem zip_chain {N k : Nat} {a b : List Nat} (ha : a ∈ subs (List.range N) k) (hb : b ∈ subs (List.range N) k) :
    Chain (a.zip b) (a.zip b) ∧ (a.zip b).length = k ∧ ∀ p ∈ a.zip b, p.1 < N ∧ p.2 < N := by
  have ha' := mem_subs.1 ha
  have hb' := mem_subs.1 hb
  have hl : (a.zip b).length = k := by rw [List.length_zip]; omega
  refine ⟨⟨pairwise_pt.2 fun i j hij hj => ?_, fun p hp => hp⟩, hl, fun p hp => ?_⟩
  · rw [hl] at hj
    rw [pt_zip (by omega) (by omega), pt_zip (by omega) (by omega)]
    exact ⟨getD_lt ha hij hj, getD_lt hb hij hj⟩
  · have h := List.of_mem_zip (a := p.1) (b := p.2) hp
    exact ⟨List.mem_range.1 (ha'.1.subset h.1), List.mem_range.1 (hb'.1.subset h.2)⟩

theorem unzip_chain {N : Nat} {w P : List Pt} (hw : w.Sublist (grid N)) (hP : Chain w P) :
    P.map Prod.fst ∈ subs (List.range N) P.length ∧ P.map Prod.snd ∈ subs (List.range N) P.length ∧
      (P.map Prod.fst).zip (P.map Prod.snd) = P := by
  refine ⟨mem_subs.2 ⟨sublist_range (List.pairwise_map.2 (hP.1.imp fun h => h.1)) fun p hp => ?_, List.length_map _⟩,
    mem_subs.2 ⟨sublist_range (List.pairwise_map.2 (hP.1.imp fun h => h.2)) fun p hp => ?_, List.length_map _⟩, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (mem_grid.1 (hw.subset (hP.2 q hq))).1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (mem_grid.1 (hw.subset (hP.2 q hq))).2
  · have := List.zip_unzip P
    rwa [List.unzip_eq_map] at this

variable {u : Par}

/-- One defect that depends on the set, in all places of a set of `t` places. -/
theorem sum_defect {k t n : Nat} {R : List Pt → List Pt → Nat → Prop} {B : Nat}
    (hB : ∀ c : List Pt, Chain c c → c.length = k → (∀ p ∈ c, p.1 < u.N ∧ p.2 < u.N) → ∀ I ∈ subs (List.range k) t,
      num (subs (grid u.N) n) (fun w => (∀ p ∈ c, p ∈ w) ∧ ∀ i ∈ I, R w c i) ≤ B) :
    num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) t, ∀ i ∈ I, R w P i) ≤
      ch k t * (ch u.N k * (ch u.N k * B)) := by
  have hT : ch k t = (subs (List.range k) t).length := by rw [length_subs, List.length_range]
  have hS : ch u.N k = (subs (List.range u.N) k).length := by rw [length_subs, List.length_range]
  rw [hT, hS]
  refine union3 (R := fun I a b w => (∀ p ∈ a.zip b, p ∈ w) ∧ ∀ i ∈ I, R w (a.zip b) i) ?_ fun I hI a ha => sum_le fun b hb => ?_
  · rintro w hw ⟨P, hD, rfl, I, hI, h⟩
    obtain ⟨h1, h2, h3⟩ := unzip_chain (mem_subs.1 hw).1 hD.1
    exact ⟨I, hI, _, h1, _, h2, by rw [h3]; exact hD.1.2, by rw [h3]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := zip_chain ha hb
    exact hB _ h1 h2 h3 I hI

/-- Small gaps between the first coordinates. -/
theorem sum_DX {k t n j : Nat} (hk : k = j + t) (hn : k ≤ n) :
    num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) t, ∀ i ∈ I, DX u P i) ≤
      ch k t * (ch u.N k * (u.D ^ t * ch u.N j * ch (u.N * u.N) (n - k))) := by
  have hT : ch k t = (subs (List.range k) t).length := by rw [length_subs, List.length_range]
  have hS : ch u.N k = (subs (List.range u.N) k).length := by rw [length_subs, List.length_range]
  rw [hT, hS]
  refine union3 (B := subs (List.range u.N) k) (R := fun I b a w => (∀ p ∈ a.zip b, p ∈ w) ∧ ∀ i ∈ I, DX u (a.zip b) i) ?_
    fun I hI b hb => ?_
  · rintro w hw ⟨P, hD, rfl, I, hI, h⟩
    obtain ⟨h1, h2, h3⟩ := unzip_chain (mem_subs.1 hw).1 hD.1
    exact ⟨I, hI, _, h2, _, h1, by rw [h3]; exact hD.1.2, by rw [h3]; exact h⟩
  · have hI' := mem_subs.1 hI
    by_cases h0 : ∀ i ∈ I, 0 < i
    · have hg := num_gaps u.N u.D I.reverse (List.pairwise_reverse.2 (List.pairwise_lt_range.sublist hI'.1))
        (fun i hi => h0 i (List.mem_reverse.1 hi)) j
      rw [List.length_reverse, hI'.2, ← hk] at hg
      refine Nat.le_trans (sum_le_num_mul (P := fun Z : List Nat => ∀ i ∈ I.reverse, i < Z.length ∧ Z.getD i 0 < Z.getD (i - 1) 0 + u.D)
        (m := ch (u.N * u.N) (n - k)) (fun a ha _ => ?_) fun a ha hn => ?_) (Nat.mul_le_mul_right _ hg)
      · obtain ⟨h1, h2, _⟩ := zip_chain ha hb
        have := contain_bound (N := u.N) h1.nodup (n - k)
        rw [h2, Nat.sub_add_cancel hn] at this
        exact Nat.le_trans (num_mono fun w _ h => h.1) this
      · refine num_none fun w _ h => hn fun i hi => ?_
        have h1 := h.2 i (List.mem_reverse.1 hi)
        have ha' := (mem_subs.1 ha).2
        have hb' := (mem_subs.1 hb).2
        have h2 := h1.2.1
        have h3 := h1.2.2
        rw [List.length_zip] at h2
        rw [pt_zip (by omega) (by omega), pt_zip (by omega) (by omega)] at h3
        exact ⟨by omega, h3⟩
    · refine Nat.le_trans (sum_le (c := 0) fun a _ => Nat.le_of_eq (num_none fun w _ h => h0 fun i hi => (h.2 i hi).1)) (by simp)

/-- Small gaps between the second coordinates. -/
theorem sum_DY {k t n j : Nat} (hk : k = j + t) (hn : k ≤ n) :
    num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) t, ∀ i ∈ I, DY u P i) ≤
      ch k t * (ch u.N k * (u.D ^ t * ch u.N j * ch (u.N * u.N) (n - k))) := by
  have hT : ch k t = (subs (List.range k) t).length := by rw [length_subs, List.length_range]
  have hS : ch u.N k = (subs (List.range u.N) k).length := by rw [length_subs, List.length_range]
  rw [hT, hS]
  refine union3 (B := subs (List.range u.N) k) (R := fun I a b w => (∀ p ∈ a.zip b, p ∈ w) ∧ ∀ i ∈ I, DY u (a.zip b) i) ?_
    fun I hI a ha => ?_
  · rintro w hw ⟨P, hD, rfl, I, hI, h⟩
    obtain ⟨h1, h2, h3⟩ := unzip_chain (mem_subs.1 hw).1 hD.1
    exact ⟨I, hI, _, h1, _, h2, by rw [h3]; exact hD.1.2, by rw [h3]; exact h⟩
  · have hI' := mem_subs.1 hI
    have hg := num_gaps u.N u.D (I.map (· + 1)).reverse
      (List.pairwise_reverse.2 (List.pairwise_map.2 ((List.pairwise_lt_range.sublist hI'.1).imp fun h => Nat.succ_lt_succ h)))
      (fun i hi => by obtain ⟨i', _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hi); omega) j
    rw [List.length_reverse, List.length_map, hI'.2, ← hk] at hg
    refine Nat.le_trans (sum_le_num_mul (P := fun Z : List Nat => ∀ i ∈ (I.map (· + 1)).reverse, i < Z.length ∧
      Z.getD i 0 < Z.getD (i - 1) 0 + u.D)
      (m := ch (u.N * u.N) (n - k)) (fun b hb _ => ?_) fun b hb hn => ?_) (Nat.mul_le_mul_right _ hg)
    · obtain ⟨h1, h2, _⟩ := zip_chain ha hb
      have := contain_bound (N := u.N) h1.nodup (n - k)
      rw [h2, Nat.sub_add_cancel hn] at this
      exact Nat.le_trans (num_mono fun w _ h => h.1) this
    · refine num_none fun w _ h => hn fun i hi => ?_
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hi)
      have h1 := h.2 i' hi'
      have ha' := (mem_subs.1 ha).2
      have hb' := (mem_subs.1 hb).2
      have h2 := h1.1
      have h3 := h1.2
      rw [List.length_zip] at h2
      rw [pt_zip (by omega) (by omega), pt_zip (by omega) (by omega)] at h3
      exact ⟨by omega, h3⟩

/-- The number of sets of `n` points whose chain `P` has `k` points, but few safe ones. -/
theorem few_bound {k s n j m : Nat} (hk : k = j + (s + 1)) (hn : n = m + (s + 1) + k) :
    num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ sc u w P + 6 * s + 2 < k) ≤
      2 * (ch k (s + 1) * (ch u.N k * (u.D ^ (s + 1) * ch u.N j * ch (u.N * u.N) (m + (s + 1))))) +
      2 * (ch k (s + 1) * (ch u.N k * (ch u.N k * ((u.E * u.H) ^ (s + 1) * ch (u.N * u.N) m)))) +
      2 * (ch k (s + 1) * (ch u.N k * (ch u.N k * ch (u.N * u.N - (s + 1) * ((u.D - u.E) * u.H)) (m + (s + 1))))) := by
  have hX := sum_DX (u := u) (n := n) hk (by omega)
  have hY := sum_DY (u := u) (n := n) hk (by omega)
  rw [show n - k = m + (s + 1) by omega] at hX hY
  have hlt : ∀ {I : List Nat}, I ∈ subs (List.range k) (s + 1) → I.Pairwise (· < ·) ∧ I.length = s + 1 := fun h =>
    ⟨List.pairwise_lt_range.sublist (mem_subs.1 h).1, (mem_subs.1 h).2⟩
  have hA := sum_defect (u := u) (k := k) (t := s + 1) (n := n) (R := DA u) (B := (u.E * u.H) ^ (s + 1) * ch (u.N * u.N) m)
    fun c hc hl _ I hI => by
      have := bound_A (u := u) hc (hlt hI).1 m
      rwa [(hlt hI).2, hl, ← hn] at this
  have hB := sum_defect (u := u) (k := k) (t := s + 1) (n := n) (R := DB u) (B := (u.E * u.H) ^ (s + 1) * ch (u.N * u.N) m)
    fun c hc hl _ I hI => by
      have := bound_B (u := u) hc (hlt hI).1 m
      rwa [(hlt hI).2, hl, ← hn] at this
  have hC := sum_defect (u := u) (k := k) (t := s + 1) (n := n) (R := DC u)
    (B := ch (u.N * u.N - (s + 1) * ((u.D - u.E) * u.H)) (m + (s + 1)))
    fun c hc hl hN I hI => by
      have := bound_C (u := u) hc (hlt hI).1 hN (m + (s + 1))
      rwa [(hlt hI).2, hl, ← hn] at this
  have hR := sum_defect (u := u) (k := k) (t := s + 1) (n := n) (R := DR u)
    (B := ch (u.N * u.N - (s + 1) * ((u.D - u.E) * u.H)) (m + (s + 1)))
    fun c hc hl hN I hI => by
      have := bound_R (u := u) hc (hlt hI).1 hN (m + (s + 1))
      rwa [(hlt hI).2, hl, ← hn] at this
  refine Nat.le_trans (num_mono (Q := fun w =>
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DX u P i) ∨
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DY u P i) ∨
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DA u w P i) ∨
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DB u w P i) ∨
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DC u w P i) ∨
    (∃ P, Dom w P ∧ P.length = k ∧ ∃ I ∈ subs (List.range P.length) (s + 1), ∀ i ∈ I, DR u w P i)) ?_) ?_
  · rintro w _ ⟨P, hD, hl, h⟩
    obtain ⟨I, hI, h⟩ := few_safe (u := u) (w := w) (P := P) (s := s) (by omega)
    rcases h with h | h | h | h | h | h
    · exact Or.inl ⟨P, hD, hl, I, hI, h⟩
    · exact Or.inr (Or.inl ⟨P, hD, hl, I, hI, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨P, hD, hl, I, hI, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, hD, hl, I, hI, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P, hD, hl, I, hI, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨P, hD, hl, I, hI, h⟩))))
  · refine Nat.le_trans (num_or _ _ _) ?_
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left (Nat.le_trans (num_or _ _ _)
      (Nat.add_le_add_left (Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left (num_or _ _ _) _)) _)) _)) _) ?_
    omega

end

/-! ## The length of the longest chain -/

/-- The points of one of the squares with side `B` along the diagonal. -/
def Box (B b : Nat) (r : Pt) : Prop := (b * B ≤ r.1 ∧ r.1 < b * B + B) ∧ b * B ≤ r.2 ∧ r.2 < b * B + B

theorem box_next {b b' : Nat} (B : Nat) (h : b < b') : b * B + B ≤ b' * B := by
  have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

/-- Points in `k` diagonal squares give a chain with `k` points. -/
theorem boxes_le {w P : List Pt} (hD : Dom w P) (B J : Nat) : num (List.range J) (fun b => ∃ r ∈ w, Box B b r) ≤ P.length := by
  classical
  have hz : ∀ b, ∃ z : Pt, (∃ r ∈ w, Box B b r) → z ∈ w ∧ Box B b z := fun b => by
    by_cases h : ∃ r ∈ w, Box B b r
    · obtain ⟨r, h⟩ := h; exact ⟨r, fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  obtain ⟨z, hz⟩ := Classical.skolem.1 hz
  rw [num_eq, ← List.length_map (f := z)]
  have hm : ∀ b ∈ (List.range J).filter (fun b => decide (∃ r ∈ w, Box B b r)), z b ∈ w ∧ Box B b (z b) := fun b hb =>
    hz b (by simpa using (List.mem_filter.1 hb).2)
  refine hD.2.1 _ ⟨?_, fun p hp => ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.sublist List.filter_sublist).imp_of_mem fun {b b'} hb hb' h => ?_
    have h1 := (hm b hb).2
    have h2 := (hm b' hb').2
    have h3 := box_next B h
    unfold Box at h1 h2
    exact ⟨by omega, by omega⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    exact (hm b hb).1

/-- Few sets have only short chains. -/
theorem short_bound {N B k t : Nat} (n : Nat) (h : (k + t) * B ≤ N) :
    num (subs (grid N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ k) ≤ ch (k + t) t * ch (N * N - t * (B * B)) n := by
  have h1 : num (subs (grid N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ k) ≤
      num (subs (grid N) n) (fun w => ∃ I ∈ subs (List.range (k + t)) t, ∀ b ∈ I, ∀ r ∈ w, ¬ Box B b r) := by
    refine num_mono fun w _ ⟨P, hD, hl⟩ => ?_
    have h2 := boxes_le hD B (k + t)
    have h3 := num_not (List.range (k + t)) (fun b => ∃ r ∈ w, Box B b r)
    rw [List.length_range] at h3
    obtain ⟨I, hI, h⟩ := exists_sub (L := List.range (k + t)) (P := fun b => ¬ ∃ r ∈ w, Box B b r) (t := t) (by omega)
    exact ⟨I, hI, fun b hb r hr hr' => h b hb ⟨r, hr, hr'⟩⟩
  refine Nat.le_trans h1 (Nat.le_trans (num_exists _ _ _) (Nat.le_trans (sum_le (c := ch (N * N - t * (B * B)) n) fun I hI => ?_) ?_))
  · have hI' := mem_subs.1 hI
    obtain ⟨V, hV, h⟩ := avoid_bound (N := N) (I := I) (R := Box B) (A := B * B) (by
        refine (List.pairwise_lt_range.sublist hI'.1).imp fun {b b'} hb r hr hr' => ?_
        have h3 := box_next B hb
        unfold Box at hr hr'; omega) (by
        intro b hb
        have h2 : b < k + t := List.mem_range.1 (hI'.1.subset hb)
        have h3 := box_next B h2
        exact Nat.le_of_eq (num_rect (by omega) (by omega)).symm)
    have h2 := h [] (by simp) n
    rw [hI'.2] at hV
    refine Nat.le_trans (num_mono fun w _ hw => ⟨by simp, hw⟩) (Nat.le_trans h2 (ch_mono n (by omega)))
  · rw [length_subs, List.length_range]; exact Nat.le_refl _

/-- The number of sets with a chain of `h` points. -/
theorem long_bound {N h m : Nat} : num (subs (grid N) (m + h)) (fun w => ∃ P, Dom w P ∧ h ≤ P.length) ≤ ch N h *
    (ch N h * ch (N * N) m) := by
  have hS : ch N h = (subs (List.range N) h).length := by rw [length_subs, List.length_range]
  have := union3 (Ω := subs (grid N) (m + h)) (T := [()]) (A := subs (List.range N) h) (B := subs (List.range N) h)
    (Q := fun w => ∃ P, Dom w P ∧ h ≤ P.length) (R := fun _ a b w => ∀ p ∈ a.zip b, p ∈ w) (c := ch N h * ch (N * N) m) ?_ ?_
  · rwa [← hS, List.length_singleton, Nat.one_mul] at this
  · rintro w hw ⟨P, hD, hl⟩
    have hc : Chain w (P.take h) := hD.1.sub (List.take_sublist _ _)
    obtain ⟨h1, h2, h3⟩ := unzip_chain (mem_subs.1 hw).1 hc
    have h4 : (P.take h).length = h := by rw [List.length_take]; omega
    rw [h4] at h1 h2
    exact ⟨(), List.mem_singleton.2 rfl, _, h1, _, h2, by rw [h3]; exact hc.2⟩
  · intro _ _ a ha
    rw [hS]
    refine sum_le fun b hb => ?_
    obtain ⟨h1, h2, _⟩ := zip_chain ha hb
    have := contain_bound (N := N) h1.nodup m
    rwa [h2] at this

/-! ## Numerical estimates -/

theorem pow_self_le (k : Nat) : k ^ k ≤ 4 ^ k * fac k := by
  have h1 := ch_mul_fac_ge k k (2 * k) (by omega)
  have h2 := ch_le_two_pow (2 * k) k
  rw [Nat.pow_mul] at h2
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- The expected number of chains with `k` points. -/
theorem first_moment {N n m k : Nat} (hV : 2 * n ≤ N * N) (h : m + k ≤ n) :
    ch N k * (ch N k * ch (N * N) m) * (fac k * fac k) ≤ (2 * n) ^ k * ch (N * N) (m + k) := by
  have h1 := ch_mul_fac N k
  calc ch N k * (ch N k * ch (N * N) m) * (fac k * fac k) = (ch N k * fac k) * (ch N k * fac k) * ch (N * N) m := by ac_rfl
    _ ≤ N ^ k * N ^ k * ch (N * N) m := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h1)
    _ = ch (N * N) m * (N * N) ^ k := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := ch_down hV m k h

theorem fac_large {n k : Nat} (h : 2 * n ≤ 256 * (k * k)) : (2 * n) ^ k ≤ 2 ^ (12 * k) * (fac k * fac k) := by
  have h1 := pow_self_le k
  calc (2 * n) ^ k ≤ (256 * (k * k)) ^ k := Nat.pow_le_pow_left h k
    _ = 256 ^ k * (k ^ k * k ^ k) := by rw [Nat.mul_pow, Nat.mul_pow]
    _ ≤ 256 ^ k * ((4 ^ k * fac k) * (4 ^ k * fac k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1)
    _ = (256 ^ k * 4 ^ k * 4 ^ k) * (fac k * fac k) := by ac_rfl
    _ = 2 ^ (12 * k) * (fac k * fac k) := by rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.pow_mul]

/-- The expected number of chains with `k` points is at most `2 ^ (12 k)`, if `k` is not too small. -/
theorem first_moment' {N n m k : Nat} (hV : 2 * n ≤ N * N) (h : m + k ≤ n) (hk : 2 * n ≤ 256 * (k * k)) :
    ch N k * (ch N k * ch (N * N) m) ≤ 2 ^ (12 * k) * ch (N * N) (m + k) := by
  have h1 := first_moment hV h
  have h2 := fac_large hk
  refine Nat.le_of_mul_le_mul_right (c := fac k * fac k) ?_ (Nat.mul_pos (fac_pos k) (fac_pos k))
  calc _ ≤ (2 * n) ^ k * ch (N * N) (m + k) := h1
    _ ≤ (2 ^ (12 * k) * (fac k * fac k)) * ch (N * N) (m + k) := Nat.mul_le_mul_right _ h2
    _ = _ := Nat.mul_right_comm _ _ _

/-- Long chains are rare. -/
theorem long_chain {N n m h : Nat} (hV : 2 * n ≤ N * N) (hn : n = m + h) (hh : 128 * n ≤ h * h) :
    ch N h * (ch N h * ch (N * N) m) * 4 ^ h ≤ ch (N * N) n := by
  subst hn
  have h1 := first_moment hV (Nat.le_refl (m + h))
  have h2 := pow_self_le h
  have h3 : (2 * (m + h)) ^ h * 4 ^ h ≤ fac h * fac h := by
    refine Nat.le_of_mul_le_mul_right (c := 4 ^ h * 4 ^ h) ?_ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    calc (2 * (m + h)) ^ h * 4 ^ h * (4 ^ h * 4 ^ h) = (128 * (m + h)) ^ h := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]; congr 1; omega
      _ ≤ (h * h) ^ h := Nat.pow_le_pow_left hh h
      _ = h ^ h * h ^ h := Nat.mul_pow _ _ _
      _ ≤ (4 ^ h * fac h) * (4 ^ h * fac h) := Nat.mul_le_mul h2 h2
      _ = fac h * fac h * (4 ^ h * 4 ^ h) := by ac_rfl
  refine Nat.le_of_mul_le_mul_right (c := fac h * fac h) ?_ (Nat.mul_pos (fac_pos h) (fac_pos h))
  calc ch N h * (ch N h * ch (N * N) m) * 4 ^ h * (fac h * fac h)
      = ch N h * (ch N h * ch (N * N) m) * (fac h * fac h) * 4 ^ h := Nat.mul_right_comm _ _ _
    _ ≤ (2 * (m + h)) ^ h * ch (N * N) (m + h) * 4 ^ h := Nat.mul_le_mul_right _ h1
    _ = ((2 * (m + h)) ^ h * 4 ^ h) * ch (N * N) (m + h) := Nat.mul_right_comm _ _ _
    _ ≤ (fac h * fac h) * ch (N * N) (m + h) := Nat.mul_le_mul_right _ h3
    _ = _ := Nat.mul_comm _ _

theorem bernoulli (a b : Nat) : ∀ j, a ^ (j + 1) + (j + 1) * (b * a ^ j) ≤ (a + b) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := bernoulli a b j
    have h : (a ^ (j + 1) + (j + 1) * (b * a ^ j)) * (a + b) =
        a ^ (j + 1 + 1) + (j + 1 + 1) * (b * a ^ (j + 1)) + (j + 1) * (b * b * a ^ j) := by
      simp only [Nat.pow_succ]; grind
    calc a ^ (j + 1 + 1) + (j + 1 + 1) * (b * a ^ (j + 1)) ≤ (a ^ (j + 1) + (j + 1) * (b * a ^ j)) * (a + b) := by rw [h]; omega
      _ ≤ (a + b) ^ (j + 1) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = _ := (Nat.pow_succ _ _).symm

/-- Removing `t` parts of size `A` divides the power by `2 ^ t`. -/
theorem halves {A V j : Nat} (h : V ≤ (j + 1) * A) : ∀ (t : Nat) {V' : Nat}, V' + t * A ≤ V → V' ^ (j + 1) * 2 ^ t ≤ V ^ (j + 1)
  | 0, V', hV => by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.pow_le_pow_left (by omega) _
  | t + 1, V', hV => by
    rw [Nat.succ_mul] at hV
    have ih := halves h t (V' := V' + A) (by omega)
    have h1 := bernoulli V' A j
    have h2 : V' ^ (j + 1) * 2 ≤ (V' + A) ^ (j + 1) := by
      have h3 : V' ^ (j + 1) ≤ (j + 1) * (A * V' ^ j) := by
        rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    calc V' ^ (j + 1) * 2 ^ (t + 1) = (V' ^ (j + 1) * 2) * 2 ^ t := by rw [Nat.pow_succ 2 t]; ac_rfl
      _ ≤ (V' + A) ^ (j + 1) * 2 ^ t := Nat.mul_le_mul_right _ h2
      _ ≤ _ := ih

/-- Avoiding `t` regions of size `A` has probability at most `2 ^ (-c t)`. -/
theorem avoid_ratio {A V V' j t c m : Nat} (h0 : 0 < V) (h : V ≤ (j + 1) * A) (hV : V' + t * A ≤ V) (hm : (j + 1) * c ≤ m) :
    ch V' m * 2 ^ (c * t) ≤ ch V m := by
  have h1 := ch_shrink (V' := V') (V := V) (by omega) m
  have h2 := halves h t hV
  have h3 : V' ^ m * 2 ^ (c * t) ≤ V ^ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc V' ^ ((j + 1) * c + d) * 2 ^ (c * t) = (V' ^ (j + 1) * 2 ^ t) ^ c * V' ^ d := by
          rw [Nat.pow_add, Nat.pow_mul, Nat.mul_pow, Nat.mul_comm c t, Nat.pow_mul]; ac_rfl
      _ ≤ (V ^ (j + 1)) ^ c * V ^ d := Nat.mul_le_mul (Nat.pow_le_pow_left h2 c) (Nat.pow_le_pow_left (by omega) d)
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]
  refine Nat.le_of_mul_le_mul_right (c := V ^ m) ?_ (Nat.pow_pos h0)
  calc ch V' m * 2 ^ (c * t) * V ^ m = (ch V' m * V ^ m) * 2 ^ (c * t) := Nat.mul_right_comm _ _ _
    _ ≤ (V' ^ m * ch V m) * 2 ^ (c * t) := Nat.mul_le_mul_right _ h1
    _ = (V' ^ m * 2 ^ (c * t)) * ch V m := Nat.mul_right_comm _ _ _
    _ ≤ V ^ m * ch V m := Nat.mul_le_mul_right _ h3
    _ = _ := Nat.mul_comm _ _

theorem fac_add_le (j : Nat) : ∀ t, fac (j + t) ≤ (j + t) ^ t * fac j
  | 0 => by simp
  | t + 1 => by
    have ih := fac_add_le j t
    calc fac (j + (t + 1)) = (j + t + 1) * fac (j + t) := rfl
      _ ≤ (j + t + 1) * ((j + t) ^ t * fac j) := Nat.mul_le_mul_left _ ih
      _ ≤ (j + t + 1) * ((j + t + 1) ^ t * fac j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) t))
      _ = (j + (t + 1)) ^ (t + 1) * fac j := by rw [← Nat.add_assoc, Nat.pow_succ]; ac_rfl

/-- A sum of small terms. -/
theorem geometric {a : Nat → Nat} {U : Nat} : ∀ K, (∀ k, k < K → a k * 2 ^ (k + 1) ≤ U) → 2 ^ K * ((List.range K).map a).sum + U ≤ 2 ^ K * U
  | 0, _ => by simp
  | K + 1, h => by
    have ih := geometric K fun k hk => h k (by omega)
    have h1 := h K (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h2 : 2 ^ (K + 1) * (((List.range K).map a).sum + a K) = 2 * (2 ^ K * ((List.range K).map a).sum) + a K * 2 ^ (K + 1) := by
      rw [Nat.pow_succ]; grind
    have h3 : 2 ^ (K + 1) * U = 2 * (2 ^ K * U) := by rw [Nat.pow_succ]; ac_rfl
    omega

theorem geometric' {a : Nat → Nat} {U K : Nat} (h : ∀ k, k < K → a k * 2 ^ (k + 1) ≤ U) : ((List.range K).map a).sum ≤ U := by
  have := geometric K h
  exact Nat.le_of_mul_le_mul_left (c := 2 ^ K) (by omega) (Nat.pow_pos (by omega))

section

variable {u : Par}

/-! ## Few safe points are rare -/

theorem term_X {k t j m n q : Nat} (hk : k = j + t) (hV : 2 * n ≤ u.N * u.N) (hn : n = m + t + k) (h0 : 0 < u.N)
    (hk' : 2 * n ≤ 256 * (k * k)) (hq : k * u.D * q ≤ u.N) :
    ch u.N k * (u.D ^ t * ch u.N j * ch (u.N * u.N) (m + t)) * q ^ t ≤ 2 ^ (12 * k) * ch (u.N * u.N) n := by
  have h1 := ch_mul_fac u.N k
  have h2 := ch_mul_fac u.N j
  have h3 : fac k ≤ k ^ t * fac j := by rw [hk]; exact fac_add_le j t
  have h4 := ch_down (n := n) hV (m + t) k (by omega)
  rw [← hn] at h4
  have h5 := fac_large hk'
  have h6 : (k * u.D * q) ^ t ≤ u.N ^ t := Nat.pow_le_pow_left hq t
  refine Nat.le_of_mul_le_mul_right (c := (fac k * fac k) * u.N ^ t) ?_
    (Nat.mul_pos (Nat.mul_pos (fac_pos k) (fac_pos k)) (Nat.pow_pos h0))
  generalize ch (u.N * u.N) (m + t) = V₁ at *
  generalize ch (u.N * u.N) n = U at *
  generalize ch u.N k = a at *
  generalize ch u.N j = b at *
  calc a * (u.D ^ t * b * V₁) * q ^ t * (fac k * fac k * u.N ^ t)
      = (a * fac k) * ((b * fac k) * ((u.D ^ t * q ^ t) * (u.N ^ t * V₁))) := by ac_rfl
    _ ≤ u.N ^ k * ((b * (k ^ t * fac j)) * ((u.D ^ t * q ^ t) * (u.N ^ t * V₁))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3))
    _ = (b * fac j) * (u.N ^ k * ((k ^ t * (u.D ^ t * q ^ t)) * (u.N ^ t * V₁))) := by ac_rfl
    _ ≤ u.N ^ j * (u.N ^ k * ((k ^ t * (u.D ^ t * q ^ t)) * (u.N ^ t * V₁))) := Nat.mul_le_mul_right _ h2
    _ = (V₁ * (u.N ^ k * (u.N ^ j * u.N ^ t))) * (k ^ t * (u.D ^ t * q ^ t)) := by ac_rfl
    _ = (V₁ * (u.N * u.N) ^ k) * (k * u.D * q) ^ t := by
        rw [← Nat.pow_add, ← hk, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_assoc k]
    _ ≤ ((2 * n) ^ k * U) * u.N ^ t := Nat.mul_le_mul h4 h6
    _ ≤ ((2 ^ (12 * k) * (fac k * fac k)) * U) * u.N ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)
    _ = 2 ^ (12 * k) * U * (fac k * fac k * u.N ^ t) := by ac_rfl

theorem term_A {k t m n q A : Nat} (hV : 2 * n ≤ u.N * u.N) (hn : n = m + t + k) (h0 : 0 < u.N)
    (hk' : 2 * n ≤ 256 * (k * k)) (hq : 2 * n * A * q ≤ u.N * u.N) :
    ch u.N k * (ch u.N k * (A ^ t * ch (u.N * u.N) m)) * q ^ t ≤ 2 ^ (12 * k) * ch (u.N * u.N) n := by
  have h1 := first_moment' (N := u.N) (m := m + t) (k := k) hV (by omega) hk'
  rw [← hn] at h1
  have h2 := ch_down (n := n) hV m t (by omega)
  have h3 : (2 * n * A * q) ^ t ≤ (u.N * u.N) ^ t := Nat.pow_le_pow_left hq t
  refine Nat.le_of_mul_le_mul_right (c := (u.N * u.N) ^ t) ?_ (Nat.pow_pos (Nat.mul_pos h0 h0))
  generalize ch (u.N * u.N) (m + t) = V₁ at *
  generalize ch (u.N * u.N) n = U at *
  generalize ch (u.N * u.N) m = V₂ at *
  generalize ch u.N k = a at *
  generalize (u.N * u.N) ^ t = V₃ at *
  calc a * (a * (A ^ t * V₂)) * q ^ t * V₃ = (V₂ * V₃) * (a * (a * (A ^ t * q ^ t))) := by ac_rfl
    _ ≤ ((2 * n) ^ t * V₁) * (a * (a * (A ^ t * q ^ t))) := Nat.mul_le_mul_right _ h2
    _ = (a * (a * V₁)) * ((2 * n) ^ t * A ^ t * q ^ t) := by ac_rfl
    _ = (a * (a * V₁)) * (2 * n * A * q) ^ t := by rw [← Nat.mul_pow, ← Nat.mul_pow]
    _ ≤ (2 ^ (12 * k) * U) * V₃ := Nat.mul_le_mul h1 h3

theorem term_C {k t m n A j : Nat} (hV : 2 * n ≤ u.N * u.N) (hn : n = m + t + k) (h0 : 0 < u.N)
    (hk' : 2 * n ≤ 256 * (k * k)) (hA : u.N * u.N ≤ (j + 1) * A) (hj : (j + 1) * 160 ≤ m + t) :
    ch u.N k * (ch u.N k * ch (u.N * u.N - t * A) (m + t)) * 2 ^ (160 * t) ≤ 2 ^ (12 * k) * ch (u.N * u.N) n := by
  have h1 := first_moment' (N := u.N) (m := m + t) (k := k) hV (by omega) hk'
  rw [← hn] at h1
  by_cases h : t * A ≤ u.N * u.N
  · have h2 := avoid_ratio (V' := u.N * u.N - t * A) (t := t) (c := 160) (m := m + t) (Nat.mul_pos h0 h0) hA (by omega) hj
    generalize ch (u.N * u.N) (m + t) = V₁ at *
    generalize ch (u.N * u.N - t * A) (m + t) = V₂ at *
    calc ch u.N k * (ch u.N k * V₂) * 2 ^ (160 * t) = ch u.N k * (ch u.N k * (V₂ * 2 ^ (160 * t))) := by ac_rfl
      _ ≤ ch u.N k * (ch u.N k * V₁) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ ≤ _ := h1
  · rw [show u.N * u.N - t * A = 0 by omega, ch_of_lt (n := 0) (k := m + t) (by omega)]; simp

/-- Few sets have a chain with `k` points of which few are safe. -/
theorem few_small {k n j : Nat} (h0 : 0 < u.N) (hk1 : 1 < k) (hkn : k + (k / 8 + 1) ≤ n) (hV : 2 * n ≤ u.N * u.N)
    (hk' : 2 * n ≤ 256 * (k * k)) (hX : k * u.D * 2 ^ 160 ≤ u.N) (hA : 2 * n * (u.E * u.H) * 2 ^ 160 ≤ u.N * u.N)
    (hC : u.N * u.N ≤ (j + 1) * ((u.D - u.E) * u.H)) (hj : (j + 1) * 160 + k ≤ n) :
    num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ sc u w P + 6 * (k / 8) + 2 < k) * 2 ^ (7 * k + 17) ≤
      ch (u.N * u.N) n := by
  obtain ⟨s, hs⟩ : ∃ s, k / 8 = s := ⟨_, rfl⟩
  rw [hs] at hkn ⊢
  obtain ⟨m, hm⟩ : ∃ m, n = m + (s + 1) + k := ⟨n - (s + 1) - k, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, k = i + (s + 1) := ⟨k - (s + 1), by omega⟩
  have h := few_bound (u := u) hi hm
  have tX := term_X (u := u) (t := s + 1) hi hV hm h0 hk' hX
  have tA := term_A (u := u) (t := s + 1) hV hm h0 hk' hA
  have tC := term_C (u := u) (t := s + 1) hV hm h0 hk' hC (by omega)
  have hT := ch_le_two_pow k (s + 1)
  generalize num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ sc u w P + 6 * s + 2 < k) = F at *
  generalize ch u.N k * (u.D ^ (s + 1) * ch u.N i * ch (u.N * u.N) (m + (s + 1))) = X at *
  generalize ch u.N k * (ch u.N k * ((u.E * u.H) ^ (s + 1) * ch (u.N * u.N) m)) = Y at *
  generalize ch u.N k * (ch u.N k * ch (u.N * u.N - (s + 1) * ((u.D - u.E) * u.H)) (m + (s + 1))) = Z at *
  generalize ch (u.N * u.N) n = U at *
  generalize ch k (s + 1) = T at *
  rw [← Nat.pow_mul] at tX tA
  generalize hQ : 2 ^ (160 * (s + 1)) = Q at *
  generalize hG : 2 ^ (12 * k) = G at *
  have h1 : F * Q ≤ 2 ^ k * (6 * (G * U)) := by
    calc F * Q ≤ (2 * (T * X) + 2 * (T * Y) + 2 * (T * Z)) * Q := Nat.mul_le_mul_right _ h
      _ = T * (2 * (X * Q) + 2 * (Y * Q) + 2 * (Z * Q)) := by grind
      _ ≤ 2 ^ k * (6 * (G * U)) := Nat.mul_le_mul hT (by omega)
  have h2 : 2 ^ (7 * k + 17) * 2 ^ (13 * k + 3) ≤ Q := by
    rw [← hQ, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ k * (6 * (G * U)) ≤ 2 ^ (13 * k + 3) * U := by
    have : 2 ^ (13 * k + 3) = 2 ^ k * (8 * G) := by
      rw [← hG, show 13 * k + 3 = k + (3 + 12 * k) by omega, Nat.pow_add, Nat.pow_add]
    rw [this, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (13 * k + 3)) ?_ (Nat.pow_pos (by omega))
  calc F * 2 ^ (7 * k + 17) * 2 ^ (13 * k + 3) = F * (2 ^ (7 * k + 17) * 2 ^ (13 * k + 3)) := Nat.mul_assoc _ _ _
    _ ≤ F * Q := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ (13 * k + 3) * U := Nat.le_trans h1 h3
    _ = _ := Nat.mul_comm _ _

/-- Few sets have many safe points and few nonempty small squares. -/
theorem cnt_small {n b g r : Nat} (h0 : 0 < u.N) (hb : b < r) (h : 8 * r * (u.N * u.N) ≤ g * ((u.E - 1) * (u.E - 1)) * n) :
    Cnt u n b (g + r) * 4 ^ r ≤ ch (u.N * u.N) n := by
  have hV : 0 < u.N * u.N := Nat.mul_pos h0 h0
  have h4 : Cnt u (n + r) (b + r) g ≤ ch (u.N * u.N) (n + r) := by
    refine Nat.le_trans (num_le _ _) ?_
    rw [length_subs, length_grid]; exact Nat.le_refl _
  have h1 := iterate (u := u) r n b g
  have h2 := ch_up (u.N * u.N) n r
  generalize (u.E - 1) * (u.E - 1) = e at *
  generalize ch (u.N * u.N) (n + r) = V₁ at *
  generalize ch (u.N * u.N) n = U at *
  generalize Cnt u (n + r) (b + r) g = F' at *
  generalize Cnt u n b (g + r) = F at *
  generalize u.N * u.N = V at *
  have h3 : F * (g * e * n) ^ r ≤ (2 * r * V) ^ r * U := by
    calc F * (g * e * n) ^ r = F * (g * e) ^ r * n ^ r := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (V₁ * (b + r) ^ r) * n ^ r := Nat.mul_le_mul_right _ (Nat.le_trans h1 (Nat.mul_le_mul_right _ h4))
      _ = (V₁ * n ^ r) * (b + r) ^ r := Nat.mul_right_comm _ _ _
      _ ≤ (V ^ r * U) * (2 * r) ^ r := Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by omega) r)
      _ = (2 * r * V) ^ r * U := by rw [Nat.mul_pow (2 * r)]; ac_rfl
  refine Nat.le_of_mul_le_mul_right (c := (2 * r * V) ^ r) ?_ (Nat.pow_pos (Nat.mul_pos (by omega) hV))
  calc F * 4 ^ r * (2 * r * V) ^ r = F * (4 * (2 * r * V)) ^ r := by rw [Nat.mul_pow 4, Nat.mul_assoc]
    _ ≤ F * (g * e * n) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have : 4 * (2 * r * V) = 8 * r * V := by grind
        omega) r)
    _ ≤ (2 * r * V) ^ r * U := h3
    _ = _ := Nat.mul_comm _ _

end

/-! ## Random points in the grid -/

/-- The sides of the regions and of the grid. -/
def par (q s e : Nat) (hq : 0 < q) : Par where
  E := e + 1
  D := 2 ^ 12 * q * (e + 1)
  H := 2 ^ 30 * (q * q * q) * (e + 1)
  N := s * (2 ^ 16 * (q * q) * (e + 1))
  hE := by omega
  hED := Nat.le_mul_of_pos_left _ (by omega)
  hEH := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos hq hq) hq))

section Numbers
variable {q s e n r : Nat} (hq : 0 < q) (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) (hs : 1024 ≤ s)

theorem two_n (h2 : n < (s + 1) * (s + 1)) (hs : 1024 ≤ s) : n ≤ 2 * (s * s) := by
  have h3 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by grind
  have h4 := Nat.mul_le_mul_right s hs
  omega

theorem N_pos (hs : 1024 ≤ s) : 0 < (par q s e hq).N :=
  Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hq hq)) (by omega))

theorem NN_eq : (par q s e hq).N * (par q s e hq).N = 2 ^ 32 * (s * s) * (q * q * q * q) * ((e + 1) * (e + 1)) := by
  show s * (2 ^ 16 * (q * q) * (e + 1)) * (s * (2 ^ 16 * (q * q) * (e + 1))) = _
  grind

include h2 hs

theorem NN_ge : 2 * n ≤ (par q s e hq).N * (par q s e hq).N := by
  rw [NN_eq, Nat.mul_assoc]
  have h3 := two_n h2 hs
  have h4 : 0 < q * q * q * q * ((e + 1) * (e + 1)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq hq) hq) hq) (Nat.mul_pos (by omega) (by omega))
  refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ h4)
  omega

/-- The sets with a longest chain of medium length and few safe points. -/
theorem medium {k : Nat} (h1 : s * s ≤ n) (hq' : q = 2 ^ 160) (hk : s < 8 * k) (hk' : k < 16 * s) :
    num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ P.length = k ∧ sc (par q s e hq) w P + 6 * (k / 8) + 2 < k) *
      2 ^ (7 * k + 17) ≤
      ch ((par q s e hq).N * (par q s e hq).N) n := by
  have h3 := two_n h2 hs
  have h4 := Nat.mul_le_mul_right s hs
  refine few_small (u := par q s e hq) (j := s * s / 512) (N_pos hq hs) (by omega) (by omega) (NN_ge hq h2 hs) ?_ ?_ ?_ ?_ (by omega)
  · have h5 : s * s ≤ (8 * k) * (8 * k) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : (8 * k) * (8 * k) = 64 * (k * k) := by grind
    omega
  · rw [← hq']
    show k * (2 ^ 12 * q * (e + 1)) * q ≤ s * (2 ^ 16 * (q * q) * (e + 1))
    calc k * (2 ^ 12 * q * (e + 1)) * q = k * (2 ^ 12 * (q * q * (e + 1))) := by ac_rfl
      _ ≤ (16 * s) * (2 ^ 12 * (q * q * (e + 1))) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by grind
  · rw [← hq', NN_eq]
    show 2 * n * ((e + 1) * (2 ^ 30 * (q * q * q) * (e + 1))) * q ≤ _
    calc 2 * n * ((e + 1) * (2 ^ 30 * (q * q * q) * (e + 1))) * q = (2 * n) * (2 ^ 30 * (q * q * q * q) * ((e + 1) * (e + 1))) := by ac_rfl
      _ ≤ (4 * (s * s)) * (2 ^ 30 * (q * q * q * q) * ((e + 1) * (e + 1))) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by grind
  · rw [NN_eq]
    show _ ≤ (s * s / 512 + 1) * ((2 ^ 12 * q * (e + 1) - (e + 1)) * (2 ^ 30 * (q * q * q) * (e + 1)))
    have h5 : 2 ^ 11 * q * (e + 1) ≤ 2 ^ 12 * q * (e + 1) - (e + 1) := by
      have h6 : 2 ^ 12 * q * (e + 1) = 2 ^ 11 * q * (e + 1) + 2 ^ 11 * q * (e + 1) := by grind
      have h7 : (e + 1) ≤ 2 ^ 11 * q * (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc 2 ^ 32 * (s * s) * (q * q * q * q) * ((e + 1) * (e + 1)) = (s * s) * (2 ^ 32 * (q * q * q * q) * ((e + 1) * (e + 1))) := by ac_rfl
      _ ≤ ((s * s / 512 + 1) * 512) * (2 ^ 32 * (q * q * q * q) * ((e + 1) * (e + 1))) := Nat.mul_le_mul_right _ (by omega)
      _ = (s * s / 512 + 1) * ((2 ^ 11 * q * (e + 1)) * (2 ^ 30 * (q * q * q) * (e + 1))) := by
          generalize s * s / 512 + 1 = j; grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)

omit h2 in
/-- The sets with many safe points and few nonempty small squares. -/
theorem many_safe {b : Nat} (h1 : s * s ≤ n) (he : 0 < e) (hb : b < r) :
    Cnt (par q s e hq) n b (2 ^ 37 * (q * q * q * q) * r + r) * 4 ^ r ≤ ch ((par q s e hq).N * (par q s e hq).N) n := by
  refine cnt_small (N_pos hq hs) hb ?_
  rw [NN_eq]
  show _ ≤ 2 ^ 37 * (q * q * q * q) * r * ((e + 1 - 1) * (e + 1 - 1)) * n
  rw [Nat.add_sub_cancel]
  have h3 : (e + 1) * (e + 1) ≤ (2 * e) * (2 * e) := Nat.mul_le_mul (by omega) (by omega)
  calc 8 * r * (2 ^ 32 * (s * s) * (q * q * q * q) * ((e + 1) * (e + 1))) ≤ 8 * r * (2 ^ 32 * n * (q * q * q * q) * ((2 * e) * (2 * e))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h3)
    _ = _ := by grind

omit h2 in
/-- The sets with short chains only. -/
theorem short (h1 : s * s ≤ n) (hr : 64 * r ≤ s) :
    num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ s / 8) * 2 ^ (r + 2) ≤
      ch ((par q s e hq).N * (par q s e hq).N) n := by
  have h0 := N_pos (e := e) hq hs
  have h4 := Nat.mul_le_mul_right s hs
  obtain ⟨W, hW, hW0⟩ : ∃ W, (par q s e hq).N = s * W ∧ 0 < W :=
    ⟨_, rfl, Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hq hq)) (by omega)⟩
  generalize (par q s e hq).N = N at *
  obtain ⟨t, ht⟩ : ∃ t, s / 8 + t = s / 2 := ⟨s / 2 - s / 8, by omega⟩
  have hB : (s / 8 + t) * (2 * W) ≤ N := by
    rw [ht, hW, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h5 := short_bound (B := 2 * W) (k := s / 8) (t := t) n hB
  have hN : N * N = (s * s) * (W * W) := by rw [hW]; ac_rfl
  have hB' : 2 * W * (2 * W) = 4 * (W * W) := by grind
  have h6 : t * (2 * W * (2 * W)) ≤ N * N := by
    rw [hN, hB', ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h7 := avoid_ratio (A := 2 * W * (2 * W)) (V := N * N) (V' := N * N - t * (2 * W * (2 * W))) (j := s * s / 4) (t := t) (c := 3)
    (m := n)
    (Nat.mul_pos h0 h0) (by rw [hN, hB', ← Nat.mul_assoc (s * s / 4 + 1)]; exact Nat.mul_le_mul_right _ (by omega)) (by omega) (by omega)
  have h8 := ch_le_two_pow (s / 8 + t) t
  rw [ht] at h8 h5
  generalize num (subs (grid N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ s / 8) = F at *
  generalize ch (N * N - t * (2 * W * (2 * W))) n = V₁ at *
  generalize ch (N * N) n = U at *
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (s / 2)) ?_ (Nat.pow_pos (by omega))
  calc F * 2 ^ (r + 2) * 2 ^ (s / 2) = F * 2 ^ (r + 2 + s / 2) := by rw [Nat.pow_add _ (r + 2), Nat.mul_assoc]
    _ ≤ (ch (s / 2) t * V₁) * 2 ^ (3 * t) := Nat.mul_le_mul h5 (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ (2 ^ (s / 2) * V₁) * 2 ^ (3 * t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    _ = V₁ * 2 ^ (3 * t) * 2 ^ (s / 2) := by ac_rfl
    _ ≤ U * 2 ^ (s / 2) := Nat.mul_le_mul_right _ h7

/-- The sets with very long chains. -/
theorem long (h1 : s * s ≤ n) (hr : 64 * r ≤ s) :
    num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ 16 * s ≤ P.length) * 2 ^ (r + 2) ≤
      ch ((par q s e hq).N * (par q s e hq).N) n := by
  have h3 := two_n h2 hs
  have h4 := Nat.mul_le_mul_right s hs
  have hV := NN_ge (e := e) hq h2 hs
  generalize (par q s e hq).N = N at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * s := ⟨n - 16 * s, by omega⟩
  have h5 := long_bound (N := N) (h := 16 * s) (m := m)
  have h6 : (16 * s) * (16 * s) = 256 * (s * s) := by grind
  have h7 := long_chain (N := N) hV rfl (h := 16 * s) (by omega)
  refine Nat.le_trans (Nat.mul_le_mul h5 ?_) h7
  rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Almost all sets of `n` points have at least `2 ^ r` longest chains. -/
theorem grid_bad (h1 : s * s ≤ n) (hq' : q = 2 ^ 160) (he : 0 < e) (hr : 64 * (2 ^ 37 * (q * q * q * q) * r + r) ≤ s) :
    num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ bc (par q s e hq) w P < r) * 2 ^ r ≤
      2 * ch ((par q s e hq).N * (par q s e hq).N) n := by
  have hr' : 64 * r ≤ s := by omega
  have t0 := short (e := e) (r := r) hq hs h1 hr'
  have t1 := long (e := e) (r := r) hq h2 hs h1 hr'
  have t2 := geometric' (U := ch ((par q s e hq).N * (par q s e hq).N) n) (K := 16 * s)
    (a := fun k => num (subs (grid (par q s e hq).N) n) (fun w => s < 8 * k ∧ ∃ P, Dom w P ∧ P.length = k ∧
      sc (par q s e hq) w P + 6 * (k / 8) + 2 < k) * 2 ^ (r + 2)) (by
    intro k hk
    by_cases h : s < 8 * k
    · refine Nat.le_trans ?_ (medium (e := e) hq h2 hs h1 hq' h hk)
      rw [Nat.mul_assoc, ← Nat.pow_add]
      exact Nat.mul_le_mul (num_mono fun w _ h => h.2) (Nat.pow_le_pow_right (by omega) (by omega))
    · show num _ _ * _ * _ ≤ _
      rw [num_none fun w _ h' => h h'.1]; simp)
  have t3 := geometric' (U := ch ((par q s e hq).N * (par q s e hq).N) n) (K := r)
    (a := fun b => Cnt (par q s e hq) n b (2 ^ 37 * (q * q * q * q) * r + r) * 2 ^ r) (by
    intro b hb
    refine Nat.le_trans ?_ (many_safe (e := e) hq hs h1 he hb)
    rw [Nat.mul_assoc, ← Nat.pow_add, show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [sum_mul] at t2 t3
  have hc : num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ bc (par q s e hq) w P < r) ≤
      num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ s / 8) +
      (num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ 16 * s ≤ P.length) +
      (((List.range (16 * s)).map fun k => num (subs (grid (par q s e hq).N) n) (fun w => s < 8 * k ∧ ∃ P, Dom w P ∧ P.length = k ∧
        sc (par q s e hq) w P + 6 * (k / 8) + 2 < k)).sum +
      ((List.range r).map fun b => Cnt (par q s e hq) n b (2 ^ 37 * (q * q * q * q) * r + r)).sum)) := by
    refine Nat.le_trans (num_mono (Q := fun w => (∃ P, Dom w P ∧ P.length ≤ s / 8) ∨ (∃ P, Dom w P ∧ 16 * s ≤ P.length) ∨
      (∃ k ∈ List.range (16 * s), s < 8 * k ∧ ∃ P, Dom w P ∧ P.length = k ∧ sc (par q s e hq) w P + 6 * (k / 8) + 2 < k) ∨
      (∃ b ∈ List.range r, ∃ P, Dom w P ∧ bc (par q s e hq) w P = b ∧ 2 ^ 37 * (q * q * q * q) * r + r ≤ sc (par q s e hq) w P)) ?_) ?_
    · rintro w _ ⟨P, hD, hb⟩
      by_cases h3 : P.length ≤ s / 8
      · exact Or.inl ⟨P, hD, h3⟩
      by_cases h4 : 16 * s ≤ P.length
      · exact Or.inr (Or.inl ⟨P, hD, h4⟩)
      by_cases h5 : sc (par q s e hq) w P + 6 * (P.length / 8) + 2 < P.length
      · exact Or.inr (Or.inr (Or.inl ⟨_, List.mem_range.2 (by omega), by omega, P, hD, rfl, h5⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, List.mem_range.2 hb, P, hD, rfl, by omega⟩))
    · refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
      refine Nat.le_trans (num_or _ _ _) (Nat.add_le_add_left ?_ _)
      exact Nat.le_trans (num_or _ _ _) (Nat.add_le_add (num_exists _ _ _) (num_exists _ _ _))
  refine Nat.le_trans (Nat.mul_le_mul_right _ hc) ?_
  rw [Nat.pow_add] at t0 t1 t2
  generalize num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ P.length ≤ s / 8) = F₀ at *
  generalize num (subs (grid (par q s e hq).N) n) (fun w => ∃ P, Dom w P ∧ 16 * s ≤ P.length) = F₁ at *
  generalize ((List.range (16 * s)).map fun k => num (subs (grid (par q s e hq).N) n) (fun w => s < 8 * k ∧ ∃ P, Dom w P ∧ P.length = k ∧
        sc (par q s e hq) w P + 6 * (k / 8) + 2 < k)).sum = F₂ at *
  generalize ((List.range r).map fun b => Cnt (par q s e hq) n b (2 ^ 37 * (q * q * q * q) * r + r)).sum = F₃ at *
  generalize ch ((par q s e hq).N * (par q s e hq).N) n = U at *
  generalize 2 ^ r = R at *
  have e0 : F₀ * (R * 2 ^ 2) = 4 * (F₀ * R) := by grind
  have e1 : F₁ * (R * 2 ^ 2) = 4 * (F₁ * R) := by grind
  have e2 : F₂ * (R * 2 ^ 2) = 4 * (F₂ * R) := by grind
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

end Numbers

/-! ## Permutations -/

section Orders
variable {α : Type}

theorem mem_inserts {a : α} : ∀ {l p : List α}, p ∈ inserts a l ↔ ∃ s t, l = s ++ t ∧ p = s ++ a :: t
  | [], p => by
    rw [inserts, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨s, t, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
      rfl
  | b :: l, p => by
    rw [inserts, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨[], b :: l, rfl, rfl⟩
      · obtain ⟨s, t, rfl, rfl⟩ := mem_inserts.1 hq
        exact ⟨b :: s, t, rfl, rfl⟩
    · rintro ⟨s, t, h, rfl⟩
      cases s with
      | nil => left; rw [List.nil_append] at h; rw [h]; rfl
      | cons c s =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨s ++ a :: t, mem_inserts.2 ⟨s, t, rfl, rfl⟩, rfl⟩

theorem length_inserts (a : α) : ∀ l : List α, (inserts a l).length = l.length + 1
  | [] => rfl
  | b :: l => by rw [inserts, List.length_cons, List.length_map, length_inserts a l, List.length_cons]

theorem nodup_inserts {a : α} : ∀ {l : List α}, a ∉ l → (inserts a l).Nodup
  | [], _ => by simp [inserts]
  | b :: l, h => by
    rw [List.mem_cons, not_or] at h
    rw [inserts, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (nodup_inserts h.2) fun _ _ _ _ he => (List.cons.inj he).2⟩
    obtain ⟨q, _, he⟩ := List.mem_map.1 hm
    exact h.1 (List.cons.inj he).1.symm

/-- The orders of a list are the lists with the same entries. -/
theorem mem_orders : ∀ {l p : List α}, p ∈ orders l ↔ p.Perm l
  | [], p => by rw [orders, List.mem_singleton, List.perm_nil]
  | a :: l, p => by
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hp⟩
      obtain ⟨s, t, rfl, rfl⟩ := mem_inserts.1 hp
      exact List.perm_middle.trans ((mem_orders.1 hq).cons a)
    · intro h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.symm.subset List.mem_cons_self)
      exact ⟨s ++ t, mem_orders.2 (List.perm_middle.symm.trans h).cons_inv, mem_inserts.2 ⟨s, t, rfl, rfl⟩⟩

theorem nodup_orders : ∀ {l : List α}, l.Nodup → (orders l).Nodup
  | [], _ => by simp [orders]
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [orders, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun p hp => nodup_inserts fun ha => h.1 ((mem_orders.1 hp).subset ha),
      (nodup_orders h.2).imp_of_mem fun {p q} hp hq hpq x hx y hy e => ?_⟩
    subst e
    classical
    have key : ∀ {p : List α}, p ∈ orders l → x ∈ inserts a p → x.erase a = p := by
      intro p hp hx
      obtain ⟨s, t, rfl, rfl⟩ := mem_inserts.1 hx
      have ha : a ∉ s ++ t := fun ha => h.1 ((mem_orders.1 hp).subset ha)
      rw [List.erase_append_right _ fun hs => ha (List.mem_append_left _ hs), List.erase_cons_head]
    exact hpq ((key hp hx).symm.trans (key hq hy))

theorem length_orders : ∀ l : List α, (orders l).length = fac l.length
  | [] => rfl
  | a :: l => by
    have h : ((orders l).map fun p => (inserts a p).length) = (orders l).map fun _ => l.length + 1 :=
      List.map_congr_left fun p hp => by rw [length_inserts, (mem_orders.1 hp).length_eq]
    rw [orders, List.length_flatMap, h, sum_const, length_orders l, Nat.mul_comm]; rfl

theorem mem_subseqs : ∀ {l p : List α}, p ∈ subseqs l ↔ p.Sublist l
  | [], p => by rw [subseqs, List.mem_singleton, List.sublist_nil]
  | a :: l, p => by
    rw [subseqs, List.mem_append, List.mem_map, List.sublist_cons_iff]
    refine or_congr mem_subseqs ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, rfl, mem_subseqs.1 hq⟩
    · rintro ⟨q, rfl, hq⟩; exact ⟨q, mem_subseqs.2 hq, rfl⟩

theorem nodup_subseqs : ∀ {l : List α}, l.Nodup → (subseqs l).Nodup
  | [], _ => by simp [subseqs]
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [subseqs, List.nodup_append]
    refine ⟨nodup_subseqs h.2, nodup_map_on (nodup_subseqs h.2) fun _ _ _ _ he => (List.cons.inj he).2, fun p hp q hq e => ?_⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hq
    subst e
    exact h.1 ((mem_subseqs.1 hp).subset List.mem_cons_self)

end Orders

theorem mem_perms {n : Nat} {p : List Nat} : p ∈ perms n ↔ p.Perm (List.range n) := mem_orders
theorem nodup_perms (n : Nat) : (perms n).Nodup := nodup_orders List.nodup_range
theorem length_perms (n : Nat) : (perms n).length = fac n := by rw [perms, length_orders, List.length_range]

/-- `M` as a program. -/
theorem M_eq (p : List Nat) : M p = ((subseqs p).filter fun a => decide (Inc a ∧ ∀ b ∈ subseqs p, Inc b → b.length ≤ a.length)).length := by
  rw [← num_eq (subseqs p) fun a => Inc a ∧ ∀ b ∈ subseqs p, Inc b → b.length ≤ a.length]
  exact num_congr fun a _ => and_congr_right fun _ => ⟨fun h b hb => h b (mem_subseqs.1 hb), fun h b hb => h b (mem_subseqs.2 hb)⟩

example : M [2, 0, 3, 1] = 3 := by rw [M_eq]; decide
example : (List.range 4).map (fun n => ((perms n).map M).sum) = [1, 1, 3, 10] := by
  simp only [show M = _ from funext M_eq]; decide

/-! ### Points for a permutation -/

/-- The points with first coordinates from `X`, second coordinates from `Y`, in the order given by `p`. -/
def pts (p X Y : List Nat) : List Pt := (List.range p.length).map fun i => (X.getD i 0, Y.getD (p.getD i 0) 0)

theorem range_map_getD (p : List Nat) : (List.range p.length).map (fun i => p.getD i 0) = p := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem getD_mem_lt {N n : Nat} {X : List Nat} (hX : X ∈ subs (List.range N) n) {i : Nat} (hi : i < n) : X.getD i 0 < N := by
  have h := mem_subs.1 hX
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.mem_range.1 (h.1.subset (List.getElem_mem _))

theorem pts_snd (p X Y : List Nat) : (pts p X Y).map Prod.snd = p.map fun y => Y.getD y 0 := by
  have h := congrArg (List.map fun y => Y.getD y 0) (range_map_getD p)
  rw [List.map_map] at h
  rw [pts, List.map_map]; exact h

section Points
variable {N n : Nat} {p X Y : List Nat} (hp : p ∈ perms n) (hX : X ∈ subs (List.range N) n) (hY : Y ∈ subs (List.range N) n)
include hp

theorem perm_length : p.length = n := by rw [(mem_perms.1 hp).length_eq, List.length_range]
theorem perm_nodup : p.Nodup := (mem_perms.1 hp).symm.nodup List.nodup_range
theorem perm_lt {i : Nat} (hi : i < n) : p.getD i 0 < n := by
  have h := perm_length hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.mem_range.1 ((mem_perms.1 hp).subset (List.getElem_mem _))

include hX

theorem pts_fst (Y : List Nat) : (pts p X Y).map Prod.fst = X := by
  have h := range_map_getD X
  rw [(mem_subs.1 hX).2] at h
  rw [pts, perm_length hp, List.map_map]; exact h

theorem pts_sorted : (pts p X Y).Pairwise fun a b => a.1 < b.1 := by
  rw [pts, perm_length hp, List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj h => getD_lt hX h (List.mem_range.1 hj)

include hY

theorem pts_mem : pts p X Y ∈ subs (grid N) n := by
  refine mem_subs.2 ⟨sublist_of_sorted (r := fun a b : Pt => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) (fun a b h h' => by omega)
    ((pts_sorted hp hX).imp Or.inl) ?_ fun q hq => ?_, ?_⟩
  · rw [grid, List.pairwise_flatMap]
    refine ⟨fun x _ => List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h⟩),
      List.pairwise_lt_range.imp fun {x y} h a ha b hb => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    exact Or.inl h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    rw [perm_length hp, List.mem_range] at hi
    exact mem_grid.2 ⟨getD_mem_lt hX hi, getD_mem_lt hY (perm_lt hp hi)⟩
  · rw [pts, List.length_map, List.length_range, perm_length hp]

/-- Chains of points correspond to increasing subsequences. -/
theorem chain_iff {I : List Nat} (hI : I.Sublist (List.range n)) :
    Chain (pts p X Y) (I.map fun i => (X.getD i 0, Y.getD (p.getD i 0) 0)) ↔ Inc (I.map fun i => p.getD i 0) := by
  have hl : ∀ {i}, i ∈ I → i < n := fun hi => List.mem_range.1 (hI.subset hi)
  have hI' := List.pairwise_lt_range.sublist hI
  unfold Chain Inc
  rw [List.pairwise_map, List.pairwise_map]
  constructor
  · rintro ⟨h, _⟩
    refine h.imp_of_mem fun {i j} hi hj h => ?_
    rcases Nat.lt_or_ge (p.getD i 0) (p.getD j 0) with h' | h'
    · exact h'
    · rcases Nat.lt_or_eq_of_le h' with h' | h'
      · have h1 := getD_lt hY h' (perm_lt hp (hl hi))
        have h2 := h.2
        exact absurd h2 (Nat.lt_asymm h1)
      · have h2 := h.2
        rw [h'] at h2
        exact absurd h2 (Nat.lt_irrefl _)
  · refine fun h => ⟨(hI'.and h).imp_of_mem fun {i j} _ hj h => ⟨getD_lt hX h.1 (hl hj), getD_lt hY h.2 (perm_lt hp (hl hj))⟩,
      fun q hq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by rw [perm_length hp]; exact hl hi), rfl⟩

/-- A longest chain that can be changed in `b` places gives `2 ^ b` longest increasing subsequences. -/
theorem pow_le_M {u : Par} {P : List Pt} (hD : Dom (pts p X Y) P) : 2 ^ bc u (pts p X Y) P ≤ M p := by
  obtain ⟨C, h1, h2, h3⟩ := many_chains (u := u) hD.1
  have hr := range_map_getD p
  rw [perm_length hp] at hr
  rw [← h2, ← num_all (P := fun _ => True) (L := C) fun _ _ => trivial, M]
  refine num_rel h1 (fun c a => ∃ I : List Nat, I.Sublist (List.range n) ∧ c = I.map (fun i => (X.getD i 0, Y.getD (p.getD i 0) 0)) ∧
    a = I.map fun i => p.getD i 0) (fun c hc _ => ?_) ?_
  · obtain ⟨h4, h5⟩ := h3 c hc
    have h6 : c.Sublist (pts p X Y) := sublist_of_sorted (r := fun a b : Pt => a.1 < b.1) (fun a b h h' => Nat.lt_asymm h h')
      (h4.1.imp fun h => h.1) (pts_sorted hp hX) h4.2
    rw [pts, perm_length hp, List.sublist_map_iff] at h6
    obtain ⟨I, hI, rfl⟩ := h6
    refine ⟨I.map fun i => p.getD i 0, mem_subseqs.2 ?_, ⟨(chain_iff hp hX hY hI).1 h4, fun b hb hb' => ?_⟩, I, hI, rfl, rfl⟩
    · have := hI.map (fun i => p.getD i 0)
      rwa [hr] at this
    · rw [← hr, List.sublist_map_iff] at hb
      obtain ⟨J, hJ, rfl⟩ := hb
      have h7 := hD.2.1 _ ((chain_iff hp hX hY hJ).2 hb')
      rw [List.length_map] at h7 h5 ⊢
      rw [List.length_map]; omega
  · rintro c _ c' _ a _ _ ⟨I, hI, rfl, rfl⟩ ⟨I', hI', rfl, h⟩
    have key : ∀ {I : List Nat}, I.Sublist (List.range n) → (I.map fun i => p.getD i 0).map (fun x => p.idxOf x) = I := by
      intro I hI
      rw [List.map_map]
      refine (List.map_congr_left fun i hi => ?_).trans (List.map_id I)
      have h1 := List.mem_range.1 (hI.subset hi)
      have h2 := perm_length hp
      show p.idxOf (p.getD i 0) = i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact (perm_nodup hp).idxOf_getElem i (by omega)
    rw [← key hI, ← key hI', h]

/-- The points determine the permutation and the coordinates. -/
theorem pts_inj {p' X' Y' : List Nat} (hp' : p' ∈ perms n) (hX' : X' ∈ subs (List.range N) n) (hY' : Y' ∈ subs (List.range N) n)
    (h : pts p X Y = pts p' X' Y') : p = p' ∧ X = X' ∧ Y = Y' := by
  have h1 := pts_fst hp hX Y
  have h2 := pts_snd p X Y
  rw [h, pts_fst hp' hX'] at h1
  rw [h, pts_snd] at h2
  have hr : ∀ {p Y : List Nat}, p ∈ perms n → Y ∈ subs (List.range N) n → (p.map fun y => Y.getD y 0).Perm Y := by
    intro p Y hp hY
    have h := (mem_perms.1 hp).map fun y => Y.getD y 0
    have h' := range_map_getD Y
    rw [(mem_subs.1 hY).2] at h'
    rwa [h'] at h
  have hYY : Y = Y' := eq_of_mem List.nodup_range (mem_subs.1 hY).1 (mem_subs.1 hY').1 fun a => by
    rw [← (hr hp hY).mem_iff, ← (hr hp' hY').mem_iff, h2]
  subst hYY
  refine ⟨?_, h1.symm, rfl⟩
  have key : ∀ {p : List Nat}, p ∈ perms n → (p.map fun y => Y.getD y 0).map (fun x => Y.idxOf x) = p := by
    intro p hp
    rw [List.map_map]
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id p)
    have h3 := List.mem_range.1 ((mem_perms.1 hp).subset hy)
    have h4 := (mem_subs.1 hY).2
    show Y.idxOf (Y.getD y 0) = y
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact (List.nodup_range.sublist (mem_subs.1 hY).1).idxOf_getElem y (by omega)
  rw [← key hp, ← key hp', h2]

end Points

/-! ### Pairs -/

section Pairs
variable {α β : Type}

/-- All pairs. -/
def pairs (A : List α) (B : List β) : List (α × β) := A.flatMap fun a => B.map fun b => (a, b)

theorem mem_pairs {A : List α} {B : List β} {p : α × β} : p ∈ pairs A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  rw [pairs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨ha, hb⟩
  · exact fun h => ⟨p.1, h.1, List.mem_map.2 ⟨p.2, h.2, rfl⟩⟩

theorem nodup_pairs {A : List α} {B : List β} (hA : A.Nodup) (hB : B.Nodup) : (pairs A B).Nodup := by
  rw [pairs, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun a _ => nodup_map_on hB fun _ _ _ _ h => (Prod.mk.inj h).2, hA.imp fun {a a'} h x hx y hy e => h ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  exact (Prod.mk.inj e).1

theorem num_pairs (P : α → Prop) (B : List β) : ∀ A : List α, num (pairs A B) (fun p => P p.1) = num A P * B.length
  | [] => by rw [num_nil, Nat.zero_mul]; exact num_nil _
  | a :: A => by
    have h : num (pairs (a :: A) B) (fun p => P p.1) = num (B.map fun b => (a, b)) (fun p => P p.1) + num (pairs A B) (fun p => P p.1) := by
      rw [← num_append]; rfl
    rw [h, num_pairs P B A, num_map]
    by_cases ha : P a
    · rw [num_all fun _ _ => ha, num_cons_pos ha, Nat.succ_mul, Nat.add_comm]
    · rw [num_none fun _ _ => ha, num_cons_neg ha, Nat.zero_add]

theorem length_pairs (A : List α) (B : List β) : (pairs A B).length = A.length * B.length := by
  have h := num_pairs (fun _ : α => True) B A
  rwa [num_all fun _ _ => trivial, num_all fun _ _ => trivial] at h

end Pairs

/-! ### Random points and random permutations -/

theorem pow_add_le (a b : Nat) : ∀ j, (a + b) ^ (j + 1) ≤ a ^ (j + 1) + (j + 1) * (b * (a + b) ^ j)
  | 0 => by simp
  | j + 1 => by
    have ih := pow_add_le a b j
    calc (a + b) ^ (j + 1 + 1) = a * (a + b) ^ (j + 1) + b * (a + b) ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
      _ ≤ a * (a ^ (j + 1) + (j + 1) * (b * (a + b) ^ j)) + b * (a + b) ^ (j + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = a ^ (j + 1 + 1) + ((j + 1) * (b * (a * (a + b) ^ j)) + b * (a + b) ^ (j + 1)) := by
          rw [Nat.pow_succ a (j + 1), Nat.mul_add]; grind
      _ ≤ a ^ (j + 1 + 1) + ((j + 1) * (b * (a + b) ^ (j + 1)) + b * (a + b) ^ (j + 1)) := by
          refine Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)) _) _
          rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [Nat.succ_mul (j + 1)]

theorem pow_le_two {N n : Nat} (h : 2 * (n * n) ≤ N) : N ^ n ≤ 2 * (N - n) ^ n := by
  cases n with
  | zero => simp
  | succ j =>
    have h0 : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h1 := pow_add_le (N - (j + 1)) (j + 1) j
    rw [Nat.sub_add_cancel (by omega)] at h1
    have h2 : 2 * ((j + 1) * ((j + 1) * N ^ j)) ≤ N ^ (j + 1) := by
      rw [← Nat.mul_assoc (j + 1), ← Nat.mul_assoc 2, Nat.pow_succ, Nat.mul_comm (N ^ j)]
      exact Nat.mul_le_mul_right _ h
    omega

/-- The number of sets of `n` points is at most four times the number of triples. -/
theorem ch_square {N n : Nat} (h : 2 * (n * n) ≤ N) : ch (N * N) n ≤ 4 * (fac n * (ch N n * ch N n)) := by
  have h1 := ch_mul_fac (N * N) n
  have h2 := pow_le_two h
  have hn : n ≤ N := by
    cases n with
    | zero => omega
    | succ j =>
      have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have h3 := ch_mul_fac_ge (N - n) n N (by omega)
  have h4 : N ^ n ≤ 2 * (ch N n * fac n) := Nat.le_trans h2 (Nat.mul_le_mul_left _ h3)
  refine Nat.le_of_mul_le_mul_right (c := fac n) ?_ (fac_pos n)
  calc ch (N * N) n * fac n ≤ (N * N) ^ n := h1
    _ = N ^ n * N ^ n := Nat.mul_pow _ _ _
    _ ≤ (2 * (ch N n * fac n)) * (2 * (ch N n * fac n)) := Nat.mul_le_mul h4 h4
    _ = _ := by grind

/-- Few permutations have fewer than `2 ^ r` longest increasing subsequences. -/
theorem lower {q s n r : Nat} (hq' : q = 2 ^ 160) (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) (hs : 1024 ≤ s)
    (hr : 64 * (2 ^ 37 * (q * q * q * q) * r + r) ≤ s) : num (perms n) (fun p => M p < 2 ^ r) * 2 ^ r ≤ 8 * fac n := by
  have hq : 0 < q := by rw [hq']; exact Nat.pow_pos (by omega)
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) h1
  have hb := grid_bad (e := 2 * (n * n)) hq h2 hs h1 hq' (Nat.mul_pos (by omega) (Nat.mul_pos hn hn)) hr
  have hN : 2 * (n * n) ≤ (par q s (2 * (n * n)) hq).N := by
    show _ ≤ s * (2 ^ 16 * (q * q) * (2 * (n * n) + 1))
    have h3 : 0 < s * (2 ^ 16 * (q * q)) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos hq hq))
    rw [← Nat.mul_assoc s]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ h3)
  generalize par q s (2 * (n * n)) hq = u at hb hN
  have hc := ch_square hN
  have hnN : n ≤ u.N := by
    have : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
    omega
  have hp : 0 < ch u.N n := ch_pos hnN
  have hS : (subs (List.range u.N) n).length = ch u.N n := by rw [length_subs, List.length_range]
  have hi : num (perms n) (fun p => M p < 2 ^ r) * (ch u.N n * ch u.N n) ≤
      num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ bc u w P < r) := by
    rw [← hS, ← length_pairs, ← num_pairs]
    refine num_inj (nodup_pairs (nodup_perms n) (nodup_pairs (nodup_subs List.nodup_range n) (nodup_subs List.nodup_range n)))
      (fun t => pts t.1 t.2.1 t.2.2) (fun t ht hM => ?_) fun t ht t' ht' _ _ he => ?_
    · obtain ⟨h3, h4⟩ := mem_pairs.1 ht
      obtain ⟨h4, h5⟩ := mem_pairs.1 h4
      obtain ⟨P, hD⟩ := exists_dom (pts t.1 t.2.1 t.2.2)
      exact ⟨pts_mem h3 h4 h5, P, hD, (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt (pow_le_M h3 h4 h5 hD) hM)⟩
    · obtain ⟨h3, h4⟩ := mem_pairs.1 ht
      obtain ⟨h4, h5⟩ := mem_pairs.1 h4
      obtain ⟨h3', h4'⟩ := mem_pairs.1 ht'
      obtain ⟨h4', h5'⟩ := mem_pairs.1 h4'
      obtain ⟨e1, e2, e3⟩ := pts_inj h3 h4 h5 h3' h4' h5' he
      exact Prod.ext e1 (Prod.ext e2 e3)
  generalize num (subs (grid u.N) n) (fun w => ∃ P, Dom w P ∧ bc u w P < r) = F at *
  generalize num (perms n) (fun p => M p < 2 ^ r) = G at *
  refine Nat.le_of_mul_le_mul_right (c := ch u.N n * ch u.N n) ?_ (Nat.mul_pos hp hp)
  calc G * 2 ^ r * (ch u.N n * ch u.N n) = G * (ch u.N n * ch u.N n) * 2 ^ r := Nat.mul_right_comm _ _ _
    _ ≤ F * 2 ^ r := Nat.mul_le_mul_right _ hi
    _ ≤ 2 * ch (u.N * u.N) n := hb
    _ ≤ 2 * (4 * (fac n * (ch u.N n * ch u.N n))) := Nat.mul_le_mul_left _ hc
    _ = _ := by grind

/-! ## The upper bound -/

theorem sum_comm {ι κ : Type} (f : ι → κ → Nat) (J : List κ) : ∀ I : List ι,
    (I.map fun i => (J.map fun j => f i j).sum).sum = (J.map fun j => (I.map fun i => f i j).sum).sum
  | [] => by simp [sum_const]
  | i :: I => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_comm f J I, sum_add]

theorem le_sum {ι : Type} {f : ι → Nat} {i : ι} : ∀ {I : List ι}, i ∈ I → f i ≤ (I.map f).sum
  | a :: I, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum (f := f) h; omega

/-! ### Permutations with a given increasing subsequence -/

/-- Replace the entries of `a` by those of `b`. -/
def sw (a b : List Nat) (x : Nat) : Nat := if x ∈ a then b.getD (a.idxOf x) 0 else x

theorem sw_mem {a b : List Nat} (h : b.Perm a) (x : Nat) : sw a b x ∈ a ↔ x ∈ a := by
  unfold sw
  split
  · next hx =>
    have h1 := List.idxOf_lt_length_of_mem hx
    have h2 := h.length_eq
    refine ⟨fun _ => hx, fun _ => h.subset ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  · next hx => exact ⟨fun h => absurd h hx, fun h => absurd h hx⟩

theorem sw_sw {a b : List Nat} (h : b.Perm a) (ha : a.Nodup) (x : Nat) : sw b a (sw a b x) = x := by
  by_cases hx : x ∈ a
  · have h1 := List.idxOf_lt_length_of_mem hx
    have h2 := h.length_eq
    have h3 : sw a b x = b[a.idxOf x]'(by omega) := by
      rw [sw, ite_eq_left hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have h4 : b[a.idxOf x]'(by omega) ∈ b := List.getElem_mem _
    rw [h3, sw, ite_eq_left h4, (h.symm.nodup ha).idxOf_getElem _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    exact List.getElem_idxOf h1
  · have h3 : sw a b x = x := ite_eq_right hx
    rw [h3]; exact ite_eq_right fun h' => hx (h.subset h')

theorem map_sw {a b : List Nat} (h : b.Perm a) (ha : a.Nodup) : a.map (sw a b) = b := by
  refine List.ext_getElem (by rw [List.length_map, h.length_eq]) fun i h1 h2 => ?_
  have h3 : i < a.length := by rwa [List.length_map] at h1
  rw [List.getElem_map, sw, ite_eq_left (List.getElem_mem _), ha.idxOf_getElem i h3, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]
  rfl

theorem filter_eq {a p : List Nat} (hp : p.Nodup) (ha : a.Sublist p) : p.filter (fun x => decide (x ∈ a)) = a :=
  eq_of_mem hp List.filter_sublist ha fun x => by
    rw [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨ha.subset h, h⟩⟩

/-- At most `n! / k!` permutations have a given increasing subsequence with `k` entries. -/
theorem num_with {n : Nat} {a : List Nat} (ha : a.Nodup) : num (perms n) (fun p => a.Sublist p) * fac a.length ≤ fac n := by
  rw [← length_orders a, ← num_pairs]
  refine Nat.le_trans (num_inj (L' := perms n) (P' := fun _ => True) (nodup_pairs (nodup_perms n) (nodup_orders ha))
    (fun t => t.1.map (sw a t.2)) (fun t ht h => ⟨mem_perms.2 ?_, trivial⟩) fun t ht t' ht' h h' he => ?_)
      (Nat.le_trans (num_le _ _) (Nat.le_of_eq (length_perms n)))
  · obtain ⟨h1, h2⟩ := mem_pairs.1 ht
    have hn := perm_nodup h1
    have h3 := (List.filter_append_perm (fun x => decide (x ∈ a)) t.1)
    rw [filter_eq hn h] at h3
    have h4 := h3.symm.map (sw a t.2)
    rw [List.map_append, map_sw (mem_orders.1 h2) ha] at h4
    have h5 : (t.1.filter fun x => !decide (x ∈ a)).map (sw a t.2) = t.1.filter fun x => !decide (x ∈ a) := by
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      have := (List.mem_filter.1 hx).2
      exact ite_eq_right (by simpa using this)
    rw [h5] at h4
    exact (h4.trans ((mem_orders.1 h2).append_right _)).trans (h3.trans (mem_perms.1 h1))
  · obtain ⟨h1, h2⟩ := mem_pairs.1 ht
    obtain ⟨h1', h2'⟩ := mem_pairs.1 ht'
    have key : ∀ {t : List Nat × List Nat}, t ∈ pairs (perms n) (orders a) → a.Sublist t.1 →
        (t.1.map (sw a t.2)).filter (fun x => decide (x ∈ a)) = t.2 := by
      intro t ht h
      obtain ⟨h1, h2⟩ := mem_pairs.1 ht
      rw [List.filter_map]
      have h3 : ((fun x => decide (x ∈ a)) ∘ sw a t.2) = fun x => decide (x ∈ a) :=
        funext fun x => decide_eq_decide.2 (sw_mem (mem_orders.1 h2) x)
      rw [h3, filter_eq (perm_nodup h1) h, map_sw (mem_orders.1 h2) ha]
    have he : t.1.map (sw a t.2) = t'.1.map (sw a t'.2) := he
    have e2 : t.2 = t'.2 := by rw [← key ht h, ← key ht' h', he]
    have back : ∀ {t : List Nat × List Nat}, t ∈ pairs (perms n) (orders a) → (t.1.map (sw a t.2)).map (sw t.2 a) = t.1 := by
      intro t ht
      rw [List.map_map]
      exact (List.map_congr_left fun x _ => sw_sw (mem_orders.1 (mem_pairs.1 ht).2) ha x).trans (List.map_id _)
    exact Prod.ext (by rw [← back ht, ← back ht', he, e2]) e2

/-- The longest increasing subsequences have one length. -/
theorem M_le {n : Nat} {p : List Nat} (hp : p ∈ perms n) :
    M p ≤ ((List.range (n + 1)).map fun k => num (subs (List.range n) k) (fun a => a.Sublist p)).sum := by
  rcases Nat.eq_zero_or_pos (M p) with h | h
  · rw [h]; exact Nat.zero_le _
  obtain ⟨a, ha, h1, h2⟩ := num_pos h
  have ha' := mem_subseqs.1 ha
  have hl := ha'.length_le
  rw [perm_length hp] at hl
  refine Nat.le_trans ?_ (le_sum (f := fun k => num (subs (List.range n) k) (fun a => a.Sublist p))
    (List.mem_range.2 (Nat.lt_succ_of_le hl)))
  refine num_inj (nodup_subseqs (perm_nodup hp)) id (fun b hb h3 => ?_) fun _ _ _ _ _ _ he => he
  have hb' := mem_subseqs.1 hb
  refine ⟨mem_subs.2 ⟨sublist_range h3.1 fun x hx => List.mem_range.1 ((mem_perms.1 hp).subset (hb'.subset hx)), ?_⟩, hb'⟩
  exact Nat.le_antisymm (h2 b hb' h3.1) (h3.2 a ha' h1)

theorem sum_M_le (n : Nat) : ((perms n).map M).sum ≤ ((List.range (n + 1)).map fun k => ch n k * (fac n / fac k)).sum := by
  refine Nat.le_trans (sum_mono fun p hp => M_le hp) ?_
  rw [sum_comm (fun p k => num (subs (List.range n) k) (fun a => a.Sublist p))]
  refine sum_mono fun k _ => ?_
  rw [num_comm (fun (p a : List Nat) => a.Sublist p) (subs (List.range n) k) (perms n)]
  have hS : ch n k = (subs (List.range n) k).length := by rw [length_subs, List.length_range]
  rw [hS]
  refine sum_le fun a ha => (Nat.le_div_iff_mul_le (fac_pos k)).2 ?_
  have ha' := mem_subs.1 ha
  have := num_with (n := n) (List.nodup_range.sublist ha'.1)
  rwa [ha'.2] at this

/-! ### The partial sums of the exponential series -/

theorem exp_step {w : Nat → Nat} (y : Nat) : ∀ K, (∀ k, k < K → w k = 16 * (k + 1) * w (k + 1)) →
    16 * ((List.range (K + 1)).map fun k => (y + 1) ^ k * w k).sum ≤
      16 * ((List.range (K + 1)).map fun k => y ^ k * w k).sum + ((List.range K).map fun k => (y + 1) ^ k * w k).sum
  | 0, _ => by simp
  | K + 1, h => by
    have ih := exp_step y K fun k hk => h k (by omega)
    have h1 := h K (by omega)
    have h2 := Nat.mul_le_mul_right (16 * w (K + 1)) (pow_add_le y 1 K)
    rw [Nat.one_mul, Nat.add_mul] at h2
    have h3 : (y + 1) ^ K * w K = (K + 1) * (y + 1) ^ K * (16 * w (K + 1)) := by rw [h1]; ac_rfl
    have h4 : (y + 1) ^ (K + 1) * (16 * w (K + 1)) = 16 * ((y + 1) ^ (K + 1) * w (K + 1)) := by ac_rfl
    have h5 : y ^ (K + 1) * (16 * w (K + 1)) = 16 * (y ^ (K + 1) * w (K + 1)) := by ac_rfl
    rw [List.range_succ (n := K + 1), List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_singleton,
      List.map_singleton,
      List.sum_singleton, List.sum_singleton]
    have h6 : ((List.range (K + 1)).map fun k => (y + 1) ^ k * w k).sum = ((List.range K).map fun k => (y + 1) ^ k * w k).sum +
      (y + 1) ^ K * w K := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

theorem exp_le {w : Nat → Nat} {K : Nat} (h : ∀ k, k < K → w k = 16 * (k + 1) * w (k + 1)) :
    ∀ y, 15 ^ y * ((List.range (K + 1)).map fun k => y ^ k * w k).sum ≤ 16 ^ y * w 0
  | 0 => by
    have h1 : ∀ K, ((List.range (K + 1)).map fun k => 0 ^ k * w k).sum = w 0 := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih,
        Nat.zero_pow (by omega)]; omega
    rw [h1]; simp
  | y + 1 => by
    have ih := exp_le h y
    have h1 := exp_step y K h
    have h2 : ((List.range K).map fun k => (y + 1) ^ k * w k).sum ≤ ((List.range (K + 1)).map fun k => (y + 1) ^ k * w k).sum := by
      rw [List.range_succ, List.map_append, List.sum_append]; omega
    generalize ((List.range (K + 1)).map fun k => (y + 1) ^ k * w k).sum = A at *
    generalize ((List.range K).map fun k => (y + 1) ^ k * w k).sum = A' at *
    generalize ((List.range (K + 1)).map fun k => y ^ k * w k).sum = B at *
    calc 15 ^ (y + 1) * A = 15 ^ y * (15 * A) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 15 ^ y * (16 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * (15 ^ y * B) := by ac_rfl
      _ ≤ 16 * (16 ^ y * w 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem sum_sq_le (f : Nat → Nat) : ∀ I : List Nat, (I.map fun k => f k * f k).sum ≤ (I.map f).sum * (I.map f).sum
  | [] => by simp
  | k :: I => by
    have ih := sum_sq_le f I
    simp only [List.map_cons, List.sum_cons]
    have : (f k + (I.map f).sum) * (f k + (I.map f).sum) = f k * f k + 2 * (f k * (I.map f).sum) + (I.map f).sum * (I.map f).sum := by grind
    omega

theorem fac_dvd {k n : Nat} (h : k ≤ n) : fac k ∣ fac n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.dvd_refl _
  | succ d ih => exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem div_fac {k n : Nat} (h : k ≤ n) : fac n / fac k * fac k = fac n := Nat.div_mul_cancel (fac_dvd h)

theorem div_fac_succ {k n : Nat} (h : k < n) : fac n / fac k = (k + 1) * (fac n / fac (k + 1)) := by
  refine Nat.eq_of_mul_eq_mul_right (fac_pos k) ?_
  rw [div_fac (Nat.le_of_lt h)]
  calc fac n = fac n / fac (k + 1) * ((k + 1) * fac k) := (div_fac h).symm
    _ = _ := by ac_rfl

theorem exp_bound (n x : Nat) : ((List.range (n + 1)).map fun k => x ^ k * (fac n / fac k)).sum * 15 ^ (16 * x) ≤ 16 ^ (16 * x) *
    fac n := by
  have h := exp_le (w := fun k => fac n / fac k * 16 ^ (n - k)) (K := n) (fun k hk => by
    show fac n / fac k * 16 ^ (n - k) = 16 * (k + 1) * (fac n / fac (k + 1) * 16 ^ (n - (k + 1)))
    rw [div_fac_succ hk, show n - k = n - (k + 1) + 1 by omega, Nat.pow_succ]; ac_rfl) (16 * x)
  have h1 : ((List.range (n + 1)).map fun k => (16 * x) ^ k * (fac n / fac k * 16 ^ (n - k))).sum =
      ((List.range (n + 1)).map fun k => x ^ k * (fac n / fac k)).sum * 16 ^ n := by
    rw [← sum_mul]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.1 hk
    calc (16 * x) ^ k * (fac n / fac k * 16 ^ (n - k)) = x ^ k * (fac n / fac k) * (16 ^ k * 16 ^ (n - k)) := by rw [Nat.mul_pow]; ac_rfl
      _ = _ := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  rw [h1] at h
  have h2 : fac n / fac 0 * 16 ^ (n - 0) = fac n * 16 ^ n := by rw [show fac 0 = 1 from rfl, Nat.div_one, Nat.sub_zero]
  rw [h2] at h
  refine Nat.le_of_mul_le_mul_right (c := 16 ^ n) ?_ (Nat.pow_pos (by omega))
  calc _ = _ := by ac_rfl
    _ ≤ _ := h
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- The mean number of longest increasing subsequences is at most `8 ^ x`, if `n ≤ x ^ 2`. -/
theorem mean_le {n x : Nat} (h : n ≤ x * x) : ((perms n).map M).sum ≤ 8 ^ x * fac n := by
  have h1 := exp_bound n x
  have h2 : ((List.range (n + 1)).map fun k => ch n k * (fac n / fac k)).sum * fac n ≤
      ((List.range (n + 1)).map fun k => x ^ k * (fac n / fac k)).sum *
        ((List.range (n + 1)).map fun k => x ^ k * (fac n / fac k)).sum := by
    rw [← sum_mul]
    refine Nat.le_trans (sum_mono fun k hk => ?_) (sum_sq_le _ _)
    have hk := List.mem_range.1 hk
    have h3 := div_fac (show k ≤ n by omega)
    calc ch n k * (fac n / fac k) * fac n = ch n k * (fac n / fac k) * (fac n / fac k * fac k) := by rw [h3]
      _ = (ch n k * fac k) * ((fac n / fac k) * (fac n / fac k)) := by ac_rfl
      _ ≤ (x * x) ^ k * ((fac n / fac k) * (fac n / fac k)) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (ch_mul_fac n k) (Nat.pow_le_pow_left h k))
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  refine Nat.le_trans (sum_M_le n) ?_
  generalize ((List.range (n + 1)).map fun k => ch n k * (fac n / fac k)).sum = A at *
  generalize ((List.range (n + 1)).map fun k => x ^ k * (fac n / fac k)).sum = B at *
  have h3 : (16 ^ (16 * x) * 16 ^ (16 * x) : Nat) ≤ 8 ^ x * (15 ^ (16 * x) * 15 ^ (16 * x)) := by
    have h4 : 16 ^ 16 * 16 ^ 16 ≤ 8 * (15 ^ 16 * 15 ^ 16) := by decide
    have h5 := Nat.pow_le_pow_left h4 x
    rwa [Nat.mul_pow, Nat.mul_pow 8, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h5
  have h15 : 0 < 15 ^ (16 * x) := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right (c := fac n * (15 ^ (16 * x) * 15 ^ (16 * x))) ?_ (Nat.mul_pos (fac_pos n) (Nat.mul_pos h15 h15))
  generalize 15 ^ (16 * x) = t at *
  generalize 16 ^ (16 * x) = v at *
  generalize fac n = f at *
  calc A * (f * (t * t)) = (A * f) * (t * t) := by ac_rfl
    _ ≤ (B * B) * (t * t) := Nat.mul_le_mul_right _ h2
    _ = (B * t) * (B * t) := by ac_rfl
    _ ≤ (v * f) * (v * f) := Nat.mul_le_mul h1 h1
    _ = (v * v) * (f * f) := by ac_rfl
    _ ≤ (8 ^ x * (t * t)) * (f * f) := Nat.mul_le_mul_right _ h3
    _ = _ := by ac_rfl

/-! ## The main theorems -/

theorem fac_mono {m n : Nat} (h : m ≤ n) : fac m ≤ fac n := Nat.le_of_dvd (fac_pos n) (fac_dvd h)

theorem upper {n s : Nat} (h2 : n < (s + 1) * (s + 1)) : num (perms n) (fun p => 2 ^ (4 * s) < M p) * 2 ^ s ≤ 8 * fac n := by
  have h1 := mean_le (n := n) (x := s + 1) (by omega)
  have h3 : num (perms n) (fun p => 2 ^ (4 * s) < M p) * 2 ^ (4 * s) ≤ ((perms n).map M).sum := num_mul_le_sum fun p _ h => Nat.le_of_lt h
  have h4 : (2 ^ (4 * s) : Nat) = 2 ^ s * 8 ^ s := by rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  refine Nat.le_of_mul_le_mul_right (c := 8 ^ s) ?_ (Nat.pow_pos (by omega))
  rw [Nat.mul_assoc, ← h4]
  refine Nat.le_trans h3 (Nat.le_trans h1 (Nat.le_of_eq ?_))
  rw [Nat.pow_succ]; ac_rfl

/-- **Theorem.** There is a constant `C` such that all but a fraction `2 ^ (-s / C)` of the permutations of `n` numbers, where `s` is the
integer part of the square root of `n`, have at least `2 ^ (s / C)` and at most `2 ^ (4 s)` longest increasing subsequences. -/
theorem typical : ∃ C, 0 < C ∧ ∀ n s, s * s ≤ n → n < (s + 1) * (s + 1) →
    num (perms n) (fun p => ¬ (2 ^ (s / C) ≤ M p ∧ M p ≤ 2 ^ (4 * s))) * 2 ^ (s / C) ≤ (perms n).length := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 64 * (2 ^ 37 * (q * q * q * q) + 1) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Nat.pow_pos (by omega)
  have hc0 : 1024 ≤ c := by
    have : 0 < q * q * q * q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq0 hq0) hq0) hq0
    omega
  refine ⟨8 * c, by omega, fun n s h1 h2 => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, s / (8 * c) = r := ⟨_, rfl⟩
  rw [hr]
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; rw [Nat.pow_zero, Nat.mul_one]; exact num_le _ _
  have h3 : 8 * c * r ≤ s := by rw [← hr]; exact Nat.mul_div_le _ _
  have h4 : c * (8 * r) ≤ s := by rw [← Nat.mul_assoc, Nat.mul_comm c 8]; exact h3
  have h5 : c * (8 * r) = 64 * (2 ^ 37 * (q * q * q * q) * (8 * r) + 8 * r) := by rw [hc]; grind
  have h6 : c * 8 ≤ c * (8 * r) := Nat.mul_le_mul_left _ (by omega)
  have h7 := lower (r := 8 * r) hq h1 h2 (by omega) (by omega)
  have h8 := upper h2
  have h9 : 8 * r ≤ s := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) h4
  have hA : num (perms n) (fun p => ¬ (2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s))) ≤
      num (perms n) (fun p => M p < 2 ^ (8 * r)) + num (perms n) (fun p => 2 ^ (4 * s) < M p) := by
    refine Nat.le_trans (num_mono fun p _ h => ?_) (num_or _ _ _)
    have : 2 ^ r ≤ 2 ^ (8 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e1 : (2 ^ r * 16 : Nat) ≤ 2 ^ (8 * r) := by
    rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (2 ^ r * 16 : Nat) ≤ 2 ^ s := Nat.le_trans e1 (Nat.pow_le_pow_right (by omega) h9)
  have g1 := Nat.le_trans (Nat.mul_le_mul_left _ e1) h7
  have g2 := Nat.le_trans (Nat.mul_le_mul_left _ e2) h8
  rw [length_perms]
  rw [← Nat.mul_assoc] at g1 g2
  have g3 := Nat.mul_le_mul_right (2 ^ r) hA
  rw [Nat.add_mul] at g3
  omega

/-! ### Means -/

/-- The inequality between the arithmetic and the geometric mean. -/
theorem am_gm {ι : Type} (f : ι → Nat) : ∀ I : List ι, (I.map f).prod * I.length ^ I.length ≤ (I.map f).sum ^ I.length
  | [] => by simp
  | i :: I => by
    have ih := am_gm f I
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    generalize (I.map f).prod = P at *
    generalize (I.map f).sum = S at *
    generalize f i = x at *
    rcases Nat.eq_zero_or_pos I.length with h0 | h0
    · rw [h0] at ih ⊢
      have hP : P ≤ 1 := by simpa using ih
      have : x * P ≤ x * 1 := Nat.mul_le_mul_left _ hP
      simp only [Nat.zero_add, Nat.pow_one, Nat.mul_one] at this ⊢
      omega
    · generalize I.length = m at *
      have key : (m + 1) * ((m + 1) * S) ^ m * (m * x) ≤ (m * (x + S)) ^ (m + 1) := by
        have e : (m + 1) * (m * x) + (m + 1) * ((m + 1) * S) = (m + 1) * S + (m + 1) * (m * (x + S)) := by grind
        rcases Nat.le_total ((m + 1) * S) (m * (x + S)) with h | h
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
          rw [hd] at e ⊢
          have h1 := bernoulli ((m + 1) * S) d m
          rw [Nat.mul_add (m + 1) ((m + 1) * S) d] at e
          have h2 : (m + 1) * (m * x) = (m + 1) * S + (m + 1) * d := by omega
          generalize (m + 1) * S = A at *
          calc (m + 1) * A ^ m * (m * x) = ((m + 1) * (m * x)) * A ^ m := by ac_rfl
            _ = A ^ (m + 1) + (m + 1) * (d * A ^ m) := by rw [h2, Nat.pow_succ]; grind
            _ ≤ _ := h1
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
          have h1 := pow_add_le (m * (x + S)) d m
          rw [← hd] at h1
          have h2 : (m + 1) * (m * x) + (m + 1) * d = (m + 1) * S := by
            have h3 : (m + 1) * ((m + 1) * S) = (m + 1) * (m * (x + S)) + (m + 1) * d := by rw [← Nat.mul_add, ← hd]
            omega
          generalize (m + 1) * S = A at *
          have h4 : (m + 1) * A ^ m * (m * x) + (m + 1) * (d * A ^ m) = A ^ (m + 1) := by
            calc _ = ((m + 1) * (m * x) + (m + 1) * d) * A ^ m := by grind
              _ = _ := by rw [h2, Nat.pow_succ, Nat.mul_comm]
          omega
      refine Nat.le_of_mul_le_mul_right (c := m ^ m * m) ?_ (Nat.mul_pos (Nat.pow_pos h0) h0)
      calc x * P * (m + 1) ^ (m + 1) * (m ^ m * m) = (P * m ^ m) * ((m + 1) ^ (m + 1) * (m * x)) := by ac_rfl
        _ ≤ S ^ m * ((m + 1) ^ (m + 1) * (m * x)) := Nat.mul_le_mul_right _ ih
        _ = (m + 1) * ((m + 1) * S) ^ m * (m * x) := by rw [Nat.mul_pow, Nat.pow_succ]; ac_rfl
        _ ≤ (m * (x + S)) ^ (m + 1) := key
        _ = _ := by rw [Nat.mul_pow, Nat.pow_succ m, Nat.mul_comm]

/-- The decreasing order has at least two longest increasing subsequences. -/
theorem two_le {n : Nat} (h : 2 ≤ n) : ∃ p ∈ perms n, 2 ≤ M p := by
  refine ⟨(List.range n).reverse, mem_perms.2 (List.reverse_perm _), ?_⟩
  have hL : ([[0], [1]] : List (List Nat)).Nodup := by simp
  have h1 := num_inj (L := [[0], [1]]) (L' := subseqs (List.range n).reverse) (P := fun _ => True) (P' := IsLis (List.range n).reverse)
    hL id (fun a ha _ => ?_) fun _ _ _ _ _ _ he => he
  · rwa [num_all fun _ _ => trivial] at h1
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 2 ∧ a = [i] := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, List.mem_singleton.1 ha⟩
    refine ⟨mem_subseqs.2 (List.singleton_sublist.2 (List.mem_reverse.2 (List.mem_range.2 (by omega)))), by simp, fun b hb hb' => ?_⟩
    have h2 : b.Pairwise (fun x y => y < x) := (List.pairwise_reverse.2 List.pairwise_lt_range).sublist hb
    match b, hb', h2 with
    | [], _, _ => simp
    | [_], _, _ => simp
    | x :: y :: b, h3, h4 =>
      have h3 := (List.pairwise_cons.1 h3).1 y List.mem_cons_self
      have h4 := (List.pairwise_cons.1 h4).1 y List.mem_cons_self
      omega

/-- **Theorem.** The mean of the logarithm of the number of longest increasing subsequences and the logarithm of the mean number both
have the order of the square root of `n`. -/
theorem means : ∃ C, 0 < C ∧ ∀ n s, 2 ≤ n → s * s ≤ n → n < (s + 1) * (s + 1) →
    s * (perms n).length ≤ C * ((perms n).map fun p => (M p).log2).sum ∧
    ((perms n).map M).prod * (perms n).length ^ (perms n).length ≤ ((perms n).map M).sum ^ (perms n).length ∧
    ((perms n).map M).sum ≤ 8 ^ (s + 1) * (perms n).length := by
  obtain ⟨C, hC, h⟩ := typical
  refine ⟨4 * C + C * fac (C * C), by omega, fun n s hn h1 h2 => ⟨?_, am_gm M _, by rw [length_perms]; exact mean_le (by omega)⟩⟩
  have hlog : ∀ {k m : Nat}, 2 ^ k ≤ m → k ≤ m.log2 := fun {k m} h =>
    (Nat.le_log2 (by have : 0 < 2 ^ k := Nat.pow_pos (by omega); omega)).2 h
  rw [Nat.add_mul]
  rcases Nat.lt_or_ge s C with hs | hs
  · obtain ⟨p, hp, h3⟩ := two_le hn
    have h4 : 1 ≤ (M p).log2 := hlog (by omega)
    have h5 := le_sum (f := fun p => (M p).log2) hp
    have h6 : fac n ≤ fac (C * C) := fac_mono (by
      have : (s + 1) * (s + 1) ≤ C * C := Nat.mul_le_mul hs hs
      omega)
    have h7 : 1 ≤ ((perms n).map fun p => (M p).log2).sum := by omega
    rw [length_perms]
    calc s * fac n ≤ C * fac (C * C) * 1 := by rw [Nat.mul_one]; exact Nat.mul_le_mul (Nat.le_of_lt hs) h6
      _ ≤ C * fac (C * C) * ((perms n).map fun p => (M p).log2).sum := Nat.mul_le_mul_left _ h7
      _ ≤ _ := Nat.le_add_left _ _
  · have h3 := h n s h1 h2
    have h4 : 1 ≤ s / C := (Nat.le_div_iff_mul_le hC).2 (by omega)
    have h5 : s < C * (s / C + 1) := by
      have := Nat.lt_mul_div_succ s hC; exact this
    generalize s / C = r at *
    have h6 := num_not (perms n) (fun p => 2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s))
    have h7 : num (perms n) (fun p => 2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s)) * r ≤ ((perms n).map fun p => (M p).log2).sum :=
      num_mul_le_sum fun p _ h => hlog h.1
    have h8 : num (perms n) (fun p => ¬ (2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s))) * 2 ≤ (perms n).length :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by rw [show 2 = 2 ^ 1 from rfl]; exact Nat.pow_le_pow_right (by omega) h4)) h3
    generalize num (perms n) (fun p => ¬ (2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s))) = B at *
    generalize num (perms n) (fun p => 2 ^ r ≤ M p ∧ M p ≤ 2 ^ (4 * s)) = G at *
    generalize ((perms n).map fun p => (M p).log2).sum = S at *
    generalize (perms n).length = L at *
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    calc s * L ≤ (C * (2 * r)) * (2 * G) := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt h5) (Nat.mul_le_mul_left _ (by omega))) (by omega)
      _ = 4 * C * (G * r) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ h7

end Longest

#print axioms Longest.typical
#print axioms Longest.means
