/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

The number of words of a given length at a given edit distance (insertions, deletions and changes of single letters).
Lean 4.37.1 without other libraries. The last section has the statements of the paper.

`lev_least`            the recursion `lev` is the least number of edits
`number_two`           the exact number of words at distance two from every word
`greatest_two`         the greatest number for at least three letters, and the words that attain it
`greatest_two_binary`  the greatest number for two letters
`greatest_near`        bounds for the greatest number at every distance `p` for at least three letters, `greatest_near_binary` for two letters
`growth`               the leading term for a fixed distance `p` for at least three letters, `growth_binary` for two letters
`greatest_far`         the greatest number at distance `p` if `M³ (L - p) ≤ L`, and the words that attain it
`greatest_far_limit`   the greatest number is larger if `L < M (L - p) + 2`
-/
namespace Edit

section
section
variable {α : Type}

/-- Induction in the order of the recursion. -/
theorem two_lists {P : List α → List α → Prop} (h1 : ∀ v, P [] v) (h2 : ∀ u, P u [])
    (h3 : ∀ a u b v, P u v → P u (b :: v) → P (a :: u) v → P (a :: u) (b :: v)) : ∀ u v, P u v
  | [] => h1
  | a :: u => fun v => by
    induction v with
    | nil => exact h2 _
    | cons b v ih => exact h3 a u b v (two_lists h1 h2 h3 u v) (two_lists h1 h2 h3 u (b :: v)) ih

/-! ### One change and one insertion -/

/-- The words differ in exactly one place. -/
def Sub : List α → List α → Prop
  | a :: u, b :: v => (a = b ∧ Sub u v) ∨ (a ≠ b ∧ u = v)
  | _, _ => False

/-- The second word arises from the first one by inserting a letter. -/
def Ins : List α → List α → Prop
  | [], v => ∃ c, v = [c]
  | a :: u, b :: v => v = a :: u ∨ (a = b ∧ Ins u v)
  | _ :: _, [] => False

theorem ins_front (a : α) : ∀ u : List α, Ins u (a :: u)
  | [] => ⟨a, rfl⟩
  | _ :: _ => .inl rfl

theorem ins_nil : ∀ u : List α, ¬ Ins u []
  | [], ⟨_, h⟩ => by cases h
  | _ :: _, h => h

theorem ins_length : ∀ {u v : List α}, Ins u v → v.length = u.length + 1
  | [], _, ⟨_, h⟩ => by rw [h]; rfl
  | a :: u, b :: v, h => by
    rcases h with h | ⟨_, h⟩
    · rw [h]; rfl
    · rw [List.length_cons, ins_length h]; rfl
  | _ :: _, [], h => h.elim

theorem sub_length : ∀ {u v : List α}, Sub u v → v.length = u.length
  | a :: u, b :: v, h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [List.length_cons, sub_length h]; rfl
    · rw [h]; rfl
  | [], [], h => h.elim
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem sub_irrefl : ∀ u : List α, ¬ Sub u u
  | [], h => h.elim
  | _ :: u, h => by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact sub_irrefl u h
    · exact h rfl

end

variable {α : Type} [DecidableEq α]

/-! ### The distance -/

/-- The Levenshtein distance, by the usual recursion. -/
def lev : List α → List α → Nat
  | [], v => v.length
  | _ :: u, [] => u.length + 1
  | a :: u, b :: v => if a = b then lev u v else 1 + min (lev u v) (min (lev u (b :: v)) (lev (a :: u) v))
termination_by u v => u.length + v.length

theorem lev_nil (v : List α) : lev [] v = v.length := by rw [lev]
theorem lev_nil' : ∀ u : List α, lev u [] = u.length
  | [] => by rw [lev]
  | _ :: _ => by rw [lev]; rfl
theorem lev_same (a : α) (u v : List α) : lev (a :: u) (a :: v) = lev u v := by rw [lev, ite_eq_left rfl]
theorem lev_diff {a b : α} (h : a ≠ b) (u v : List α) :
    lev (a :: u) (b :: v) = 1 + min (lev u v) (min (lev u (b :: v)) (lev (a :: u) v)) := by rw [lev, ite_eq_right h]

theorem lev_comm : ∀ u v : List α, lev u v = lev v u :=
  two_lists (fun v => by rw [lev_nil, lev_nil']) (fun u => by rw [lev_nil, lev_nil']) (fun a u b v h1 h2 h3 => by
    by_cases h : a = b
    · subst h; rw [lev_same, lev_same, h1]
    · rw [lev_diff h, lev_diff (Ne.symm h), h1, h2, h3, Nat.min_comm (lev (b :: v) u)])

theorem lev_length : ∀ u v : List α, v.length ≤ u.length + lev u v :=
  two_lists (fun v => by rw [lev_nil, List.length_nil, Nat.zero_add]; exact Nat.le_refl _) (fun u => Nat.zero_le _) (fun a u b v h1 h2 h3 => by
    by_cases h : a = b
    · subst h; rw [lev_same]; simp only [List.length_cons]; omega
    · rw [lev_diff h]; simp only [List.length_cons] at *; omega)

theorem lev_length' (u v : List α) : u.length ≤ v.length + lev u v := by rw [lev_comm]; exact lev_length v u

theorem lev_zero : ∀ u v : List α, lev u v = 0 ↔ u = v :=
  two_lists (fun v => by rw [lev_nil, List.length_eq_zero_iff, eq_comm]) (fun u => by rw [lev_nil', List.length_eq_zero_iff])
    (fun a u b v h1 h2 h3 => by
      by_cases h : a = b
      · subst h; rw [lev_same, h1, List.cons.injEq, eq_self, true_and]
      · rw [lev_diff h]; simp [h])

theorem lev_one : ∀ u v : List α, u.length = v.length → (lev u v = 1 ↔ Sub u v)
  | [], [], _ => by rw [lev_nil]; exact ⟨fun h => (by cases h), fun h => h.elim⟩
  | a :: u, b :: v, h => by
    have hl : u.length = v.length := Nat.succ.inj h
    by_cases hab : a = b
    · subst hab
      rw [lev_same, lev_one u v hl]
      exact ⟨fun h => .inl ⟨rfl, h⟩, fun h => (h.resolve_right (fun h => h.1 rfl)).2⟩
    · rw [lev_diff hab]
      have h1 := lev_length u (b :: v)
      have h2 := lev_length' (a :: u) v
      simp only [List.length_cons] at h1 h2
      have h3 := lev_zero u v
      constructor
      · intro h4; exact .inr ⟨hab, h3.mp (by omega)⟩
      · intro h4
        have := h3.mpr (h4.resolve_left (fun h => hab h.1)).2
        omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem lev_ins : ∀ u v : List α, v.length = u.length + 1 → (lev u v = 1 ↔ Ins u v)
  | [], v, h => by
    rw [lev_nil]
    match v, h with
    | [c], _ => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
  | a :: u, [], h => by cases h
  | a :: u, b :: v, h => by
    have hl : v.length = u.length + 1 := Nat.succ.inj h
    by_cases hab : a = b
    · subst hab
      rw [lev_same, lev_ins u v hl]
      refine ⟨fun h => .inr ⟨rfl, h⟩, fun h => ?_⟩
      rcases h with h | h
      · rw [h]; exact ins_front a u
      · exact h.2
    · rw [lev_diff hab]
      have h1 := lev_length u v
      have h2 := lev_length u (b :: v)
      simp only [List.length_cons] at h2
      have h3 := lev_zero (a :: u) v
      constructor
      · intro h4; exact .inl (h3.mp (by omega)).symm
      · intro h4
        have := h3.mpr (h4.resolve_right (fun h => hab h.1)).symm
        omega

/-- The distance two for words of the same length with different first letters. -/
theorem lev_two {a b : α} (hab : a ≠ b) {u v : List α} (h : u.length = v.length) :
    lev (a :: u) (b :: v) = 2 ↔ u ≠ v ∧ (Sub u v ∨ Ins u (b :: v) ∨ Ins v (a :: u)) := by
  rw [lev_diff hab, ← lev_one u v h, ← lev_ins u (b :: v) (by rw [List.length_cons, h]), ← lev_ins v (a :: u) (by rw [List.length_cons, h]),
    lev_comm v (a :: u)]
  have h1 := lev_length u (b :: v)
  have h2 := lev_length' (a :: u) v
  simp only [List.length_cons] at h1 h2
  have h3 : u ≠ v ↔ lev u v ≠ 0 := not_congr (lev_zero u v).symm
  rw [h3]
  omega
end

open Classical

section
/-! ### The number of elements with a property -/

section
variable {A B : Type}

/-- There are exactly `k` elements with the property `P`. -/
def Card (P : A → Prop) (k : Nat) : Prop := ∃ X : List A, X.Nodup ∧ (∀ a, a ∈ X ↔ P a) ∧ X.length = k

theorem Card.unique {P : A → Prop} {k k' : Nat} (h : Card P k) (h' : Card P k') : k = k' := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  rw [← h3, ← h3']
  exact ((List.perm_ext_iff_of_nodup h1 h1').mpr (fun a => (h2 a).trans (h2' a).symm)).length_eq

theorem Card.congr {P Q : A → Prop} {k : Nat} (h : Card P k) (e : ∀ a, P a ↔ Q a) : Card Q k := by
  obtain ⟨X, h1, h2, h3⟩ := h
  exact ⟨X, h1, fun a => (h2 a).trans (e a), h3⟩

theorem card_none {P : A → Prop} (h : ∀ a, ¬ P a) : Card P 0 :=
  ⟨[], List.nodup_nil, fun a => ⟨fun h => (by cases h), fun h' => (h a h').elim⟩, rfl⟩

theorem card_one (a : A) : Card (fun x => x = a) 1 := ⟨[a], by simp, fun x => List.mem_singleton, rfl⟩

theorem Card.or {P Q : A → Prop} {n m : Nat} (h : Card P n) (h' : Card Q m) (hd : ∀ a, P a → ¬ Q a) : Card (fun a => P a ∨ Q a) (n + m) := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  refine ⟨X ++ X', List.nodup_append.mpr ⟨h1, h1', ?_⟩, fun a => ?_, by rw [List.length_append, h3, h3']⟩
  · intro a ha b hb e
    subst e
    exact hd a ((h2 a).mp ha) ((h2' a).mp hb)
  · rw [List.mem_append, h2, h2']

theorem Card.map {P : A → Prop} {n : Nat} (h : Card P n) (f : A → B) (hf : ∀ x y, f x = f y → x = y) : Card (fun b => ∃ a, P a ∧ f a = b) n := by
  obtain ⟨X, h1, h2, h3⟩ := h
  refine ⟨X.map f, List.pairwise_map.mpr (h1.imp (fun h e => h (hf _ _ e))), fun b => ?_, by rw [List.length_map, h3]⟩
  rw [List.mem_map]
  exact ⟨fun ⟨a, h, e⟩ => ⟨a, (h2 a).mp h, e⟩, fun ⟨a, h, e⟩ => ⟨a, (h2 a).mpr h, e⟩⟩

theorem Card.and {P : A → Prop} {n : Nat} (h : Card P n) (Q : A → Prop) : ∃ k, Card (fun a => P a ∧ Q a) k := by
  obtain ⟨X, h1, h2, h3⟩ := h
  exact ⟨_, X.filter (fun a => decide (Q a)), h1.filter _, fun a => by rw [List.mem_filter, h2, decide_eq_true_iff], rfl⟩

theorem Card.diff {P Q : A → Prop} {n k : Nat} (h : Card P n) (h' : Card Q k) (hQ : ∀ a, Q a → P a) :
    ∃ m, Card (fun a => P a ∧ ¬ Q a) m ∧ m + k = n := by
  obtain ⟨m, hm⟩ := h.and (fun a => ¬ Q a)
  refine ⟨m, hm, ((hm.or h' (fun a h h' => h.2 h')).congr (fun a => ?_)).unique h⟩
  by_cases hq : Q a
  · simp [hq, hQ a hq]
  · simp [hq]

/-- The same number of elements for each member of a list. -/
theorem card_pairs {P : B → Prop} {m : Nat} (h : Card P m) (f : A → B → B) (hf : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') :
    ∀ X : List A, X.Nodup → Card (fun y => ∃ a b, y = f a b ∧ a ∈ X ∧ P b) (X.length * m)
  | [], _ => by
    rw [List.length_nil, Nat.zero_mul]
    exact card_none (fun y ⟨_, _, _, h, _⟩ => by cases h)
  | a :: X, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have h3 := (h.map (f a) (fun x y e => (hf _ _ _ _ e).2)).or (card_pairs h f hf X h2) (by
      rintro y ⟨b, _, e⟩ ⟨a', b', e', h4, _⟩
      rw [← e] at e'
      exact h1 ((hf _ _ _ _ e').1 ▸ h4))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine h3.congr (fun y => ⟨?_, ?_⟩)
    · rintro (⟨b, h5, e⟩ | ⟨a', b, e, h5, h6⟩)
      · exact ⟨a, b, e.symm, .head _, h5⟩
      · exact ⟨a', b, e, .tail _ h5, h6⟩
    · rintro ⟨a', b, e, h5, h6⟩
      rcases List.mem_cons.mp h5 with h5 | h5
      · subst h5; exact .inl ⟨b, h6, e.symm⟩
      · exact .inr ⟨a', b, e, h5, h6⟩
end
end

section
/-! ### The question -/

/-- The words `y` of the same length as `x` at distance `p` from `x`. -/
def At {α : Type} [DecidableEq α] (p : Nat) (x y : List α) : Prop := x.length = y.length ∧ lev x y = p

/-- The greatest number of words at distance `p` from a word of length `L` is `n`. -/
def Greatest (α : Type) [DecidableEq α] (p L n : Nat) : Prop :=
  (∃ x : List α, x.length = L ∧ Card (At p x) n) ∧ ∀ (x : List α) (m : Nat), x.length = L → Card (At p x) m → m ≤ n
end

section
/-! ### Words -/

section
variable {α : Type} {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

/-- Words with the first letter `a`. -/
theorem card_same {Q : List α → Prop} {m : Nat} (h : Card Q m) (a : α) : Card (fun y => ∃ v, y = a :: v ∧ Q v) m :=
  (h.map (a :: ·) (fun _ _ e => (List.cons.inj e).2)).congr
    (fun _ => ⟨fun ⟨v, h, e⟩ => ⟨v, e.symm, h⟩, fun ⟨v, e, h⟩ => ⟨v, h, e.symm⟩⟩)

include hE hE' in
/-- Words with another first letter. -/
theorem card_other {Q : List α → Prop} {m : Nat} (h : Card Q m) (a : α) :
    Card (fun y => ∃ b v, y = b :: v ∧ b ≠ a ∧ Q v) ((E.length - 1) * m) := by
  have h1 := card_pairs h (fun (b : α) v => b :: v) (fun _ _ _ _ e => List.cons.inj e) (E.filter (fun b => decide (b ≠ a))) (hE.filter _)
  have h2 : (E.filter (fun b => decide (b ≠ a))).length = E.length - 1 := by
    obtain ⟨X, Y, e⟩ := List.append_of_mem (hE' a)
    rw [e] at hE ⊢
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hE
    have n4 := (List.nodup_cons.mp n2).1
    rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), List.filter_eq_self.mpr, List.filter_eq_self.mpr]
    · simp only [List.length_append, List.length_cons]; omega
    · intro b hb; exact decide_eq_true (fun e => n4 (e ▸ hb))
    · intro b hb; exact decide_eq_true (fun e => n3 b hb a (.head _) e)
  rw [h2] at h1
  refine h1.congr (fun y => ⟨?_, ?_⟩)
  · rintro ⟨b, v, e, h3, h4⟩; exact ⟨b, v, e, of_decide_eq_true (List.mem_filter.mp h3).2, h4⟩
  · rintro ⟨b, v, e, h3, h4⟩; exact ⟨b, v, e, List.mem_filter.mpr ⟨hE' b, decide_eq_true h3⟩, h4⟩

include hE hE' in
theorem card_sub : ∀ u : List α, Card (Sub u) (u.length * (E.length - 1))
  | [] => by rw [List.length_nil, Nat.zero_mul]; exact card_none (fun _ h => h.elim)
  | a :: u => by
    have h := (card_same (card_sub u) a).or (card_other hE hE' (card_one u) a) (by
      rintro y ⟨v, e, _⟩ ⟨b, w, e', h, _⟩
      rw [e] at e'; exact h (List.cons.inj e').1.symm)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_one] at h
    refine h.congr (fun y => ⟨?_, ?_⟩)
    · rintro (⟨v, rfl, h1⟩ | ⟨b, v, rfl, h1, h2⟩)
      · exact .inl ⟨rfl, h1⟩
      · exact .inr ⟨Ne.symm h1, h2.symm⟩
    · intro h
      match y, h with
      | b :: v, .inl ⟨h1, h2⟩ => exact .inl ⟨v, by rw [h1], h2⟩
      | b :: v, .inr ⟨h1, h2⟩ => exact .inr ⟨b, v, rfl, Ne.symm h1, h2.symm⟩

include hE hE' in
/-- The words that arise from `u` by an insertion, except for one with the new letter in front. -/
theorem card_ins : ∀ (u : List α) (c : α), Card (fun v => Ins u v ∧ v ≠ c :: u) ((u.length + 1) * (E.length - 1))
  | [], c => by
    have h := card_other hE hE' (card_one ([] : List α)) c
    rw [Nat.mul_one] at h
    rw [List.length_nil, Nat.zero_add, Nat.one_mul]
    refine h.congr (fun y => ⟨?_, ?_⟩)
    · rintro ⟨b, v, rfl, h, rfl⟩; exact ⟨⟨b, rfl⟩, fun e => h (List.cons.inj e).1⟩
    · rintro ⟨⟨b, rfl⟩, h⟩; exact ⟨b, [], rfl, fun e => h (by rw [e]), rfl⟩
  | a :: u, c => by
    have h := (card_other hE hE' (card_one (a :: u)) c).or (card_same (card_ins u a) a) (by
      rintro y ⟨b, v, e, _, e2⟩ ⟨w, e', _, h⟩
      rw [e] at e'; exact h ((List.cons.inj e').2 ▸ e2))
    rw [List.length_cons, Nat.add_mul _ 1, Nat.one_mul, Nat.add_comm]
    rw [Nat.mul_one] at h
    refine h.congr (fun y => ⟨?_, ?_⟩)
    · rintro (⟨b, v, rfl, h, rfl⟩ | ⟨v, rfl, h, h'⟩)
      · exact ⟨.inl rfl, fun e => h (List.cons.inj e).1⟩
      · exact ⟨.inr ⟨rfl, h⟩, fun e => h' (List.cons.inj e).2⟩
    · rintro ⟨h, h'⟩
      match y, h with
      | b :: v, .inl h => exact .inl ⟨b, v, rfl, fun e => h' (by rw [e, h]), h⟩
      | b :: v, .inr ⟨h1, h2⟩ =>
        by_cases h3 : v = a :: u
        · exact .inl ⟨b, v, rfl, fun e => h' (by rw [e, h3]), h3⟩
        · exact .inr ⟨v, by rw [h1], h2, h3⟩
end

section
variable {α : Type} [DecidableEq α]

/-- The number of positions at which the letter changes. -/
def ch : List α → Nat
  | a :: c :: w => (if a = c then 0 else 1) + ch (c :: w)
  | _ => 0

theorem ch_cons_same (a : α) (w : List α) : ch (a :: a :: w) = ch (a :: w) := by
  show (if a = a then 0 else 1) + _ = _; rw [ite_eq_left rfl, Nat.zero_add]
theorem ch_cons_other {a c : α} (h : a ≠ c) (w : List α) : ch (a :: c :: w) = ch (c :: w) + 1 := by
  show (if a = c then 0 else 1) + _ = _; rw [ite_eq_right h, Nat.add_comm]

/-- The words that arise from `a :: w` by the deletion of a letter, except for `w`. -/
theorem card_del : ∀ (w : List α) (a : α), Card (fun z => Ins z (a :: w) ∧ z ≠ w) (ch (a :: w))
  | [], a => card_none (fun z ⟨h1, h2⟩ => by
      match z, h1 with
      | [], _ => exact h2 rfl
      | _ :: z, .inl h => cases h
      | _ :: z, .inr ⟨_, h⟩ => exact ins_nil z h)
  | c :: w, a => by
    have ih := card_del w c
    have key : ∀ z, Ins z (a :: c :: w) ∧ z ≠ c :: w ↔ ∃ z', z = a :: z' ∧ Ins z' (c :: w) ∧ a :: z' ≠ c :: w := by
      intro z
      constructor
      · rintro ⟨h1, h2⟩
        match z, h1 with
        | [], ⟨_, h⟩ => cases h
        | e :: z, .inl h => exact absurd h.symm h2
        | e :: z, .inr ⟨h, h'⟩ => subst h; exact ⟨z, rfl, h', h2⟩
      · rintro ⟨z', rfl, h1, h2⟩; exact ⟨.inr ⟨rfl, h1⟩, h2⟩
    refine Card.congr ?_ (fun z => (key z).symm)
    by_cases h : a = c
    · subst h
      rw [ch_cons_same]
      refine (card_same ih a).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e, h1, h2⟩; exact ⟨v, e, h1, fun e => h2 (List.cons.inj e).2⟩
      · rintro ⟨v, e, h1, h2⟩; exact ⟨v, e, h1, fun e => h2 (by rw [e])⟩
    · rw [ch_cons_other h, Nat.add_comm]
      refine (card_same ((card_one w).or ih (fun z e h => h.2 e)) a).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e, h1 | h1⟩
        · exact ⟨v, e, by rw [h1]; exact ins_front c w, fun e => h (List.cons.inj e).1⟩
        · exact ⟨v, e, h1.1, fun e => h (List.cons.inj e).1⟩
      · rintro ⟨v, e, h1, _⟩
        by_cases h2 : v = w
        · exact ⟨v, e, .inl h2⟩
        · exact ⟨v, e, .inr ⟨h1, h2⟩⟩

/-- Words that differ from `u` in at least two places and arise from `a :: u` by a deletion. -/
theorem card_left : ∀ (u : List α) (a : α), Card (fun v => Ins v (a :: u) ∧ v ≠ u ∧ ¬ Sub u v) (ch (a :: u) - 1)
  | [], a => card_none (fun v ⟨h1, h2, _⟩ => h2 (List.length_eq_zero_iff.mp (Nat.succ.inj (ins_length h1)).symm))
  | c :: w, a => by
    have key : ∀ v, Ins v (a :: c :: w) ∧ v ≠ c :: w ∧ ¬ Sub (c :: w) v ↔
        ∃ z, v = a :: z ∧ Ins z (c :: w) ∧ a :: z ≠ c :: w ∧ ¬ Sub (c :: w) (a :: z) := by
      intro v
      constructor
      · rintro ⟨h1, h2, h3⟩
        match v, h1 with
        | [], ⟨_, h⟩ => cases h
        | e :: z, .inl h => exact absurd h.symm h2
        | e :: z, .inr ⟨h, h'⟩ => subst h; exact ⟨z, rfl, h', h2, h3⟩
      · rintro ⟨z, rfl, h1, h2, h3⟩; exact ⟨.inr ⟨rfl, h1⟩, h2, h3⟩
    refine Card.congr ?_ (fun z => (key z).symm)
    by_cases h : a = c
    · subst h
      rw [ch_cons_same]
      refine (card_same (card_left w a) a).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e, h1, h2, h3⟩
        exact ⟨v, e, h1, fun e => h2 (List.cons.inj e).2, fun h => h.elim (fun h => h3 h.2) (fun h => h.1 rfl)⟩
      · rintro ⟨v, e, h1, h2, h3⟩; exact ⟨v, e, h1, fun e => h2 (by rw [e]), fun h => h3 (.inl ⟨rfl, h⟩)⟩
    · rw [ch_cons_other h, Nat.add_sub_cancel]
      refine (card_same (card_del w c) a).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e, h1, h2⟩
        exact ⟨v, e, h1, fun e => h (List.cons.inj e).1, fun h' => h'.elim (fun h' => h h'.1.symm) (fun h' => h2 h'.2.symm)⟩
      · rintro ⟨v, e, h1, h2, h3⟩; exact ⟨v, e, h1, fun e => h3 (.inr ⟨Ne.symm h, e.symm⟩)⟩

/-- The number of letters after the first position at which the letter changes. -/
def after : List α → Nat
  | a :: c :: w => if a = c then after (c :: w) else w.length + 1
  | _ => 0

/-- Words that differ from `c :: w` in at least two places and arise from `w` by an insertion. -/
theorem card_right {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) : ∀ (w : List α) (c : α),
    Card (fun v => Ins w v ∧ v ≠ c :: w ∧ ¬ Sub (c :: w) v) (after (c :: w) * (E.length - 1))
  | [], c => by
    show Card _ (0 * _)
    rw [Nat.zero_mul]
    refine card_none (fun v ⟨⟨e, h1⟩, h2, h3⟩ => ?_)
    subst h1
    by_cases h : c = e
    · exact h2 (by rw [h])
    · exact h3 (.inr ⟨h, rfl⟩)
  | e :: w, c => by
    have key : ∀ v, Ins (e :: w) v ∧ v ≠ c :: e :: w ∧ ¬ Sub (c :: e :: w) v ↔
        ∃ z, v = e :: z ∧ Ins w z ∧ e :: z ≠ c :: e :: w ∧ ¬ Sub (c :: e :: w) (e :: z) := by
      intro v
      constructor
      · rintro ⟨h1, h2, h3⟩
        match v, h1 with
        | d :: z, .inl h =>
          subst h
          by_cases h : c = d
          · exact absurd (by rw [h]) h2
          · exact absurd (.inr ⟨h, rfl⟩) h3
        | d :: z, .inr ⟨h, h'⟩ => subst h; exact ⟨z, rfl, h', h2, h3⟩
      · rintro ⟨z, rfl, h1, h2, h3⟩; exact ⟨.inr ⟨rfl, h1⟩, h2, h3⟩
    refine Card.congr ?_ (fun z => (key z).symm)
    show Card _ ((if c = e then after (e :: w) else w.length + 1) * _)
    by_cases h : c = e
    · subst h
      rw [ite_eq_left rfl]
      refine (card_same (card_right hE hE' w c) c).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e, h1, h2, h3⟩
        exact ⟨v, e, h1, fun e => h2 (List.cons.inj e).2, fun h => h.elim (fun h => h3 h.2) (fun h => h.1 rfl)⟩
      · rintro ⟨v, e, h1, h2, h3⟩; exact ⟨v, e, h1, fun e => h2 (by rw [e]), fun h => h3 (.inl ⟨rfl, h⟩)⟩
    · rw [ite_eq_right h]
      refine (card_same (card_ins hE hE' w e) e).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, e', h1, h2⟩
        exact ⟨v, e', h1, fun e => h (List.cons.inj e).1.symm, fun h' => h'.elim (fun h' => h h'.1) (fun h' => h2 h'.2.symm)⟩
      · rintro ⟨v, e', h1, h2, h3⟩; exact ⟨v, e', h1, fun e => h3 (.inr ⟨h, e.symm⟩)⟩

/-- The length of the longest beginning of the word that has the form `a c a c …`. -/
def alt : α → α → List α → Nat
  | a, c, e :: w => if e = a then alt c a w + 1 else 0
  | _, _, [] => 0

/-- Words that arise in both ways. -/
theorem card_both : ∀ (w : List α) {a c : α}, a ≠ c → Card (fun z => Ins z (c :: w) ∧ z ≠ w ∧ Ins w (a :: z)) (alt a c w)
  | [], a, c, _ => card_none (fun z ⟨_, h2, ⟨_, h3⟩⟩ => h2 (List.cons.inj h3).2)
  | e :: w, a, c, h => by
    show Card _ (if e = a then alt c a w + 1 else 0)
    by_cases he : e = a
    · subst he
      rw [ite_eq_left rfl, Nat.add_comm]
      refine (card_same ((card_one w).or (card_both w (Ne.symm h)) (fun z e h => h.2.1 e)) c).congr (fun z => ⟨?_, ?_⟩)
      · rintro ⟨v, rfl, h1 | ⟨h1, h2, h3⟩⟩
        · subst h1; exact ⟨.inr ⟨rfl, ins_front e v⟩, fun e => h (List.cons.inj e).1.symm, .inr ⟨rfl, ins_front c v⟩⟩
        · exact ⟨.inr ⟨rfl, h1⟩, fun e => h (List.cons.inj e).1.symm, .inr ⟨rfl, h3⟩⟩
      · rintro ⟨h1, h2, h3⟩
        match z, h1 with
        | [], ⟨_, h1⟩ => cases h1
        | d :: z, .inl h1 => exact absurd h1.symm h2
        | d :: z, .inr ⟨h1, h1'⟩ =>
          subst h1
          refine ⟨z, rfl, ?_⟩
          by_cases hz : z = w
          · exact .inl hz
          · refine .inr ⟨h1', hz, (h3.resolve_left h2).2⟩
    · rw [ite_eq_right he]
      exact card_none (fun z ⟨_, h2, h3⟩ => h3.elim h2 (fun h3 => he h3.1))
end
end

section
variable {α : Type} [DecidableEq α]

/-! ### The number of words at distance two -/

/-- The letters after the second change if the word begins with a change. -/
def jump : List α → Nat
  | a :: c :: w => if a = c then 0 else after (c :: w)
  | _ => 0

/-- The number of `j ≥ 3` such that the first `j` letters alternate between two letters. -/
def cross : List α → Nat
  | a :: c :: w => if a = c then 0 else alt a c w
  | _ => 0

/-- The words from the insertions that are not counted before. -/
theorem card_third {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (a : α) : ∀ u : List α,
    ∃ n, Card (fun y => ∃ c w v, u = c :: w ∧ a ≠ c ∧ y = c :: v ∧ (Ins w v ∧ v ≠ u ∧ ¬ Sub u v) ∧ ¬ Ins v (a :: u)) n ∧
      n + cross (a :: u) = jump (a :: u) * (E.length - 1)
  | [] => ⟨0, card_none (fun _ ⟨_, _, _, h, _⟩ => by cases h), (Nat.zero_mul _).symm⟩
  | c :: w => by
    by_cases h : a = c
    · refine ⟨0, card_none (fun _ ⟨c', w', _, e, h', _⟩ => h' (h.trans (List.cons.inj e).1)), ?_⟩
      show 0 + (if a = c then 0 else _) = (if a = c then 0 else _) * _
      rw [ite_eq_left h, ite_eq_left h, Nat.zero_mul]
    · obtain ⟨n, h1, h2⟩ := (card_right hE hE' w c).diff (card_same (card_both w h) a) (by
        rintro v ⟨z, rfl, h1, h2, h3⟩
        exact ⟨h3, fun e => h (List.cons.inj e).1, fun h' => h'.elim (fun h' => h h'.1.symm) (fun h' => h2 h'.2.symm)⟩)
      refine ⟨n, (card_same h1 c).congr (fun y => ⟨?_, ?_⟩), ?_⟩
      · rintro ⟨v, e, h3, h4⟩
        refine ⟨c, w, v, rfl, h, e, h3, fun h5 => h4 ?_⟩
        match v, h5 with
        | [], ⟨_, h5⟩ => cases h5
        | d :: z, .inl h5 => exact absurd h5.symm h3.2.1
        | d :: z, .inr ⟨h5, h6⟩ =>
          subst h5
          exact ⟨z, rfl, h6, fun e => h3.2.2 (.inr ⟨Ne.symm h, e.symm⟩), h3.1⟩
      · rintro ⟨c', w', v, e, h1, h2, h3, h4⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        refine ⟨v, h2, h3, ?_⟩
        rintro ⟨z, rfl, h5, _⟩
        exact h4 (.inr ⟨rfl, h5⟩)
      · show n + (if a = c then 0 else alt a c w) = (if a = c then 0 else after (c :: w)) * _
        rw [ite_eq_right h, ite_eq_right h, h2]

/-- One letter more in front. -/
theorem card_step {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (a : α) (u : List α) {n : Nat}
    (h : Card (fun v => u.length = v.length ∧ lev u v = 2) n) :
    ∃ k, Card (fun y => (a :: u).length = y.length ∧ lev (a :: u) y = 2) k ∧
      k + cross (a :: u) = n + u.length * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * (ch (a :: u) - 1) + jump (a :: u) * (E.length - 1) := by
  obtain ⟨n', h4, e4⟩ := card_third hE hE' a u
  have h1 := card_same h a
  have h2 := card_other hE hE' (card_sub hE hE' u) a
  have h3 := card_other hE hE' (card_left u a) a
  have d1 : ∀ y, (∃ v, y = a :: v ∧ (u.length = v.length ∧ lev u v = 2)) → ¬ ((∃ b v, y = b :: v ∧ b ≠ a ∧ Sub u v) ∨
      (∃ b v, y = b :: v ∧ b ≠ a ∧ (Ins v (a :: u) ∧ v ≠ u ∧ ¬ Sub u v)) ∨
      ∃ c w v, u = c :: w ∧ a ≠ c ∧ y = c :: v ∧ (Ins w v ∧ v ≠ u ∧ ¬ Sub u v) ∧ ¬ Ins v (a :: u)) := by
    rintro y ⟨v, rfl, _⟩ (⟨b, w, e, h, _⟩ | ⟨b, w, e, h, _⟩ | ⟨c, w, v, _, h, e, _⟩)
    · exact h (List.cons.inj e).1.symm
    · exact h (List.cons.inj e).1.symm
    · exact h (List.cons.inj e).1
  have d2 : ∀ y, (∃ b v, y = b :: v ∧ b ≠ a ∧ Sub u v) → ¬ ((∃ b v, y = b :: v ∧ b ≠ a ∧ (Ins v (a :: u) ∧ v ≠ u ∧ ¬ Sub u v)) ∨
      ∃ c w v, u = c :: w ∧ a ≠ c ∧ y = c :: v ∧ (Ins w v ∧ v ≠ u ∧ ¬ Sub u v) ∧ ¬ Ins v (a :: u)) := by
    rintro y ⟨b, v, rfl, _, h⟩ (⟨b', w, e, _, _, _, h'⟩ | ⟨c, w, v', _, _, e, ⟨_, _, h'⟩, _⟩)
    · exact h' ((List.cons.inj e).2 ▸ h)
    · exact h' ((List.cons.inj e).2 ▸ h)
  have d3 : ∀ y, (∃ b v, y = b :: v ∧ b ≠ a ∧ (Ins v (a :: u) ∧ v ≠ u ∧ ¬ Sub u v)) →
      ¬ ∃ c w v, u = c :: w ∧ a ≠ c ∧ y = c :: v ∧ (Ins w v ∧ v ≠ u ∧ ¬ Sub u v) ∧ ¬ Ins v (a :: u) := by
    rintro y ⟨b, v, rfl, _, h, _⟩ ⟨c, w, v', _, _, e, _, h'⟩
    exact h' ((List.cons.inj e).2 ▸ h)
  refine ⟨_, (h1.or (h2.or (h3.or h4 d3) d2) d1).congr (fun y => ⟨?_, ?_⟩), ?_⟩
  · rintro (⟨v, rfl, e, h⟩ | ⟨b, v, rfl, hb, h⟩ | ⟨b, v, rfl, hb, h, hu, hs⟩ | ⟨c, w, v, rfl, hb, rfl, ⟨h, hu, hs⟩, hi⟩)
    · exact ⟨congrArg (· + 1) e, by rw [lev_same, h]⟩
    · have e : u.length = v.length := (sub_length h).symm
      exact ⟨congrArg (· + 1) e, (lev_two (Ne.symm hb) e).mpr ⟨fun e => sub_irrefl u (by rw [← e] at h; exact h), .inl h⟩⟩
    · have e : u.length = v.length := Nat.succ.inj (ins_length h)
      exact ⟨congrArg (· + 1) e, (lev_two (Ne.symm hb) e).mpr ⟨Ne.symm hu, .inr (.inr h)⟩⟩
    · have e : (c :: w).length = v.length := (ins_length h).symm
      exact ⟨congrArg (· + 1) e, (lev_two hb e).mpr ⟨Ne.symm hu, .inr (.inl (.inr ⟨rfl, h⟩))⟩⟩
  · rintro ⟨e, h⟩
    match y, e, h with
    | b :: v, e0, h =>
      have e : u.length = v.length := Nat.succ.inj e0
      by_cases hb : a = b
      · subst hb; rw [lev_same] at h; exact .inl ⟨v, rfl, e, h⟩
      · obtain ⟨hu, h⟩ := (lev_two hb e).mp h
        by_cases hs : Sub u v
        · exact .inr (.inl ⟨b, v, rfl, Ne.symm hb, hs⟩)
        · by_cases hi : Ins v (a :: u)
          · exact .inr (.inr (.inl ⟨b, v, rfl, Ne.symm hb, hi, Ne.symm hu, hs⟩))
          · have h := (h.resolve_left hs).resolve_right hi
            match u, h, hu, hs, hi with
            | [], ⟨_, h⟩, hu, _, _ => exact absurd (List.cons.inj h).2.symm hu
            | c :: w, .inl h, hu, _, _ => exact absurd h.symm hu
            | c :: w, .inr ⟨h, h'⟩, hu, hs, hi =>
              subst h
              exact .inr (.inr (.inr ⟨c, w, v, rfl, hb, rfl, ⟨h', Ne.symm hu, hs⟩, hi⟩))
  · rw [Nat.mul_left_comm (E.length - 1) u.length]
    omega

/-- The numbers `0`, `0`, `1`, `3`, `6`, … -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_eq : ∀ n, 2 * tri n = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show 2 * (tri (n + 1) + (n + 1)) = (n + 2) * (n + 1)
    have h : 2 * tri (n + 1) = (n + 1) * n := tri_eq (n + 1)
    rw [Nat.mul_add, h, Nat.mul_comm 2, ← Nat.mul_add, Nat.mul_comm]

/-- The number of pairs of positions between which a part of the word can be shifted to the left or to the right. -/
def shifts : List α → Nat
  | a :: u => shifts u + (ch (a :: u) - 1) + jump (a :: u)
  | [] => 0

/-- The number of pairs `i`, `j` with `i + 2 ≤ j` such that the letters from `i` to `j` alternate between two letters. -/
def pairs : List α → Nat
  | a :: u => pairs u + cross (a :: u)
  | [] => 0

/-- The exact number for every word. -/
theorem card_two {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) : ∀ x : List α,
    ∃ n, Card (fun y => x.length = y.length ∧ lev x y = 2) n ∧
      n + pairs x = tri x.length * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * shifts x
  | [] => by
    refine ⟨0, card_none (fun y ⟨h1, h2⟩ => ?_), ?_⟩
    · rw [lev_nil, ← h1] at h2; cases h2
    · show 0 = 0 * _ + _ * 0
      rw [Nat.zero_mul, Nat.mul_zero]
  | a :: u => by
    obtain ⟨n, h1, h2⟩ := card_two hE hE' u
    obtain ⟨k, h3, h4⟩ := card_step hE hE' a u h1
    refine ⟨k, h3, ?_⟩
    show k + (pairs u + cross (a :: u)) = (tri u.length + u.length) * _ + _ * (shifts u + (ch (a :: u) - 1) + jump (a :: u))
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm _ (jump (a :: u))]
    omega

/-! ### The greatest number for at least three letters -/

theorem ch_le : ∀ (u : List α) (a : α), ch (a :: u) ≤ u.length
  | [], _ => Nat.le_refl _
  | c :: w, a => by
    have := ch_le w c
    by_cases h : a = c
    · subst h; rw [ch_cons_same, List.length_cons]; omega
    · rw [ch_cons_other h, List.length_cons]; omega

theorem after_le : ∀ (w : List α) (c : α), after (c :: w) ≤ w.length
  | [], _ => Nat.le_refl _
  | e :: w, c => by
    have := after_le w e
    show (if c = e then _ else _) ≤ _
    rw [List.length_cons]; split <;> omega

theorem jump_le (a : α) : ∀ u : List α, jump (a :: u) ≤ u.length - 1
  | [] => Nat.le_refl _
  | c :: w => by
    have := after_le w c
    show (if a = c then _ else _) ≤ _
    rw [List.length_cons]; split <;> omega

theorem shifts_le : ∀ x : List α, shifts x ≤ 2 * tri (x.length - 1)
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | a :: c :: w => by
    have h1 := shifts_le (c :: w)
    have h2 := ch_le (c :: w) a
    have h3 := jump_le a (c :: w)
    show shifts (c :: w) + _ + _ ≤ 2 * (tri w.length + w.length)
    simp only [List.length_cons, Nat.add_sub_cancel] at h1 h2 h3
    omega

/-- Any three consecutive letters are different. -/
def Varied (x : List α) : Prop := ∀ u a b c v, x = u ++ a :: b :: c :: v → a ≠ b ∧ a ≠ c ∧ b ≠ c

omit [DecidableEq α] in
theorem Varied.tail {a : α} {x : List α} (h : Varied (a :: x)) : Varied x :=
  fun u b c d v e => h (a :: u) b c d v (by rw [e]; rfl)

/-- For varied words the shifts are as many as possible, and no part alternates. -/
theorem Varied.values : ∀ {w : List α} {a b c : α}, Varied (a :: b :: c :: w) → ch (a :: b :: c :: w) = w.length + 2 ∧
    after (a :: b :: c :: w) = w.length + 2 ∧ shifts (a :: b :: c :: w) = 2 * tri (w.length + 2) ∧ pairs (a :: b :: c :: w) = 0 := by
  intro w
  induction w with
  | nil =>
    intro a b c h
    obtain ⟨h1, h2, h3⟩ := h [] a b c [] rfl
    simp [ch, after, shifts, pairs, jump, cross, alt, tri, h1, h3, Ne.symm h2]
  | cons d w ih =>
    intro a b c h
    obtain ⟨h1, h2, h3⟩ := h [] a b c _ rfl
    obtain ⟨i1, i2, i3, i4⟩ := ih h.tail
    have e1 : ch (a :: b :: c :: d :: w) = w.length + 3 := by rw [ch_cons_other h1, i1]
    have e2 : after (a :: b :: c :: d :: w) = w.length + 3 := by
      show (if a = b then _ else _) = _; rw [ite_eq_right h1]; rfl
    refine ⟨e1, e2, ?_, ?_⟩
    · show shifts (b :: c :: d :: w) + (ch (a :: b :: c :: d :: w) - 1) + (if a = b then 0 else after (b :: c :: d :: w)) = 2 * (tri (w.length + 2) + (w.length + 2))
      rw [ite_eq_right h1, e1, i2, i3]; omega
    · show pairs (b :: c :: d :: w) + (if a = b then 0 else (if c = a then _ else 0)) = 0
      rw [i4, ite_eq_right h1, ite_eq_right (Ne.symm h2)]

/-- If the shifts are as many as possible, then neighbouring letters are different. -/
theorem shifts_max {a b : α} {w : List α} (h : shifts (a :: b :: w) = 2 * tri (w.length + 1)) (hw : w ≠ []) : ch (a :: b :: w) = w.length + 1 := by
  have h1 := shifts_le (b :: w)
  have h2 := ch_le (b :: w) a
  have h3 := jump_le a (b :: w)
  have h4 : shifts (b :: w) + (ch (a :: b :: w) - 1) + jump (a :: b :: w) = 2 * (tri w.length + w.length) := h
  have h5 := List.length_pos_iff.mpr hw
  simp only [List.length_cons, Nat.add_sub_cancel] at h1 h2 h3
  omega

theorem ch_max : ∀ {u : List α} {a b : α} {v : List α}, ch (u ++ a :: b :: v) + 1 = (u ++ a :: b :: v).length → a ≠ b
  | [], a, b, v, h, e => by
    subst e
    have := ch_le v a
    rw [List.nil_append, ch_cons_same] at h
    simp only [List.length_cons] at h
    omega
  | [c], a, b, v, h, e => by
    have h1 := ch_le (b :: v) a
    have h2 : ch (c :: a :: b :: v) ≤ ch (a :: b :: v) + 1 := by
      show (if c = a then 0 else 1) + _ ≤ _; split <;> omega
    refine ch_max (u := []) (a := a) (b := b) (v := v) ?_ e
    simp only [List.nil_append, List.cons_append, List.length_cons] at h h1 ⊢
    omega
  | c :: d :: u, a, b, v, h, e => by
    have h1 := ch_le (u ++ a :: b :: v) d
    have h2 : ch (c :: d :: (u ++ a :: b :: v)) ≤ ch (d :: (u ++ a :: b :: v)) + 1 := by
      show (if c = d then 0 else 1) + _ ≤ _; split <;> omega
    refine ch_max (u := d :: u) (a := a) (b := b) (v := v) ?_ e
    simp only [List.cons_append, List.length_cons] at h h1 ⊢
    omega

theorem pairs_zero : ∀ {u : List α} {a b c : α} {v : List α}, pairs (u ++ a :: b :: c :: v) = 0 → a ≠ b → a ≠ c
  | [], a, b, c, v, h, h1, e => by
    have : pairs (b :: c :: v) + (if a = b then 0 else (if c = a then alt b a v + 1 else 0)) = 0 := h
    rw [ite_eq_right h1, ite_eq_left e.symm] at this
    omega
  | d :: u, a, b, c, v, h, h1, e => by
    have : pairs (u ++ a :: b :: c :: v) + _ = 0 := h
    exact pairs_zero (u := u) (v := v) (by omega) h1 e

/-- The bound for all words, and the words for which it is attained. -/
theorem bound {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (hM : 2 ≤ E.length) {x : List α} {n : Nat}
    (h : Card (fun y => x.length = y.length ∧ lev x y = 2) n) :
    n ≤ tri x.length * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * (2 * tri (x.length - 1)) ∧
      (n = tri x.length * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * (2 * tri (x.length - 1)) ↔ Varied x) := by
  obtain ⟨n', h1, h2⟩ := card_two hE hE' x
  cases h.unique h1
  have h3 := shifts_le x
  have h4 := Nat.mul_le_mul_left (E.length - 1) h3
  refine ⟨by omega, ?_, ?_⟩
  · intro h5 u a b c v e
    subst e
    have h6 : (E.length - 1) * shifts (u ++ a :: b :: c :: v) = (E.length - 1) * (2 * tri ((u ++ a :: b :: c :: v).length - 1)) := by omega
    have h7 := Nat.eq_of_mul_eq_mul_left (by omega) h6
    have h8 : pairs (u ++ a :: b :: c :: v) = 0 := by omega
    have h9 : ch (u ++ a :: b :: c :: v) + 1 = (u ++ a :: b :: c :: v).length := by
      match u, h7 with
      | [], h7 => exact congrArg (· + 1) (shifts_max (w := c :: v) h7 (by simp))
      | [d], h7 => exact congrArg (· + 1) (shifts_max (w := b :: c :: v) h7 (by simp))
      | d :: d' :: u, h7 => exact congrArg (· + 1) (shifts_max (w := u ++ a :: b :: c :: v) h7 (by simp))
    have h10 := ch_max h9
    refine ⟨h10, pairs_zero h8 h10, ?_⟩
    have e : u ++ a :: b :: c :: v = (u ++ [a]) ++ b :: c :: v := by simp
    exact ch_max (e ▸ h9)
  · intro hx
    match x, hx, h2 with
    | [], _, h2 => simpa [pairs, shifts, tri] using h2
    | [_], _, h2 => simpa [pairs, shifts, tri, cross, jump, ch] using h2
    | [a, b], _, h2 =>
      have h : ch [a, b] ≤ 1 := ch_le [b] a
      have h' : ch [a, b] - 1 = 0 := by omega
      simpa [pairs, shifts, tri, cross, jump, h', after, alt, show ch [b] = 0 from rfl] using h2
    | a :: b :: c :: w, hx, h2 =>
      obtain ⟨_, _, h5, h6⟩ := hx.values
      rw [h5, h6] at h2
      exact h2

/-- The word `a b c a b c …` of length `n`. -/
def cycle (a b c : α) : Nat → List α
  | 0 => []
  | n + 1 => a :: cycle b c a n

omit [DecidableEq α] in
theorem cycle_length : ∀ n (a b c : α), (cycle a b c n).length = n
  | 0, _, _, _ => rfl
  | n + 1, a, b, c => by show (cycle b c a n).length + 1 = _; rw [cycle_length n]

omit [DecidableEq α] in
theorem cycle_varied : ∀ n {a b c : α}, a ≠ b → a ≠ c → b ≠ c → Varied (cycle a b c n)
  | 0, _, _, _, _, _, _, u, _, _, _, _, e => by cases u <;> cases e
  | n + 1, a, b, c, h1, h2, h3, u, x, y, z, v, e => by
    cases u with
    | cons d u => exact cycle_varied n h3 (Ne.symm h1) (Ne.symm h2) u x y z v (List.cons.inj e).2
    | nil =>
      match n, e with
      | n + 2, e =>
        obtain ⟨e1, e⟩ := List.cons.inj e
        obtain ⟨e2, e⟩ := List.cons.inj e
        obtain ⟨e3, _⟩ := List.cons.inj e
        rw [← e1, ← e2, ← e3]
        exact ⟨h1, h2, h3⟩
end

section
variable {α : Type} [DecidableEq α]

/-! ### The exact number in closed form -/

/-- The length of the first run, the longest beginning with equal letters. -/
def run : List α → Nat
  | a :: c :: w => if a = c then run (c :: w) + 1 else 1
  | [_] => 1
  | [] => 0

theorem run_same (a : α) (w : List α) : run (a :: a :: w) = run (a :: w) + 1 := by rw [run, ite_eq_left rfl]
theorem run_other {a c : α} (h : a ≠ c) (w : List α) : run (a :: c :: w) = 1 := by rw [run, ite_eq_right h]
theorem run_one (a : α) : run [a] = 1 := by rw [run]

theorem run_pos : ∀ (u : List α) (a : α), 1 ≤ run (a :: u)
  | [], a => by rw [run_one]; exact Nat.le_refl _
  | c :: w, a => by
    by_cases h : a = c
    · subst h; rw [run_same]; omega
    · rw [run_other h]; exact Nat.le_refl _

theorem after_run : ∀ (w : List α) (c : α), after (c :: w) + run (c :: w) = w.length + 1
  | [], c => by rw [run_one]; rfl
  | e :: w, c => by
    have := after_run w e
    by_cases h : c = e
    · subst h
      have h1 : after (c :: c :: w) = after (c :: w) := by show (if c = c then _ else _) = _; rw [ite_eq_left rfl]
      rw [h1, run_same, List.length_cons]; omega
    · have h1 : after (c :: e :: w) = w.length + 1 := by show (if c = e then _ else _) = _; rw [ite_eq_right h]
      rw [h1, run_other h, List.length_cons]

/-- The last run becomes longer only for words with one letter. -/
theorem run_append : ∀ (v : List α) (a : α), (ch (v ++ [a]) = 0 → run (v ++ [a]) = v.length + 1) ∧ (ch (v ++ [a]) ≠ 0 → run (v ++ [a]) = run v)
  | [], a => ⟨fun _ => run_one a, fun h => absurd rfl h⟩
  | [e], a => by
    show (ch [e, a] = 0 → run [e, a] = 2) ∧ (ch [e, a] ≠ 0 → run [e, a] = run [e])
    by_cases h : e = a
    · subst h
      have : ch [e, e] = 0 := ch_cons_same e []
      rw [run_same, run_one]; exact ⟨fun _ => rfl, fun h => absurd this h⟩
    · have : ch [e, a] = 1 := ch_cons_other h []
      rw [run_other h, run_one, this]; exact ⟨fun h => (by cases h), fun _ => rfl⟩
  | e :: d :: v, a => by
    obtain ⟨h1, h2⟩ := run_append (d :: v) a
    simp only [List.cons_append] at h1 h2 ⊢
    by_cases h : e = d
    · subst h
      rw [ch_cons_same, run_same, run_same]
      exact ⟨fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]⟩
    · rw [ch_cons_other h, run_other h, run_other h]
      exact ⟨fun h => (by cases h), fun _ => rfl⟩

theorem ch_append : ∀ (v : List α) (a b : α), ch (v ++ [a, b]) = ch (v ++ [a]) + (if a = b then 0 else 1)
  | [], a, b => by show (if a = b then 0 else 1) + 0 = 0 + _; omega
  | [e], a, b => by
    show (if e = a then 0 else 1) + ((if a = b then 0 else 1) + 0) = (if e = a then 0 else 1) + 0 + _; omega
  | e :: d :: v, a, b => by
    have := ch_append (d :: v) a b
    simp only [List.cons_append] at this ⊢
    show (if e = d then 0 else 1) + _ = (if e = d then 0 else 1) + _ + _
    omega

theorem ch_reverse : ∀ x : List α, ch x.reverse = ch x
  | [] => rfl
  | [_] => rfl
  | a :: c :: w => by
    have h := ch_reverse (c :: w)
    rw [List.reverse_cons] at h
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    show ch (w.reverse ++ [c, a]) = (if a = c then 0 else 1) + _
    rw [ch_append, h, Nat.add_comm]
    by_cases h : a = c
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The closed form of the shifts by the changes, the first run and the last run. -/
theorem shifts_eq : ∀ x : List α, shifts x + 2 * x.length = ch x * x.length + run x + run x.reverse
  | [] => rfl
  | [a] => by
    show 0 + (0 - 1) + 0 + 2 * 1 = 0 * 1 + run [a] + run [a]
    rw [run_one]
  | a :: c :: w => by
    have ih := shifts_eq (c :: w)
    have h0 := ch_reverse (a :: c :: w)
    obtain ⟨h1, h2⟩ := run_append (c :: w).reverse a
    rw [← List.reverse_cons, h0] at h1 h2
    rw [List.length_reverse] at h1
    have h3 : shifts (a :: c :: w) = shifts (c :: w) + (ch (a :: c :: w) - 1) + (if a = c then 0 else after (c :: w)) := rfl
    have h4 := after_run w c
    have hl : (a :: c :: w).length = (c :: w).length + 1 := rfl
    have hl' : (c :: w).length = w.length + 1 := rfl
    by_cases h : a = c
    · subst h
      rw [ite_eq_left rfl, ch_cons_same] at h3
      rw [ch_cons_same] at h1 h2
      rw [run_same, ch_cons_same, h3, hl, Nat.mul_add (ch (a :: w)), Nat.mul_one]
      by_cases h5 : ch (a :: w) = 0
      · rw [h1 h5]
        have h6 : run (a :: w).reverse = (a :: w).length := by
          have := (run_append w.reverse a).1
          rw [← List.reverse_cons, ch_reverse, List.length_reverse] at this
          exact this h5
        rw [h6] at ih
        rw [h5] at ih ⊢
        omega
      · rw [h2 h5]; omega
    · rw [ite_eq_right h, ch_cons_other h] at h3
      rw [ch_cons_other h] at h1 h2
      rw [run_other h, ch_cons_other h, h3, h2 (by omega), hl, Nat.add_mul, Nat.one_mul, Nat.mul_add (ch (c :: w)), Nat.mul_one]
      omega

/-- The exact number of words at distance two from a given word. -/
theorem exact {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (x : List α) :
    ∃ n, Card (fun y => x.length = y.length ∧ lev x y = 2) n ∧
      n + pairs x + (E.length - 1) * (2 * x.length) =
        tri x.length * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * (ch x * x.length + run x + run x.reverse) := by
  obtain ⟨n, h1, h2⟩ := card_two hE hE' x
  refine ⟨n, h1, ?_⟩
  rw [h2, ← shifts_eq, Nat.mul_add, Nat.add_assoc]
end

section
variable {α : Type} [DecidableEq α]

/-! ### Two letters: the bound for a fixed number of blocks -/

/-- The length of the first block, the longest beginning in which neighbouring letters are different. -/
def first : List α → Nat
  | a :: c :: w => if a = c then 1 else first (c :: w) + 1
  | [_] => 1
  | [] => 0

/-- There are no three different letters. -/
def Two (α : Type) : Prop := ∀ a b c : α, a ≠ c → b ≠ c → a = b

theorem first_one (a : α) : first [a] = 1 := by rw [first]
theorem first_same (a : α) (w : List α) : first (a :: a :: w) = 1 := by rw [first, ite_eq_left rfl]
theorem first_other {a c : α} (h : a ≠ c) (w : List α) : first (a :: c :: w) = first (c :: w) + 1 := by rw [first, ite_eq_right h]

theorem first_alt (h2 : Two α) : ∀ (w : List α) {a c : α}, a ≠ c → alt a c w + 1 = first (c :: w)
  | [], a, c, _ => by rw [first_one]; rfl
  | e :: w, a, c, h => by
    show (if e = a then alt c a w + 1 else 0) + 1 = _
    by_cases he : e = a
    · subst he
      rw [ite_eq_left rfl, first_other (Ne.symm h), first_alt h2 w (Ne.symm h)]
    · have := h2 c e a (Ne.symm h) he
      subst this
      rw [ite_eq_right he, first_same]

/-- Words with one letter only. -/
theorem flat : ∀ (w : List α) (c : α), ch (c :: w) = 0 → shifts (c :: w) = 0 ∧ pairs (c :: w) = 0 ∧ after (c :: w) = 0 ∧ first (c :: w) = 1
  | [], c, _ => ⟨rfl, rfl, rfl, first_one c⟩
  | e :: w, c, h => by
    by_cases he : c = e
    · subst he
      rw [ch_cons_same] at h
      obtain ⟨h1, h2, h3, _⟩ := flat w c h
      have e1 : shifts (c :: c :: w) = shifts (c :: w) + (ch (c :: c :: w) - 1) + (if c = c then 0 else after (c :: w)) := rfl
      have e2 : pairs (c :: c :: w) = pairs (c :: w) + (if c = c then 0 else alt c c w) := rfl
      have e3 : after (c :: c :: w) = if c = c then after (c :: w) else w.length + 1 := rfl
      rw [ite_eq_left rfl] at e1 e2 e3
      rw [ch_cons_same, h] at e1
      exact ⟨by omega, by omega, by omega, first_same c w⟩
    · rw [ch_cons_other he] at h; cases h

/-- Twice the greatest value for `b` blocks if the lengths of all blocks are `q` or `q + 1`. -/
def top (q L b : Int) : Int := 2 * (L * L) - 2 * ((q + 1) * L) + 4 + b * ((q - 1) * (q + 2) - 2 * L)

theorem top_same (q L b : Int) : top q (L + 1) (b + 1) = top q L b + 2 * (L - b) + (q * (q - 1) - 4) := by unfold top; grind
theorem top_other (q L b : Int) : top q (L + 1) b = top q L b + 2 * (2 * L - b - q) := by unfold top; grind
theorem top_start (q L : Int) : top q (L + 1) L = (q - 2) * (q + 1) * (L - 1) + (2 - q) * (1 - q) := by unfold top; grind

theorem two_choose (z : Int) : 0 ≤ z * (z - 1) := by
  by_cases h : 1 ≤ z
  · exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem upper (h2 : Two α) {q : Int} (hq : 2 ≤ q) : ∀ (u : List α) (a : α), ch (a :: u) ≠ 0 →
    (run (a :: u) = 1 ∧ 2 * ((shifts (a :: u) : Int) - pairs (a :: u)) + (first (a :: u) - q) * (first (a :: u) - q - 1) ≤
      top q (a :: u).length ((a :: u).length - ch (a :: u))) ∨
    (2 ≤ run (a :: u) ∧ first (a :: u) = 1 ∧ 2 * ((shifts (a :: u) : Int) - pairs (a :: u)) + (q * (q - 1) - 2) ≤
      top q (a :: u).length ((a :: u).length - ch (a :: u)))
  | [], a, h => absurd rfl h
  | c :: w, a, h => by
    have q0 : (2 : Int) ≤ q * (q - 1) := by
      have := Int.mul_le_mul hq (show (1 : Int) ≤ q - 1 by omega) (by omega) (by omega)
      omega
    have e1 : shifts (a :: c :: w) = shifts (c :: w) + (ch (a :: c :: w) - 1) + (if a = c then 0 else after (c :: w)) := rfl
    have e2 : pairs (a :: c :: w) = pairs (c :: w) + (if a = c then 0 else alt a c w) := rfl
    have e3 : ((a :: c :: w).length : Int) = ((c :: w).length : Int) + 1 := by rw [List.length_cons]; omega
    by_cases hac : a = c
    · subst hac
      rw [ite_eq_left rfl] at e1 e2
      rw [ch_cons_same] at h e1
      have ih := upper h2 hq w a h
      refine .inr ⟨by rw [run_same]; have := run_pos w a; omega, first_same a w, ?_⟩
      have hb : ((a :: a :: w).length : Int) - ch (a :: a :: w) = (((a :: w).length : Int) - ch (a :: w)) + 1 := by rw [ch_cons_same]; omega
      rw [hb, e3, top_same]
      have h3 := two_choose (first (a :: w) - q)
      rcases ih with ⟨_, ih⟩ | ⟨_, _, ih⟩ <;> omega
    · rw [ite_eq_right hac] at e1 e2
      rw [ch_cons_other hac] at e1
      have h3 := after_run w c
      have h4 := first_alt h2 w hac
      have h5 : ((c :: w).length : Int) = w.length + 1 := by rw [List.length_cons]; omega
      refine .inl ⟨run_other hac w, ?_⟩
      have hb : ((a :: c :: w).length : Int) - ch (a :: c :: w) = (((c :: w).length : Int) - ch (c :: w)) := by rw [ch_cons_other hac]; omega
      rw [hb, e3, first_other hac]
      by_cases h6 : ch (c :: w) = 0
      · obtain ⟨f1, f2, f3, f4⟩ := flat w c h6
        rw [h6, f4]
        have : ((c :: w).length : Int) - ((0 : Nat) : Int) = (c :: w).length := by omega
        rw [this, top_start]
        have h7 : 0 ≤ (q - 2) * (q + 1) * (((c :: w).length : Int) - 1) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have h8 : (((1 + 1 : Nat) : Int) - q) * (((1 + 1 : Nat) : Int) - q - 1) = (2 - q) * (1 - q) := by grind
        omega
      · rw [top_other]
        rcases upper h2 hq w c h6 with ⟨f1, ih⟩ | ⟨f1, f2, ih⟩
        · have h8 : (((first (c :: w) + 1 : Nat) : Int) - q) * (((first (c :: w) + 1 : Nat) : Int) - q - 1) =
              (first (c :: w) - q) * (first (c :: w) - q - 1) + 2 * (first (c :: w) - q) := by grind
          omega
        · rw [f2] at h4 ⊢
          have h8 : (((1 + 1 : Nat) : Int) - q) * (((1 + 1 : Nat) : Int) - q - 1) = q * (q - 1) + 2 - 2 * q := by grind
          omega

/-- The bound for words with at least one change, for every `q ≥ 2`. -/
theorem upper' (h2 : Two α) {q : Int} (hq : 2 ≤ q) {x : List α} (h : ch x ≠ 0) :
    2 * ((shifts x : Int) - pairs x) ≤ top q x.length (x.length - ch x) := by
  match x, h with
  | [], h => exact absurd rfl h
  | a :: u, h =>
    have q0 : (2 : Int) ≤ q * (q - 1) := by
      have := Int.mul_le_mul hq (show (1 : Int) ≤ q - 1 by omega) (by omega) (by omega)
      omega
    have h3 := two_choose (first (a :: u) - q)
    rcases upper h2 hq u a h with ⟨_, ih⟩ | ⟨_, _, ih⟩ <;> omega

/-! ### Two letters: the best number of blocks -/

theorem top_slide (q L k b : Int) : top q L k = top q L b + (k - b) * ((q - 1) * (q + 2) - 2 * L) := by unfold top; grind

theorem slide_down {q L k b : Int} (h : k ≤ b) (h' : 2 * L ≤ (q - 1) * (q + 2)) : top q L k ≤ top q L b := by
  rw [top_slide q L k b]
  have := Int.mul_nonneg (show 0 ≤ b - k by omega) (show 0 ≤ (q - 1) * (q + 2) - 2 * L by omega)
  have e : (k - b) * ((q - 1) * (q + 2) - 2 * L) = - ((b - k) * ((q - 1) * (q + 2) - 2 * L)) := by grind
  omega

theorem slide_up {q L k b : Int} (h : b ≤ k) (h' : (q - 1) * (q + 2) ≤ 2 * L) : top q L k ≤ top q L b := by
  rw [top_slide q L k b]
  have := Int.mul_nonneg (show 0 ≤ k - b by omega) (show 0 ≤ 2 * L - (q - 1) * (q + 2) by omega)
  have e : (k - b) * ((q - 1) * (q + 2) - 2 * L) = - ((k - b) * (2 * L - (q - 1) * (q + 2))) := by grind
  omega

/-- Every number `k` of blocks is at most as good as `b`. -/
theorem best {L b q r : Int} (h0 : 0 ≤ r) (hr : r < b) (hL : L = q * b + r) (h1 : 2 * (b * (b - 1)) + 1 ≤ L) (h2 : L ≤ 2 * (b * (b + 1)) + 1)
    (hL2 : 2 ≤ L) {k : Int} (hk : 1 ≤ k) : ∃ s, 2 ≤ s ∧ top s L k ≤ top q L b := by
  by_cases hb : b = 1
  · subst hb
    have hr0 : r = 0 := by omega
    subst hr0
    have hq : L = q := by omega
    subst hq
    have : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
    unfold top
    rcases this with h | h | h | h <;> subst h
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · by_cases hk' : k = 1
      · subst hk'; exact ⟨3, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    · by_cases hk' : k = 1
      · subst hk'; exact ⟨4, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
  · have hb : 2 ≤ b := by omega
    have e1 : b * (b - 1) = b * b - b := by grind
    have e2 : b * (b + 1) = b * b + b := by grind
    rw [e1] at h1
    rw [e2] at h2
    have hq1 : 2 * b - 2 ≤ q := by
      apply Classical.byContradiction
      intro h
      have h3 := Int.mul_le_mul_of_nonneg_right (show q ≤ 2 * b - 3 by omega) (show 0 ≤ b by omega)
      have e : (2 * b - 3) * b = 2 * (b * b) - 3 * b := by grind
      omega
    have hq2 : q ≤ 2 * b + 2 := by
      apply Classical.byContradiction
      intro h
      have h3 := Int.mul_le_mul_of_nonneg_right (show 2 * b + 3 ≤ q by omega) (show 0 ≤ b by omega)
      have e : (2 * b + 3) * b = 2 * (b * b) + 3 * b := by grind
      omega
    have s0 : (2 * b - 1) * (2 * b + 2) = 4 * (b * b) + 2 * b - 2 := by grind
    have : q = 2 * b - 2 ∨ q = 2 * b - 1 ∨ q = 2 * b ∨ q = 2 * b + 1 ∨ q = 2 * b + 2 := by omega
    rcases this with h | h | h | h | h <;> subst h
    · have e3 : (2 * b - 2) * b = 2 * (b * b) - 2 * b := by grind
      have e4 : (2 * b - 2 - 1) * (2 * b - 2 + 2) = 4 * (b * b) - 6 * b := by grind
      by_cases hkb : b ≤ k
      · exact ⟨2 * b - 2, by omega, slide_up hkb (by omega)⟩
      · refine ⟨2 * b, by omega, Int.le_trans (slide_down (show k ≤ b - 1 by omega) (by omega)) ?_⟩
        have e5 : top (2 * b) L (b - 1) = top (2 * b - 2) L b + 2 * (2 * (b * b) - 2 * b + 1 - L) := by unfold top; grind
        omega
    · have e3 : (2 * b - 1) * b = 2 * (b * b) - b := by grind
      have e4 : (2 * b - 1 - 1) * (2 * b - 1 + 2) = 4 * (b * b) - 2 * b - 2 := by grind
      by_cases hkb : b ≤ k
      · exact ⟨2 * b - 1, by omega, slide_up hkb (by omega)⟩
      · refine ⟨2 * b, by omega, Int.le_trans (slide_down (show k ≤ b - 1 by omega) (by omega)) ?_⟩
        have e5 : top (2 * b) L (b - 1) = top (2 * b - 1) L b - 2 * (b - 1) := by unfold top; grind
        omega
    · have e3 : 2 * b * b = 2 * (b * b) := by grind
      have e4 : (2 * b - 1 - 1) * (2 * b - 1 + 2) = 4 * (b * b) - 2 * b - 2 := by grind
      by_cases hkb : k ≤ b
      · exact ⟨2 * b, by omega, slide_down hkb (by omega)⟩
      · refine ⟨2 * b - 1, by omega, Int.le_trans (slide_up (show b + 1 ≤ k by omega) (by omega)) ?_⟩
        have e5 : top (2 * b - 1) L (b + 1) = top (2 * b) L b - 2 * (b + 1) := by unfold top; grind
        omega
    · have e3 : (2 * b + 1) * b = 2 * (b * b) + b := by grind
      have e4 : (2 * b + 1 - 1) * (2 * b + 1 + 2) = 4 * (b * b) + 6 * b := by grind
      by_cases hkb : k ≤ b
      · exact ⟨2 * b + 1, by omega, slide_down hkb (by omega)⟩
      · refine ⟨2 * b, by omega, Int.le_trans (slide_up (show b + 1 ≤ k by omega) (by omega)) ?_⟩
        have e5 : top (2 * b) L (b + 1) = top (2 * b + 1) L b - 2 := by unfold top; grind
        omega
    · have e3 : (2 * b + 2) * b = 2 * (b * b) + 2 * b := by grind
      have e4 : (2 * b + 2 - 1) * (2 * b + 2 + 2) = 4 * (b * b) + 10 * b + 4 := by grind
      by_cases hkb : k ≤ b
      · exact ⟨2 * b + 2, by omega, slide_down hkb (by omega)⟩
      · refine ⟨2 * b, by omega, Int.le_trans (slide_up (show b + 1 ≤ k by omega) (by omega)) ?_⟩
        have e5 : top (2 * b) L (b + 1) = top (2 * b + 2) L b + 2 * (L - 2 * (b * b) - 2 * b - 1) := by unfold top; grind
        omega
end

section
variable {α : Type} [DecidableEq α]

/-! ### The greatest number -/

/-- A word with blocks of given lengths. -/
theorem build (h2 : Two α) : ∀ (ls : List Nat) (l : Nat) (a c : α), a ≠ c → (∀ m ∈ ls, 1 ≤ m) →
    ∃ w : List α, (a :: w).length = l + 1 + ls.sum ∧ ch (a :: w) + (ls.length + 1) = (a :: w).length ∧
      pairs (a :: w) = tri l + (ls.map (fun m => tri (m - 1))).sum ∧ first (a :: w) = l + 1 := by
  intro ls
  induction ls with
  | nil =>
    intro l
    induction l with
    | zero => intro a c _ _; exact ⟨[], rfl, rfl, rfl, first_one a⟩
    | succ l ih =>
      intro a c h hp
      obtain ⟨w, h3, h4, h5, h6⟩ := ih c a (Ne.symm h) hp
      have h7 := first_alt h2 w h
      have e2 : pairs (a :: c :: w) = pairs (c :: w) + (if a = c then 0 else alt a c w) := rfl
      rw [ite_eq_right h] at e2
      have e3 : tri (l + 1) = tri l + l := rfl
      refine ⟨c :: w, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, h3]; omega
      · rw [ch_cons_other h]; simp only [List.length_cons] at h4 ⊢; omega
      · rw [e2, h5, e3]; omega
      · rw [first_other h, h6]
  | cons m ls ih0 =>
    intro l
    induction l with
    | zero =>
      intro a c h hp
      have hm := hp m (.head _)
      obtain ⟨w, h3, h4, h5, h6⟩ := ih0 (m - 1) a c h (fun k hk => hp k (.tail _ hk))
      have e2 : pairs (a :: a :: w) = pairs (a :: w) + (if a = a then 0 else alt a a w) := rfl
      rw [ite_eq_left rfl] at e2
      have e3 : tri 0 = 0 := rfl
      refine ⟨a :: w, ?_, ?_, ?_, first_same a w⟩
      · rw [List.length_cons, h3, List.sum_cons]; omega
      · rw [ch_cons_same]; simp only [List.length_cons] at h4 ⊢; omega
      · rw [e2, h5, List.map_cons, List.sum_cons, e3]; omega
    | succ l ih =>
      intro a c h hp
      obtain ⟨w, h3, h4, h5, h6⟩ := ih c a (Ne.symm h) hp
      have h7 := first_alt h2 w h
      have e2 : pairs (a :: c :: w) = pairs (c :: w) + (if a = c then 0 else alt a c w) := rfl
      rw [ite_eq_right h] at e2
      have e3 : tri (l + 1) = tri l + l := rfl
      refine ⟨c :: w, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, h3]; omega
      · rw [ch_cons_other h]; simp only [List.length_cons] at h4 ⊢; omega
      · rw [e2, h5, e3]; omega
      · rw [first_other h, h6]

/-- The lengths of the blocks for the best words. -/
theorem lengths (q r s : Nat) : let ls := List.replicate s q ++ List.replicate r (q + 1)
    ls.length = s + r ∧ ls.sum = s * q + r * (q + 1) ∧ (ls.map (fun m => tri (m - 1))).sum = s * tri (q - 1) + r * tri q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, List.length_replicate]
  · rw [List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat]
  · rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate, List.sum_replicate_nat, List.sum_replicate_nat, Nat.add_sub_cancel]

omit [DecidableEq α] in
theorem two_of_length {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (hM : E.length = 2) : Two α ∧ ∃ a c : α, a ≠ c := by
  match E, hM with
  | [e, f], _ =>
    have h : e ≠ f := fun h => by subst h; simp at hE
    refine ⟨fun a b c h1 h2 => ?_, e, f, h⟩
    have h3 := hE' a
    have h4 := hE' b
    have h5 := hE' c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 h4 h5
    grind

/-- For at least three letters. -/
theorem three_letters {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (hM : 3 ≤ E.length) (L : Nat) :
    Greatest α 2 L (tri L * ((E.length - 1) * (E.length - 1)) + (E.length - 1) * (2 * tri (L - 1))) := by
  refine ⟨?_, ?_⟩
  · match E, hM with
    | a :: b :: c :: E, _ =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hE
      have h3 := (List.nodup_cons.mp h2).1
      have h : Varied (cycle a b c L) := cycle_varied L (fun h => h1 (h ▸ .head _)) (fun h => h1 (h ▸ .tail _ (.head _))) (fun h => h3 (h ▸ .head _))
      obtain ⟨n, h4, _⟩ := card_two hE hE' (cycle a b c L)
      have h5 := (bound hE hE' (by simp) h4).2.mpr h
      rw [cycle_length] at h5
      exact ⟨_, cycle_length L a b c, h5 ▸ h4⟩
  · intro x m hx h
    have := (bound hE hE' (by omega) h).1
    rw [hx] at this
    exact this

/-- For two letters. -/
theorem two_letters {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (hM : E.length = 2) {L b q r n : Nat}
    (h1 : 2 * (b * (b - 1)) + 1 ≤ L) (h2 : L ≤ 2 * (b * (b + 1)) + 1) (hL : L = q * b + r) (hr : r < b)
    (hn : n + (b + 2) * L + (b - r) * tri (q - 1) + r * tri q = tri L + L * L + 2) : Greatest α 2 L n := by
  obtain ⟨hT, a, c, hac⟩ := two_of_length hE hE' hM
  have hq : 1 ≤ q := by
    apply Classical.byContradiction
    intro h
    have : q = 0 := by omega
    subst this
    have : b - 1 ≤ b * (b - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have key : 2 * (n : Int) = 2 * tri L + top q L b := by
    have t1 := tri_eq (q - 1)
    have t2 := tri_eq q
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, b = s + r := ⟨b - r, by omega⟩
    rw [Nat.add_sub_cancel] at t1 t2
    rw [show s + r - r = s by omega, Nat.add_sub_cancel] at hn
    unfold top
    have t3 : 2 * (tri q' : Int) = q' * (q' - 1) := by
      cases q' with
      | zero => rfl
      | succ k => rw [Nat.add_sub_cancel] at t1; have : ((2 * tri (k + 1) : Nat) : Int) = ((k + 1) * k : Nat) := by rw [t1]
                  grind
    have t4 : 2 * (tri (q' + 1) : Int) = (q' + 1) * q' := by
      have : ((2 * tri (q' + 1) : Nat) : Int) = ((q' + 1) * q' : Nat) := by rw [t2]
      grind
    have t5 : ((n + (s + r + 2) * L + s * tri q' + r * tri (q' + 1) : Nat) : Int) = (tri L + L * L + 2 : Nat) := by rw [hn]
    have t6 : (L : Int) = (q' + 1) * (s + r) + r := by rw [hL]; grind
    have t7 : 2 * ((s : Int) * tri q') = s * (q' * (q' - 1)) := by rw [← t3]; grind
    have t8 : 2 * ((r : Int) * tri (q' + 1)) = r * ((q' + 1) * q') := by rw [← t4]; grind
    have t9 : 2 * (n : Int) + 2 * ((s + r + 2) * L) + s * (q' * (q' - 1)) + r * ((q' + 1) * q') = 2 * tri L + 2 * (L * L) + 4 := by
      rw [← t7, ← t8]; grind
    generalize (tri L : Int) = t at t9 ⊢
    generalize (n : Int) = m at t9 ⊢
    grind
  have up : ∀ (x : List α) (m : Nat), x.length = L → Card (fun y => x.length = y.length ∧ lev x y = 2) m → m ≤ n := by
    intro x m hx h
    obtain ⟨n', h3, h4⟩ := card_two hE hE' x
    cases h.unique h3
    rw [hM, hx] at h4
    have h5 : m + pairs x = tri L + shifts x := by omega
    by_cases hL2 : 2 ≤ L
    · have hc : ∃ k : Int, 1 ≤ k ∧ ∀ s : Int, 2 ≤ s → 2 * ((shifts x : Int) - pairs x) ≤ top s L k := by
        by_cases h6 : ch x = 0
        · refine ⟨(L : Int) - 1, by omega, fun s hs => ?_⟩
          have h8 : shifts x = 0 ∧ pairs x = 0 := by
            match x, h6 with
            | [], _ => exact ⟨rfl, rfl⟩
            | c :: w, h6 => exact ⟨(flat w c h6).1, (flat w c h6).2.1⟩
          have h9 := top_start s ((L : Int) - 1)
          rw [show (L : Int) - 1 + 1 = L by omega] at h9
          have h10 : 0 ≤ (s - 2) * (s + 1) * ((L : Int) - 1 - 1) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
          have h11 : (2 - s) * (1 - s) = (s - 1) * (s - 1 - 1) := by grind
          have h12 := two_choose (s - 1)
          rw [h8.1, h8.2, h9, h11]
          omega
        · refine ⟨x.length - ch x, ?_, fun s hs => by rw [← hx]; exact upper' hT hs h6⟩
          match x, h6 with
          | a :: u, _ => have := ch_le u a; rw [List.length_cons]; omega
      obtain ⟨k, hk, h6⟩ := hc
      have e1 : 2 * ((b : Int) * (b - 1)) + 1 ≤ L := by
        have : ((2 * (b * (b - 1)) + 1 : Nat) : Int) ≤ L := by omega
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega)] at this
        exact this
      have e2 : (L : Int) ≤ 2 * ((b : Int) * (b + 1)) + 1 := by
        have : (L : Int) ≤ (2 * (b * (b + 1)) + 1 : Nat) := by omega
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_add] at this
        exact this
      obtain ⟨s, hs, h7⟩ := best (L := L) (b := b) (q := q) (r := r) (by omega) (by omega) (by rw [hL]; grind) e1 e2 (by omega) hk
      have := h6 s hs
      omega
    · match x, hx with
      | [], hx => exact absurd hx (by simp only [List.length_nil]; omega)
      | [e], hx =>
        have : tri 1 = 0 := rfl
        have h6 : shifts [e] = 0 := rfl
        rw [← hx, List.length_singleton, this, h6] at h5
        omega
      | _ :: _ :: _, hx => exact absurd hx (by simp only [List.length_cons]; omega)
  refine ⟨?_, up⟩
  obtain ⟨h3, h4, h5⟩ := lengths q r (b - r - 1)
  obtain ⟨w, h6, h7, h8, _⟩ := build hT _ (q - 1) a c hac (fun m hm => by
    rcases List.mem_append.mp hm with hm | hm
    · rw [(List.mem_replicate.mp hm).2]; exact hq
    · rw [(List.mem_replicate.mp hm).2]; omega : ∀ m ∈ List.replicate (b - r - 1) q ++ List.replicate r (q + 1), 1 ≤ m)
  obtain ⟨s, rfl⟩ : ∃ s, b = s + 1 + r := ⟨b - r - 1, by omega⟩
  rw [show s + 1 + r - r - 1 = s by omega] at h3 h4 h5 h6 h7 h8
  rw [show s + 1 + r - r = s + 1 by omega, Nat.add_mul s 1, Nat.one_mul] at hn
  rw [h3] at h7
  rw [h4] at h6
  rw [h5] at h8
  have hx : (a :: w).length = L := by
    rw [h6, hL, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm q s, Nat.mul_comm q r]; omega
  obtain ⟨n', h9, h10⟩ := card_two hE hE' (a :: w)
  have h11 := up _ _ hx h9
  have h12 := shifts_eq (a :: w)
  have h13 := run_pos w a
  have h14 : 1 ≤ run (a :: w).reverse := by
    have : (a :: w).reverse ≠ [] := by simp
    match (a :: w).reverse, this with
    | [], h => exact absurd rfl h
    | e :: u, _ => exact run_pos u e
  rw [hx] at h7 h10 h12
  rw [hM] at h10
  have h15 : ch (a :: w) * L + (s + 1 + r) * L = L * L := by
    rw [← Nat.add_mul, show ch (a :: w) + (s + 1 + r) = L by omega]
  have h16 : (s + 1 + r + 2) * L = (s + 1 + r) * L + 2 * L := Nat.add_mul _ _ _
  have h17 : n' = n := by omega
  exact ⟨_, hx, h17 ▸ h9⟩
end

section
variable {α : Type}

/-! ### The distance is the least number of edits -/

/-- One insertion, one deletion or one change of a letter. -/
inductive Step : List α → List α → Prop
  | insert (u : List α) (a : α) (v : List α) : Step (u ++ v) (u ++ a :: v)
  | delete (u : List α) (a : α) (v : List α) : Step (u ++ a :: v) (u ++ v)
  | change (u : List α) (a b : α) (v : List α) : Step (u ++ a :: v) (u ++ b :: v)

/-- `k` edits lead from the first word to the second one. -/
inductive Steps : Nat → List α → List α → Prop
  | none (x : List α) : Steps 0 x x
  | more {k : Nat} {x y z : List α} : Step x y → Steps k y z → Steps (k + 1) x z

theorem Step.cons (e : α) {x y : List α} : Step x y → Step (e :: x) (e :: y)
  | .insert u a v => .insert (e :: u) a v
  | .delete u a v => .delete (e :: u) a v
  | .change u a b v => .change (e :: u) a b v

theorem Steps.cons (e : α) {k : Nat} {x y : List α} (h : Steps k x y) : Steps k (e :: x) (e :: y) := by
  induction h with
  | none x => exact .none _
  | more h _ ih => exact .more (h.cons e) ih

variable [DecidableEq α]

/-- As many edits as the recursion says are enough. -/
theorem steps_lev : ∀ x y : List α, Steps (lev x y) x y :=
  two_lists
    (fun y => by
      rw [lev_nil]
      induction y with
      | nil => exact .none _
      | cons b y ih => exact .more (.insert [] b []) (ih.cons b))
    (fun x => by
      rw [lev_nil']
      induction x with
      | nil => exact .none _
      | cons a x ih => exact .more (.delete [] a x) ih)
    (fun a x b y h1 h2 h3 => by
      by_cases h : a = b
      · subst h; rw [lev_same]; exact h1.cons a
      · rw [lev_diff h, Nat.add_comm]
        have : min (lev x y) (min (lev x (b :: y)) (lev (a :: x) y)) = lev x y ∨
            min (lev x y) (min (lev x (b :: y)) (lev (a :: x) y)) = lev x (b :: y) ∨
            min (lev x y) (min (lev x (b :: y)) (lev (a :: x) y)) = lev (a :: x) y := by omega
        rcases this with e | e | e <;> rw [e]
        · exact .more (.change [] a b x) (h1.cons b)
        · exact .more (.delete [] a x) h2
        · exact .more (.insert [] b (a :: x)) (h3.cons b))

/-- A letter more in one of the words changes the distance by at most one. -/
theorem lev_near : ∀ (n : Nat) (x y : List α), x.length + y.length = n →
    (∀ b, lev x (b :: y) ≤ lev x y + 1) ∧ (∀ a, lev (a :: x) y ≤ lev x y + 1) ∧
      (∀ b, lev x y ≤ lev x (b :: y) + 1) ∧ (∀ a, lev x y ≤ lev (a :: x) y + 1) := by
  have key : ∀ (n : Nat), (∀ m, m < n → ∀ (x y : List α), x.length + y.length = m →
      (∀ b, lev x (b :: y) ≤ lev x y + 1) ∧ (∀ a, lev x y ≤ lev (a :: x) y + 1)) →
      ∀ (x y : List α), x.length + y.length = n → (∀ b, lev x (b :: y) ≤ lev x y + 1) ∧ (∀ a, lev x y ≤ lev (a :: x) y + 1) := by
    intro n ih x y hn
    constructor
    · intro b
      match x with
      | [] => rw [lev_nil, lev_nil]; exact Nat.le_refl _
      | a :: x =>
        by_cases h : a = b
        · subst h; rw [lev_same]
          exact (ih _ (by rw [← hn, List.length_cons]; omega) x y rfl).2 a
        · rw [lev_diff h]; omega
    · intro a
      match y with
      | [] => rw [lev_nil', lev_nil']; simp only [List.length_cons]; omega
      | b :: y =>
        obtain ⟨h1, h2⟩ := ih _ (by rw [← hn, List.length_cons]; omega) x y rfl
        have h1 := h1 b
        have h2 := h2 a
        by_cases h : a = b
        · subst h; rw [lev_same]; exact h1
        · rw [lev_diff h]; omega
  have all : ∀ (n : Nat) (x y : List α), x.length + y.length = n → (∀ b, lev x (b :: y) ≤ lev x y + 1) ∧ (∀ a, lev x y ≤ lev (a :: x) y + 1) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih => exact key n ih
  intro n x y _
  obtain ⟨h1, h2⟩ := all _ x y rfl
  obtain ⟨h3, h4⟩ := all _ y x rfl
  refine ⟨h1, fun a => ?_, fun b => ?_, h2⟩
  · rw [lev_comm (a :: x), lev_comm x]; exact h3 a
  · rw [lev_comm x, lev_comm x]; exact h4 b

/-- One edit changes the distance from any word by at most one. -/
theorem lev_step {x z : List α} (h : Step x z) : ∀ y, lev x y ≤ lev z y + 1 := by
  have ext : ∀ (u x z : List α), (∀ y, lev x y ≤ lev z y + 1) → ∀ y, lev (u ++ x) y ≤ lev (u ++ z) y + 1 := by
    intro u x z h
    induction u with
    | nil => exact h
    | cons e u ih =>
      intro y
      show lev (e :: (u ++ x)) y ≤ lev (e :: (u ++ z)) y + 1
      induction y with
      | nil => have := ih []; rw [lev_nil', lev_nil'] at this ⊢; simp only [List.length_cons]; omega
      | cons b y ih' =>
        by_cases h : e = b
        · subst h; rw [lev_same, lev_same]; exact ih y
        · rw [lev_diff h, lev_diff h]
          have h1 := ih y
          have h2 := ih (b :: y)
          omega
  cases h with
  | insert u a v => exact ext u _ _ (fun y => (lev_near _ v y rfl).2.2.2 a)
  | delete u a v => exact ext u _ _ (fun y => (lev_near _ v y rfl).2.1 a)
  | change u a b v =>
    refine ext u _ _ (fun y => ?_)
    induction y with
    | nil => rw [lev_nil', lev_nil']; exact Nat.le_succ _
    | cons c y ih =>
      obtain ⟨h1, h2, h3, h4⟩ := lev_near _ v y rfl
      have h1 := h1 c
      have h3 := h3 c
      have h2 := h2 b
      have h4 := h4 b
      by_cases ha : a = c
      · subst ha
        by_cases hb : b = a
        · subst hb; omega
        · rw [lev_same, lev_diff hb]; omega
      · by_cases hb : b = c
        · subst hb; rw [lev_same, lev_diff ha]; omega
        · rw [lev_diff ha, lev_diff hb]; omega

/-- The distance is the least number of edits. -/
theorem lev_least (x y : List α) : Steps (lev x y) x y ∧ ∀ k, Steps k x y → lev x y ≤ k := by
  refine ⟨steps_lev x y, fun k h => ?_⟩
  induction h with
  | none x => rw [(lev_zero x x).mpr rfl]; exact Nat.le_refl _
  | more h _ ih => exact Nat.le_trans (lev_step h _) (Nat.succ_le_succ ih)
end

section
variable {α : Type} [DecidableEq α]

/-! ### The number of different places -/

/-- The number of places in which two words of the same length differ. -/
def ham : List α → List α → Nat
  | a :: u, b :: v => (if a = b then 0 else 1) + ham u v
  | _, _ => 0

theorem ham_same (a : α) (u v : List α) : ham (a :: u) (a :: v) = ham u v := by
  show (if a = a then 0 else 1) + _ = _; rw [ite_eq_left rfl, Nat.zero_add]
theorem ham_other {a b : α} (h : a ≠ b) (u v : List α) : ham (a :: u) (b :: v) = ham u v + 1 := by
  show (if a = b then 0 else 1) + _ = _; rw [ite_eq_right h, Nat.add_comm]

theorem ham_le : ∀ x y : List α, ham x y ≤ x.length
  | [], _ => Nat.le_refl _
  | _ :: _, [] => Nat.zero_le _
  | a :: u, b :: v => by
    have := ham_le u v
    show (if a = b then 0 else 1) + _ ≤ _
    rw [List.length_cons]; split <;> omega

/-- One change for one pair of letters. -/
theorem lev_pair (a b : α) (u v : List α) : lev (a :: u) (b :: v) ≤ (if a = b then 0 else 1) + lev u v := by
  by_cases h : a = b
  · subst h; rw [lev_same, ite_eq_left rfl]; omega
  · rw [lev_diff h, ite_eq_right h]; omega

theorem lev_ham : ∀ x y : List α, x.length = y.length → lev x y ≤ ham x y
  | [], [], _ => by rw [lev_nil]; exact Nat.le_refl _
  | a :: u, b :: v, h => by
    have h1 := lev_ham u v (Nat.succ.inj h)
    have h2 := lev_pair a b u v
    show _ ≤ (if a = b then 0 else 1) + ham u v
    omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- A letter more in front, for words with a property `T`. -/
theorem pascal {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) {x : List α} {T : List α → Prop} {n k t : Nat}
    (H : ∀ h, Card (fun y => T y ∧ ham x y = h + t) (k * (choose n h * (E.length - 1) ^ h))) (ht : ∀ y, T y → t ≤ ham x y) (e : α) (h : Nat) :
    Card (fun y => (∃ b v, y = b :: v ∧ T v) ∧ ham (e :: x) y = h + t) (k * (choose (n + 1) h * (E.length - 1) ^ h)) := by
  match h with
  | 0 =>
    have h1 := H 0
    rw [choose_zero] at h1 ⊢
    refine (card_same h1 e).congr (fun y => ⟨?_, ?_⟩)
    · rintro ⟨v, rfl, h2, h3⟩; exact ⟨⟨e, v, rfl, h2⟩, by rw [ham_same]; exact h3⟩
    · rintro ⟨⟨b, v, rfl, h2⟩, h3⟩
      by_cases hb : e = b
      · subst hb; rw [ham_same] at h3; exact ⟨v, rfl, h2, h3⟩
      · rw [ham_other hb] at h3; have := ht v h2; omega
  | h + 1 =>
    have h1 := (card_same (H (h + 1)) e).or (card_other hE hE' (H h) e) (by
      rintro y ⟨v, rfl, _⟩ ⟨b, w, e', hb, _⟩; exact hb (List.cons.inj e').1.symm)
    have h2 : k * (choose n (h + 1) * (E.length - 1) ^ (h + 1)) + (E.length - 1) * (k * (choose n h * (E.length - 1) ^ h)) =
        k * (choose (n + 1) (h + 1) * (E.length - 1) ^ (h + 1)) := by
      show _ = k * ((choose n h + choose n (h + 1)) * (E.length - 1) ^ (h + 1))
      rw [Nat.pow_succ]; grind
    rw [h2] at h1
    refine h1.congr (fun y => ⟨?_, ?_⟩)
    · rintro (⟨v, rfl, h3, h4⟩ | ⟨b, v, rfl, hb, h3, h4⟩)
      · exact ⟨⟨e, v, rfl, h3⟩, by rw [ham_same]; exact h4⟩
      · exact ⟨⟨b, v, rfl, h3⟩, by rw [ham_other (Ne.symm hb), h4]; omega⟩
    · rintro ⟨⟨b, v, rfl, h3⟩, h4⟩
      by_cases hb : e = b
      · subst hb; rw [ham_same] at h4; exact .inl ⟨v, rfl, h3, h4⟩
      · rw [ham_other hb] at h4; exact .inr ⟨b, v, rfl, Ne.symm hb, h3, by omega⟩

/-- The number of words that differ from a given word in `h` places. -/
theorem card_ham {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) : ∀ (x : List α) (h : Nat),
    Card (fun y => x.length = y.length ∧ ham x y = h) (choose x.length h * (E.length - 1) ^ h)
  | [], h => by
    match h with
    | 0 =>
      refine (card_one ([] : List α)).congr (fun y => ⟨?_, ?_⟩)
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h.symm
    | h + 1 =>
      show Card _ (0 * _)
      rw [Nat.zero_mul]
      exact card_none (fun y ⟨_, h⟩ => by cases h)
  | e :: x, h => by
    have h1 := pascal hE hE' (T := fun y => x.length = y.length) (x := x) (n := x.length) (k := 1) (t := 0)
      (fun h => by rw [Nat.one_mul]; exact card_ham hE hE' x h) (fun _ _ => Nat.zero_le _) e h
    rw [Nat.one_mul] at h1
    refine h1.congr (fun y => ⟨?_, ?_⟩)
    · rintro ⟨⟨b, v, rfl, h2⟩, h3⟩; exact ⟨congrArg (· + 1) h2, h3⟩
    · rintro ⟨h2, h3⟩
      match y, h2 with
      | b :: v, h2 => exact ⟨⟨b, v, rfl, Nat.succ.inj h2⟩, h3⟩

/-! ### Words with at most one change -/

/-- The number of letters `a`. -/
def cnt (a : α) : List α → Nat
  | [] => 0
  | b :: v => (if a = b then 1 else 0) + cnt a v

theorem cnt_append (a : α) : ∀ u v : List α, cnt a (u ++ v) = cnt a u + cnt a v
  | [], v => (Nat.zero_add _).symm
  | b :: u, v => by
    show (if a = b then 1 else 0) + cnt a (u ++ v) = (if a = b then 1 else 0) + cnt a u + cnt a v
    rw [cnt_append a u v]; omega

theorem cnt_le (a : α) : ∀ u : List α, cnt a u ≤ u.length
  | [] => Nat.le_refl _
  | b :: u => by
    have := cnt_le a u
    show (if a = b then 1 else 0) + _ ≤ _
    rw [List.length_cons]; split <;> omega

theorem ham_replicate (a : α) : ∀ (z : List α), ham (List.replicate z.length a) z + cnt a z = z.length
  | [] => rfl
  | b :: z => by
    have := ham_replicate a z
    show (if a = b then 0 else 1) + ham (List.replicate z.length a) z + ((if a = b then 1 else 0) + cnt a z) = z.length + 1
    split <;> omega

theorem ham_append : ∀ (u u' v v' : List α), u.length = u'.length → ham (u ++ v) (u' ++ v') = ham u u' + ham v v'
  | [], [], _, _, _ => (Nat.zero_add _).symm
  | a :: u, b :: u', v, v', h => by
    show (if a = b then 0 else 1) + ham (u ++ v) (u' ++ v') = (if a = b then 0 else 1) + ham u u' + ham v v'
    rw [ham_append u u' v v' (Nat.succ.inj h)]; omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem lev_replicate (a : α) : ∀ (z : List α) (i : Nat), z.length ≤ lev (List.replicate i a) z + cnt a z ∧ i ≤ lev (List.replicate i a) z + cnt a z := by
  intro z
  induction z with
  | nil => intro i; rw [lev_nil', List.length_replicate]; exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  | cons b z ih =>
    intro i
    induction i with
    | zero => rw [List.replicate_zero, lev_nil]; exact ⟨Nat.le_add_right _ _, Nat.zero_le _⟩
    | succ i ih' =>
      have h1 := ih i
      have h2 := ih (i + 1)
      have h3 : cnt a (b :: z) = (if a = b then 1 else 0) + cnt a z := rfl
      rw [List.replicate_succ] at h2 ⊢
      rw [h3] at ih' ⊢
      by_cases h : a = b
      · subst h; rw [lev_same, ite_eq_left rfl, List.length_cons]; omega
      · rw [ite_eq_right h] at ih' ⊢
        rw [lev_diff h]
        rw [List.length_cons] at ih' ⊢
        omega

/-- The second word splits if the first word splits. -/
theorem lev_split : ∀ (u v y : List α), ∃ y1 y2, y = y1 ++ y2 ∧ lev u y1 + lev v y2 ≤ lev (u ++ v) y := by
  intro u v
  induction u with
  | nil => intro y; exact ⟨[], y, rfl, by rw [lev_nil]; show 0 + _ ≤ _; rw [Nat.zero_add]; exact Nat.le_refl _⟩
  | cons a u ih =>
    intro y
    induction y with
    | nil => exact ⟨[], [], rfl, by rw [lev_nil', lev_nil', lev_nil', List.length_append]; exact Nat.le_refl _⟩
    | cons b y ih' =>
      have near := fun z => (lev_near _ u z rfl).2.1 a
      rw [List.cons_append]
      by_cases h : a = b
      · subst h
        obtain ⟨y1, y2, rfl, h1⟩ := ih y
        exact ⟨a :: y1, y2, rfl, by rw [lev_same, lev_same]; exact h1⟩
      · rw [lev_diff h]
        obtain ⟨y1, y2, e1, h1⟩ := ih y
        obtain ⟨z1, z2, e2, h2⟩ := ih (b :: y)
        obtain ⟨w1, w2, e3, h3⟩ := ih'
        have : min (lev (u ++ v) y) (min (lev (u ++ v) (b :: y)) (lev (a :: (u ++ v)) y)) = lev (u ++ v) y ∨
            min (lev (u ++ v) y) (min (lev (u ++ v) (b :: y)) (lev (a :: (u ++ v)) y)) = lev (u ++ v) (b :: y) ∨
            min (lev (u ++ v) y) (min (lev (u ++ v) (b :: y)) (lev (a :: (u ++ v)) y)) = lev (a :: (u ++ v)) y := by omega
        rcases this with e | e | e <;> rw [e]
        · refine ⟨b :: y1, y2, by rw [e1]; rfl, ?_⟩
          rw [lev_diff h]; omega
        · refine ⟨z1, z2, e2, ?_⟩
          have := near z1; omega
        · refine ⟨b :: w1, w2, by rw [e3]; rfl, ?_⟩
          rw [lev_diff h]
          have : lev (a :: (u ++ v)) y = lev (a :: u ++ v) y := rfl
          omega

/-- For words with at most one change the distance is the number of different places. -/
theorem lev_eq_ham (a b : α) (i j : Nat) {y : List α} (h : y.length = i + j) :
    lev (List.replicate i a ++ List.replicate j b) y = ham (List.replicate i a ++ List.replicate j b) y := by
  refine Nat.le_antisymm (lev_ham _ _ (by rw [List.length_append, List.length_replicate, List.length_replicate, h])) ?_
  obtain ⟨y1, y2, rfl, h1⟩ := lev_split (List.replicate i a) (List.replicate j b) y
  refine Nat.le_trans ?_ h1
  obtain ⟨a1, a2⟩ := lev_replicate a y1 i
  obtain ⟨b1, b2⟩ := lev_replicate b y2 j
  rw [List.length_append] at h
  by_cases hi : i ≤ y1.length
  · obtain ⟨z1, z2, rfl, hz⟩ : ∃ z1 z2, y1 = z1 ++ z2 ∧ z1.length = i :=
      ⟨y1.take i, y1.drop i, (List.take_append_drop i y1).symm, by rw [List.length_take]; omega⟩
    subst hz
    rw [List.length_append] at h a1
    have hj : j = (z2 ++ y2).length := by rw [List.length_append]; omega
    rw [List.append_assoc, ham_append _ _ _ _ (List.length_replicate ..)]
    have c1 := ham_replicate a z1
    have c2 := ham_replicate b (z2 ++ y2)
    rw [← hj] at c2
    rw [cnt_append] at a1 a2 c2
    have := cnt_le a z2
    omega
  · obtain ⟨z1, z2, rfl, hz⟩ : ∃ z1 z2, y2 = z1 ++ z2 ∧ z1.length = i - y1.length :=
      ⟨y2.take (i - y1.length), y2.drop (i - y1.length), (List.take_append_drop _ y2).symm, by rw [List.length_take]; omega⟩
    rw [List.length_append] at h b1
    have hi : i = (y1 ++ z1).length := by rw [List.length_append]; omega
    have hj : j = z2.length := by omega
    rw [← List.append_assoc, ham_append _ _ _ _ (by rw [List.length_replicate]; exact hi)]
    have c1 := ham_replicate a (y1 ++ z1)
    have c2 := ham_replicate b z2
    rw [← hi] at c1
    rw [← hj] at c2
    rw [cnt_append] at b1 b2 c1
    have := cnt_le b z1
    omega
end

section
variable {α : Type} [DecidableEq α]

theorem flat_word : ∀ (w : List α) (b : α), ch (b :: w) = 0 → b :: w = List.replicate (w.length + 1) b
  | [], _, _ => rfl
  | c :: w, b, h => by
    by_cases hb : b = c
    · subst hb
      rw [ch_cons_same] at h
      rw [List.length_cons, List.replicate_succ, ← flat_word w b h]
    · rw [ch_cons_other hb] at h; cases h

theorem first_change : ∀ (w : List α) (b : α), ch (b :: w) ≠ 0 →
    ∃ j c v, b :: w = List.replicate j b ++ b :: c :: v ∧ b ≠ c ∧ ch (b :: w) = ch (c :: v) + 1
  | [], _, h => absurd rfl h
  | c :: w, b, h => by
    by_cases hb : b = c
    · subst hb
      rw [ch_cons_same] at h ⊢
      obtain ⟨j, c, v, h1, h2, h3⟩ := first_change w b h
      exact ⟨j + 1, c, v, by rw [h1]; rfl, h2, h3⟩
    · exact ⟨0, c, w, rfl, hb, ch_cons_other hb w⟩

/-- Words with at most one change. -/
theorem lev_flat {x y : List α} (h : ch x ≤ 1) (hl : x.length = y.length) : lev x y = ham x y := by
  match x with
  | [] =>
    have := List.length_eq_zero_iff.mp hl.symm
    subst this
    exact lev_nil _
  | a :: w =>
    by_cases h0 : ch (a :: w) = 0
    · have h1 := flat_word w a h0
      have h2 := lev_eq_ham a a (w.length + 1) 0 (y := y) hl.symm
      rw [List.replicate_zero, List.append_nil, ← h1] at h2
      exact h2
    · obtain ⟨j, c, v, h1, _, h3⟩ := first_change w a h0
      have h4 := flat_word v c (by omega)
      have h5 : a :: w = List.replicate (j + 1) a ++ List.replicate (v.length + 1) c := by
        rw [h1, h4, List.replicate_succ' (n := j), List.append_assoc]; rfl
      rw [h5] at hl ⊢
      exact lev_eq_ham a c _ _ (by rw [← hl, List.length_append, List.length_replicate, List.length_replicate])

/-- Many words for which the distance is less than the number of different places. -/
theorem pattern {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) : ∀ {x : List α}, 2 ≤ ch x → ∃ (n : Nat) (T : List α → Prop), x.length = n + 3 ∧
    (∀ y, T y → x.length = y.length ∧ 3 ≤ ham x y ∧ lev x y + 1 ≤ ham x y) ∧
      ∀ h, Card (fun y => T y ∧ ham x y = h + 3) ((E.length - 1) * (choose n h * (E.length - 1) ^ h)) := by
  -- after the first change
  have mid : ∀ (b c : α) (v : List α), b ≠ c → ∀ j, ∃ T : List α → Prop,
      (∀ y, T y → (List.replicate j b ++ b :: c :: v).length = y.length ∧ 2 ≤ ham (List.replicate j b ++ b :: c :: v) y ∧
        lev (List.replicate j b ++ c :: v) y + 1 ≤ ham (List.replicate j b ++ b :: c :: v) y) ∧
      ∀ h, Card (fun y => T y ∧ ham (List.replicate j b ++ b :: c :: v) y = h + 2) ((E.length - 1) * (choose (v.length + j) h * (E.length - 1) ^ h)) := by
    intro b c v hb j
    induction j with
    | zero =>
      refine ⟨fun y => ∃ z w, y = c :: z :: w ∧ z ≠ c ∧ v.length = w.length, ?_, ?_⟩
      · rintro y ⟨z, w, rfl, hz, hl⟩
        show (b :: c :: v).length = _ ∧ 2 ≤ ham (b :: c :: v) _ ∧ lev (c :: v) _ + 1 ≤ ham (b :: c :: v) _
        rw [ham_other hb, ham_other (Ne.symm hz), lev_same]
        have h1 := (lev_near _ v w rfl).1 z
        have h2 := lev_ham v w hl
        refine ⟨by simp only [List.length_cons, hl], by omega, by omega⟩
      · intro h
        refine (card_same (card_other hE hE' (card_ham hE hE' v h) c) c).congr (fun y => ⟨?_, ?_⟩)
        · rintro ⟨_, rfl, z, w, rfl, hz, hl, hw⟩
          refine ⟨⟨z, w, rfl, hz, hl⟩, ?_⟩
          show ham (b :: c :: v) _ = _
          rw [ham_other hb, ham_other (Ne.symm hz), hw]
        · rintro ⟨⟨z, w, rfl, hz, hl⟩, hw⟩
          refine ⟨_, rfl, z, w, rfl, hz, hl, ?_⟩
          have hw : ham (b :: c :: v) (c :: z :: w) = h + 2 := hw
          rw [ham_other hb, ham_other (Ne.symm hz)] at hw
          omega
    | succ j ih =>
      obtain ⟨T, h1, h2⟩ := ih
      refine ⟨fun y => ∃ e v, y = e :: v ∧ T v, ?_, pascal hE hE' h2 (fun y hy => (h1 y hy).2.1) b⟩
      rintro y ⟨e, w, rfl, hw⟩
      obtain ⟨h3, h4, h5⟩ := h1 w hw
      have h6 := lev_pair b e (List.replicate j b ++ c :: v) w
      show (b :: (List.replicate j b ++ b :: c :: v)).length = _ ∧ 2 ≤ (if b = e then 0 else 1) + ham (List.replicate j b ++ b :: c :: v) w ∧
        lev (b :: (List.replicate j b ++ c :: v)) (e :: w) + 1 ≤ (if b = e then 0 else 1) + ham (List.replicate j b ++ b :: c :: v) w
      exact ⟨congrArg (· + 1) h3, by omega, by omega⟩
  intro x
  induction x with
  | nil => intro h; exact absurd h (by show ¬ 2 ≤ 0; omega)
  | cons a w ih =>
    intro h
    by_cases h0 : 2 ≤ ch w
    · obtain ⟨n, T, h1, h2, h3⟩ := ih h0
      refine ⟨n + 1, fun y => ∃ e v, y = e :: v ∧ T v, by rw [List.length_cons, h1], ?_, pascal hE hE' h3 (fun y hy => (h2 y hy).2.1) a⟩
      rintro y ⟨e, z, rfl, hz⟩
      obtain ⟨h4, h5, h6⟩ := h2 z hz
      have h7 := lev_pair a e w z
      show _ ∧ 3 ≤ (if a = e then 0 else 1) + ham w z ∧ lev (a :: w) (e :: z) + 1 ≤ (if a = e then 0 else 1) + ham w z
      exact ⟨congrArg (· + 1) h4, by omega, by omega⟩
    · match w, h, h0 with
      | [], h, _ => exact absurd h (by show ¬ 2 ≤ 0; omega)
      | b :: w, h, h0 =>
        have hab : a ≠ b := fun e => by subst e; rw [ch_cons_same] at h; exact h0 h
        rw [ch_cons_other hab] at h
        obtain ⟨j, c, v, h1, hb, _⟩ := first_change w b (by omega)
        obtain ⟨T, h2, h3⟩ := mid b c v hb j
        rw [h1]
        refine ⟨v.length + j, fun y => ∃ v, y = b :: v ∧ T v, ?_, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, List.length_replicate]; omega
        · rintro y ⟨z, rfl, hz⟩
          obtain ⟨h4, h5, h6⟩ := h2 z hz
          rw [ham_other hab]
          have h7 : lev (a :: (List.replicate j b ++ b :: c :: v)) (b :: z) ≤ 1 + lev (List.replicate j b ++ b :: c :: v) (b :: z) := by
            rw [lev_diff hab]; omega
          have h8 : List.replicate j b ++ b :: c :: v = b :: (List.replicate j b ++ c :: v) := by
            rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
          have h9 : lev (List.replicate j b ++ b :: c :: v) (b :: z) = lev (List.replicate j b ++ c :: v) z := by rw [h8, lev_same]
          exact ⟨congrArg (· + 1) h4, by omega, by omega⟩
        · intro h
          refine (card_same (h3 h) b).congr (fun y => ⟨?_, ?_⟩)
          · rintro ⟨z, rfl, h4, h5⟩; exact ⟨⟨z, rfl, h4⟩, by rw [ham_other hab, h5]⟩
          · rintro ⟨⟨z, rfl, h4⟩, h5⟩; rw [ham_other hab] at h5; exact ⟨z, rfl, h4, by omega⟩

/-! ### Binomial coefficients -/

theorem absorb : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, 0 => by
    have h : 1 * choose (n + 1) 1 = (n + 1) * choose n 0 := absorb n 0
    show 1 * (choose (n + 1) 0 + choose (n + 1) 1) = _
    rw [choose_zero] at h ⊢
    omega
  | n + 1, k + 1 => by
    have h1 := absorb n k
    have h2 := absorb n (k + 1)
    show (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) = (n + 2) * choose (n + 1) (k + 1)
    have h3 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    grind

theorem choose_step (n k : Nat) (h : k ≤ n) : (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := absorb n k
  have h2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
  rw [h2, Nat.mul_add] at h1
  have h3 : (n + 1) * choose n k = (n - k) * choose n k + (k + 1) * choose n k := by rw [← Nat.add_mul]; congr 1; omega
  omega

theorem choose_self : ∀ n, choose n n = 1 ∧ ∀ k, n < k → choose n k = 0
  | 0 => ⟨rfl, fun k h => by match k, h with | k + 1, _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := choose_self n
    refine ⟨?_, fun k h => ?_⟩
    · show choose n n + choose n (n + 1) = 1
      rw [h1, h2 _ (Nat.lt_succ_self n)]
    · match k, h with
      | k + 1, h =>
        show choose n k + choose n (k + 1) = 0
        rw [h2 k (by omega), h2 (k + 1) (by omega)]

theorem shrink {n q M : Nat} (h : (n + 1) * M ≤ (q + 1) * (M + 1)) : M * choose (n + 1) (q + 1) ≤ (M + 1) * choose n q := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos n)
  have h1 := absorb n q
  have h2 := Nat.mul_le_mul_right (choose (n + 1) (q + 1)) h
  calc (n + 1) * (M * choose (n + 1) (q + 1)) = (n + 1) * M * choose (n + 1) (q + 1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (q + 1) * (M + 1) * choose (n + 1) (q + 1) := h2
    _ = (M + 1) * ((q + 1) * choose (n + 1) (q + 1)) := by grind
    _ = (n + 1) * ((M + 1) * choose n q) := by rw [h1]; grind
end

section
variable {α : Type} [DecidableEq α]

/-! ### Distances close to the length -/

/-- The number of words that differ from a word of length `L` in `h` places. -/
def shell (m L h : Nat) : Nat := choose L h * m ^ h

/-- The sum for `p + 1`, …, `p + j` places. -/
def beyond (m L p : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => beyond m L p j + shell m L (p + j + 1)

theorem card_beyond {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (x : List α) (p : Nat) : ∀ j,
    Card (fun y => x.length = y.length ∧ p < ham x y ∧ ham x y ≤ p + j) (beyond (E.length - 1) x.length p j)
  | 0 => card_none (fun y ⟨_, h1, h2⟩ => by omega)
  | j + 1 => by
    refine ((card_beyond hE hE' x p j).or (card_ham hE hE' x (p + j + 1)) (fun y h h' => by omega)).congr (fun y => ?_)
    omega

/-- Consecutive numbers decrease by a factor of at least `M² + M + 1`, where `M = m + 1`. -/
theorem shell_step {m L p h : Nat} (hm : 1 ≤ m) (hL : (m + 1) ^ 3 * (L - p) ≤ L) (hp : p ≤ h) (hh : h < L) :
    ((m + 1) * (m + 2) + 1) * shell m L (h + 1) ≤ shell m L h := by
  obtain ⟨s, hs⟩ : ∃ s, L = p + s := ⟨L - p, by omega⟩
  have hs0 : 0 < s := by omega
  rw [show L - p = s by omega] at hL
  have h1 : (h + 1) * shell m L (h + 1) = (L - h) * m * shell m L h := by
    unfold shell
    calc (h + 1) * (choose L (h + 1) * m ^ (h + 1)) = (h + 1) * choose L (h + 1) * m ^ (h + 1) := (Nat.mul_assoc _ _ _).symm
      _ = (L - h) * choose L h * m ^ (h + 1) := by rw [choose_step L h (by omega)]
      _ = (L - h) * m * (choose L h * m ^ h) := by rw [Nat.pow_succ]; grind
  have h2 : m * ((m + 1) * (m + 2) + 1) * s ≤ h + 1 := by
    have : (m + 1) ^ 3 * s = m * ((m + 1) * (m + 2) + 1) * s + s := by grind
    omega
  have h3 : (L - h) * m * shell m L h ≤ s * m * shell m L h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h4 := Nat.mul_le_mul_right (shell m L (h + 1)) h2
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hs0 hm)
  calc s * m * (((m + 1) * (m + 2) + 1) * shell m L (h + 1)) = m * ((m + 1) * (m + 2) + 1) * s * shell m L (h + 1) := by grind
    _ ≤ (h + 1) * shell m L (h + 1) := h4
    _ = (L - h) * m * shell m L h := h1
    _ ≤ s * m * shell m L h := h3

theorem beyond_le {m L p : Nat} (hm : 1 ≤ m) (hL : (m + 1) ^ 3 * (L - p) ≤ L) : ∀ j, p + j ≤ L →
    (m + 1) * (m + 2) * beyond m L p j + shell m L (p + j) ≤ shell m L p
  | 0, _ => by show _ * 0 + _ ≤ _; rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
  | j + 1, h => by
    have h1 := beyond_le hm hL j (by omega)
    have h2 := shell_step (h := p + j) hm hL (by omega) (by omega)
    show (m + 1) * (m + 2) * (beyond m L p j + shell m L (p + j + 1)) + shell m L (p + j + 1) ≤ _
    rw [Nat.mul_add]
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-- The words of `pattern` are at least a fixed part of all words. -/
theorem shell_part {m n q : Nat} (h : (m + 1) ^ 3 * (n - q) ≤ n + 3) (hm : 1 ≤ m) (hq : q ≤ n) :
    shell m (n + 3) (q + 3) ≤ (m + 1) * (m + 2) * (m * shell m n q) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = q + s := ⟨n - q, by omega⟩
  rw [show q + s - q = s by omega] at h
  have hs : (m + 2) * s ≤ q + s + 1 := by
    by_cases h0 : s = 0
    · subst h0; omega
    · have h1 : (m + 1) ^ 3 * s = (m + 2) * s + (m * m * m + 3 * (m * m) + 2 * m - 1) * s := by
        rw [← Nat.add_mul]; congr 1
        have : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by grind
        omega
      have h2 : 2 * 1 ≤ (m * m * m + 3 * (m * m) + 2 * m - 1) * s := Nat.mul_le_mul (by have := Nat.mul_pos hm hm; omega) (by omega)
      omega
  have e : ∀ i, (q + s + i + 1) * (m + 1) ≤ (q + i + 1) * (m + 1 + 1) := by
    intro i
    have h1 : (q + s + i + 1) * (m + 1) + (q + s + i + 1) = (q + i + 1) * (m + 1 + 1) + (m + 2) * s := by grind
    omega
  have h1 := shrink (e 0)
  have h2 := shrink (e 1)
  have h3 := shrink (e 2)
  have h4 : (m + 1) * ((m + 1) * ((m + 1) * choose (q + s + 3) (q + 3))) ≤ (m + 2) * ((m + 2) * ((m + 2) * choose (q + s) q)) := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)) ?_
    rw [Nat.mul_left_comm (m + 1) (m + 1 + 1), Nat.mul_left_comm (m + 1) (m + 1 + 1)]
    refine Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ h2) ?_)
    rw [Nat.mul_left_comm (m + 1) (m + 1 + 1)]
    exact Nat.mul_le_mul_left _ h1
  have h6 : m * (m + 2) ≤ (m + 1) * (m + 1) := by
    have : (m + 1) * (m + 1) = m * (m + 2) + 1 := by grind
    omega
  have h5 : m * m * choose (q + s + 3) (q + 3) ≤ (m + 1) * (m + 2) * choose (q + s) q := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 2) * (m + 2) from Nat.mul_pos (by omega) (by omega))
    calc (m + 2) * (m + 2) * (m * m * choose (q + s + 3) (q + 3)) = (m * (m + 2)) * (m * (m + 2)) * choose (q + s + 3) (q + 3) := by grind
      _ ≤ ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) * choose (q + s + 3) (q + 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h6 h6)
      _ = (m + 1) * ((m + 1) * ((m + 1) * ((m + 1) * choose (q + s + 3) (q + 3)))) := by grind
      _ ≤ (m + 1) * ((m + 2) * ((m + 2) * ((m + 2) * choose (q + s) q))) := Nat.mul_le_mul_left _ h4
      _ = (m + 2) * (m + 2) * ((m + 1) * (m + 2) * choose (q + s) q) := by grind
  unfold shell
  calc choose (q + s + 3) (q + 3) * m ^ (q + 3) = m * m * choose (q + s + 3) (q + 3) * (m * m ^ q) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; grind
    _ ≤ (m + 1) * (m + 2) * choose (q + s) q * (m * m ^ q) := Nat.mul_le_mul_right _ h5
    _ = _ := by grind

theorem Card.le {A : Type} {P Q : A → Prop} {n m : Nat} (h : Card P n) (h' : Card Q m) (e : ∀ a, P a → Q a) : n ≤ m := by
  obtain ⟨k, _, h1⟩ := h'.diff h e
  omega

/-- The bound for distances close to the length, and the words for which it is attained. -/
theorem end_bound {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E) (hM : 2 ≤ E.length) {p n : Nat} {x : List α} (hp : p ≤ x.length)
    (hL : E.length ^ 3 * (x.length - p) ≤ x.length) (hn : Card (fun y => x.length = y.length ∧ lev x y = p) n) :
    n ≤ choose x.length p * (E.length - 1) ^ p ∧ (n = choose x.length p * (E.length - 1) ^ p ↔ ch x ≤ 1) := by
  by_cases hc : ch x ≤ 1
  · have h1 := (card_ham hE hE' x p).unique (hn.congr (fun y => and_congr_right (fun h => by rw [lev_flat hc h])))
    exact ⟨by omega, fun _ => hc, fun _ => h1.symm⟩
  · obtain ⟨k, T, h1, h2, h3⟩ := pattern hE hE' (show 2 ≤ ch x by omega)
    obtain ⟨m, hm⟩ : ∃ m, E.length = m + 1 := ⟨E.length - 1, by omega⟩
    rw [hm] at hL h3 ⊢
    have c1 := card_ham hE hE' x p
    have c2 := card_beyond hE hE' x p (x.length - p)
    rw [hm] at c1 c2
    rw [Nat.add_sub_cancel] at h3 c1 c2 ⊢
    have hm1 : 1 ≤ m := by omega
    have hp3 : 3 ≤ p := by
      have : 8 * (x.length - p) ≤ (m + 1) ^ 3 * (x.length - p) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ m + 1 by omega) 3)
      omega
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
    have c3 := h3 q
    have b1 := beyond_le hm1 hL (x.length - (q + 3)) (by omega)
    have b2 := shell_part (n := k) (q := q) (by rw [← h1, show k - q = x.length - (q + 3) by omega]; exact hL) hm1 (by omega)
    rw [← h1] at b2
    have b3 : 1 ≤ shell m x.length (q + 3 + (x.length - (q + 3))) := by
      rw [show q + 3 + (x.length - (q + 3)) = x.length by omega]
      unfold shell
      rw [(choose_self _).1, Nat.one_mul]
      exact Nat.pow_pos hm1
    have b4 : n + m * shell m k q ≤ shell m x.length (q + 3) + beyond m x.length (q + 3) (x.length - (q + 3)) := by
      refine (hn.or c3 ?_).le (c1.or c2 (fun y h h' => by omega)) ?_
      · rintro y ⟨_, h4⟩ ⟨h5, h6⟩
        have := (h2 y h5).2.2
        omega
      · rintro y (⟨h4, h5⟩ | ⟨h5, h6⟩)
        · have h6 := lev_ham x y h4
          have h7 := ham_le x y
          by_cases h8 : ham x y = q + 3
          · exact .inl ⟨h4, h8⟩
          · exact .inr ⟨h4, by omega, by omega⟩
        · exact .inl ⟨(h2 y h5).1, h6⟩
    have b5 : beyond m x.length (q + 3) (x.length - (q + 3)) < m * shell m k q := by
      refine Nat.lt_of_mul_lt_mul_left (a := (m + 1) * (m + 2)) ?_
      omega
    have b6 : shell m x.length (q + 3) = choose x.length (q + 3) * m ^ (q + 3) := rfl
    exact ⟨by omega, fun h => by omega, fun h => absurd h hc⟩
end

section
variable {α : Type} [DecidableEq α]

/-! ### The word `a b … b a` -/

/-- The word with the letter `a` at both ends and `k` letters `b` between them. -/
def arch (a b : α) (k : Nat) : List α := a :: (List.replicate k b ++ [a])

omit [DecidableEq α] in
theorem arch_length (a b : α) (k : Nat) : (arch a b k).length = k + 2 := by
  rw [arch, List.length_cons, List.length_append, List.length_replicate]; rfl

theorem ham_arch {a b : α} (hab : a ≠ b) {k : Nat} {y : List α} (h : y.length = k + 2) :
    ham (arch a b k) y + cnt b y + (if y.head? = some a then 1 else 0) + (if y.getLast? = some a then 1 else 0) =
      k + 2 + (if y.head? = some b then 1 else 0) + (if y.getLast? = some b then 1 else 0) := by
  match y, h with
  | e :: y, h =>
    rcases List.eq_nil_or_concat y with rfl | ⟨w, e', rfl⟩
    · simp at h
    · rw [List.concat_eq_append] at h ⊢
      have hw : w.length = k := by simp at h; exact h
      subst hw
      have h1 := ham_replicate b w
      have h2 : ham (arch a b w.length) (e :: (w ++ [e'])) = (if a = e then 0 else 1) + (ham (List.replicate w.length b) w + ((if a = e' then 0 else 1) + 0)) := by
        show (if a = e then 0 else 1) + ham (List.replicate w.length b ++ [a]) (w ++ [e']) = _
        rw [ham_append _ _ _ _ (List.length_replicate ..)]; rfl
      have h3 : cnt b (e :: (w ++ [e'])) = (if b = e then 1 else 0) + (cnt b w + ((if b = e' then 1 else 0) + 0)) := by
        show (if b = e then 1 else 0) + cnt b (w ++ [e']) = _
        rw [cnt_append]; rfl
      have h4 : (e :: (w ++ [e'])).head? = some e := rfl
      have h5 : (e :: (w ++ [e'])).getLast? = some e' := by rw [← List.cons_append, List.getLast?_append]; rfl
      rw [h2, h3, h4, h5]
      have i1 : (some e = some a) = (a = e) := propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
      have i2 : (some e = some b) = (b = e) := propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
      have i3 : (some e' = some a) = (a = e') := propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
      have i4 : (some e' = some b) = (b = e') := propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
      simp only [i1, i2, i3, i4]
      by_cases c1 : a = e
      · by_cases c2 : a = e'
        · subst c1; subst c2; simp only [ite_true, ite_eq_right (Ne.symm hab)]; omega
        · subst c1; simp only [ite_true, ite_eq_right c2, ite_eq_right (Ne.symm hab)]; split <;> omega
      · by_cases c2 : a = e'
        · subst c2; simp only [ite_true, ite_eq_right c1, ite_eq_right (Ne.symm hab)]; split <;> omega
        · simp only [ite_eq_right c1, ite_eq_right c2]; split <;> split <;> omega

theorem lev_letter (a : α) (z : List α) : z.length ≤ 1 + lev [a] z ∧ 1 ≤ z.length + lev [a] z ∧ (cnt a z = 0 → z.length ≤ lev [a] z) := by
  refine ⟨lev_length [a] z, lev_length' [a] z, fun h => ?_⟩
  have := (lev_replicate a z 1).1
  rw [h] at this; exact this

theorem lev_one_one (a e : α) : lev [a] [e] = if a = e then 0 else 1 := by
  by_cases h : a = e
  · subst h; rw [lev_same, ite_eq_left rfl, lev_nil]; rfl
  · rw [lev_diff h, ite_eq_right h, lev_nil]; rfl

omit [DecidableEq α] in
theorem from_right (z : List α) : z = [] ∨ (∃ e, z = [e]) ∨ ∃ r f e, z = r ++ [f, e] := by
  rcases List.eq_nil_or_concat z with h | ⟨r, e, h⟩
  · exact .inl h
  · rcases List.eq_nil_or_concat r with h' | ⟨r', f, h'⟩
    · subst h'; exact .inr (.inl ⟨e, h⟩)
    · subst h'; exact .inr (.inr ⟨r', f, e, by rw [h]; simp⟩)

/-- The distance is the number of different places or one less, and the words for which it is less. -/
theorem lev_arch {a b : α} (hab : a ≠ b) {k : Nat} {y : List α} (h : y.length = k + 2) :
    ham (arch a b k) y ≤ lev (arch a b k) y + 1 ∧ (lev (arch a b k) y < ham (arch a b k) y →
      (∃ z e, y = b :: (z ++ [a, e]) ∧ e ≠ a) ∨ (∃ e z, y = e :: a :: (z ++ [b]) ∧ e ≠ a)) := by
  have h1 := ham_arch hab h
  obtain ⟨z1, y', rfl, h2⟩ := lev_split [a] (List.replicate k b ++ [a]) y
  obtain ⟨z2, z3, rfl, h3⟩ := lev_split (List.replicate k b) [a] y'
  have h2 : lev [a] z1 + lev (List.replicate k b ++ [a]) (z2 ++ z3) ≤ lev (arch a b k) (z1 ++ (z2 ++ z3)) := h2
  obtain ⟨p1, p2, p3⟩ := lev_letter a z1
  obtain ⟨q1, q2, q3⟩ := lev_letter a z3
  obtain ⟨r1, r2⟩ := lev_replicate b z2 k
  rw [cnt_append, cnt_append] at h1
  rw [List.length_append, List.length_append] at h
  -- the first and the last letter
  have f : (z1 = [] ∧ lev [a] z1 = 1 ∧ cnt b z1 = 0) ∨
      (∃ e r, z1 = e :: r ∧ (z1 ++ (z2 ++ z3)).head? = some e ∧ (if some e = some b then 1 else 0) ≤ cnt b z1 ∧
        (r = [] → lev [a] z1 + (if some e = some a then 1 else 0) = 1)) := by
    match z1 with
    | [] => exact .inl ⟨rfl, by rw [lev_nil']; rfl, rfl⟩
    | e :: r =>
      refine .inr ⟨e, r, rfl, rfl, ?_, ?_⟩
      · show _ ≤ (if b = e then 1 else 0) + cnt b r
        by_cases c : b = e
        · subst c; simp
        · rw [ite_eq_right (fun c' => c (Option.some.inj c').symm)]; exact Nat.zero_le _
      · rintro rfl
        rw [lev_one_one]
        by_cases c : a = e
        · subst c; simp
        · rw [ite_eq_right c, ite_eq_right (fun c' => c (Option.some.inj c').symm)]
  have g : (z3 = [] ∧ lev [a] z3 = 1 ∧ cnt b z3 = 0) ∨
      (∃ e r, z3 = r ++ [e] ∧ (z1 ++ (z2 ++ z3)).getLast? = some e ∧ (if some e = some b then 1 else 0) ≤ cnt b z3 ∧
        (r = [] → lev [a] z3 + (if some e = some a then 1 else 0) = 1)) := by
    rcases List.eq_nil_or_concat z3 with rfl | ⟨r, e, rfl⟩
    · exact .inl ⟨rfl, by rw [lev_nil']; rfl, rfl⟩
    · rw [List.concat_eq_append]
      refine .inr ⟨e, r, rfl, ?_, ?_, ?_⟩
      · rw [← List.append_assoc, ← List.append_assoc, List.getLast?_append]; rfl
      · rw [cnt_append]
        show _ ≤ cnt b r + ((if b = e then 1 else 0) + 0)
        by_cases c : b = e
        · subst c; simp
        · rw [ite_eq_right (fun c' => c (Option.some.inj c').symm)]; exact Nat.zero_le _
      · rintro rfl
        rw [List.nil_append, lev_one_one]
        by_cases c : a = e
        · subst c; simp
        · rw [ite_eq_right c, ite_eq_right (fun c' => c (Option.some.inj c').symm)]
  have both : ∀ o : Option α, (if o = some a then 1 else 0) + (if o = some b then 1 else 0) ≤ 1 := by
    intro o
    by_cases c : o = some a
    · subst c; rw [ite_eq_right (fun c' => hab (Option.some.inj c'))]; split <;> omega
    · rw [ite_eq_right c]; split <;> omega
  have hh := both (z1 ++ (z2 ++ z3)).head?
  have hl := both (z1 ++ (z2 ++ z3)).getLast?
  generalize hD : lev (arch a b k) (z1 ++ (z2 ++ z3)) = D at *
  generalize hd : ham (arch a b k) (z1 ++ (z2 ++ z3)) = d at *
  generalize lev (List.replicate k b ++ [a]) (z2 ++ z3) = D' at *
  generalize lev (List.replicate k b) z2 = D2 at *
  generalize hy : (z1 ++ (z2 ++ z3)).head? = o at *
  generalize hy' : (z1 ++ (z2 ++ z3)).getLast? = o' at *
  rcases f with ⟨f1, f2, f3⟩ | ⟨e, r, f1, rfl, f3, f4⟩ <;> rcases g with ⟨g1, g2, g3⟩ | ⟨e', r', g1, rfl, g3, g4⟩
  · subst f1; subst g1
    simp only [List.length_nil] at *
    exact ⟨by omega, fun _ => by omega⟩
  · subst f1
    simp only [List.length_nil] at *
    by_cases c : r' = []
    · subst c; subst g1; have := g4 rfl
      simp only [List.nil_append, List.length_cons, List.length_nil] at *
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨u, f, rfl⟩ : ∃ u f, r' = u ++ [f] := by
        rcases List.eq_nil_or_concat r' with h | ⟨u, f, h⟩
        · exact absurd h c
        · exact ⟨u, f, by rw [h, List.concat_eq_append]⟩
      have c' : z3.length = u.length + 2 := by rw [g1]; simp
      refine ⟨by omega, fun hlt => .inl ?_⟩
      have c1 : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst c1
      have c2 : cnt a z3 ≠ 0 := fun h => by have := q3 h; omega
      have c3 : o = some b := Classical.byContradiction (fun h => by rw [ite_eq_right h] at h1; omega)
      have c4 : e' ≠ a := fun h => by subst h; rw [ite_eq_left rfl] at h1; omega
      have c5 : f = a := Classical.byContradiction (fun h => c2 (by
        rw [g1]
        show (if a = f then 1 else 0) + ((if a = e' then 1 else 0) + 0) = 0
        rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm c4)]))
      subst c5; subst g1
      match z2, hy with
      | [], hy => rw [c3] at hy; exact absurd (Option.some.inj hy) hab
      | b' :: z, hy => rw [c3] at hy; have := Option.some.inj hy; subst this; exact ⟨z, e', rfl, c4⟩
  · subst g1
    simp only [List.length_nil] at *
    match r, f1 with
    | [], f1 =>
      subst f1; have := f4 rfl
      simp only [List.length_cons, List.length_nil] at *
      exact ⟨by omega, fun _ => by omega⟩
    | f :: u, f1 =>
      have c' : z1.length = u.length + 2 := by rw [f1]; simp
      refine ⟨by omega, fun hlt => .inr ?_⟩
      have c1 : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst c1
      have c2 : cnt a z1 ≠ 0 := fun h => by have := p3 h; omega
      have c3 : o' = some b := Classical.byContradiction (fun h => by rw [ite_eq_right h] at h1; omega)
      have c4 : e ≠ a := fun h => by subst h; rw [ite_eq_left rfl] at h1; omega
      have c5 : f = a := Classical.byContradiction (fun h => c2 (by
        rw [f1]
        show (if a = e then 1 else 0) + ((if a = f then 1 else 0) + 0) = 0
        rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm c4)]))
      subst c5; subst f1
      rcases List.eq_nil_or_concat z2 with rfl | ⟨z, b', rfl⟩
      · rw [c3] at hy'; exact absurd (Option.some.inj hy') hab
      · rw [List.concat_eq_append] at hy' ⊢
        rw [c3, List.append_nil, List.getLast?_append, List.getLast?_append] at hy'
        have := Option.some.inj hy'; subst this
        exact ⟨e, z, by rw [List.append_nil]; rfl, c4⟩
  · have c1 : 1 ≤ z1.length := by rw [f1]; simp
    have c3 : 1 ≤ z3.length := by rw [g1]; simp
    have d1 : z1.length = 1 → lev [a] z1 + (if some e = some a then 1 else 0) = 1 := fun h => f4 (by rw [f1] at h; exact List.length_eq_zero_iff.mp (Nat.succ.inj h))
    have d3 : z3.length = 1 → lev [a] z3 + (if some e' = some a then 1 else 0) = 1 := fun h => g4 (by rw [g1, List.length_append] at h; exact List.length_eq_zero_iff.mp (Nat.succ.inj h))
    by_cases i1 : z1.length = 1 <;> by_cases i3 : z3.length = 1
    · have := d1 i1; have := d3 i3; exact ⟨by omega, fun _ => by omega⟩
    · have := d1 i1; exact ⟨by omega, fun _ => by omega⟩
    · have := d3 i3; exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
end

section
variable {α : Type} [DecidableEq α]

theorem lev_front (a b : α) (u v : List α) : lev (a :: u) v ≤ lev u v + 1 ∧ lev u (b :: v) ≤ lev u v + 1 :=
  ⟨(lev_near _ u v rfl).2.1 a, (lev_near _ u v rfl).1 b⟩

theorem lev_back (a b : α) (u v : List α) : lev (u ++ [a]) v ≤ lev u v + 1 ∧ lev u (v ++ [b]) ≤ lev u v + 1 := by
  have h : ∀ (c : α) (w z : List α), lev (w ++ [c]) z ≤ lev w z + 1 := fun c w z => by
    have := lev_step (Step.delete w c []) z
    rwa [List.append_nil] at this
  exact ⟨h a u v, by rw [lev_comm u, lev_comm u]; exact h b v u⟩

/-- For these words the distance is smaller. -/
theorem lev_arch_less {a b : α} (hab : a ≠ b) {k : Nat} {y : List α} (h : y.length = k + 2)
    (hy : (∃ z e, y = b :: (z ++ [a, e]) ∧ e ≠ a) ∨ (∃ e z, y = e :: a :: (z ++ [b]) ∧ e ≠ a)) : lev (arch a b k) y + 1 ≤ ham (arch a b k) y := by
  have h1 := ham_arch hab h
  rcases hy with ⟨z, e, rfl, he⟩ | ⟨e, z, rfl, he⟩
  · have hz : z.length + 1 = k := by simp at h; omega
    have h2 := (lev_front a b (List.replicate k b ++ [a]) (b :: (z ++ [a, e]))).1
    have h3 := (lev_back a e (List.replicate k b ++ [a]) (b :: (z ++ [a]))).2
    have h4 := lev_ham (List.replicate k b ++ [a]) ((b :: z) ++ [a]) (by simp; omega)
    rw [ham_append _ _ _ _ (by rw [List.length_replicate, List.length_cons, hz])] at h4
    have h5 := ham_replicate b (b :: z)
    rw [List.length_cons, hz] at h5
    have h6 : cnt b (b :: (z ++ [a, e])) = cnt b (b :: z) + (if b = e then 1 else 0) := by
      show (if b = b then 1 else 0) + cnt b (z ++ [a, e]) = (if b = b then 1 else 0) + cnt b z + _
      rw [cnt_append]
      show _ + (cnt b z + ((if b = a then 1 else 0) + ((if b = e then 1 else 0) + 0))) = _
      rw [ite_eq_right (Ne.symm hab)]; omega
    have h7 : (b :: (z ++ [a, e])).getLast? = some e := by
      rw [show b :: (z ++ [a, e]) = (b :: (z ++ [a])) ++ [e] by simp, List.getLast?_append]; rfl
    have h8 : (b :: (z ++ [a, e])).head? = some b := rfl
    have h9 : b :: (z ++ [a, e]) = (b :: (z ++ [a])) ++ [e] := by simp
    have h10 : ham [a] [a] = 0 := by rw [ham_same]; rfl
    have h11 : (b :: z) ++ [a] = b :: (z ++ [a]) := rfl
    rw [h6, h7, h8, ite_eq_right (fun c => hab (Option.some.inj c).symm), ite_eq_right (fun c => he (Option.some.inj c)), ite_eq_left rfl] at h1
    rw [← h9] at h3
    rw [h10, h11] at h4
    have h12 : lev (arch a b k) (b :: (z ++ [a, e])) ≤ lev (List.replicate k b ++ [a]) (b :: (z ++ [a, e])) + 1 := h2
    have h13 : (if b = e then 1 else 0) = (if some e = some b then 1 else 0) := by
      by_cases c : b = e
      · subst c; simp
      · rw [ite_eq_right c, ite_eq_right (fun c' => c (Option.some.inj c').symm)]
    omega
  · have hz : z.length + 1 = k := by simp at h; omega
    have h2 := (lev_front a e (arch a b k) (a :: (z ++ [b]))).2
    have h3 := (lev_back a b (a :: List.replicate k b) (a :: (z ++ [b]))).1
    have h4 := lev_ham (a :: List.replicate k b) (a :: (z ++ [b])) (by simp; omega)
    rw [ham_same] at h4
    have h5 := ham_replicate b (z ++ [b])
    rw [List.length_append, List.length_singleton, hz] at h5
    have h6 : cnt b (e :: a :: (z ++ [b])) = (if b = e then 1 else 0) + cnt b (z ++ [b]) := by
      show (if b = e then 1 else 0) + ((if b = a then 1 else 0) + _) = _
      rw [ite_eq_right (Ne.symm hab), Nat.zero_add]
    have h7 : (e :: a :: (z ++ [b])).getLast? = some b := by
      rw [show e :: a :: (z ++ [b]) = (e :: a :: z) ++ [b] by simp, List.getLast?_append]; rfl
    have h8 : (e :: a :: (z ++ [b])).head? = some e := rfl
    rw [h6, h7, h8, ite_eq_right (fun c => hab (Option.some.inj c).symm), ite_eq_right (fun c => he (Option.some.inj c)), ite_eq_left rfl] at h1
    have h12 : lev (arch a b k) (a :: (z ++ [b])) ≤ lev (a :: List.replicate k b) (a :: (z ++ [b])) + 1 := h3
    have h13 : (if b = e then 1 else 0) = (if some e = some b then 1 else 0) := by
      by_cases c : b = e
      · subst c; simp
      · rw [ite_eq_right c, ite_eq_right (fun c' => c (Option.some.inj c').symm)]
    omega

/-! ### The number of these words -/

section
variable {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

include hE hE' in
/-- Words with `j` free letters in front of an end with a property `T`. -/
theorem card_free (b : α) {u : List α} {T : List α → Prop} {c t : Nat} (H : Card T c) (ht : ∀ v, T v → ham u v = t) :
    ∀ j h, Card (fun y => (∃ z v, y = z ++ v ∧ z.length = j ∧ T v) ∧ ham (List.replicate j b ++ u) y = h + t) (c * (choose j h * (E.length - 1) ^ h))
  | 0, h => by
    match h with
    | 0 =>
      rw [choose_zero, Nat.pow_zero, Nat.mul_one]
      refine H.congr (fun y => ⟨fun h => ⟨⟨[], y, rfl, rfl, h⟩, ?_⟩, ?_⟩)
      · rw [Nat.zero_add]; exact ht y h
      · rintro ⟨⟨z, v, rfl, hz, h⟩, _⟩
        rw [List.length_eq_zero_iff.mp hz]; exact h
    | h + 1 =>
      rw [show choose 0 (h + 1) = 0 from rfl, Nat.zero_mul, Nat.mul_zero]
      refine card_none ?_
      rintro y ⟨⟨z, v, rfl, hz, h1⟩, h2⟩
      rw [List.length_eq_zero_iff.mp hz] at h2
      have h2 : ham u v = h + 1 + t := h2
      rw [ht v h1] at h2; omega
  | j + 1, h => by
    refine (pascal hE hE' (card_free b H ht j) ?_ b h).congr (fun y => and_congr_left (fun _ => ⟨?_, ?_⟩))
    · rintro y ⟨z, v, rfl, hz, h1⟩
      rw [ham_append _ _ _ _ (by rw [List.length_replicate, hz]), ht v h1]; exact Nat.le_add_left _ _
    · rintro ⟨e, w, rfl, z, v, rfl, hz, h1⟩; exact ⟨e :: z, v, rfl, congrArg (· + 1) hz, h1⟩
    · rintro ⟨z, v, rfl, hz, h1⟩
      match z, hz with
      | e :: z, hz => exact ⟨e, z ++ v, rfl, z, v, rfl, Nat.succ.inj hz, h1⟩

/-- The words of `lev_arch_less`. -/
def Better (a b : α) (y : List α) : Prop := (∃ z e, y = b :: (z ++ [a, e]) ∧ e ≠ a) ∨ (∃ e z, y = e :: a :: (z ++ [b]) ∧ e ≠ a)

/-- The number of words with both differences. -/
def twice (n m : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => choose n h * m ^ h

include hE hE' in
/-- Their number at `h + 3` different places. -/
theorem card_better {a b : α} (hab : a ≠ b) (n h : Nat) :
    ∃ u, Card (fun y => (y.length = n + 4 ∧ Better a b y) ∧ ham (arch a b (n + 2)) y = h + 3) u ∧
      u + twice n (E.length - 1) h = 2 * ((E.length - 1) * (choose (n + 1) h * (E.length - 1) ^ h)) := by
  have hr : ∀ j, List.replicate (j + 1) b ++ [a] = List.replicate j b ++ [b, a] := fun j => by rw [List.replicate_succ', List.append_assoc]; rfl
  have x1 : arch a b (n + 2) = a :: (List.replicate (n + 1) b ++ [b, a]) := by rw [arch, hr]
  have x2 : arch a b (n + 2) = a :: b :: (List.replicate (n + 1) b ++ [a]) := rfl
  have x3 : arch a b (n + 2) = a :: b :: (List.replicate n b ++ [b, a]) := by rw [x2, hr]
  -- a missing letter in front
  have c1 := card_free hE hE' b (u := [b, a]) (t := 2) (card_same (card_other hE hE' (card_one ([] : List α)) a) a) (by
    rintro v ⟨_, rfl, e, _, rfl, he, rfl⟩
    rw [ham_other (Ne.symm hab), ham_other (Ne.symm he)]; rfl) (n + 1) h
  have c1 := (card_same c1 b).congr (Q := fun y => (∃ z e, y = b :: (z ++ [a, e]) ∧ z.length = n + 1 ∧ e ≠ a) ∧ ham (arch a b (n + 2)) y = h + 3) (fun y => ⟨by
      rintro ⟨_, rfl, ⟨z, _, rfl, hz, _, rfl, e, _, rfl, he, rfl⟩, h1⟩
      exact ⟨⟨z, e, rfl, hz, he⟩, by rw [x1, ham_other hab, h1]⟩, by
      rintro ⟨⟨z, e, rfl, hz, he⟩, h1⟩
      rw [x1, ham_other hab] at h1
      exact ⟨_, rfl, ⟨z, _, rfl, hz, _, rfl, e, _, rfl, he, rfl⟩, Nat.succ.inj h1⟩⟩)
  -- a missing letter at the end
  have c2 := card_free hE hE' b (u := [a]) (t := 1) (card_one [b]) (by rintro v rfl; rw [ham_other hab]; rfl) (n + 1) h
  have c2 := (card_other hE hE' (card_same c2 a) a).congr (Q := fun y => (∃ e z, y = e :: a :: (z ++ [b]) ∧ z.length = n + 1 ∧ e ≠ a) ∧ ham (arch a b (n + 2)) y = h + 3) (fun y => ⟨by
      rintro ⟨e, _, rfl, he, _, rfl, ⟨z, _, rfl, hz, rfl⟩, h1⟩
      exact ⟨⟨e, z, rfl, hz, he⟩, by rw [x2, ham_other (Ne.symm he), ham_other (Ne.symm hab), h1]⟩, by
      rintro ⟨⟨e, z, rfl, hz, he⟩, h1⟩
      rw [x2, ham_other (Ne.symm he), ham_other (Ne.symm hab)] at h1
      exact ⟨e, _, rfl, he, _, rfl, ⟨z, _, rfl, hz, rfl⟩, by omega⟩⟩)
  -- both
  have two : ∀ y, ((∃ z e, y = b :: (z ++ [a, e]) ∧ z.length = n + 1 ∧ e ≠ a) ∧ ∃ e z, y = e :: a :: (z ++ [b]) ∧ z.length = n + 1 ∧ e ≠ a) ↔
      ∃ w, y = b :: a :: (w ++ [a, b]) ∧ w.length = n := by
    intro y
    constructor
    · rintro ⟨⟨z, e, rfl, hz, he⟩, e', z', h1, hz', _⟩
      match z, hz with
      | f :: w, hz =>
        have h2 := (List.cons.inj h1).2
        have h3 := (List.cons.inj h2).1
        have h4 : (w ++ [a]) ++ [e] = z' ++ [b] := by rw [List.append_assoc]; exact (List.cons.inj h2).2
        have h5 := List.cons.inj (List.append_inj_right' h4 rfl)
        exact ⟨w, by rw [h3, h5.1]; rfl, Nat.succ.inj hz⟩
    · rintro ⟨w, rfl, hw⟩
      exact ⟨⟨a :: w, b, rfl, congrArg (· + 1) hw, Ne.symm hab⟩, b, w ++ [a], by simp, by simp [hw], Ne.symm hab⟩
  have c3 : Card (fun y => ((∃ z e, y = b :: (z ++ [a, e]) ∧ z.length = n + 1 ∧ e ≠ a) ∧ ∃ e z, y = e :: a :: (z ++ [b]) ∧ z.length = n + 1 ∧ e ≠ a) ∧
      ham (arch a b (n + 2)) y = h + 3) (twice n (E.length - 1) h) := by
    match h with
    | 0 =>
      refine card_none ?_
      rintro y ⟨h1, h2⟩
      obtain ⟨w, rfl, hw⟩ := (two y).mp h1
      rw [x3, ham_other hab, ham_other (Ne.symm hab), ham_append _ _ _ _ (by rw [List.length_replicate, hw]), ham_other (Ne.symm hab), ham_other hab] at h2
      omega
    | h + 1 =>
      have c := card_free hE hE' b (u := [b, a]) (t := 2) (card_one [a, b]) (by rintro v rfl; rw [ham_other (Ne.symm hab), ham_other hab]; rfl) n h
      rw [Nat.one_mul] at c
      refine (card_same (card_same c a) b).congr (fun y => ⟨?_, ?_⟩)
      · rintro ⟨_, rfl, _, rfl, ⟨w, _, rfl, hw, rfl⟩, h1⟩
        exact ⟨(two _).mpr ⟨w, rfl, hw⟩, by rw [x3, ham_other hab, ham_other (Ne.symm hab), h1]⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨w, rfl, hw⟩ := (two y).mp h1
        rw [x3, ham_other hab, ham_other (Ne.symm hab)] at h2
        exact ⟨_, rfl, _, rfl, ⟨w, _, rfl, hw, rfl⟩, by omega⟩
  obtain ⟨k, c4, c5⟩ := c2.diff c3 (fun y hy => ⟨hy.1.2, hy.2⟩)
  refine ⟨_, (c1.or c4 (fun y h1 h2 => h2.2 ⟨⟨h1.1, h2.1.1⟩, h1.2⟩)).congr (fun y => ⟨?_, ?_⟩), by rw [Nat.mul_one] at *; rw [Nat.one_mul] at c5; omega⟩
  · rintro (⟨⟨z, e, rfl, hz, he⟩, h1⟩ | ⟨⟨⟨e, z, rfl, hz, he⟩, h1⟩, _⟩)
    · exact ⟨⟨by simp [hz], .inl ⟨z, e, rfl, he⟩⟩, h1⟩
    · exact ⟨⟨by simp [hz], .inr ⟨e, z, rfl, he⟩⟩, h1⟩
  · rintro ⟨⟨hl, h1⟩, h2⟩
    have p1 : (∃ z e, y = b :: (z ++ [a, e]) ∧ e ≠ a) → ∃ z e, y = b :: (z ++ [a, e]) ∧ z.length = n + 1 ∧ e ≠ a := by
      rintro ⟨z, e, rfl, he⟩; exact ⟨z, e, rfl, by simp at hl; omega, he⟩
    have p2 : (∃ e z, y = e :: a :: (z ++ [b]) ∧ e ≠ a) → ∃ e z, y = e :: a :: (z ++ [b]) ∧ z.length = n + 1 ∧ e ≠ a := by
      rintro ⟨e, z, rfl, he⟩; exact ⟨e, z, rfl, by simp at hl; omega, he⟩
    by_cases h3 : ∃ z e, y = b :: (z ++ [a, e]) ∧ z.length = n + 1 ∧ e ≠ a
    · exact .inl ⟨h3, h2⟩
    · rcases h1 with h1 | h1
      · exact absurd (p1 h1) h3
      · exact .inr ⟨⟨p2 h1, h2⟩, fun h => h3 h.1.1⟩
end
end

section
variable {α : Type} [DecidableEq α]

theorem choose_pos : ∀ n k, k ≤ n → 1 ≤ choose n k
  | _, 0, _ => by rw [choose_zero]; exact Nat.le_refl 1
  | n + 1, k + 1, h => Nat.le_trans (choose_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem better_more {m i r A B C : Nat} (hB : (i + 1) * B = (r + 1) * A) (hC : (i + 2) * C = r * B) (hA : 1 ≤ A) (h : i + 3 ≤ m * (r + 1)) :
    2 * m ^ 2 * (A + B) + m * B < 2 * m ^ 3 * (B + C) + A := by
  obtain ⟨d, hd⟩ : ∃ d, m * (r + 1) = i + 3 + d := ⟨m * (r + 1) - (i + 3), by omega⟩
  have hm : 1 ≤ m := by cases m with | zero => omega | succ m => omega
  have e1 : (i + 1) * (i + 2) * B = (i + 2) * (r + 1) * A := by rw [Nat.mul_right_comm, hB]; grind
  have e2 : (i + 1) * (i + 2) * C = r * (r + 1) * A := by rw [Nat.mul_assoc, hC]; grind
  -- both sides multiplied by `(i + 1) (i + 2)`
  have key : (i + 1) * (i + 2) * (2 * m ^ 2 * (A + B) + m * B) + A * (2 * m ^ 2 * (i + 1) * (d + 1) + 2 * m * (i + 3 + d) * (d + 1)) =
      (i + 1) * (i + 2) * (2 * m ^ 3 * (B + C) + A) + A * ((i + 2) * (d + 1) + (i + 2)) := by
    have f1 : (i + 1) * (i + 2) * (2 * m ^ 2 * (A + B) + m * B) = 2 * m ^ 2 * ((i + 1) * (i + 2)) * A + (2 * m + 1) * (i + 2) * (m * (r + 1)) * A := by grind
    have f2 : (i + 1) * (i + 2) * (2 * m ^ 3 * (B + C) + A) + 2 * m ^ 2 * (m * (r + 1)) * A = 2 * m ^ 2 * (i + 2) * (m * (r + 1)) * A + 2 * m * (m * (r + 1)) * (m * (r + 1)) * A + (i + 1) * (i + 2) * A := by grind
    rw [hd] at f1 f2
    grind
  have small : (i + 2) * (d + 1) + (i + 2) < 2 * m ^ 2 * (i + 1) * (d + 1) + 2 * m * (i + 3 + d) * (d + 1) := by
    have g1 : 2 * (i + 3 + d) * (d + 1) ≤ 2 * m * (i + 3 + d) * (d + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have g2 : (i + 2) * (d + 1) + (i + 2) < 2 * (i + 3 + d) * (d + 1) := by grind
    omega
  have small := Nat.mul_lt_mul_of_pos_left small hA
  refine Nat.lt_of_mul_lt_mul_left (a := (i + 1) * (i + 2)) ?_
  omega

section
variable {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

include hE hE' in
/-- Close to the length the word `a b … b a` is better than the words with one letter, if `p` is not close enough. -/
theorem arch_better {a b : α} (hab : a ≠ b) (hM : 2 ≤ E.length) {n p : Nat} (hp : 2 ≤ p) (hpL : p < n + 4) (h : n + 4 < E.length * (n + 4 - p) + 2) :
    ∃ N, Card (At p (arch a b (n + 2))) N ∧ choose (n + 4) p * (E.length - 1) ^ p < N := by
  have hl : (arch a b (n + 2)).length = n + 4 := arch_length a b (n + 2)
  have c := card_ham hE hE' (arch a b (n + 2)) p
  rw [hl] at c
  -- the numbers of better words with `p` and with `p + 1` different places
  obtain ⟨u, u', c1, c2, hu⟩ : ∃ u u', Card (fun y => (y.length = n + 4 ∧ Better a b y) ∧ ham (arch a b (n + 2)) y = p) u ∧
      Card (fun y => (y.length = n + 4 ∧ Better a b y) ∧ ham (arch a b (n + 2)) y = p + 1) u' ∧ u < u' := by
    have big : ∀ y, y.length = n + 4 → Better a b y → 3 ≤ ham (arch a b (n + 2)) y := by
      rintro y hy (⟨z, e, rfl, he⟩ | ⟨e, z, rfl, he⟩)
      · have hz : z.length = n + 1 := by simp at hy; omega
        rw [show arch a b (n + 2) = a :: (List.replicate (n + 1) b ++ [b, a]) by rw [arch, List.replicate_succ', List.append_assoc]; rfl, ham_other hab,
          ham_append _ _ _ _ (by rw [List.length_replicate, hz]), ham_other (Ne.symm hab), ham_other (Ne.symm he)]
        omega
      · have hz : z.length = n + 1 := by simp at hy; omega
        rw [show arch a b (n + 2) = a :: b :: (List.replicate (n + 1) b ++ [a]) from rfl, ham_other (Ne.symm he), ham_other (Ne.symm hab),
          ham_append _ _ _ _ (by rw [List.length_replicate, hz]), ham_other hab]
        omega
    match p, hp with
    | 2, _ =>
      obtain ⟨u', c2, e⟩ := card_better hE hE' hab n 0
      refine ⟨0, u', card_none (fun y hy => ?_), c2, ?_⟩
      · have := big y hy.1.1 hy.1.2; omega
      · have e : u' + 0 = 2 * ((E.length - 1) * (choose (n + 1) 0 * 1)) := e
        rw [choose_zero] at e; omega
    | 3, _ =>
      obtain ⟨u, c1, e1⟩ := card_better hE hE' hab n 0
      obtain ⟨u', c2, e2⟩ := card_better hE hE' hab n 1
      refine ⟨u, u', c1, c2, ?_⟩
      have e1 : u + 0 = 2 * ((E.length - 1) * (choose (n + 1) 0 * 1)) := e1
      have e2 : u' + choose n 0 * 1 = 2 * ((E.length - 1) * (choose (n + 1) 1 * (E.length - 1) ^ 1)) := e2
      rw [choose_zero] at e1 e2
      have e3 : 1 * choose (n + 1) 1 = (n + 1) * choose n 0 := absorb n 0
      rw [choose_zero] at e3
      rw [show E.length = E.length - 1 + 1 by omega, show n + 4 - 3 = n + 1 by omega, Nat.add_mul, Nat.one_mul] at h
      have hm : 1 ≤ E.length - 1 := by omega
      generalize E.length - 1 = m at *
      have e4 : choose (n + 1) 1 * m ^ 1 = m * (n + 1) := by
        rw [Nat.pow_one, Nat.mul_comm]; congr 1; omega
      rw [e4] at e2
      have e5 := Nat.mul_le_mul_left m (show 2 ≤ m * (n + 1) by omega)
      omega
    | i + 4, _ =>
      obtain ⟨u, c1, e1⟩ := card_better hE hE' hab n (i + 1)
      obtain ⟨u', c2, e2⟩ := card_better hE hE' hab n (i + 2)
      refine ⟨u, u', c1, c2, ?_⟩
      have e1 : u + choose n i * (E.length - 1) ^ i = 2 * ((E.length - 1) * ((choose n i + choose n (i + 1)) * (E.length - 1) ^ (i + 1))) := e1
      have e2 : u' + choose n (i + 1) * (E.length - 1) ^ (i + 1) = 2 * ((E.length - 1) * ((choose n (i + 1) + choose n (i + 2)) * (E.length - 1) ^ (i + 2))) := e2
      obtain ⟨r, hr⟩ : ∃ r, n = i + r + 1 := ⟨n - i - 1, by omega⟩
      have g1 := choose_step n i (by omega)
      have g2 := choose_step n (i + 1) (by omega)
      have g3 := choose_pos n i (by omega)
      rw [show n - i = r + 1 by omega] at g1
      rw [show n - (i + 1) = r by omega] at g2
      rw [show E.length = E.length - 1 + 1 by omega, show n + 4 - (i + 4) = r + 1 by omega, Nat.add_mul, Nat.one_mul] at h
      have hm : 1 ≤ E.length - 1 := by omega
      generalize E.length - 1 = m at *
      have g4 := Nat.mul_lt_mul_of_pos_right (better_more (m := m) g1 g2 g3 (by omega)) (Nat.pow_pos (n := i) hm)
      rw [Nat.pow_succ] at e1 e2
      rw [Nat.pow_succ m (i + 1), Nat.pow_succ m i] at e2
      generalize m ^ i = z at *
      generalize choose n i = A at *
      generalize choose n (i + 1) = B at *
      generalize choose n (i + 2) = C at *
      have f1 : 2 * (m * ((A + B) * (z * m))) = 2 * m ^ 2 * (A + B) * z := by grind
      have f2 : 2 * (m * ((B + C) * (z * m * m))) = 2 * m ^ 3 * (B + C) * z := by grind
      have f3 : (2 * m ^ 2 * (A + B) + m * B) * z = 2 * m ^ 2 * (A + B) * z + B * (z * m) := by grind
      have f4 : (2 * m ^ 3 * (B + C) + A) * z = 2 * m ^ 3 * (B + C) * z + A * z := by grind
      omega
  obtain ⟨t, c3, e⟩ := c.diff c1 (fun y hy => ⟨hy.1.1.symm, hy.2⟩)
  refine ⟨_, (c3.or c2 (fun y h1 h2 => by have := h1.1.2; omega)).congr (fun y => ?_), by omega⟩
  show _ ↔ (arch a b (n + 2)).length = y.length ∧ _
  rw [hl]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · have := lev_ham (arch a b (n + 2)) y (by rw [hl]; exact h1)
      refine ⟨h1, Classical.byContradiction (fun h4 => h3 ⟨⟨h1.symm, (lev_arch hab (k := n + 2) h1.symm).2 (by omega)⟩, h2⟩)⟩
    · have h4 := lev_arch_less hab (k := n + 2) h1 h2
      have h5 := (lev_arch hab (k := n + 2) h1).1
      exact ⟨h1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    have h3 := lev_ham (arch a b (n + 2)) y (by rw [hl]; exact h1)
    have h4 := lev_arch hab (k := n + 2) h1.symm
    by_cases h5 : Better a b y
    · have h6 := lev_arch_less hab (k := n + 2) h1.symm h5
      exact .inr ⟨⟨h1.symm, h5⟩, by omega⟩
    · have h6 : ¬ lev (arch a b (n + 2)) y < ham (arch a b (n + 2)) y := fun h6 => h5 (h4.2 h6)
      exact .inl ⟨⟨h1, by omega⟩, fun h7 => h5 h7.1.2⟩
end
end

section
variable {α : Type} [DecidableEq α]

theorem three_places {a b : α} (hab : a ≠ b) : pairs [a, b, a] = 1 ∧ ch [a, b, a] = 2 ∧ run [a, b, a] = 1 ∧ run [a, b, a].reverse = 1 := by
  have h : run [a, b, a] = 1 := run_other hab _
  refine ⟨?_, ?_, h, h⟩
  · simp [pairs, cross, alt, hab]
  · rw [ch_cons_other hab, ch_cons_other (Ne.symm hab)]; rfl
end

section
variable {α : Type} [DecidableEq α]

/-! ### The growth for a fixed distance: upper bound -/

/-- The coefficient of `t ^ d` in the `q`-th power of `m + m t + 1 / t`. -/
def coef (m : Nat) : Nat → Int → Nat
  | 0, d => if d = 0 then 1 else 0
  | q + 1, d => m * coef m q d + m * coef m q (d - 1) + coef m q (d + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem coef_top (m : Nat) : ∀ q : Nat, m ^ q ≤ coef m q q
  | 0 => Nat.le_refl 1
  | q + 1 => by
    have h : ((q + 1 : Nat) : Int) - 1 = q := by omega
    show _ ≤ m * _ + m * coef m q (((q + 1 : Nat) : Int) - 1) + _
    rw [h, Nat.pow_succ, Nat.mul_comm]
    have := Nat.mul_le_mul_left m (coef_top m q)
    omega

theorem fact_le : ∀ q : Nat, fact q ≤ q ^ q
  | 0 => Nat.le_refl 1
  | q + 1 => by
    show (q + 1) * fact q ≤ _
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (fact_le q) (Nat.pow_le_pow_left (Nat.le_succ q) q))

theorem pow_step (t : Nat) : ∀ q : Nat, t ^ (q + 1) + (q + 1) * t ^ q ≤ (t + 1) ^ (q + 1)
  | 0 => by simp
  | q + 1 => by
    have h := Nat.mul_le_mul_right (t + 1) (pow_step t q)
    rw [Nat.pow_succ (t + 1) (q + 1)]
    refine Nat.le_trans ?_ h
    have e : (t ^ (q + 1) + (q + 1) * t ^ q) * (t + 1) = t ^ (q + 1 + 1) + (q + 1 + 1) * t ^ (q + 1) + (q + 1) * t ^ q := by
      rw [Nat.pow_succ t (q + 1), Nat.pow_succ t q]; grind
    omega

/-- The words `y` with `d` letters more than `x` at distance `q` from `x`. -/
def Around (q : Nat) (d : Int) (x y : List α) : Prop := (y.length : Int) = x.length + d ∧ lev x y = q

theorem Card.cover {A : Type} {P Q R : A → Prop} {n m k : Nat} (h : Card P n) (h' : Card Q m) (h'' : Card R k) (e : ∀ a, R a → P a ∨ Q a) :
    k ≤ n + m := by
  obtain ⟨i, hi⟩ := h''.and P
  obtain ⟨j, hj, h1⟩ := h''.diff hi (fun a h => h.1)
  have h2 := hi.le h (fun a h => h.2)
  have h3 := hj.le h' (fun a ⟨h, h'⟩ => (e a h).resolve_left (fun h1 => h' ⟨h, h1⟩))
  omega

section
variable {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

omit [DecidableEq α] in
include hE hE' in
theorem card_words (hM : 1 ≤ E.length) : ∀ k : Nat, Card (fun y : List α => y.length = k) (E.length ^ k)
  | 0 => (card_one ([] : List α)).congr (fun y => List.length_eq_zero_iff.symm)
  | k + 1 => by
    refine cast (congrArg _ ?_) ((card_pairs (card_words hM k) (fun (b : α) v => b :: v) (fun _ _ _ _ e => List.cons.inj e) E hE).congr (fun y => ⟨?_, ?_⟩))
    · rw [Nat.pow_succ, Nat.mul_comm]
    · rintro ⟨b, v, rfl, _, h⟩; exact congrArg (· + 1) h
    · intro h
      match y, h with
      | b :: v, h => exact ⟨b, v, rfl, hE' b, Nat.succ.inj h⟩

omit [DecidableEq α] in
include hE hE' in
theorem fin_length (hM : 1 ≤ E.length) (P : List α → Prop) (k : Int) : ∃ n, Card (fun y : List α => (y.length : Int) = k ∧ P y) n := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, h⟩ := (card_words hE hE' hM k.toNat).and P
    exact ⟨n, h.congr (fun y => by constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩))⟩
  · exact ⟨0, card_none (fun y h => by omega)⟩

include hE hE' in
/-- The number of words at distance `q` whose length differs by `d`, up to terms of lower order. -/
theorem around_le (hM : 2 ≤ E.length) : ∀ (q : Nat) (x : List α) (d : Int) (n : Nat), Card (Around q d x) n →
    fact q * n ≤ coef (E.length - 1) q d * (x.length + 2 * q) ^ q
  | 0, x, d, n, h => by
    show 1 * n ≤ coef _ 0 d * 1
    rw [Nat.one_mul, Nat.mul_one]
    by_cases hd : d = 0
    · have h1 := h.le (card_one x) (fun y h => ((lev_zero x y).mp h.2).symm)
      show _ ≤ if d = 0 then 1 else 0
      rw [ite_eq_left hd]; exact h1
    · have h1 := h.le (card_none (P := fun _ => False) (fun _ h => h)) (fun y ⟨h1, h2⟩ => by
        rw [← (lev_zero x y).mp h2] at h1; omega)
      omega
  | q + 1, [], d, n, h => by
    by_cases hd : d = ((q + 1 : Nat) : Int)
    · subst hd
      have h1 := h.le (card_words hE hE' (by omega) (q + 1)) (fun y ⟨_, h2⟩ => by rw [lev_nil] at h2; exact h2)
      have h2 : E.length ^ (q + 1) ≤ 2 ^ (q + 1) * (E.length - 1) ^ (q + 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      calc fact (q + 1) * n ≤ (q + 1) ^ (q + 1) * (2 ^ (q + 1) * (E.length - 1) ^ (q + 1)) := Nat.mul_le_mul (fact_le _) (Nat.le_trans h1 h2)
        _ = (E.length - 1) ^ (q + 1) * (0 + 2 * (q + 1)) ^ (q + 1) := by rw [Nat.zero_add, Nat.mul_pow]; grind
        _ ≤ _ := Nat.mul_le_mul_right _ (coef_top _ _)
    · have h1 := h.le (card_none (P := fun _ => False) (fun _ h => h)) (fun y ⟨h1, h2⟩ => by
        rw [lev_nil] at h2; simp only [List.length_nil] at h1; omega)
      have : n = 0 := by omega
      subst this; exact Nat.zero_le _
  | q + 1, a :: u, d, n, h => by
    obtain ⟨n0, h0⟩ := fin_length hE hE' (by omega) (fun y => lev u y = q + 1) (u.length + d)
    obtain ⟨n1, h1⟩ := fin_length hE hE' (by omega) (fun y => lev u y = q) (u.length + d)
    obtain ⟨n2, h2⟩ := fin_length hE hE' (by omega) (fun y => lev (a :: u) y = q) ((a :: u).length + (d - 1))
    obtain ⟨n3, h3⟩ := fin_length hE hE' (by omega) (fun y => lev u y = q) (u.length + (d + 1))
    obtain ⟨n12, h12⟩ := fin_length hE hE' (by omega) (fun y => ∃ b v, y = b :: v ∧ b ≠ a ∧ (lev u v = q ∨ lev (a :: u) v = q)) ((a :: u).length + d)
    obtain ⟨n012, h012⟩ := fin_length hE hE' (by omega) (fun y => ∃ b v, y = b :: v ∧ ((b = a ∧ lev u v = q + 1) ∨ (b ≠ a ∧ (lev u v = q ∨ lev (a :: u) v = q)))) ((a :: u).length + d)
    have c1 : n12 ≤ (E.length - 1) * n1 + (E.length - 1) * n2 := (card_other hE hE' h1 a).cover (card_other hE hE' h2 a) h12 (by
      rintro y ⟨hl, b, v, rfl, hb, h | h⟩ <;> simp only [List.length_cons] at hl
      · exact .inl ⟨b, v, rfl, hb, by omega, h⟩
      · exact .inr ⟨b, v, rfl, hb, by simp only [List.length_cons]; omega, h⟩)
    have c2 : n012 ≤ n0 + n12 := (card_same h0 a).cover h12 h012 (by
      rintro y ⟨hl, b, v, rfl, ⟨hb, h4⟩ | ⟨hb, h4⟩⟩
      · subst hb; simp only [List.length_cons] at hl; exact .inl ⟨v, rfl, by omega, h4⟩
      · exact .inr ⟨hl, b, v, rfl, hb, h4⟩)
    have c3 : n ≤ n012 + n3 := h012.cover h3 h (by
      rintro y ⟨hl, h⟩
      match y with
      | [] =>
        rw [lev_nil'] at h
        simp only [List.length_cons, List.length_nil] at h hl
        exact .inr ⟨by simp only [List.length_nil]; omega, by rw [lev_nil']; omega⟩
      | b :: v =>
        by_cases hb : a = b
        · subst hb; rw [lev_same] at h; exact .inl ⟨hl, a, v, rfl, .inl ⟨rfl, h⟩⟩
        · rw [lev_diff hb] at h
          by_cases h4 : lev u (b :: v) = q
          · simp only [List.length_cons] at hl
            exact .inr ⟨by simp only [List.length_cons]; omega, h4⟩
          · exact .inl ⟨hl, b, v, rfl, .inr ⟨Ne.symm hb, by omega⟩⟩)
    have b0 := around_le hM (q + 1) u d n0 h0
    have b1 := around_le hM q u d n1 h1
    have b2 := around_le hM q (a :: u) (d - 1) n2 h2
    have b3 := around_le hM q u (d + 1) n3 h3
    rw [List.length_cons] at b2 ⊢
    generalize E.length - 1 = m at *
    have m1 := Nat.pow_le_pow_left (show u.length + 2 * q ≤ u.length + 2 * (q + 1) by omega) q
    have m2 := Nat.pow_le_pow_left (show u.length + 1 + 2 * q ≤ u.length + 2 * (q + 1) by omega) q
    have m3 := pow_step (u.length + 2 * (q + 1)) q
    have b1 := Nat.mul_le_mul_left m (Nat.le_trans b1 (Nat.mul_le_mul_left _ m1))
    have b2 := Nat.mul_le_mul_left m (Nat.le_trans b2 (Nat.mul_le_mul_left _ m2))
    have b3 := Nat.le_trans b3 (Nat.mul_le_mul_left _ m1)
    generalize ht : u.length + 2 * (q + 1) = t at *
    have e1 : fact (q + 1) = (q + 1) * fact q := rfl
    have e2 : coef m (q + 1) d = m * coef m q d + m * coef m q (d - 1) + coef m q (d + 1) := rfl
    calc fact (q + 1) * n ≤ fact (q + 1) * (n0 + (m * n1 + m * n2) + n3) := Nat.mul_le_mul_left _ (by omega)
      _ = fact (q + 1) * n0 + (q + 1) * (m * (fact q * n1) + m * (fact q * n2) + fact q * n3) := by rw [e1]; grind
      _ ≤ coef m (q + 1) d * t ^ (q + 1) + (q + 1) * (m * (coef m q d * t ^ q) + m * (coef m q (d - 1) * t ^ q) + coef m q (d + 1) * t ^ q) :=
        Nat.add_le_add b0 (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add b1 b2) b3))
      _ = coef m (q + 1) d * (t ^ (q + 1) + (q + 1) * t ^ q) := by rw [e2]; grind
      _ ≤ coef m (q + 1) d * (t + 1) ^ (q + 1) := Nat.mul_le_mul_left _ m3
      _ = _ := by rw [show t + 1 = u.length + 1 + 2 * (q + 1) by omega]
end
end

section
variable {α : Type} [DecidableEq α]

/-! ### The growth for a fixed distance: words with distant edits -/

/-- The word of length `n` with the letters `g (n - 1), …, g 0`. -/
def tl (g : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => g n :: tl g n

omit [DecidableEq α] in
theorem tl_length (g : Nat → α) : ∀ n, (tl g n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (tl_length g n)

/-- Words that arise from `tl g n` by `q` edits. The first edit comes after at least `r` letters, the later ones after at least `W` more
letters, and all of them at a place where the letter changes. -/
inductive Good (g : Nat → α) (W : Nat) : Nat → Nat → Nat → List α → Prop
  | done (r n : Nat) : Good g W 0 r n (tl g n)
  | keep {q r n : Nat} {v : List α} : Good g W q (r - 1) n v → Good g W q r (n + 1) (g n :: v)
  | sub {q n : Nat} {b : α} {v : List α} : b ≠ g (n + 1) → g (n + 1) ≠ g n → Good g W q W (n + 1) v → Good g W (q + 1) 0 (n + 2) (b :: v)
  | ins {q n : Nat} {b : α} {v : List α} : b ≠ g (n + 1) → g (n + 1) ≠ g n → Good g W q W (n + 2) v → Good g W (q + 1) 0 (n + 2) (b :: v)
  | del {q n : Nat} {v : List α} : g (n + 1) ≠ g n → Good g W q W (n + 1) v → Good g W (q + 1) 0 (n + 2) v

omit [DecidableEq α] in
theorem Good.head {g : Nat → α} {W q r n : Nat} {y : List α} (h : Good g W q (r + 1) (n + 1) y) : ∃ v, y = g n :: v ∧ Good g W q r n v := by
  cases h with
  | done => exact ⟨_, rfl, .done _ _⟩
  | keep h => exact ⟨_, rfl, h⟩

theorem front_weak {g : Nat → α} {c : Nat} {v : List α} (h : ∀ k, c ≤ lev (tl g k) v) (b : α) : ∀ k, c ≤ lev (tl g k) (b :: v)
  | 0 => by have := h 0; rw [tl, lev_nil] at *; rw [List.length_cons]; omega
  | k + 1 => by
    have h1 := h k
    have h2 := h (k + 1)
    have h3 := front_weak h b k
    rw [tl] at h2 ⊢
    by_cases hb : g k = b
    · subst hb; rw [lev_same]; exact h1
    · rw [lev_diff hb]; omega

theorem front_strong {g : Nat → α} {c : Nat} {v : List α} (h : ∀ k, c ≤ lev (tl g k) v) {b : α} :
    ∀ {k}, (∀ j, k = j + 1 → g j = b → c + 1 ≤ lev (tl g j) v) → c + 1 ≤ lev (tl g k) (b :: v)
  | 0, _ => by have := h 0; rw [tl, lev_nil] at *; rw [List.length_cons]; omega
  | k + 1, hk => by
    have h1 := h k
    have h2 := h (k + 1)
    have h3 := front_weak h b k
    rw [tl] at h2 ⊢
    by_cases hb : g k = b
    · have := hk k rfl hb; subst hb; rw [lev_same]; exact this
    · rw [lev_diff hb]; omega

theorem lev_delete (a : α) (u y : List α) : lev (a :: u) y ≤ lev u y + 1 := lev_step (Step.delete [] a u) y

/-- The first `G` letters do not repeat at distance at most `T`. -/
def Apart (g : Nat → α) (G T : Nat) : Prop := ∀ k n, (tl g k).take G = (tl g n).take G → k = n ∨ n + T < k ∨ k + T < n

theorem far {g : Nat → α} {G T : Nat} (hs : Apart g G T) {q n : Nat} {v : List α} (h : lev (tl g n) v = q) (hq : 2 * q ≤ T) {k : Nat} (hk : k ≠ n)
    (ht : (tl g k).take G = (tl g n).take G) : q + 1 ≤ lev (tl g k) v := by
  have h1 := lev_length (tl g n) v
  have h2 := lev_length' (tl g n) v
  have h3 := lev_length (tl g k) v
  have h4 := lev_length' (tl g k) v
  rw [tl_length] at h1 h2 h3 h4
  have := hs k n ht
  omega

omit [DecidableEq α] in
theorem take_less {l l' : List α} {i j : Nat} (h : i ≤ j) (e : l.take j = l'.take j) : l.take i = l'.take i := by
  have := congrArg (List.take i) e
  rwa [List.take_take, List.take_take, Nat.min_eq_left h] at this

/-- The distance of these words from `tl g n` is `q`, and from every other word `tl g k` it is larger if there are enough letters in front. -/
theorem Good.facts {g : Nat → α} {G T : Nat} (hs : Apart g G T) {q r n : Nat} {y : List α} (h : Good g (2 * G) q r n y) : 2 * q ≤ T →
    lev (tl g n) y = q ∧ (∀ k, q ≤ lev (tl g k) y + 1) ∧ (∀ k, (tl g k).take r ≠ (tl g n).take r → q ≤ lev (tl g k) y) ∧
    (∀ k, G ≤ r → (tl g k).take (r - G) ≠ (tl g n).take (r - G) → q + 1 ≤ lev (tl g k) y) := by
  have other : ∀ {q n v}, 2 * q ≤ T → (lev (tl g n) v = q ∧ (∀ k, q ≤ lev (tl g k) v + 1) ∧ (∀ k, (tl g k).take (2 * G) ≠ (tl g n).take (2 * G) → q ≤ lev (tl g k) v) ∧
      (∀ k, G ≤ 2 * G → (tl g k).take (2 * G - G) ≠ (tl g n).take (2 * G - G) → q + 1 ≤ lev (tl g k) v)) → ∀ k, k ≠ n → q + 1 ≤ lev (tl g k) v := by
    intro q n v hq ⟨h1, _, _, h4⟩ k hk
    by_cases h5 : (tl g k).take (2 * G - G) = (tl g n).take (2 * G - G)
    · exact far hs h1 hq hk (take_less (by omega) h5)
    · exact h4 k (by omega) h5
  induction h with
  | done r n =>
    intro _
    refine ⟨(lev_zero _ _).mpr rfl, fun k => Nat.zero_le _, fun k _ => Nat.zero_le _, fun k _ h => ?_⟩
    have : lev (tl g k) (tl g n) ≠ 0 := fun e => h (by rw [(lev_zero _ _).mp e])
    omega
  | @keep q r n v _ ih =>
    intro hq
    obtain ⟨h1, h2, h3, h4⟩ := ih hq
    refine ⟨by rw [tl, lev_same]; exact h1, ?_, ?_, ?_⟩
    · intro k
      have := front_weak (g := g) (c := q - 1) (v := v) (fun k => by have := h2 k; omega) (g n) k
      omega
    · intro k hk
      match r with
      | 0 => exact (hk rfl).elim
      | r + 1 =>
        match q with
        | 0 => exact Nat.zero_le _
        | q + 1 =>
          refine front_strong (fun k => by have := h2 k; omega) (fun j hj hg => ?_)
          subst hj
          refine h3 j (fun e => hk ?_)
          rw [tl, tl, List.take_succ_cons, List.take_succ_cons, hg]
          exact congrArg _ e
    · intro k hr hk
      obtain ⟨i, hi⟩ : ∃ i, r - G = i + 1 := by
        cases hi : r - G with
        | zero => rw [hi] at hk; exact (hk rfl).elim
        | succ i => exact ⟨i, rfl⟩
      rw [hi] at hk
      refine front_strong (fun k => ?_) (fun j hj hg => ?_)
      · by_cases h5 : (tl g k).take (r - 1) = (tl g n).take (r - 1)
        · by_cases h6 : k = n
          · rw [h6, h1]; exact Nat.le_refl _
          · exact Nat.le_of_succ_le (far hs h1 hq h6 (take_less (by omega) h5))
        · exact h3 k h5
      · subst hj
        refine h4 j (by omega) (fun e => hk ?_)
        rw [show r - 1 - G = i by omega] at e
        rw [tl, tl, List.take_succ_cons, List.take_succ_cons, hg]
        exact congrArg _ e
  | @sub q n b v hb hg _ ih =>
    intro hq
    have h1 := ih (by omega)
    have h2 := other (by omega) h1
    have h3 : ∀ k, q ≤ lev (tl g k) v := fun k => by
      by_cases h : k = n + 1
      · rw [h, h1.1]; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (h2 k h)
    have h4 := front_weak h3 b
    refine ⟨?_, fun k => Nat.succ_le_succ (h4 k), fun k h => (h rfl).elim, fun k _ h => (h (by rw [Nat.zero_sub]; rfl)).elim⟩
    have h5 := h4 (n + 1)
    have h6 := h3 (n + 2)
    have h7 := h1.1
    rw [show tl g (n + 2) = g (n + 1) :: tl g (n + 1) from rfl] at h6 ⊢
    rw [lev_diff (Ne.symm hb)]
    omega
  | @ins q n b v hb hg _ ih =>
    intro hq
    have h1 := ih (by omega)
    have h2 := other (by omega) h1
    have h3 : ∀ k, q ≤ lev (tl g k) v := fun k => by
      by_cases h : k = n + 2
      · rw [h, h1.1]; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (h2 k h)
    have h4 := front_weak h3 b
    refine ⟨?_, fun k => Nat.succ_le_succ (h4 k), fun k h => (h rfl).elim, fun k _ h => (h (by rw [Nat.zero_sub]; rfl)).elim⟩
    have h5 := h4 (n + 1)
    have h6 := h3 (n + 1)
    have h7 := h1.1
    rw [show tl g (n + 2) = g (n + 1) :: tl g (n + 1) from rfl] at h7 ⊢
    rw [lev_diff (Ne.symm hb)]
    omega
  | @del q n v hg _ ih =>
    intro hq
    have h1 := ih (by omega)
    have h2 := other (by omega) h1
    have h3 : ∀ k, q ≤ lev (tl g k) v := fun k => by
      by_cases h : k = n + 1
      · rw [h, h1.1]; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (h2 k h)
    refine ⟨?_, fun k => Nat.succ_le_succ (h3 k), fun k h => (h rfl).elim, fun k _ h => (h (by rw [Nat.zero_sub]; rfl)).elim⟩
    have h5 := h2 (n + 2) (by omega)
    have h6 := lev_delete (g (n + 1)) (tl g (n + 1)) v
    rw [h1.1] at h6
    exact Nat.le_antisymm h6 h5

/-- The distance from the other words `tl g k`. -/
theorem Good.other {g : Nat → α} {G T : Nat} (hs : Apart g G T) {q n : Nat} {y : List α} (h : Good g (2 * G) q (2 * G) n y) (hq : 2 * q ≤ T) {k : Nat} (hk : k ≠ n) :
    q + 1 ≤ lev (tl g k) y := by
  obtain ⟨h1, _, _, h4⟩ := h.facts hs hq
  by_cases h5 : (tl g k).take (2 * G - G) = (tl g n).take (2 * G - G)
  · exact far hs h1 hq hk (take_less (by omega) h5)
  · exact h4 k (by omega) h5
end

section
variable {α : Type} [DecidableEq α]

/-! ### The growth for a fixed distance: the number of words with distant edits -/

omit [DecidableEq α] in
theorem Good.zero {g : Nat → α} {W q r n : Nat} {y : List α} (h : Good g W q r n y) : q = 0 → y = tl g n := by
  induction h with
  | done => intro _; rfl
  | keep _ ih => intro hq; rw [ih hq]; rfl
  | sub => intro hq; cases hq
  | ins => intro hq; cases hq
  | del => intro hq; cases hq

/-- The number of places below `n` where the letter does not change. -/
def rep (g : Nat → α) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => rep g (n + 1) + if g (n + 1) = g n then 1 else 0

theorem rep_mono (g : Nat → α) : ∀ n, rep g n ≤ rep g (n + 1)
  | 0 => Nat.le_refl 0
  | _ + 1 => Nat.le_add_right _ _

theorem pow_step' (s : Nat) : ∀ q : Nat, (s + 1) ^ (q + 1) ≤ s ^ (q + 1) + (q + 1) * (s + 1) ^ q
  | 0 => by simp
  | q + 1 => by
    have h := Nat.mul_le_mul_right (s + 1) (pow_step' s q)
    have h1 : s ^ (q + 1) ≤ (s + 1) ^ (q + 1) := Nat.pow_le_pow_left (Nat.le_succ s) (q + 1)
    have e : (s ^ (q + 1) + (q + 1) * (s + 1) ^ q) * (s + 1) = s ^ (q + 1 + 1) + s ^ (q + 1) + (q + 1) * (s + 1) ^ (q + 1) := by
      rw [Nat.pow_succ s (q + 1), Nat.pow_succ (s + 1) q]; grind
    have e' : (q + 1 + 1) * (s + 1) ^ (q + 1) = (q + 1) * (s + 1) ^ (q + 1) + (s + 1) ^ (q + 1) := by grind
    rw [Nat.pow_succ (s + 1) (q + 1)]
    omega

theorem pow_step'' (t : Nat) (q : Nat) : t ^ q + q * t ^ (q - 1) ≤ (t + 1) ^ q := by
  match q with
  | 0 => simp
  | q + 1 => exact pow_step t q

section
variable {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

include hE hE' in
theorem count (hM : 2 ≤ E.length) {g : Nat → α} {G T : Nat} (hs : Apart g G T) (hG : 1 ≤ G) : ∀ (q n r : Nat) (d : Int), 2 * q ≤ T →
    ∃ k, Card (fun y => (y.length : Int) = n + d ∧ Good g (2 * G) q r n y) k ∧
      coef (E.length - 1) q d * (n - r - q * (2 * G + 1)) ^ q ≤ fact q * k + q * (rep g n * (coef (E.length - 1) q d * (n - r) ^ (q - 1)))
  | 0, n, r, d, _ => by
    by_cases hd : d = 0
    · refine ⟨1, (card_one (tl g n)).congr (fun y => ⟨?_, fun h => h.2.zero rfl⟩), ?_⟩
      · rintro rfl; exact ⟨by rw [tl_length]; omega, .done _ _⟩
      · show (if d = 0 then 1 else 0) * 1 ≤ 1 * 1 + _
        rw [ite_eq_left hd]; omega
    · refine ⟨0, card_none (fun y h => ?_), ?_⟩
      · have h1 := h.1; rw [h.2.zero rfl, tl_length] at h1; omega
      · show (if d = 0 then 1 else 0) * 1 ≤ _
        rw [ite_eq_right hd]; omega
  | q + 1, 0, r, d, _ => by
    obtain ⟨k, hk⟩ := fin_length hE hE' (by omega) (Good g (2 * G) (q + 1) r 0) (((0 : Nat) : Int) + d)
    refine ⟨k, hk, ?_⟩
    rw [Nat.zero_sub, Nat.zero_sub, Nat.pow_succ, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
  | q + 1, n + 1, r + 1, d, hq => by
    obtain ⟨k, hk, h⟩ := count hM hs hG (q + 1) n r d hq
    refine ⟨k, (card_same hk (g n)).congr (fun y => ⟨?_, ?_⟩), ?_⟩
    · rintro ⟨v, rfl, h1, h2⟩; exact ⟨by rw [List.length_cons]; omega, .keep h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨v, rfl, h3⟩ := h2.head
      rw [List.length_cons] at h1
      exact ⟨v, rfl, by omega, h3⟩
    · rw [Nat.add_sub_add_right]
      exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (rep_mono g n))) _)
  | q + 1, 1, 0, d, hq => by
    obtain ⟨k, hk⟩ := fin_length hE hE' (by omega) (Good g (2 * G) (q + 1) 0 1) (((1 : Nat) : Int) + d)
    refine ⟨k, hk, ?_⟩
    have : 1 - 0 - (q + 1) * (2 * G + 1) = 0 := by
      have : (q + 1) * (2 * G + 1) = q * (2 * G + 1) + (2 * G + 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [this, Nat.pow_succ, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
  | q + 1, n + 2, 0, d, hq => by
    obtain ⟨k0, h0, b0⟩ := count hM hs hG (q + 1) (n + 1) 0 d hq
    obtain ⟨t, ht⟩ : ∃ t, t = n + 2 - 0 - (q + 1) * (2 * G + 1) := ⟨_, rfl⟩
    have e1 : (q + 1) * (2 * G + 1) = q * (2 * G + 1) + (2 * G + 1) := by rw [Nat.add_mul, Nat.one_mul]
    rw [← ht]
    match t, ht with
    | 0, _ =>
      obtain ⟨k, hk⟩ := fin_length hE hE' (by omega) (Good g (2 * G) (q + 1) 0 (n + 2)) (((n + 2 : Nat) : Int) + d)
      exact ⟨k, hk, by rw [Nat.pow_succ, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _⟩
    | s + 1, ht =>
      have p1 := pow_step' s q
      rw [show n + 1 - 0 - (q + 1) * (2 * G + 1) = s by omega, show n + 1 - 0 = n + 1 from rfl, show q + 1 - 1 = q from rfl] at b0
      rw [show n + 2 - 0 = n + 2 from rfl, show q + 1 - 1 = q from rfl]
      have p0 := Nat.mul_le_mul_left (coef (E.length - 1) (q + 1) d) p1
      by_cases hc : g (n + 1) = g n
      · refine ⟨k0, (card_same h0 (g (n + 1))).congr (fun y => ⟨?_, ?_⟩), ?_⟩
        · rintro ⟨v, rfl, h1, h2⟩; exact ⟨by rw [List.length_cons]; omega, .keep h2⟩
        · rintro ⟨h1, h2⟩
          cases h2 with
          | keep h2 => rw [List.length_cons] at h1; exact ⟨_, rfl, by omega, h2⟩
          | sub _ h _ => exact (h hc).elim
          | ins _ h _ => exact (h hc).elim
          | del h _ => exact (h hc).elim
        · have he : rep g (n + 2) = rep g (n + 1) + 1 := by rw [rep, ite_eq_left hc]
          rw [he]
          have p2 := Nat.pow_le_pow_left (show s + 1 ≤ n + 2 by omega) q
          have p3 := Nat.pow_le_pow_left (show n + 1 ≤ n + 2 by omega) q
          generalize coef (E.length - 1) (q + 1) d = c at *
          generalize rep g (n + 1) = e at *
          have p4 := Nat.mul_le_mul_left ((q + 1) * c) p2
          have p5 := Nat.mul_le_mul_left ((q + 1) * (e * c)) p3
          calc c * (s + 1) ^ (q + 1) ≤ c * (s ^ (q + 1) + (q + 1) * (s + 1) ^ q) := p0
            _ = c * s ^ (q + 1) + (q + 1) * c * (s + 1) ^ q := by grind
            _ ≤ (fact (q + 1) * k0 + (q + 1) * (e * (c * (n + 1) ^ q))) + (q + 1) * c * (n + 2) ^ q := Nat.add_le_add b0 p4
            _ = fact (q + 1) * k0 + (q + 1) * (e * c) * (n + 1) ^ q + (q + 1) * c * (n + 2) ^ q := by grind
            _ ≤ fact (q + 1) * k0 + (q + 1) * (e * c) * (n + 2) ^ q + (q + 1) * c * (n + 2) ^ q := by omega
            _ = _ := by grind
      · obtain ⟨k1, h1, b1⟩ := count hM hs hG q (n + 1) (2 * G) d (by omega)
        obtain ⟨k2, h2, b2⟩ := count hM hs hG q (n + 2) (2 * G) (d - 1) (by omega)
        obtain ⟨k3, h3, b3⟩ := count hM hs hG q (n + 1) (2 * G) (d + 1) (by omega)
        obtain ⟨W, hW⟩ : ∃ W, 2 * G = W + 1 := ⟨2 * G - 1, by omega⟩
        -- the four kinds of words are different
        have c23 : ∀ y, (∃ b v, y = b :: v ∧ b ≠ g (n + 1) ∧ (v.length : Int) = (n + 1 : Nat) + d ∧ Good g (2 * G) q (2 * G) (n + 1) v) →
            ¬ ∃ b v, y = b :: v ∧ b ≠ g (n + 1) ∧ (v.length : Int) = (n + 2 : Nat) + (d - 1) ∧ Good g (2 * G) q (2 * G) (n + 2) v := by
          rintro y ⟨b, v, rfl, _, _, h⟩ ⟨b', v', e, _, _, h'⟩
          rw [← (List.cons.inj e).2] at h'
          have i1 := h.other hs (by omega) (show n + 2 ≠ n + 1 by omega)
          have i2 := (h'.facts hs (by omega)).1
          omega
        have h12 := (card_other hE hE' h1 (g (n + 1))).or (card_other hE hE' h2 (g (n + 1))) c23
        have h123 := h12.or h3 (by
          rintro y h ⟨_, h'⟩
          rw [hW] at h'
          obtain ⟨v', rfl, h4⟩ := h'.head
          rw [← hW] at h4
          have i1 := (h4.facts hs (by omega)).1
          rcases h with ⟨b, v, e, _, _, h⟩ | ⟨b, v, e, _, _, h⟩ <;> rw [← (List.cons.inj e).2] at h
          · have := h.other hs (by omega) (show n ≠ n + 1 by omega); omega
          · have := h.other hs (by omega) (show n ≠ n + 2 by omega); omega)
        have h0123 := (card_same h0 (g (n + 1))).or h123 (by
          rintro y ⟨v, rfl, _⟩ ((⟨b, v, e, h, _⟩ | ⟨b, v, e, h, _⟩) | ⟨_, h⟩)
          · exact h (List.cons.inj e).1.symm
          · exact h (List.cons.inj e).1.symm
          · rw [hW] at h
            obtain ⟨v', e, _⟩ := h.head
            exact hc (List.cons.inj e).1)
        refine ⟨_, h0123.congr (fun y => ⟨?_, ?_⟩), ?_⟩
        · rintro (⟨v, rfl, i1, i2⟩ | (⟨b, v, rfl, hb, i1, i2⟩ | ⟨b, v, rfl, hb, i1, i2⟩) | ⟨i1, i2⟩)
          · exact ⟨by rw [List.length_cons]; omega, .keep i2⟩
          · exact ⟨by rw [List.length_cons]; omega, .sub hb hc i2⟩
          · exact ⟨by rw [List.length_cons]; omega, .ins hb hc i2⟩
          · exact ⟨by omega, .del hc i2⟩
        · rintro ⟨i1, i2⟩
          cases i2 with
          | keep i2 => rw [List.length_cons] at i1; exact .inl ⟨_, rfl, by omega, i2⟩
          | sub hb _ i2 => rw [List.length_cons] at i1; exact .inr (.inl (.inl ⟨_, _, rfl, hb, by omega, i2⟩))
          | ins hb _ i2 => rw [List.length_cons] at i1; exact .inr (.inl (.inr ⟨_, _, rfl, hb, by omega, i2⟩))
          | del _ i2 => exact .inr (.inr ⟨by omega, i2⟩)
        · have he : rep g (n + 2) = rep g (n + 1) := by rw [rep, ite_eq_right hc, Nat.add_zero]
          rw [he] at b2 ⊢
          rw [show n + 1 - 2 * G - q * (2 * G + 1) = s + 1 by omega] at b1 b3
          rw [show n + 2 - 2 * G - q * (2 * G + 1) = s + 2 by omega] at b2
          have q1 := Nat.pow_le_pow_left (show n + 1 - 2 * G ≤ n + 1 by omega) (q - 1)
          have q2 := Nat.pow_le_pow_left (show n + 2 - 2 * G ≤ n + 1 by omega) (q - 1)
          have q3 := Nat.pow_le_pow_left (show s + 1 ≤ s + 2 by omega) q
          have q4 := pow_step'' (n + 1) q
          have e2 : coef (E.length - 1) (q + 1) d = (E.length - 1) * coef (E.length - 1) q d + (E.length - 1) * coef (E.length - 1) q (d - 1) + coef (E.length - 1) q (d + 1) := rfl
          have e3 : fact (q + 1) = (q + 1) * fact q := rfl
          generalize coef (E.length - 1) (q + 1) d = c at *
          generalize coef (E.length - 1) q d = c1 at *
          generalize coef (E.length - 1) q (d - 1) = c2 at *
          generalize coef (E.length - 1) q (d + 1) = c3 at *
          generalize E.length - 1 = m at *
          generalize rep g (n + 1) = e at *
          have r1 := Nat.le_trans b1 (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_left e (Nat.mul_le_mul_left c1 q1))) _)
          have r2 := Nat.le_trans (Nat.mul_le_mul_left c2 q3) (Nat.le_trans b2 (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_left e (Nat.mul_le_mul_left c2 q2))) _))
          have r3 := Nat.le_trans b3 (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_left e (Nat.mul_le_mul_left c3 q1))) _)
          have r4 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left m r1) (Nat.mul_le_mul_left m r2)) r3)
          have r5 := Nat.mul_le_mul_left ((q + 1) * (e * c)) q4
          generalize (n + 1) ^ (q - 1) = u at *
          generalize (n + 1) ^ q = u' at *
          generalize (n + 2) ^ q = u'' at *
          calc c * (s + 1) ^ (q + 1) ≤ c * (s ^ (q + 1) + (q + 1) * (s + 1) ^ q) := p0
            _ = c * s ^ (q + 1) + (q + 1) * (m * (c1 * (s + 1) ^ q) + m * (c2 * (s + 1) ^ q) + c3 * (s + 1) ^ q) := by rw [e2]; grind
            _ ≤ (fact (q + 1) * k0 + (q + 1) * (e * (c * u'))) + (q + 1) * (m * (fact q * k1 + q * (e * (c1 * u))) + m * (fact q * k2 + q * (e * (c2 * u))) + (fact q * k3 + q * (e * (c3 * u)))) := Nat.add_le_add b0 r4
            _ = fact (q + 1) * (k0 + (m * k1 + m * k2 + k3)) + (q + 1) * (e * c) * (u' + q * u) := by rw [e3, e2]; grind
            _ ≤ fact (q + 1) * (k0 + (m * k1 + m * k2 + k3)) + (q + 1) * (e * c) * u'' := Nat.add_le_add_left r5 _
            _ = _ := by grind
end
end

section
variable {α : Type} [DecidableEq α]

/-! ### The growth for a fixed distance: a word with many good places -/

/-- The letters `c, a, b, a, b, …, a, b` with period `2 s + 1`. -/
def wave (c a b : α) (s i : Nat) : α := if i % (2 * s + 1) = 0 then c else if i % (2 * s + 1) % 2 = 1 then a else b

theorem next_mod (P i : Nat) (hP : 1 ≤ P) : (i % P + 1 < P ∧ (i + 1) % P = i % P + 1) ∨ (i % P + 1 = P ∧ (i + 1) % P = 0) := by
  have h := Nat.mod_lt i hP
  have e := Nat.div_add_mod i P
  by_cases h1 : i % P + 1 < P
  · refine .inl ⟨h1, ?_⟩
    conv => lhs; rw [← e, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  · refine .inr ⟨by omega, ?_⟩
    have h2 : i % P + 1 = P := by omega
    conv => lhs; rw [← e, Nat.add_assoc, h2, ← Nat.mul_succ, Nat.mul_mod_right]

omit [DecidableEq α] in
theorem wave_step (c : α) {a b : α} (hab : a ≠ b) (hbc : b ≠ c) (s i : Nat) (h : i % (2 * s + 1) ≠ 0) : wave c a b s (i + 1) ≠ wave c a b s i := by
  unfold wave
  rw [ite_eq_right h]
  rcases next_mod (2 * s + 1) i (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · rw [ite_eq_right (Nat.succ_ne_zero _)]
    by_cases h3 : i % (2 * s + 1) % 2 = 1
    · rw [ite_eq_left h3, ite_eq_right (by omega)]; exact Ne.symm hab
    · rw [ite_eq_right h3, ite_eq_left (by omega)]; exact hab
  · rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact Ne.symm hbc

omit [DecidableEq α] in
theorem tl_take {g : Nat → α} : ∀ {G k n : Nat}, (tl g (k + G)).take G = (tl g (n + G)).take G → ∀ j, j < G → g (k + j) = g (n + j)
  | G + 1, k, n, h, j, hj => by
    rw [← Nat.add_assoc, ← Nat.add_assoc, tl, tl, List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h
    by_cases h1 : j = G
    · subst h1; exact h.1
    · exact tl_take h.2 j (by omega)

theorem multiple (P k : Nat) (hP : 1 ≤ P) : ∃ j, j < P ∧ ∃ x, k + j = P * x := by
  have h := Nat.mod_lt k hP
  have e := Nat.div_add_mod k P
  by_cases h0 : k % P = 0
  · exact ⟨0, hP, k / P, by omega⟩
  · exact ⟨P - k % P, by omega, k / P + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

omit [DecidableEq α] in
theorem apart {g : Nat → α} {s : Nat} (H : ∀ i j, g (i + 1) = g (j + 1) → g i = g j → i % (2 * s + 1) = 0 → j % (2 * s + 1) = 0) : Apart g (2 * s + 2) (2 * s) := by
  intro k n h
  have hl := congrArg List.length h
  rw [List.length_take, List.length_take, tl_length, tl_length] at hl
  by_cases hk : 2 * s + 2 ≤ k ∧ 2 * s + 2 ≤ n
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + (2 * s + 2) := ⟨k - (2 * s + 2), by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + (2 * s + 2) := ⟨n - (2 * s + 2), by omega⟩
    obtain ⟨j, hj, x, hx⟩ := multiple (2 * s + 1) k' (by omega)
    have h1 := H (k' + j) (n' + j) (tl_take h (j + 1) (by omega)) (tl_take h j (by omega)) (by rw [hx, Nat.mul_mod_right])
    have h2 := Nat.div_add_mod (n' + j) (2 * s + 1)
    rw [h1, Nat.add_zero] at h2
    generalize (n' + j) / (2 * s + 1) = y at h2
    rcases Nat.lt_trichotomy x y with h3 | h3 | h3
    · have := Nat.mul_le_mul_left (2 * s + 1) h3; rw [Nat.mul_succ] at this; omega
    · subst h3; omega
    · have := Nat.mul_le_mul_left (2 * s + 1) h3; rw [Nat.mul_succ] at this; omega
  · omega

theorem rep_none {g : Nat → α} (h : ∀ i, g (i + 1) ≠ g i) : ∀ n, rep g n = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [rep, rep_none h (n + 1), ite_eq_right (h n)]

theorem rep_few {g : Nat → α} {P : Nat} (hP : 1 ≤ P) (h : ∀ i, i % P ≠ 0 → g (i + 1) ≠ g i) : ∀ n, P * rep g (n + 1) ≤ n + P - 1
  | 0 => Nat.zero_le _
  | n + 1 => by
    have h1 := rep_few hP h n
    rw [rep]
    by_cases h2 : n % P = 0
    · have h3 := Nat.div_add_mod n P
      rw [h2, Nat.add_zero] at h3
      have h4 : rep g (n + 1) ≤ n / P := by
        refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := P) ?_)
        rw [Nat.mul_succ]; omega
      have h5 := Nat.mul_le_mul_left P (Nat.add_le_add h4 (show (if g (n + 1) = g n then 1 else 0) ≤ 1 by split <;> omega))
      have h6 : P * (n / P + 1) = n + P := by rw [Nat.mul_succ, h3]
      omega
    · rw [ite_eq_right (h n h2), Nat.add_zero]; omega

/-! ### The growth for a fixed distance: the greatest number -/

section
variable {E : List α} (hE : E.Nodup) (hE' : ∀ a, a ∈ E)

include hE hE' in
/-- A greatest number exists. -/
theorem greatest_exists (hM : 1 ≤ E.length) (p L : Nat) : ∃ n, Greatest α p L n := by
  obtain ⟨a, _⟩ : ∃ a, a ∈ E := by cases E with | nil => cases hM | cons a _ => exact ⟨a, .head _⟩
  have h1 : ∀ x : List α, ∃ n, Card (At p x) n := fun x => by
    obtain ⟨n, h⟩ := (card_words hE hE' hM x.length).and (fun y => lev x y = p)
    exact ⟨n, h.congr (fun y => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩)⟩
  have h2 : ∀ (x : List α) m, x.length = L → Card (At p x) m → m ≤ E.length ^ L := fun x m hx h =>
    h.le (hx ▸ card_words hE hE' hM x.length) (fun y h => h.1.symm)
  have h3 : ∀ i, (∃ x : List α, ∃ m, x.length = L ∧ Card (At p x) m ∧ E.length ^ L ≤ m + i) → ∃ n, Greatest α p L n := by
    intro i
    induction i with
    | zero =>
      rintro ⟨x, m, hx, hm, h⟩
      exact ⟨m, ⟨x, hx, hm⟩, fun x' m' hx' hm' => Nat.le_trans (h2 x' m' hx' hm') h⟩
    | succ i ih =>
      rintro ⟨x, m, hx, hm, h⟩
      by_cases h4 : ∃ x' : List α, ∃ m', x'.length = L ∧ Card (At p x') m' ∧ m < m'
      · obtain ⟨x', m', hx', hm', h5⟩ := h4
        exact ih ⟨x', m', hx', hm', by omega⟩
      · exact ⟨m, ⟨x, hx, hm⟩, fun x' m' hx' hm' => Nat.le_of_not_lt (fun h5 => h4 ⟨x', m', hx', hm', h5⟩)⟩
  obtain ⟨m, hm⟩ := h1 (List.replicate L a)
  exact h3 (E.length ^ L) ⟨_, m, List.length_replicate, hm, by omega⟩

include hE hE' in
theorem growth_upper (hM : 2 ≤ E.length) {p L n : Nat} (h : Greatest α p L n) : fact p * n ≤ coef (E.length - 1) p 0 * (L + 2 * p) ^ p := by
  obtain ⟨x, rfl, h1⟩ := h.1
  exact around_le hE hE' hM p x 0 n (h1.congr (fun y => ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩))

include hE hE' in
theorem growth_lower (hM : 2 ≤ E.length) {p L n s : Nat} (h : Greatest α p L n) (hs : p ≤ s) {g : Nat → α} (hg : Apart g (2 * s + 2) (2 * s)) :
    coef (E.length - 1) p 0 * (L - p * (4 * s + 5)) ^ p ≤ fact p * n + p * (rep g L * (coef (E.length - 1) p 0 * L ^ (p - 1))) := by
  obtain ⟨k, hk, h1⟩ := count hE hE' hM hg (by omega) p L 0 0 (by omega)
  obtain ⟨m, hm⟩ := (card_words hE hE' (by omega) L).and (fun y => lev (tl g L) y = p)
  have h2 := h.2 (tl g L) m (tl_length g L) (hm.congr (fun y => ⟨fun ⟨h1, h2⟩ => ⟨by rw [tl_length, h1], h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [← h1, tl_length], h2⟩⟩))
  have h3 := hk.le hm (fun y ⟨h1, h2⟩ => ⟨by omega, (h2.facts hg (by omega)).1⟩)
  rw [Nat.sub_zero, show 2 * (2 * s + 2) + 1 = 4 * s + 5 by omega] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_trans h3 h2)) _)

include hE hE' in
/-- At least three letters. -/
theorem growth_three (hM : 3 ≤ E.length) {p L n : Nat} (hp : 1 ≤ p) (h : Greatest α p L n) :
    coef (E.length - 1) p 0 * (L - p * (4 * p + 5)) ^ p ≤ fact p * n := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    match E, hE, hM with
    | a :: b :: c :: _, h, _ => simp only [List.nodup_cons, List.mem_cons, not_or] at h; exact ⟨a, b, c, h.1.1, h.1.2.1, h.2.1.1⟩
  have hc : ∀ i, wave c a b p i = c ↔ i % (2 * p + 1) = 0 := fun i => by
    unfold wave
    by_cases h1 : i % (2 * p + 1) = 0
    · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [ite_eq_right h1]; refine ⟨fun h2 => ?_, fun h2 => (h1 h2).elim⟩
      by_cases h3 : i % (2 * p + 1) % 2 = 1
      · rw [ite_eq_left h3] at h2; exact (hac h2).elim
      · rw [ite_eq_right h3] at h2; exact (hbc h2).elim
  have h1 := growth_lower hE hE' (by omega) h (Nat.le_refl p) (apart (g := wave c a b p) (fun i j _ e h => (hc j).mp (e ▸ (hc i).mpr h)))
  rwa [rep_none, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h1
  intro i
  by_cases h2 : i % (2 * p + 1) = 0
  · rw [(hc i).mpr h2]
    intro h3
    have h3 := (hc _).mp h3
    rcases next_mod (2 * p + 1) i (by omega) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
  · exact wave_step c hab hbc p i h2

include hE hE' in
/-- Two letters. -/
theorem growth_two (hM : 2 ≤ E.length) {p L n s : Nat} (h : Greatest α p L n) (hp : p ≤ s) (hs : 1 ≤ s) :
    coef (E.length - 1) p 0 * (L - p * (4 * s + 5)) ^ p ≤ fact p * n + p * ((L / (2 * s + 1) + 1) * (coef (E.length - 1) p 0 * L ^ (p - 1))) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : α, a ≠ b := by
    match E, hE, hM with
    | a :: b :: _, h, _ => simp only [List.nodup_cons, List.mem_cons, not_or] at h; exact ⟨a, b, h.1.1⟩
  have h0 : ∀ i, i % (2 * s + 1) ≠ 0 → wave a a b s (i + 1) ≠ wave a a b s i := wave_step a hab (Ne.symm hab) s
  have hc : ∀ i, i % (2 * s + 1) = 0 → wave a a b s (i + 1) = wave a a b s i := fun i h1 => by
    unfold wave
    rcases next_mod (2 * s + 1) i (by omega) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h5, h1]; rfl
    · omega
  have h1 := growth_lower hE hE' hM h hp (apart (g := wave a a b s) (fun i j e e' h => Classical.byContradiction (fun h' => h0 j h' (by rw [← e, ← e', hc i h]))))
  refine Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)) _)
  match L with
  | 0 => exact Nat.zero_le _
  | L + 1 =>
    have h2 := rep_few (P := 2 * s + 1) (by omega) h0 L
    have h3 := Nat.div_add_mod (L + 1) (2 * s + 1)
    have h4 := Nat.mod_lt (L + 1) (show 0 < 2 * s + 1 by omega)
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 * s + 1) ?_)
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_one]
    omega
end
end

section
/-! ### The constant -/

/-- `f 0 + … + f n`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sum f n + f (n + 1)

theorem sum_congr {f g : Nat → Nat} : ∀ n, (∀ i, i ≤ n → f i = g i) → sum f n = sum g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by rw [sum, sum, sum_congr n (fun i hi => h i (by omega)), h (n + 1) (Nat.le_refl _)]

theorem sum_add (f g : Nat → Nat) : ∀ n, sum (fun i => f i + g i) n = sum f n + sum g n
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n]; omega

theorem sum_mul (m : Nat) (f : Nat → Nat) : ∀ n, sum (fun i => m * f i) n = m * sum f n
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_mul m f n, Nat.mul_add]

theorem sum_shift (f : Nat → Nat) : ∀ n, sum f (n + 1) = f 0 + sum (fun i => f (i + 1)) n
  | 0 => rfl
  | n + 1 => by rw [sum, sum_shift f n, sum]; omega

/-- Binomial coefficients with an integer below. -/
def chooseZ (n : Nat) (k : Int) : Nat := if 0 ≤ k then choose n k.toNat else 0

theorem chooseZ_succ (n : Nat) (k : Int) : chooseZ (n + 1) k = chooseZ n k + chooseZ n (k - 1) := by
  unfold chooseZ
  by_cases h : 0 ≤ k
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨i, rfl⟩ : ∃ i : Nat, k = i := ⟨k.toNat, by omega⟩
    match i with
    | 0 => rw [ite_eq_right (by omega)]; show choose (n + 1) 0 = choose n 0 + 0; rw [choose_zero, choose_zero]
    | i + 1 =>
      rw [ite_eq_left (by omega), show (((i + 1 : Nat) : Int) - 1).toNat = i by omega]
      show choose n i + choose n (i + 1) = choose n (i + 1) + choose n i
      omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]

/-- The coefficient of `t ^ d` as a sum over the number `l` of factors `1 / t`. -/
theorem coef_sum (m : Nat) : ∀ (q : Nat) (d : Int), coef m q d = sum (fun l => choose q l * chooseZ (q - l) (l + d) * m ^ (q - l)) q
  | 0, d => by
    show (if d = 0 then 1 else 0) = 1 * chooseZ 0 ((0 : Nat) + d) * 1
    unfold chooseZ
    by_cases h : d = 0
    · subst h; rfl
    · rw [ite_eq_right h]
      by_cases h' : 0 ≤ ((0 : Nat) : Int) + d
      · obtain ⟨i, hi⟩ : ∃ i, (((0 : Nat) : Int) + d).toNat = i + 1 := ⟨d.toNat - 1, by omega⟩
        rw [ite_eq_left h', hi]; rfl
      · rw [ite_eq_right h']
  | q + 1, d => by
    have h1 : coef m (q + 1) d = m * coef m q d + m * coef m q (d - 1) + coef m q (d + 1) := rfl
    rw [h1, coef_sum m q d, coef_sum m q (d - 1), coef_sum m q (d + 1), ← sum_mul, ← sum_mul, ← sum_add]
    -- the terms with the last factor `1 / t` and the others
    have h2 : sum (fun l => choose (q + 1) l * chooseZ (q + 1 - l) (l + d) * m ^ (q + 1 - l)) (q + 1) =
        sum (fun l => choose q l * chooseZ (q + 1 - l) (l + d) * m ^ (q + 1 - l)) (q + 1) + sum (fun l => choose q l * chooseZ (q - l) (l + (d + 1)) * m ^ (q - l)) q := by
      rw [sum_shift, sum_shift (fun l => choose q l * chooseZ (q + 1 - l) (l + d) * m ^ (q + 1 - l)), Nat.add_assoc, ← sum_add, choose_zero, choose_zero]
      refine congrArg _ (sum_congr q (fun l _ => ?_))
      rw [show choose (q + 1) (l + 1) = choose q l + choose q (l + 1) from rfl, Nat.add_sub_add_right, show ((l + 1 : Nat) : Int) + d = l + (d + 1) by omega]
      grind
    rw [h2]
    refine congrArg (· + _) ?_
    rw [sum, (choose_self q).2 (q + 1) (Nat.lt_succ_self q), Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    refine sum_congr q (fun l hl => ?_)
    rw [Nat.succ_sub hl, chooseZ_succ, Nat.pow_succ, show (l : Int) + (d - 1) = l + d - 1 by omega]
    grind

/-- The constant term of the `p`-th power of `m + m t + 1 / t`. -/
theorem coef_zero (m p : Nat) : coef m p 0 = sum (fun k => choose p k * choose (p - k) k * m ^ (p - k)) p := by
  rw [coef_sum]
  refine sum_congr p (fun k _ => ?_)
  unfold chooseZ
  rw [Int.add_zero, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]
end

section
/-! ### The statements for a fixed distance -/

/-- The sum of `p! / (k! k! (p - 2 k)!) m ^ (p - k)` over `k ≤ p / 2`: the terms with `p < 2 k` vanish. -/
def tau (m p : Nat) : Nat := sum (fun k => choose p k * choose (p - k) k * m ^ (p - k)) p

theorem pow_shift (L q : Nat) : ∀ a, (L + a) ^ (q + 1) ≤ L ^ (q + 1) + a * (q + 1) * (L + a) ^ q
  | 0 => Nat.le_add_right _ _
  | a + 1 => by
    have h := pow_shift L q a
    have h1 := pow_step' (L + a) q
    have h2 := Nat.mul_le_mul_left (a * (q + 1)) (Nat.pow_le_pow_left (Nat.le_succ (L + a)) q)
    have h3 : (a + 1) * (q + 1) * (L + a + 1) ^ q = a * (q + 1) * (L + a + 1) ^ q + (q + 1) * (L + a + 1) ^ q := by rw [Nat.add_mul a, Nat.one_mul, Nat.add_mul]
    rw [← Nat.add_assoc, h3]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h (Nat.add_le_add_left h2 _)) _) (Nat.le_of_eq (Nat.add_assoc _ _ _)))

theorem shift_up {L : Nat} (hL : 1 ≤ L) (t a q : Nat) : t * (L + a) ^ (q + 1) ≤ t * L ^ (q + 1) + t * (a * (q + 1) * (1 + a) ^ q) * L ^ q := by
  rw [Nat.mul_assoc t _ (L ^ q), ← Nat.mul_add]
  refine Nat.mul_le_mul_left t (Nat.le_trans (pow_shift L q a) (Nat.add_le_add_left ?_ _))
  rw [Nat.mul_assoc _ _ (L ^ q), ← Nat.mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ q)
  have := Nat.mul_le_mul_left a hL
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem shift_down (L t a q : Nat) : t * L ^ (q + 1) ≤ t * (L - a) ^ (q + 1) + t * (a * (q + 1)) * L ^ q := by
  rw [Nat.mul_assoc t _ (L ^ q), ← Nat.mul_add]
  refine Nat.mul_le_mul_left t ?_
  by_cases h : a ≤ L
  · have h1 := pow_shift (L - a) q a
    rwa [Nat.sub_add_cancel h] at h1
  · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (show L ≤ a by omega) (Nat.le_mul_of_pos_right a (Nat.succ_pos q)))
end

section
/-! ### The statements of the paper

The letters are the elements of `Fin M`. -/

theorem letters (M : Nat) : (List.finRange M).Nodup ∧ (∀ a, a ∈ List.finRange M) ∧ (List.finRange M).length = M :=
  ⟨List.nodup_finRange M, List.mem_finRange, List.length_finRange⟩

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by show choose n 0 + choose n 1 = _; rw [choose_zero, choose_one n, Nat.add_comm]

theorem tri_choose : ∀ n, tri n = choose n 2
  | 0 => rfl
  | n + 1 => by show tri n + n = choose n 1 + choose n 2; rw [choose_one, tri_choose n, Nat.add_comm]

/-- Theorem 1. The number `n` of words at distance two from `x`. Here `ch x` is the number of changes, `run x` and `run x.reverse`
are the lengths of the first and the last run, and `pairs x` counts the parts of at least three letters that alternate between two letters. -/
theorem number_two (M : Nat) (x : List (Fin M)) : ∃ n, Card (At 2 x) n ∧
    n + pairs x + 2 * (M - 1) * x.length = choose x.length 2 * (M - 1) ^ 2 + (M - 1) * (ch x * x.length + run x + run x.reverse) := by
  obtain ⟨h1, h2, h3⟩ := letters M
  obtain ⟨n, h4, h5⟩ := exact h1 h2 x
  rw [h3, tri_choose, Nat.mul_left_comm, ← Nat.mul_assoc] at h5
  rw [Nat.pow_two]
  exact ⟨n, h4, h5⟩

/-- Theorem 2. The greatest number for distance two and at least three letters, and the words for which it is attained. -/
theorem greatest_two (M L : Nat) (hM : 3 ≤ M) : Greatest (Fin M) 2 L (choose L 2 * (M - 1) ^ 2 + 2 * (M - 1) * choose (L - 1) 2) ∧
    ∀ x : List (Fin M), x.length = L → (Card (At 2 x) (choose L 2 * (M - 1) ^ 2 + 2 * (M - 1) * choose (L - 1) 2) ↔ Varied x) := by
  obtain ⟨h1, h2, h3⟩ := letters M
  have e : tri L * ((M - 1) * (M - 1)) + (M - 1) * (2 * tri (L - 1)) = choose L 2 * (M - 1) ^ 2 + 2 * (M - 1) * choose (L - 1) 2 := by
    rw [tri_choose, tri_choose, Nat.pow_two, Nat.mul_left_comm (M - 1), Nat.mul_assoc 2]
  have h4 := three_letters h1 h2 (by omega) L
  rw [h3, e] at h4
  refine ⟨h4, fun x hx => ?_⟩
  obtain ⟨n, h5, _⟩ := card_two h1 h2 x
  have h6 := (bound h1 h2 (by omega) h5).2
  rw [h3, hx, e] at h6
  exact ⟨fun h => h6.mp (h5.unique h), fun h => h6.mpr h ▸ h5⟩

/-- Theorem 3. The greatest number `n` for distance two and two letters. -/
theorem greatest_two_binary {L b q r n : Nat} (h1 : 2 * (b * (b - 1)) + 1 ≤ L) (h2 : L ≤ 2 * (b * (b + 1)) + 1) (hL : L = q * b + r) (hr : r < b)
    (hn : n + (b + 2) * L + (b - r) * choose (q - 1) 2 + r * choose q 2 = choose L 2 + L ^ 2 + 2) : Greatest (Fin 2) 2 L n := by
  obtain ⟨h3, h4, h5⟩ := letters 2
  exact two_letters h3 h4 h5 h1 h2 hL hr (by rw [tri_choose, tri_choose, tri_choose, ← Nat.pow_two]; exact hn)

/-- Theorem 4: the bounds for at least three letters. -/
theorem greatest_near (M p L : Nat) (hM : 3 ≤ M) (hp : 1 ≤ p) : ∃ n, Greatest (Fin M) p L n ∧
    tau (M - 1) p * (L - p * (4 * p + 5)) ^ p ≤ fact p * n ∧ fact p * n ≤ tau (M - 1) p * (L + 2 * p) ^ p := by
  obtain ⟨h1, h2, h3⟩ := letters M
  obtain ⟨n, h⟩ := greatest_exists h1 h2 (by omega) p L
  have h4 := growth_three h1 h2 (by omega) hp h
  have h5 := growth_upper h1 h2 (by omega) h
  rw [h3, coef_zero] at h4 h5
  exact ⟨n, h, h4, h5⟩

/-- Theorem 4: the bounds for two letters, for every `s ≥ p`. -/
theorem greatest_near_binary (p L s : Nat) (hp : 1 ≤ p) (hs : p ≤ s) : ∃ n, Greatest (Fin 2) p L n ∧
    tau 1 p * (L - p * (4 * s + 5)) ^ p ≤ fact p * n + p * ((L / (2 * s + 1) + 1) * (tau 1 p * L ^ (p - 1))) ∧ fact p * n ≤ tau 1 p * (L + 2 * p) ^ p := by
  obtain ⟨h1, h2, h3⟩ := letters 2
  obtain ⟨n, h⟩ := greatest_exists h1 h2 (by omega) p L
  have h4 := growth_two h1 h2 (by omega) h hs (by omega)
  have h5 := growth_upper h1 h2 (by omega) h
  rw [h3, coef_zero] at h4 h5
  exact ⟨n, h, h4, h5⟩

/-- Theorem 4: `p! S_p(L, M) = τ L ^ p + O(L ^ (p - 1))` for at least three letters. -/
theorem growth (M p : Nat) (hM : 3 ≤ M) (hp : 1 ≤ p) : ∃ C, ∀ L, 1 ≤ L → ∃ n, Greatest (Fin M) p L n ∧
    tau (M - 1) p * L ^ p ≤ fact p * n + C * L ^ (p - 1) ∧ fact p * n ≤ tau (M - 1) p * L ^ p + C * L ^ (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine ⟨tau (M - 1) (q + 1) * ((q + 1) * (4 * (q + 1) + 5) * (q + 1)) + tau (M - 1) (q + 1) * (2 * (q + 1) * (q + 1) * (1 + 2 * (q + 1)) ^ q), fun L hL => ?_⟩
  obtain ⟨n, h, h1, h2⟩ := greatest_near M (q + 1) L hM hp
  have h3 := shift_down L (tau (M - 1) (q + 1)) ((q + 1) * (4 * (q + 1) + 5)) q
  have h4 := shift_up hL (tau (M - 1) (q + 1)) (2 * (q + 1)) q
  refine ⟨n, h, ?_, ?_⟩ <;> rw [Nat.add_sub_cancel, Nat.add_mul] <;> omega

/-- Theorem 4: `p! S_p(L, 2) = τ L ^ p + O(L ^ (p - 1 / 2))`, with an upper bound `s` of the root of `L`. -/
theorem growth_binary (p : Nat) (hp : 1 ≤ p) : ∃ C, ∀ L s, 1 ≤ L → L ≤ s * s → ∃ n, Greatest (Fin 2) p L n ∧
    tau 1 p * L ^ p ≤ fact p * n + C * s * L ^ (p - 1) ∧ fact p * n ≤ tau 1 p * L ^ p + C * L ^ (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = tau 1 (q + 1) * (q + 1) * ((q + 1) * (4 * (q + 1) + 9) + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = tau 1 (q + 1) * (2 * (q + 1) * (q + 1) * (1 + 2 * (q + 1)) ^ q) := ⟨_, rfl⟩
  refine ⟨A + B, fun L s hL hs => ?_⟩
  have hs1 : 1 ≤ s := by cases s with | zero => omega | succ s => omega
  obtain ⟨n, h, h1, h2⟩ := greatest_near_binary (q + 1) L (q + 1 + s) hp (by omega)
  rw [Nat.add_sub_cancel] at h1 ⊢
  have h3 := shift_down L (tau 1 (q + 1)) ((q + 1) * (4 * (q + 1 + s) + 5)) q
  have h4 := shift_up hL (tau 1 (q + 1)) (2 * (q + 1)) q
  rw [← hB] at h4
  refine ⟨n, h, ?_, ?_⟩
  · have h5 : L / (2 * (q + 1 + s) + 1) + 1 ≤ 2 * s := by
      have : L / (2 * (q + 1 + s) + 1) ≤ s := Nat.div_le_of_le_mul (Nat.le_trans hs (Nat.mul_le_mul_right s (by omega)))
      omega
    have h6 : (q + 1) * (4 * (q + 1 + s) + 5) ≤ (q + 1) * (4 * (q + 1) + 9) * s := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have := Nat.mul_le_mul_left (4 * (q + 1) + 5) hs1
      grind
    have h7 := Nat.mul_le_mul_left (q + 1) (Nat.mul_le_mul_right (tau 1 (q + 1) * L ^ q) h5)
    have h8 := Nat.mul_le_mul_right (L ^ q) (Nat.mul_le_mul_left (tau 1 (q + 1)) (Nat.mul_le_mul_right (q + 1) h6))
    generalize tau 1 (q + 1) = t at *
    generalize L ^ q = u at *
    have h9 : A * s * u = t * ((q + 1) * (4 * (q + 1) + 9) * s * (q + 1)) * u + (q + 1) * (2 * s * (t * u)) := by rw [hA]; grind
    have h10 : (A + B) * s * u = A * s * u + B * s * u := by rw [Nat.add_mul, Nat.add_mul]
    omega
  · rw [Nat.add_mul]; omega

/-- Theorem 5. The greatest number for distances close to the length, and the words for which it is attained. -/
theorem greatest_far (M p L : Nat) (hM : 2 ≤ M) (hp : p ≤ L) (hL : M ^ 3 * (L - p) ≤ L) : Greatest (Fin M) p L (choose L p * (M - 1) ^ p) ∧
    ∀ x : List (Fin M), x.length = L → (Card (At p x) (choose L p * (M - 1) ^ p) ↔ ch x ≤ 1) := by
  obtain ⟨h1, h2, h3⟩ := letters M
  have key : ∀ (x : List (Fin M)) (n : Nat), x.length = L → Card (At p x) n →
      n ≤ choose L p * (M - 1) ^ p ∧ (n = choose L p * (M - 1) ^ p ↔ ch x ≤ 1) := by
    intro x n hx h
    subst hx
    have := end_bound h1 h2 (by omega) hp (by rw [h3]; exact hL) h
    rw [h3] at this
    exact this
  have fin : ∀ x : List (Fin M), ∃ n, Card (At p x) n := by
    intro x
    obtain ⟨n, h⟩ := (card_beyond h1 h2 x 0 x.length).and (fun y => lev x y = p)
    obtain ⟨k, h'⟩ := (card_ham h1 h2 x 0).and (fun y => lev x y = p)
    refine ⟨_, (h.or h' (fun y h h' => by omega)).congr (fun y => ?_)⟩
    have := ham_le x y
    show _ ↔ x.length = y.length ∧ lev x y = p
    omega
  have iff : ∀ x : List (Fin M), x.length = L → (Card (At p x) (choose L p * (M - 1) ^ p) ↔ ch x ≤ 1) := by
    intro x hx
    obtain ⟨n, h⟩ := fin x
    exact ⟨fun h' => (key x _ hx h').2.mp rfl, fun h' => (key x n hx h).2.mpr h' ▸ h⟩
  refine ⟨⟨⟨List.replicate L ⟨0, by omega⟩, List.length_replicate, (iff _ List.length_replicate).mpr ?_⟩, fun x n hx h => (key x n hx h).1⟩, iff⟩
  have flat : ∀ (n : Nat) (a : Fin M), ch (List.replicate n a) = 0 := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n => exact (ch_cons_same a (List.replicate n a)).trans ih
  rw [flat]
  exact Nat.zero_le _

/-- Proposition 6. -/
theorem greatest_far_limit {M p L n : Nat} (hL : 3 ≤ L) (hp : 2 ≤ p) (hpL : p ≤ L) (h : L < M * (L - p) + 2) (hn : Greatest (Fin M) p L n) :
    choose L p * (M - 1) ^ p < n := by
  have hM : 2 ≤ M := by
    match M, h with
    | 0, h => omega
    | 1, h => omega
    | M + 2, _ => omega
  have hp' : p < L := by
    rcases Nat.lt_or_ge p L with h1 | h1
    · exact h1
    · rw [show L - p = 0 by omega] at h; omega
  obtain ⟨h1, h2, h3⟩ := letters M
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin M, a ≠ b := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (Fin.mk.inj h)⟩
  by_cases h3L : L = 3
  · subst h3L
    have : p = 2 := by omega
    subst this
    obtain ⟨N, h4, h5⟩ := number_two M [a, b, a]
    obtain ⟨e1, e2, e3, e4⟩ := three_places hab
    refine Nat.lt_of_lt_of_le ?_ (hn.2 _ N rfl h4)
    rw [e1, e2, e3, e4] at h5
    have h5 : N + 1 + 2 * (M - 1) * 3 = choose 3 2 * (M - 1) ^ 2 + (M - 1) * (2 * 3 + 1 + 1) := h5
    omega
  · obtain ⟨l, rfl⟩ : ∃ l, L = l + 4 := ⟨L - 4, by omega⟩
    obtain ⟨N, h4, h5⟩ := arch_better h1 h2 hab (by omega) hp hp' (by rw [h3]; exact h)
    rw [h3] at h5
    exact Nat.lt_of_lt_of_le h5 (hn.2 _ N (arch_length _ _ _) h4)
end

/-- The example of the question. -/
example : lev ['a', 'b', 'c'] ['c', 'b', 'a'] = 2 := by simp [lev]

/-- The values of the constant in the paper. -/
example : [1, 2, 3, 4].map (tau 1) = [1, 3, 7, 19] ∧ [1, 2, 3, 4].map (tau 2) = [2, 8, 32, 136] ∧ [1, 2, 3, 4].map (tau 3) = [3, 15, 81, 459] := by decide

end Edit

#print axioms Edit.lev_least
#print axioms Edit.number_two
#print axioms Edit.greatest_two
#print axioms Edit.greatest_two_binary
#print axioms Edit.greatest_near
#print axioms Edit.greatest_near_binary
#print axioms Edit.growth
#print axioms Edit.growth_binary
#print axioms Edit.greatest_far
#print axioms Edit.greatest_far_limit
