import Tangrams.Count

/-! # Chunks (Lemmas 5 and 6) -/

namespace Tangrams
open List
variable {α β : Type*}

/-! ## The markers -/

/-- `n` markers from the place `i` on. -/
def mk (g : ℕ → β) : ℕ → ℕ → List β
  | _, 0 => []
  | i, n + 1 => g i :: mk g (i + 1) n

@[simp] theorem length_mk (g : ℕ → β) (i n : ℕ) : (mk g i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [mk, ih]

theorem mk_append (g : ℕ → β) (i m n : ℕ) : mk g i (m + n) = mk g i m ++ mk g (i + m) n := by
  induction m generalizing i with
  | zero => simp [mk]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by ring, mk, ih, mk, cons_append, show i + 1 + m = i + (m + 1) by ring]

theorem mk_block {g : ℕ → β} {i n : ℕ} {a f z : List β} (h : mk g i n = a ++ f ++ z) :
    f = mk g (i + a.length) f.length ∧ f.length ≤ n := by
  have hl := congrArg length h
  simp only [length_mk, length_append] at hl
  refine ⟨?_, by omega⟩
  rw [hl, mk_append, mk_append] at h
  have h1 := append_inj_left h (by simp)
  exact (append_inj_right h1 (by simp)).symm

/-! ## Sequences of chunks -/

/-- The word of a sequence of chunks; the first marker is `g i`. -/
def wd (g : ℕ → β) : ℕ → List (List α) → List (α ⊕ β)
  | _, [] => []
  | i, x :: c => x.map Sum.inl ++ Sum.inr (g i) :: wd g (i + 1) c

theorem wd_append (g : ℕ → β) (i : ℕ) (x y : List (List α)) :
    wd g i (x ++ y) = wd g i x ++ wd g (i + x.length) y := by
  induction x generalizing i with
  | nil => simp [wd]
  | cons a x ih =>
    simp only [cons_append, wd, ih, append_assoc, length_cons]
    rw [show i + 1 + x.length = i + (x.length + 1) by ring]

theorem length_wd {g : ℕ → β} {B : ℕ} {c : List (List α)} (h : ∀ x ∈ c, x.length + 1 = B) (i : ℕ) :
    (wd g i c).length = c.length * B := by
  induction c generalizing i with
  | nil => simp [wd]
  | cons x c ih =>
    rw [wd, length_append, length_cons, ih (fun x hx => h x (mem_cons_of_mem _ hx)), length_map, length_cons,
      ← h x (by simp)]
    ring

theorem wd_inj {g : ℕ → β} {B : ℕ} {c d : List (List α)} (hc : ∀ x ∈ c, x.length + 1 = B)
    (hd : ∀ x ∈ d, x.length + 1 = B) {i : ℕ} (h : wd g i c = wd g i d) : c = d := by
  induction c generalizing i d with
  | nil => cases d <;> simp_all [wd]
  | cons x c ih =>
    cases d with
    | nil => simp [wd] at h
    | cons y d =>
      rw [wd, wd] at h
      have h1 := hc x (by simp)
      have h2 := hd y (by simp)
      obtain ⟨e1, e2⟩ := append_inj h (by simp; omega)
      rw [(Sum.inl_injective.list_map e1 : x = y),
        ih (fun x hx => hc x (mem_cons_of_mem _ hx)) (fun x hx => hd x (mem_cons_of_mem _ hx)) (cons.inj e2).2]

/-- The markers in a word. -/
def marks (w : List (α ⊕ β)) : List β := w.filterMap Sum.getRight?

theorem marks_append (v w : List (α ⊕ β)) : marks (v ++ w) = marks v ++ marks w := by simp [marks]

theorem marks_wd (g : ℕ → β) (i : ℕ) (c : List (List α)) : marks (wd g i c) = mk g i c.length := by
  induction c generalizing i with
  | nil => rfl
  | cons x c ih =>
    have h1 : marks (x.map Sum.inl : List (α ⊕ β)) = [] := by simp [marks, filterMap_map, Function.comp_def]
    rw [wd, marks_append, h1, nil_append, length_cons, mk, ← ih]
    simp [marks]

/-- A block without markers lies in one chunk. -/
theorem block_in_chunk {g : ℕ → β} {c : List (List α)} {i : ℕ} {a f z : List (α ⊕ β)}
    (h : wd g i c = a ++ (f ++ z)) (hf : f ≠ []) (hm : ∀ b, Sum.inr b ∉ f) :
    ∃ x ∈ c, ∃ a' f' z', x = a' ++ f' ++ z' ∧ f = f'.map Sum.inl := by
  induction c generalizing i a with
  | nil =>
    rw [wd] at h
    have := h.symm
    rw [append_eq_nil_iff, append_eq_nil_iff] at this
    exact absurd this.2.1 hf
  | cons x c ih =>
    rw [wd] at h
    have one : ∀ c' : List (α ⊕ β), x.map Sum.inl = a ++ c' → f ++ z = c' ++ Sum.inr (g i) :: wd g (i + 1) c →
        ∃ x' ∈ x :: c, ∃ a' f' z', x' = a' ++ f' ++ z' ∧ f = f'.map Sum.inl := by
      intro c' h1 h2
      have : ∃ e, c' = f ++ e := by
        rcases append_eq_append_iff.mp h2 with ⟨e, h3, h4⟩ | ⟨e, h3, h4⟩
        · exact ⟨e, h3⟩
        · cases e with
          | nil => exact ⟨[], by simpa using h3.symm⟩
          | cons y e =>
            exfalso
            rw [cons_append, cons.injEq] at h4
            exact hm (g i) (by rw [h3, h4.1]; simp)
      obtain ⟨e, rfl⟩ := this
      obtain ⟨a', y, rfl, h3, h4⟩ := map_eq_append_iff.mp h1
      obtain ⟨f', z', rfl, h5, h6⟩ := map_eq_append_iff.mp h4
      exact ⟨a' ++ (f' ++ z'), by simp, a', f', z', by simp, h5.symm⟩
    rcases append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · cases a' with
      | nil => exact one [] (by simpa using h1.symm) (by simpa using h2.symm)
      | cons y a' =>
        rw [cons_append, cons.injEq] at h2
        obtain ⟨x', hx', r⟩ := ih h2.2
        exact ⟨x', mem_cons_of_mem _ hx', r⟩
    · exact one c' h1 h2

section
attribute [-instance] Sum.instBEq
variable [DecidableEq α] [DecidableEq β]

/-- A word without even blocks. -/
def Free (x : List α) : Prop := ∀ a f z, x = a ++ f ++ z → f ≠ [] → ¬ EvenWord f

theorem count_marks (f : List (α ⊕ β)) (b : β) : (marks f).count b = f.count (Sum.inr b) := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    cases x with
    | inl x =>
      rw [count_cons_of_ne (by simp), ← ih, marks, filterMap_cons_none rfl]
      rfl
    | inr x =>
      have : marks (Sum.inr x :: f) = x :: marks f := by simp [marks]
      rw [this, count_cons, count_cons, ih]
      simp

/-- **A tangram meets at least `T` chunks.** -/
theorem many_chunks {g : ℕ → β} {T : ℕ} (hg : ∀ i n, 0 < n → EvenWord (mk g i n) → T ≤ n)
    {c : List (List α)} (hc : ∀ x ∈ c, Free x) {i : ℕ} {a f z : List (α ⊕ β)}
    (h : wd g i c = a ++ f ++ z) (hf : f ≠ []) (he : EvenWord f) : T ≤ c.length := by
  have hm : EvenWord (marks f) := fun b => by rw [count_marks]; exact he _
  have h1 := congrArg marks h
  rw [marks_wd, marks_append, marks_append] at h1
  obtain ⟨h2, h3⟩ := mk_block h1
  by_cases h0 : marks f = []
  · exfalso
    obtain ⟨x, hx, a', f', z', h4, h5⟩ := block_in_chunk (by rw [h, append_assoc]) hf fun b hb => by
      have := count_marks f b
      rw [h0, count_nil] at this
      exact absurd (count_pos_iff.mpr hb) (by omega)
    refine hc x hx a' f' z' h4 (by rintro rfl; exact hf (by simpa using h5)) fun y => ?_
    have := he (Sum.inl y)
    rwa [h5, count_map_of_injective _ _ Sum.inl_injective] at this
  · refine (hg (i + (marks a).length) _ (length_pos_iff.mpr h0) ?_).trans h3
    rw [← h2]; exact hm

end

/-! ## Counting sequences -/

section
variable [DecidableEq α]

/-- Sequences of `j` words from `P`. -/
def seqs (P : Finset (List α)) : ℕ → Finset (List (List α))
  | 0 => {[]}
  | j + 1 => (seqs P j ×ˢ P).image fun e => e.1 ++ [e.2]

theorem mem_seqs {P : Finset (List α)} {j : ℕ} {c : List (List α)} :
    c ∈ seqs P j ↔ c.length = j ∧ ∀ x ∈ c, x ∈ P := by
  induction j generalizing c with
  | zero =>
    simp only [seqs, Finset.mem_singleton, length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ j ih =>
    simp only [seqs, Finset.mem_image, Finset.mem_product, Prod.exists, ih]
    constructor
    · rintro ⟨d, x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨by simp [h1], fun y hy => ?_⟩
      rcases mem_append.mp hy with h | h
      · exact h2 y h
      · rw [mem_singleton.mp h]; exact h3
    · rintro ⟨h1, h2⟩
      have hc : c ≠ [] := by rintro rfl; simp at h1
      refine ⟨c.dropLast, c.getLast hc, ⟨⟨by simp [h1], fun x hx => h2 x (mem_of_mem_dropLast hx)⟩,
        h2 _ (getLast_mem hc)⟩, dropLast_append_getLast hc⟩

open Classical in
/-- The good sequences: no tangram of cut number at most `k`. -/
noncomputable def good (g : ℕ → β) (P : Finset (List α)) (k j : ℕ) : Finset (List (List α)) :=
  (seqs P j).filter fun c => Avoids (wd g 0 c) k

open Classical in
/-- Sequences of `r` chunks with a tangram of cut number at most `k` that meets the first and the last. -/
noncomputable def bad (g : ℕ → β) (P : Finset (List α)) (B k r s : ℕ) : Finset (List (List α)) :=
  (seqs P r).filter fun c => ∃ a f e, wd g s c = a ++ f ++ e ∧ a.length < B ∧ e.length < B ∧ Cut f k

/-- One step: most extensions of a good sequence are good. -/
theorem step (g : ℕ → β) {P : Finset (List α)} {B k : ℕ} (hP : ∀ x ∈ P, x.length + 1 = B)
    (F : ℕ → ℕ) (hF : ∀ r s, (bad g P B k r s).card ≤ F r) (j : ℕ) :
    P.card * (good g P k j).card ≤ (good g P k (j + 1)).card +
      ∑ r ∈ Finset.Icc 1 (j + 1), F r * (good g P k (j + 1 - r)).card := by
  classical
  have h1 : P.card * (good g P k j).card = ((good g P k j ×ˢ P).image fun e => e.1 ++ [e.2]).card := by
    rw [Finset.card_image_of_injective, Finset.card_product, mul_comm]
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨h1, h2⟩ := append_inj' h rfl
    simp_all
  rw [h1]
  have h2 : ((good g P k j ×ˢ P).image fun e => e.1 ++ [e.2]) ⊆ good g P k (j + 1) ∪
      (Finset.Icc 1 (j + 1)).biUnion fun r =>
        (bad g P B k r (j + 1 - r) ×ˢ good g P k (j + 1 - r)).image fun e => e.2 ++ e.1 := by
    intro c hc
    obtain ⟨⟨d, x⟩, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at hd
    obtain ⟨hd, hx⟩ := hd
    simp only at hd hx ⊢
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    have hdx : d ++ [x] ∈ seqs P (j + 1) :=
      Finset.mem_image.mpr ⟨(d, x), Finset.mem_product.mpr ⟨hd1, hx⟩, rfl⟩
    by_cases hg : Avoids (wd g 0 (d ++ [x])) k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdx, hg⟩)
    refine Finset.mem_union_right _ ?_
    unfold Avoids at hg
    push Not at hg
    obtain ⟨a, f, e, h3, h4⟩ := hg
    obtain ⟨l1, l2⟩ := mem_seqs.mp hdx
    have hB : 0 < B := by have := hP x hx; omega
    have hlen := length_wd (g := g) (fun y hy => hP y (l2 y hy)) 0
    rw [l1] at hlen
    have hf : 0 < f.length := length_pos_iff.mpr h4.ne_nil
    have hlen' := congrArg length h3
    rw [length_append, length_append, hlen] at hlen'
    -- the tangram ends in the last chunk
    have he : e.length < B := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k1, k2⟩ := mem_seqs.mp hd1
      have hl := length_wd (g := g) (fun y hy => hP y (k2 y hy)) 0
      rw [k1] at hl
      rw [wd_append] at h3
      have : ∃ y, wd g 0 d = a ++ f ++ y := by
        rcases append_eq_append_iff.mp h3 with ⟨y, h5, h6⟩ | ⟨y, h5, h6⟩
        · have : y = [] := by
            have h7 := congrArg length h5
            simp only [length_append, hl] at h7
            rw [add_mul, one_mul] at hlen'
            exact length_eq_zero_iff.mp (by omega)
          subst this
          exact ⟨[], by simpa using h5.symm⟩
        · exact ⟨y, h5⟩
      obtain ⟨y, hy⟩ := this
      exact hd2 a f y hy h4
    -- the chunks before the tangram
    set i := a.length / B with hi
    have hij : i < j + 1 := by
      rw [hi, Nat.div_lt_iff_lt_mul hB]; omega
    have hdm := Nat.div_add_mod' a.length B
    rw [← hi] at hdm
    have hml := Nat.mod_lt a.length hB
    obtain ⟨y, z, hyz, hy⟩ : ∃ y z, d ++ [x] = y ++ z ∧ y.length = i :=
      ⟨(d ++ [x]).take i, (d ++ [x]).drop i, (take_append_drop _ _).symm, by rw [length_take, l1]; omega⟩
    have hzl : z.length = j + 1 - i := by
      have := congrArg length hyz
      rw [l1, length_append, hy] at this; omega
    have hyP : ∀ x ∈ y, x ∈ P := fun x hx => l2 x (by rw [hyz]; exact mem_append_left _ hx)
    have hzP : ∀ x ∈ z, x ∈ P := fun x hx => l2 x (by rw [hyz]; exact mem_append_right _ hx)
    have hyl := length_wd (g := g) (fun x hx => hP x (hyP x hx)) 0
    rw [hy] at hyl
    -- `y` is good
    have hyg : y ∈ good g P k i := by
      refine Finset.mem_filter.mpr ⟨mem_seqs.mpr ⟨hy, hyP⟩, ?_⟩
      have : ∃ u, d = y ++ u := by
        rcases append_eq_append_iff.mp hyz with ⟨u, h5, h6⟩ | ⟨u, h5, h6⟩
        · have h7 := congrArg length h5
          rw [length_append, hy, (mem_seqs.mp hd1).1] at h7
          have : u = [] := length_eq_zero_iff.mp (by omega)
          exact ⟨[], by simpa [this] using h5.symm⟩
        · exact ⟨u, h5⟩
      obtain ⟨u, rfl⟩ := this
      rw [wd_append] at hd2
      exact hd2.left
    refine Finset.mem_biUnion.mpr ⟨j + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_image.mpr ⟨(z, y), Finset.mem_product.mpr ⟨?_, ?_⟩, hyz.symm⟩⟩
    · refine Finset.mem_filter.mpr ⟨mem_seqs.mpr ⟨hzl, hzP⟩, ?_⟩
      rw [hyz, wd_append, zero_add, append_assoc] at h3
      have hs : j + 1 - (j + 1 - i) = y.length := by omega
      simp only [hs]
      rcases append_eq_append_iff.mp h3 with ⟨u, h5, h6⟩ | ⟨u, h5, h6⟩
      · refine ⟨u, f, e, by rw [h6, append_assoc], ?_, he, h4⟩
        have := congrArg length h5
        rw [length_append, hyl] at this
        omega
      · have h7 := congrArg length h5
        rw [length_append, hyl] at h7
        have : u = [] := length_eq_zero_iff.mp (by omega)
        subst this
        exact ⟨[], f, e, by simpa using h6.symm, by simpa using hB, he, h4⟩
    · rwa [show j + 1 - (j + 1 - i) = i by omega]
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul_right _ (hF _ _)

end

/-! ## Growth (Lemma 5) -/

/-- **Lemma 5** for `x = A / 2`. -/
theorem growth {A : ℝ} (hA : 0 < A) (C : ℕ → ℝ) (F : ℕ → ℝ) (h0 : ∀ j, 0 ≤ C j)
    (hF : ∀ r, 1 ≤ r → F r ≤ (A / 8) ^ r)
    (h : ∀ j, A * C j ≤ C (j + 1) + ∑ r ∈ Finset.Icc 1 (j + 1), F r * C (j + 1 - r)) (j : ℕ) :
    A / 2 * C j ≤ C (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h1 : ∀ i ≤ j, (A / 2) ^ i * C (j - i) ≤ C j := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih' =>
        intro hi
        have h2 := ih (j - (i + 1)) (by omega)
        rw [show j - (i + 1) + 1 = j - i by omega] at h2
        calc (A / 2) ^ (i + 1) * C (j - (i + 1)) = (A / 2) ^ i * (A / 2 * C (j - (i + 1))) := by ring
          _ ≤ (A / 2) ^ i * C (j - i) := by gcongr
          _ ≤ _ := ih' (by omega)
    have h2 : ∑ r ∈ Finset.Icc 1 (j + 1), F r * C (j + 1 - r) ≤ A / 2 * C j := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 (j + 1), A / 2 * C j * (1 / 4) ^ r := by
            refine Finset.sum_le_sum fun r hr => ?_
            obtain ⟨r1, r2⟩ := Finset.mem_Icc.mp hr
            obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
            have h3 := h1 i (by omega)
            rw [show j + 1 - (i + 1) = j - i by omega]
            calc F (i + 1) * C (j - i) ≤ (A / 8) ^ (i + 1) * C (j - i) :=
                  mul_le_mul_of_nonneg_right (hF _ r1) (h0 _)
              _ = A / 2 * (1 / 4) ^ (i + 1) * ((A / 2) ^ i * C (j - i)) := by
                  rw [show A / 8 = A / 2 * (1 / 4) by ring, mul_pow]; ring
              _ ≤ A / 2 * (1 / 4) ^ (i + 1) * C j := by gcongr
              _ = _ := by ring
        _ = A / 2 * C j * ∑ r ∈ Finset.Icc 1 (j + 1), (1 / 4 : ℝ) ^ r := by rw [Finset.mul_sum]
        _ ≤ A / 2 * C j * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (h0 j))
            have : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ r ≤ 1 - (1 / 4) ^ n := by
              intro n
              induction n with
              | zero => simp
              | succ n ih2 =>
                rw [Finset.sum_Icc_succ_top (by omega)]
                have : (0 : ℝ) < (1 / 4) ^ n := by positivity
                rw [pow_succ]
                linarith
            have h4 : (0 : ℝ) < (1 / 4) ^ (j + 1) := by positivity
            linarith [this (j + 1)]
        _ = _ := by ring
    have := h j
    linarith

end Tangrams
