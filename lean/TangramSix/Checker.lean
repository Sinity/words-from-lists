module

public import Tangrams

@[expose] public section

/-!
# Four letters and six cuts: the checker

A certificate is a tree of words on four letters, up to renaming the letters. Each leaf has a number that
encodes how a block at the end of the word can be cut into at most 7 pieces which form two equal words.
Large trees are divided: a tree can stop at a word that has been treated in an earlier theorem.
-/

namespace TangramSix
open List Tangram

variable {p q k : ℕ}

/-- `w` contains a tangram with at most 6 cuts. -/
def Has (w : Word q) : Prop := ∃ a f z : Word q, w = a ++ f ++ z ∧ Cut f 6

theorem cut_map (g : Fin p → Fin q) {f : Word p} (h : Cut f k) : Cut (f.map g) k := by
  obtain ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨ps.map (map g), u.map (map g), v.map (map g), ?_, ?_, by simpa using h3, ?_, ?_, ?_⟩
  · rw [← map_flatten, h1]
  · simpa using h2
  · rw [← map_append]; exact h4.map _
  · rw [← map_flatten, ← map_flatten, h5]
  · rw [← map_flatten]; simpa using h6

theorem has_map (g : Fin p → Fin q) {w : Word p} (h : Has w) : Has (w.map g) := by
  obtain ⟨a, f, z, rfl, hf⟩ := h
  exact ⟨a.map g, f.map g, z.map g, by simp, cut_map g hf⟩

/-- Every word of length at least 16 that begins with `w` contains such a tangram. -/
def Bad (w : Word 4) : Prop := ∀ v : Word 4, 16 ≤ (w ++ v).length → Has (w ++ v)

theorem bad_swap {w : Word 4} {c d : Fin 4} (hc : c ∉ w) (hd : d ∉ w) (h : Bad (w ++ [c])) :
    Bad (w ++ [d]) := by
  intro v hv
  have fix : w.map (Equiv.swap c d) = w := by
    conv_rhs => rw [← map_id w]
    refine map_congr_left fun a ha => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hc (e ▸ ha)) (fun e => hd (e ▸ ha))
  have h' := has_map (Equiv.swap c d) (h (v.map (Equiv.swap c d)) (by simpa using hv))
  have e : (w ++ [c] ++ v.map (Equiv.swap c d)).map (Equiv.swap c d) = w ++ [d] ++ v := by
    simp [fix, Function.comp_def]
  rwa [e] at h'

/-! ## Leaves -/

/-- The digits of `n` to base 16, up to the first 0, and the rest. -/
def digits : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | s+1, n => if n % 16 = 0 then ([], n / 16) else
      let r := digits s (n / 16)
      (n % 16 :: r.1, r.2)

def split : List ℕ → Word 4 → List (Word 4)
  | [], _ => []
  | l :: ls, f => f.take l :: split ls (f.drop l)

theorem split_length (ls : List ℕ) (f : Word 4) : (split ls f).length = ls.length := by
  induction ls generalizing f <;> simp_all [split]

theorem split_flatten (ls : List ℕ) (f : Word 4) (h : ls.sum = f.length) : (split ls f).flatten = f := by
  induction ls generalizing f with
  | nil => simp at h; simp [split, length_eq_zero_iff.mp h.symm]
  | cons l ls ih =>
    simp only [sum_cons] at h
    rw [split, flatten_cons, ih _ (by simp; omega), take_append_drop]

/-- The pieces `u` and the pieces `v` read the same nonempty word, and together they are all pieces. -/
def leaf (ps : List (Word 4)) (u v : List ℕ) : Bool :=
  (u ++ v).length == ps.length && (range ps.length).all (fun i => (u ++ v).contains i) &&
    (u.map fun i => ps.getD i []).flatten == (v.map fun i => ps.getD i []).flatten &&
    !(u.map fun i => ps.getD i []).flatten.isEmpty

theorem leaf_cut {f : Word 4} {ps : List (Word 4)} {u v : List ℕ} (hf : ps.flatten = f) (h0 : [] ∉ ps)
    (h7 : ps.length ≤ 7) (h : leaf ps u v = true) : Cut f 6 := by
  simp only [leaf, Bool.and_eq_true, beq_iff_eq, all_eq_true, mem_range, contains_iff_mem,
    Bool.not_eq_true', isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨ps, _, _, hf, h0, h7, ?_, h3, h4⟩
  have sub : range ps.length <+~ u ++ v :=
    subperm_of_subset nodup_range fun i hi => h2 i (mem_range.mp hi)
  have perm := sub.perm_of_length_le (by simp only [length_range]; omega)
  have e : ps = (range ps.length).map fun i => ps.getD i [] := by
    apply ext_getElem
    · simp
    · intro i a b; simp [getD_eq_getElem?_getD, getElem?_eq_getElem a]
  conv_lhs => rw [e]
  rw [← map_append]
  exact perm.map _

def leafCode (w : Word 4) (n : ℕ) : Bool :=
  let a := digits 8 n
  let b := digits 8 a.2
  let c := digits 8 b.2
  let ps := split a.1 (w.drop (w.length - a.1.sum))
  decide (a.1.sum ≤ w.length) && decide (ps.length ≤ 7) && ps.all (fun x => !x.isEmpty) &&
    leaf ps (b.1.map (· - 1)) (c.1.map (· - 1))

theorem leafCode_has {w : Word 4} {n : ℕ} (h : leafCode w n = true) (v : Word 4) : Has (w ++ v) := by
  simp only [leafCode, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨w.take (w.length - (digits 8 n).1.sum), w.drop (w.length - (digits 8 n).1.sum), v,
    by rw [take_append_drop], leaf_cut (split_flatten _ _ ?_) ?_ h2 h4⟩
  · rw [length_drop]; omega
  · intro hm
    have := all_eq_true.mp h3 _ hm
    simp at this

/-! ## Trees -/

/-- `n2`, `n3`, `n4` list the words that prolong a word by the first 2, 3 or 4 letters; `k` is for a word that
is known to be bad. -/
inductive Tree
  | k
  | l (n : ℕ)
  | n2 (a b : Tree)
  | n3 (a b c : Tree)
  | n4 (a b c d : Tree)

/-- The word `w` has the first `m` letters. The words in `K` are known to be bad. -/
def check (K : List (Word 4)) : Tree → Word 4 → ℕ → Bool
  | .k, w, _ => K.contains w
  | .l n, w, _ => leafCode w n
  | .n2 a b, w, m => decide (w.length < 16) && m == 1 && check K a (w ++ [0]) 1 && check K b (w ++ [1]) 2
  | .n3 a b c, w, m => decide (w.length < 16) && m == 2 && check K a (w ++ [0]) 2 && check K b (w ++ [1]) 2 &&
      check K c (w ++ [2]) 3
  | .n4 a b c d, w, m => decide (w.length < 16) && (m == 3 || m == 4) && check K a (w ++ [0]) m &&
      check K b (w ++ [1]) m && check K c (w ++ [2]) m && check K d (w ++ [3]) 4

theorem bad_of {w : Word 4} (hw : w.length < 16) (h : ∀ c : Fin 4, Bad (w ++ [c])) : Bad w := by
  intro v hv
  match v with
  | [] => simp at hv; omega
  | c :: v => simpa using h c v (by simpa using hv)

theorem sound {K : List (Word 4)} (hK : ∀ w ∈ K, Bad w) (t : Tree) :
    ∀ (w : Word 4) (m : ℕ), (∀ a ∈ w, a.val < m) → check K t w m = true → Bad w := by
  have grow : ∀ {w : Word 4} {m : ℕ} (c : Fin 4) (m' : ℕ), (∀ a ∈ w, a.val < m) → m ≤ m' → c.val < m' →
      ∀ a ∈ w ++ [c], a.val < m' := by
    intro w m c m' h h1 h2 a ha
    rcases mem_append.mp ha with ha | ha
    · exact (h a ha).trans_le h1
    · rw [mem_singleton.mp ha]; exact h2
  have new : ∀ {w : Word 4} {m : ℕ} (c d : Fin 4), (∀ a ∈ w, a.val < m) → m ≤ c.val → m ≤ d.val →
      Bad (w ++ [c]) → Bad (w ++ [d]) := by
    intro w m c d h hc hd
    exact bad_swap (fun hm => by have := h c hm; omega) (fun hm => by have := h d hm; omega)
  induction t with
  | k => intro w m _ h; exact hK w (contains_iff_mem.mp h)
  | l n => intro w m _ h v _; exact leafCode_has h v
  | n2 a b iha ihb =>
    intro w m hm h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, rfl⟩, h1⟩, h2⟩ := h
    have b0 := iha _ _ (grow 0 1 hm (by decide) (by decide)) h1
    have b1 := ihb _ _ (grow 1 2 hm (by decide) (by decide)) h2
    refine bad_of h0 fun c => ?_
    fin_cases c
    · exact b0
    · exact b1
    · exact new 1 2 hm (by decide) (by decide) b1
    · exact new 1 3 hm (by decide) (by decide) b1
  | n3 a b c iha ihb ihc =>
    intro w m hm h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h0, rfl⟩, h1⟩, h2⟩, h3⟩ := h
    have b2 := ihc _ _ (grow 2 3 hm (by decide) (by decide)) h3
    refine bad_of h0 fun c => ?_
    fin_cases c
    · exact iha _ _ (grow 0 2 hm le_rfl (by decide)) h1
    · exact ihb _ _ (grow 1 2 hm le_rfl (by decide)) h2
    · exact b2
    · exact new 2 3 hm (by decide) (by decide) b2
  | n4 a b c d iha ihb ihc ihd =>
    intro w m hm h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h5⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have m3 : 3 ≤ m := by omega
    refine bad_of h0 fun c => ?_
    fin_cases c
    · exact iha _ _ (grow 0 m hm le_rfl (lt_of_lt_of_le (by decide) m3)) h1
    · exact ihb _ _ (grow 1 m hm le_rfl (lt_of_lt_of_le (by decide) m3)) h2
    · exact ihc _ _ (grow 2 m hm le_rfl (lt_of_lt_of_le (by decide) m3)) h3
    · exact ihd _ _ (grow 3 4 hm (by omega) (by decide)) h4

theorem all_words (h : Bad [0]) (w : Word 4) (hw : 16 ≤ w.length) : Has w := by
  match w with
  | [] => simp at hw
  | c :: v => exact bad_swap (w := []) (c := 0) (d := c) (by simp) (by simp) h v (by simpa using hw)

theorem cut_mono {f : Word q} {k k' : ℕ} (hk : k ≤ k') (h : Cut f k) : Cut f k' := by
  obtain ⟨ps, u, v, h1, h2, h3, h4⟩ := h
  exact ⟨ps, u, v, h1, h2, by omega, h4⟩

/-- At most four letters and at least six cuts. -/
theorem not_avoids (h : Bad [0]) (hq : q ≤ 4) (hk : 6 ≤ k) (w : Word q)
    (hw : 16 ≤ w.length) : ¬ Avoids w k := by
  intro ha
  obtain ⟨a, f, z, e, hf⟩ := all_words h (w.map (Fin.castLE hq)) (by simpa using hw)
  obtain ⟨x, z', rfl, hx, hz⟩ := map_eq_append_iff.mp e
  obtain ⟨a', f', rfl, _, hf'⟩ := map_eq_append_iff.mp hx
  have q0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      cases hl : a' ++ f' ++ z' with
      | nil => rw [hl] at hw; simp at hw
      | cons c _ => exact c.elim0
    · exact h0
  let g : Fin 4 → Fin q := fun i => if hi : i.val < q then ⟨i.val, hi⟩ else ⟨0, q0⟩
  have back : (f'.map (Fin.castLE hq)).map g = f' := by
    rw [map_map]
    conv_rhs => rw [← map_id f']
    refine map_congr_left fun i _ => ?_
    simp [g]
  have c := cut_map g (hf'.symm ▸ hf : Cut (f'.map (Fin.castLE hq)) 6)
  rw [back] at c
  exact ha a' f' z' rfl (cut_mono hk c)

end TangramSix
