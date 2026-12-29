/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
The number of words without a repeated pair of neighbouring letters.
-/

/-!
Let `A n` be the number of words over `n` letters in which no factor of length at least two occurs at two different places. Then
`A n = 2 n (n!) ^ n (1 + O(1 / √n))` (`number_of_words`, `number_of_words_limit`). Exactly `(n!) ^ n` of these words have the
largest possible length `n ^ 2 + 1` (`longest_words`).

Outline. A word of this kind is a trail in the complete digraph on the letters, with loops. Fix the `k` arcs that it does not use.
By the theorem of van Aardenne-Ehrenfest and de Bruijn (`best`) the number of these trails is a number of trees times
factorials. Cayley's formula (`cayley`) bounds the number of trees from above. Without the trees that contain a missing arc it
gives a lower bound. The first letters and the second letters of the missing arcs form two words that are rearrangements of each
other up to one letter. So the sum over all sets of `k` missing arcs is close to `k + 1` times a sum `hh n k` over all words with
`k` letters (`T_le`, `T_le_tree`, `T_ge`). Lists with a repeated arc contribute little (`Q_le`). Removing the last letter shows
that `hh n (k + 1)` is close to `(1 - k / (2 n)) * hh n k` (`hh_ge`, `decrease`). So the sum of `k * hh n k` over `k` is close to
`2 n`. All numbers are rational.
-/
namespace Pairs

/-! ## Definitions -/

/-- The factorial. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

/-- All words of length `m` over the letters `0, …, n - 1`. -/
def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range n).flatMap fun x => (words n m).map (x :: ·)

/-- No factor of length at least two occurs at two different places. The places may overlap. -/
def NoRepeat (w : List Nat) : Prop :=
  ∀ i j l, i < j → 2 ≤ l → j + l ≤ w.length → (w.drop i).take l ≠ (w.drop j).take l

open Classical in
/-- All words over `n` letters in which no factor of length at least two occurs twice. The empty word is one of them. -/
noncomputable def good (n : Nat) : List (List Nat) :=
  ((List.range (n * n + 2)).flatMap (words n)).filter fun w => decide (NoRepeat w)

/-- The number of these words. -/
noncomputable def A (n : Nat) : Nat := (good n).length

/-! ## Proof -/

section
variable {α β : Type}

/-! ### Indicators and sums -/

open Classical in
/-- One if the statement holds, zero otherwise. -/
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_true h]; decide
  · rw [ind_false h]; decide
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_true h]; decide
  · rw [ind_false h]; decide
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> by_cases h' : q <;> simp [ind, h, h']
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]; decide
  · rw [ind_false hp]; exact ind_nonneg q
/-- An indicator as a factor allows to use the statement. -/
theorem ind_mul_congr {p : Prop} {a b : Rat} (h : p → a = b) : ind p * a = ind p * b := by
  by_cases hp : p
  · rw [h hp]
  · rw [ind_false hp]; simp

/-- The sum of `f` over a list. -/
def sl : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + sl l f

theorem sl_congr {f g : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → sl l f = sl l g
  | [], _ => rfl
  | a :: l, h => by
    rw [sl, sl, h a List.mem_cons_self, sl_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sl_mono {f g : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → sl l f ≤ sl l g
  | [], _ => Rat.le_refl
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sl_mono (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [sl, sl]; grind

theorem sl_add (f g : α → Rat) : ∀ l : List α, sl l (fun a => f a + g a) = sl l f + sl l g
  | [] => (Rat.add_zero 0).symm
  | a :: l => by rw [sl, sl, sl, sl_add f g l]; grind

theorem sl_mul (c : Rat) (f : α → Rat) : ∀ l : List α, sl l (fun a => c * f a) = c * sl l f
  | [] => by simp [sl]
  | a :: l => by rw [sl, sl, sl_mul c f l]; grind

theorem sl_mul_right (c : Rat) (f : α → Rat) (l : List α) : sl l (fun a => f a * c) = sl l f * c := by
  rw [Rat.mul_comm, ← sl_mul]; exact sl_congr fun a _ => Rat.mul_comm _ _

theorem sl_zero (l : List α) : sl l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sl, ih, Rat.add_zero]

theorem sl_const (c : Rat) : ∀ l : List α, sl l (fun _ => c) = l.length * c
  | [] => by simp [sl]
  | a :: l => by rw [sl, sl_const c l, List.length_cons, Rat.natCast_add]; grind

theorem sl_nonneg {f : α → Rat} {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ sl l f := by
  rw [← sl_zero l]; exact sl_mono h

theorem sl_append (f : α → Rat) : ∀ l m : List α, sl (l ++ m) f = sl l f + sl m f
  | [], m => by rw [List.nil_append, sl]; grind
  | a :: l, m => by rw [List.cons_append, sl, sl, sl_append f l m]; grind

theorem sl_perm {l m : List α} (h : l.Perm m) (f : α → Rat) : sl l f = sl m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [sl, sl, ih]
  | swap a b l => rw [sl, sl, sl, sl]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

theorem sl_comm (f : α → β → Rat) (m : List β) : ∀ l : List α,
    sl l (fun a => sl m fun b => f a b) = sl m fun b => sl l fun a => f a b
  | [] => by simp only [sl]; rw [sl_zero]
  | a :: l => by simp only [sl]; rw [sl_comm f m l, sl_add]

theorem sl_map (g : α → β) (f : β → Rat) : ∀ l : List α, sl (l.map g) f = sl l fun a => f (g a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, sl, sl, sl_map g f l]

theorem sl_flatMap (g : α → List β) (f : β → Rat) : ∀ l : List α, sl (l.flatMap g) f = sl l fun a => sl (g a) f
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, sl_append, sl, sl_flatMap g f l]

/-- One term of a sum. -/
theorem sl_eq {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l) (f : α → Rat) : sl l (fun a => ind (a = x) * f a) = f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [sl]
    have hl' := List.nodup_cons.1 hl
    by_cases h : a = x
    · subst h
      rw [ind_true rfl, sl_congr (g := fun _ => 0), sl_zero]
      · grind
      · intro b hb
        rw [ind_false (p := b = a) (fun e => hl'.1 (by rw [← e]; exact hb))]; simp
    · rw [ind_false h, ih hl'.2 ((List.mem_cons.1 hx).resolve_left fun e => h e.symm)]; grind

theorem sl_le_of_mem {l : List α} {f : α → Rat} (hf : ∀ a ∈ l, 0 ≤ f a) {x : α} (hx : x ∈ l) : f x ≤ sl l f := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [sl]
    have h1 := hf a List.mem_cons_self
    have h2 := sl_nonneg (l := l) fun b hb => hf b (List.mem_cons_of_mem _ hb)
    rcases List.mem_cons.1 hx with h | h
    · subst h; grind
    · have := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) h; grind

theorem sl_filter (p : α → Bool) (f : α → Rat) : ∀ l : List α, sl (l.filter p) f = sl l fun a => ind (p a = true) * f a
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, sl, sl, sl_filter p f l, ind_true h]; grind
    · rw [List.filter_cons_of_neg h, sl, sl_filter p f l, ind_false h]; grind

/-! ### Sums over words -/

/-- The sum of `F` over the words of length `m` over the alphabet `A`. -/
def sw (A : List α) : Nat → (List α → Rat) → Rat
  | 0, F => F []
  | m + 1, F => sl A fun x => sw A m fun u => F (x :: u)

/-- `u` is a word of length `m` over the alphabet. -/
def IsWord (A : List α) (m : Nat) (u : List α) : Prop := u.length = m ∧ ∀ x ∈ u, x ∈ A

theorem IsWord.cons {A : List α} {m : Nat} {u : List α} {x : α} (hx : x ∈ A) (h : IsWord A m u) : IsWord A (m + 1) (x :: u) :=
  ⟨by rw [List.length_cons, h.1], fun y hy => by
    rcases List.mem_cons.1 hy with e | e
    · rw [e]; exact hx
    · exact h.2 y e⟩

theorem sw_mono {A : List α} : ∀ {m : Nat} {F G : List α → Rat}, (∀ u, IsWord A m u → F u ≤ G u) → sw A m F ≤ sw A m G
  | 0, _, _, h => h [] ⟨rfl, by simp⟩
  | _ + 1, _, _, h => sl_mono fun _ hx => sw_mono fun _ hu => h _ (hu.cons hx)

theorem sw_congr {A : List α} : ∀ {m : Nat} {F G : List α → Rat}, (∀ u, IsWord A m u → F u = G u) → sw A m F = sw A m G
  | 0, _, _, h => h [] ⟨rfl, by simp⟩
  | _ + 1, _, _, h => sl_congr fun _ hx => sw_congr fun _ hu => h _ (hu.cons hx)

theorem sw_add {A : List α} : ∀ (m : Nat) (F G : List α → Rat), sw A m (fun u => F u + G u) = sw A m F + sw A m G
  | 0, _, _ => rfl
  | m + 1, F, G => by
    simp only [sw]
    rw [← sl_add]; exact sl_congr fun x _ => sw_add m _ _

theorem sw_mul {A : List α} (c : Rat) : ∀ (m : Nat) (F : List α → Rat), sw A m (fun u => c * F u) = c * sw A m F
  | 0, _ => rfl
  | m + 1, F => by
    simp only [sw]
    rw [← sl_mul]; exact sl_congr fun x _ => sw_mul c m _

theorem sw_zero (A : List α) : ∀ m, sw A m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp only [sw]; rw [sw_zero A m, sl_zero]

theorem sw_nonneg {A : List α} {m : Nat} {F : List α → Rat} (h : ∀ u, IsWord A m u → 0 ≤ F u) : 0 ≤ sw A m F := by
  rw [← sw_zero A m]; exact sw_mono h

theorem sw_sl {A : List α} (l : List β) : ∀ (m : Nat) (F : List α → β → Rat),
    sw A m (fun u => sl l fun b => F u b) = sl l fun b => sw A m fun u => F u b
  | 0, _ => rfl
  | m + 1, F => by
    simp only [sw]
    rw [← sl_comm]; exact sl_congr fun x _ => sw_sl l m _

theorem sw_sw {A : List α} {B : List β} (k : Nat) : ∀ (m : Nat) (F : List α → List β → Rat),
    sw A m (fun u => sw B k fun v => F u v) = sw B k fun v => sw A m fun u => F u v
  | 0, _ => rfl
  | m + 1, F => by
    simp only [sw]
    rw [sw_sl]; exact sl_congr fun x _ => sw_sw k m _

/-- The value does not change if the word is rearranged. -/
def Sym (F : List α → Rat) : Prop := ∀ u v, u.Perm v → F u = F v

theorem Sym.cons {F : List α → Rat} (h : Sym F) (x : α) : Sym fun u => F (x :: u) := fun _ _ e => h _ _ (e.cons x)

/-- The number of places of `x` in `u`. -/
noncomputable def co (x : α) : List α → Rat
  | [] => 0
  | y :: u => ind (y = x) + co x u

theorem co_perm (x : α) : Sym (co x) := by
  intro u v h
  induction h with
  | nil => rfl
  | cons a _ ih => rw [co, co, ih]
  | swap a b l => simp only [co]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

theorem co_nonneg (x : α) : ∀ u : List α, 0 ≤ co x u
  | [] => Rat.le_refl
  | y :: u => by
    have h1 := co_nonneg x u
    have h2 := ind_nonneg (y = x)
    rw [co]; grind

/-- Marking a place with the letter `x`. -/
theorem sw_count {A : List α} (hA : A.Nodup) {x : α} (hx : x ∈ A) : ∀ (m : Nat) (F : List α → Rat), Sym F →
    sw A (m + 1) (fun u => co x u * F u) = (m + 1 : Nat) * sw A m (fun u => F (x :: u))
  | 0, F, _ => by
    simp only [sw, co]
    rw [sl_congr (g := fun a => ind (a = x) * F [a]) (fun a _ => by grind), sl_eq hA hx]
    grind
  | m + 1, F, hF => by
    have h1 : sw A (m + 1 + 1) (fun u => co x u * F u) = sl A (fun a => ind (a = x) * sw A (m + 1) fun u => F (a :: u)) +
        sl A fun a => sw A (m + 1) fun u => co x u * F (a :: u) := by
      rw [← sl_add, sw]
      refine sl_congr fun a _ => ?_
      rw [← sw_mul, ← sw_add]
      refine sw_congr fun u _ => ?_
      rw [co]; grind
    rw [h1, sl_eq hA hx, sl_congr fun a _ => sw_count hA hx m _ (hF.cons a), sl_mul]
    have h2 : (sl A fun a => sw A m fun u => F (a :: x :: u)) = sw A (m + 1) fun u => F (x :: u) := by
      rw [sw]
      exact sl_congr fun a _ => sw_congr fun u _ => hF _ _ (.swap x a u)
    rw [h2]
    have h3 : ((m + 1 + 1 : Nat) : Rat) = (m + 1 : Nat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [h3]; grind

/-- Marking two places with the letter `x`. -/
theorem sw_count_two {A : List α} (hA : A.Nodup) {x : α} (hx : x ∈ A) (m : Nat) (F : List α → Rat) (hF : Sym F) :
    sw A (m + 2) (fun u => co x u * (co x u - 1) * F u) = (m + 2 : Nat) * ((m + 1 : Nat) * sw A m (fun u => F (x :: x :: u))) := by
  have h1 := sw_count hA hx (m + 1) (fun u => (co x u - 1) * F u) fun u v e => by
    show (co x u - 1) * F u = (co x v - 1) * F v
    rw [co_perm x u v e, hF u v e]
  have h2 := sw_count hA hx m (fun u => F (x :: u)) (hF.cons x)
  rw [sw_congr (G := fun u => co x u * ((co x u - 1) * F u)) (fun u _ => by grind)]
  rw [h1, sw_congr (G := fun u => co x u * F (x :: u)) (fun u _ => by rw [co, ind_true rfl]; grind), h2]

/-- A sum over pairs of words of the same length. -/
theorem sw_zip {A : List α} {B : List β} : ∀ (m : Nat) (F : List (α × β) → Rat),
    sw (A.flatMap fun a => B.map fun b => (a, b)) m F = sw A m fun u => sw B m fun v => F (u.zip v)
  | 0, _ => rfl
  | m + 1, F => by
    simp only [sw]
    rw [sl_flatMap]
    refine sl_congr fun a _ => ?_
    rw [sl_map, sw_sl]
    refine sl_congr fun b _ => ?_
    rw [sw_zip m]
    rfl

end

/-! ### Choosing a function -/

/-- Change the value at one place. -/
def upd {γ : Type} (g : Nat → γ) (i : Nat) (v : γ) : Nat → γ := fun j => if j = i then v else g j

theorem upd_self {γ : Type} (g : Nat → γ) (i : Nat) (v : γ) : upd g i v i = v := by simp [upd]
theorem upd_ne {γ : Type} (g : Nat → γ) {i j : Nat} (v : γ) (h : j ≠ i) : upd g i v j = g j := by simp [upd, h]
theorem upd_comm {γ : Type} (g : Nat → γ) {i j : Nat} (v w : γ) (h : i ≠ j) : upd (upd g i v) j w = upd (upd g j w) i v := by
  funext k
  by_cases h1 : k = i
  · subst h1; rw [upd_ne _ _ h, upd_self, upd_self]
  · by_cases h2 : k = j
    · subst h2; rw [upd_self, upd_ne _ _ h1, upd_self]
    · rw [upd_ne _ _ h2, upd_ne _ _ h1, upd_ne _ _ h1, upd_ne _ _ h2]

/-- The number of ways to choose `g i` from `C i` for all `i` in a list, such that `P` holds. The other values are given. -/
noncomputable def cnt (C : Nat → List Nat) (P : (Nat → Nat) → Prop) : List Nat → (Nat → Nat) → Rat
  | [], g => ind (P g)
  | i :: U, g => sl (C i) fun v => cnt C P U (upd g i v)

theorem cnt_nonneg (C : Nat → List Nat) (P : (Nat → Nat) → Prop) : ∀ (U : List Nat) (g : Nat → Nat), 0 ≤ cnt C P U g
  | [], _ => ind_nonneg _
  | _ :: U, _ => sl_nonneg fun _ _ => cnt_nonneg C P U _

theorem cnt_perm (C : Nat → List Nat) (P : (Nat → Nat) → Prop) {U V : List Nat} (h : U.Perm V) :
    U.Nodup → ∀ g, cnt C P U g = cnt C P V g := by
  induction h with
  | nil => intro _ _; rfl
  | cons a _ ih => intro hn g; exact sl_congr fun v _ => ih (List.nodup_cons.1 hn).2 _
  | swap a b l =>
    intro hn g
    have hab : b ≠ a := fun e => (List.nodup_cons.1 hn).1 (by rw [e]; exact List.mem_cons_self)
    simp only [cnt]
    rw [sl_comm]
    refine sl_congr fun v _ => sl_congr fun w _ => ?_
    rw [upd_comm g w v hab]
  | trans h1 _ ih1 ih2 => intro hn g; rw [ih1 hn, ih2 (h1.nodup_iff.1 hn)]

/-- `g'` is one of the functions that `cnt` counts, apart from the condition `P`. -/
def Ext (C : Nat → List Nat) (U : List Nat) (g g' : Nat → Nat) : Prop := (∀ i, i ∉ U → g' i = g i) ∧ ∀ i, i ∈ U → g' i ∈ C i

theorem cnt_mono {C : Nat → List Nat} {P Q : (Nat → Nat) → Prop} : ∀ {U : List Nat}, U.Nodup → ∀ {g : Nat → Nat},
    (∀ g', Ext C U g g' → P g' → Q g') → cnt C P U g ≤ cnt C Q U g
  | [], _, _, h => ind_mono (h _ ⟨fun _ _ => rfl, fun _ h => by cases h⟩)
  | i :: U, hn, g, h => by
    refine sl_mono fun v hv => cnt_mono (List.nodup_cons.1 hn).2 fun g' hg' => h g' ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hg'.1 j fun h' => hj (List.mem_cons_of_mem _ h'), upd_ne _ _ fun e => hj (by rw [e]; exact List.mem_cons_self)]
    · by_cases hU : j ∈ U
      · exact hg'.2 j hU
      · rw [hg'.1 j hU, (List.mem_cons.1 hj).resolve_right hU, upd_self]; exact hv

theorem cnt_congr {C : Nat → List Nat} {P Q : (Nat → Nat) → Prop} {U : List Nat} (hU : U.Nodup) {g : Nat → Nat}
    (h : ∀ g', Ext C U g g' → (P g' ↔ Q g')) : cnt C P U g = cnt C Q U g :=
  Rat.le_antisymm (cnt_mono hU fun g' hg' => (h g' hg').1) (cnt_mono hU fun g' hg' => (h g' hg').2)

theorem cnt_false (C : Nat → List Nat) : ∀ (U : List Nat) (g : Nat → Nat), cnt C (fun _ => False) U g = 0
  | [], _ => ind_false id
  | i :: U, g => by rw [cnt, sl_congr fun v _ => cnt_false C U _, sl_zero]

theorem cnt_none {C : Nat → List Nat} {P : (Nat → Nat) → Prop} {U : List Nat} (hU : U.Nodup) {g : Nat → Nat}
    (h : ∀ g', Ext C U g g' → ¬ P g') : cnt C P U g = 0 := by
  rw [cnt_congr (Q := fun _ => False) hU fun g' hg' => ⟨h g' hg', False.elim⟩, cnt_false]

/-! ### Functions that lead to one place -/

/-- Following `g` from a place leads to `t`. -/
inductive Reach (g : Nat → Nat) (t : Nat) : Nat → Prop
  | here : Reach g t t
  | step {i : Nat} : Reach g t (g i) → Reach g t i

theorem Reach.next {g : Nat → Nat} {t i : Nat} (h : Reach g t i) (hi : i ≠ t) : Reach g t (g i) := by
  cases h with
  | here => exact absurd rfl hi
  | step h => exact h

theorem Reach.trans {g : Nat → Nat} {s t i : Nat} (h : Reach g s i) (h' : Reach g t s) : Reach g t i := by
  induction h with
  | here => exact h'
  | step _ ih => exact .step ih

/-- A set that is mapped to itself and does not contain `t` does not lead to `t`. -/
theorem Reach.stuck {g : Nat → Nat} {t i : Nat} {Q : Nat → Prop} (h : Reach g t i) (hQ : ∀ j, Q j → Q (g j)) (ht : ¬ Q t) : ¬ Q i := by
  induction h with
  | here => exact ht
  | step _ ih => exact fun h => ih (hQ _ h)

/-- Following `g` leads from every place to `t`. -/
def Ok (n t : Nat) (g : Nat → Nat) : Prop := ∀ i, i < n → Reach g t i

/-- A stage of the exploration of `g`. The places in `S` lead to `t`, those in `P` lead to `p`, where `g p` is not yet known, and
nothing is known about those in `U`. -/
structure Stage (n t : Nat) (S P U : List Nat) (p : Nat) (g : Nat → Nat) : Prop where
  perm : (S ++ P ++ U).Perm (List.range n)
  hp : p ∈ P
  ht : t ∈ S
  hS : ∀ g', (∀ i, i ∈ S → i ≠ t → g' i = g i) → ∀ i, i ∈ S → Reach g' t i
  hP : ∀ g', (∀ i, i ∈ P → i ≠ p → g' i = g i) → ∀ i, i ∈ P → Reach g' p i
  hcl : ∀ i, i ∈ P → i ≠ p → g i ∈ P

section
variable {n t : Nat} {S P U : List Nat} {p : Nat} {g : Nat → Nat}

theorem Stage.nodup (h : Stage n t S P U p g) : (S ++ P ++ U).Nodup := h.perm.nodup_iff.2 List.nodup_range

theorem Stage.disj (h : Stage n t S P U p g) {i : Nat} (hi : i ∈ S) : i ∉ P := fun h' => by
  have h1 := (List.nodup_append.1 h.nodup).1
  exact (List.nodup_append.1 h1).2.2 i hi i h' rfl

theorem Stage.disjU (h : Stage n t S P U p g) {i : Nat} (hi : i ∈ S ++ P) : i ∉ U := fun h' =>
  (List.nodup_append.1 h.nodup).2.2 i hi i h' rfl

/-- If `g p` lies in `S`, then the places in `P` lead to `t`, too. -/
theorem Stage.solved (h : Stage n t S P U p g) {v : Nat} (hv : v ∈ S) (g' : Nat → Nat)
    (hg : ∀ i, i ∈ S ++ P → i ≠ t → g' i = upd g p v i) : ∀ i, i ∈ S ++ P → Reach g' t i := by
  have htP : ∀ i, i ∈ P → i ≠ t := fun i hi e => h.disj h.ht (by rw [← e]; exact hi)
  have h1 : ∀ i, i ∈ S → Reach g' t i := h.hS g' fun i hi hit => by
    rw [hg i (List.mem_append_left _ hi) hit, upd_ne _ _ fun e => h.disj hi (by rw [e]; exact h.hp)]
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · exact h1 i hi
  · have h2 := h.hP g' (fun j hj hjp => by rw [hg j (List.mem_append_right _ hj) (htP j hj), upd_ne _ _ hjp]) i hi
    refine h2.trans (.step ?_)
    rw [hg p (List.mem_append_right _ h.hp) (htP p h.hp), upd_self]
    exact h1 v hv

theorem Stage.nextS {q : Nat} (h : Stage n t S P (q :: U) p g) {v : Nat} (hv : v ∈ S) : Stage n t (S ++ P) [q] U q (upd g p v) where
  perm := by have := h.perm; simpa using this
  hp := List.mem_cons_self
  ht := List.mem_append_left _ h.ht
  hS := h.solved hv
  hP := fun g' _ i hi => by rw [List.mem_singleton.1 hi]; exact .here
  hcl := fun i hi hiq => absurd (List.mem_singleton.1 hi) hiq

theorem Stage.nextU (h : Stage n t S P U p g) {v : Nat} (hv : v ∈ U) : Stage n t S (v :: P) (U.erase v) v (upd g p v) where
  perm := by
    refine List.Perm.trans ?_ h.perm
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left S ?_
    exact (List.perm_middle (a := v) (l₁ := P) (l₂ := U.erase v)).symm.trans ((List.perm_cons_erase hv).symm.append_left P)
  hp := List.mem_cons_self
  ht := h.ht
  hS := fun g' hg => h.hS g' fun i hi hit => by
    rw [hg i hi hit, upd_ne _ _ fun e => h.disj hi (by rw [e]; exact h.hp)]
  hP := fun g' hg i hi => by
    rcases List.mem_cons.1 hi with e | hi
    · rw [e]; exact .here
    · have hvP : ∀ j, j ∈ P → j ≠ v := fun j hj e => h.disjU (List.mem_append_right _ hj) (by rw [e]; exact hv)
      refine (h.hP g' (fun j hj hjp => ?_) i hi).trans (.step ?_)
      · rw [hg j (List.mem_cons_of_mem _ hj) (hvP j hj), upd_ne _ _ hjp]
      · rw [hg p (List.mem_cons_of_mem _ h.hp) (hvP p h.hp), upd_self]; exact .here
  hcl := fun i hi hiv => by
    have hi' := (List.mem_cons.1 hi).resolve_left hiv
    by_cases hip : i = p
    · rw [hip, upd_self]; exact List.mem_cons_self
    · rw [upd_ne _ _ hip]; exact List.mem_cons_of_mem _ (h.hcl i hi' hip)

/-- If `g p` lies in `P`, then there is a cycle. -/
theorem Stage.nextP (h : Stage n t S P U p g) {v : Nat} (hv : v ∈ P) (C : Nat → List Nat) : cnt C (Ok n t) U (upd g p v) = 0 := by
  refine cnt_none (List.nodup_append.1 h.nodup).2.1 fun g' hg' hok => ?_
  have hpn : p < n := List.mem_range.1 (h.perm.mem_iff.1 (List.mem_append_left _ (List.mem_append_right _ h.hp)))
  refine (hok p hpn).stuck (Q := (· ∈ P)) (fun j hj => ?_) (h.disj h.ht) h.hp
  rw [hg'.1 j (h.disjU (List.mem_append_right _ hj))]
  by_cases hjp : j = p
  · rw [hjp, upd_self]; exact hv
  · rw [upd_ne _ _ hjp]; exact h.hcl j hj hjp

theorem Stage.last (h : Stage n t S P [] p g) {v : Nat} (hv : v ∈ S) : Ok n t (upd g p v) := fun i hi =>
  h.solved hv _ (fun _ _ _ => rfl) i (by have := h.perm.mem_iff.2 (List.mem_range.2 hi); simpa using this)

theorem Stage.length (h : Stage n t S P U p g) : (n : Rat) = S.length + P.length + U.length := by
  have := h.perm.length_eq
  rw [List.length_append, List.length_append, List.length_range] at this
  rw [← this, Rat.natCast_add, Rat.natCast_add]

/-- The number of ways to complete `g`. -/
theorem Stage.count : ∀ (m : Nat) {S P U : List Nat} {p : Nat} {g : Nat → Nat}, U.length = m → Stage n t S P U p g →
    cnt (fun _ => List.range n) (Ok n t) (p :: U) g = S.length * (n : Rat) ^ m
  | 0, S, P, U, p, g, hU, h => by
    have : U = [] := List.length_eq_zero_iff.1 hU
    subst this
    have h1 : ∀ v, v ∈ S → cnt (fun _ => List.range n) (Ok n t) [] (upd g p v) = 1 := fun v hv => ind_true (h.last hv)
    rw [cnt, ← sl_perm h.perm, sl_append, sl_append, sl, sl_congr h1,
      sl_congr (l := P) (g := fun _ => 0) fun v hv => h.nextP hv _, sl_zero, sl_const]
    grind
  | m + 1, S, P, U, p, g, hU, h => by
    have h1 : ∀ v, v ∈ S → cnt (fun _ => List.range n) (Ok n t) U (upd g p v) = (S.length + P.length) * (n : Rat) ^ m := by
      intro v hv
      cases U with
      | nil => cases hU
      | cons q U =>
        rw [Stage.count m (by simpa using hU) (h.nextS hv), List.length_append, Rat.natCast_add]
    have h2 : ∀ v, v ∈ U → cnt (fun _ => List.range n) (Ok n t) U (upd g p v) = S.length * (n : Rat) ^ m := by
      intro v hv
      rw [cnt_perm _ _ (List.perm_cons_erase hv) (List.nodup_append.1 h.nodup).2.1]
      exact Stage.count m (by rw [List.length_erase_of_mem hv, hU]; rfl) (h.nextU hv)
    rw [cnt, ← sl_perm h.perm, sl_append, sl_append, sl_congr h1, sl_congr h2,
      sl_congr (l := P) (g := fun _ => 0) fun v hv => h.nextP hv _, sl_zero, sl_const, sl_const, Rat.pow_succ]
    have h3 := h.length
    grind

end

/-- The start of the exploration at a place `q`. -/
theorem stage_start {n t q : Nat} {U : List Nat} (h : (t :: q :: U).Perm (List.range n)) (g : Nat → Nat) : Stage n t [t] [q] U q g where
  perm := by simpa using h
  hp := List.mem_cons_self
  ht := List.mem_cons_self
  hS := fun g' _ i hi => by rw [List.mem_singleton.1 hi]; exact .here
  hP := fun g' _ i hi => by rw [List.mem_singleton.1 hi]; exact .here
  hcl := fun i hi hiq => absurd (List.mem_singleton.1 hi) hiq

theorem perm_front {n i : Nat} (hi : i < n) : (List.range n).Perm (i :: (List.range n).erase i) :=
  List.perm_cons_erase (List.mem_range.2 hi)

/-- The functions without a value at `t` that lead to `t`. -/
theorem count_rest {n t : Nat} {U : List Nat} (h : (t :: U).Perm (List.range n)) (g : Nat → Nat) :
    (n : Rat) * cnt (fun _ => List.range n) (Ok n t) U g = (n : Rat) ^ U.length := by
  cases U with
  | nil =>
    have hn : n = 1 := by have := h.length_eq; simp at this; omega
    subst hn
    have h1 : Ok 1 t g := fun i hi => by
      have h2 : t ∈ List.range 1 := h.mem_iff.1 List.mem_cons_self
      have h3 := List.mem_range.1 h2
      have : i = t := by omega
      rw [this]; exact .here
    rw [cnt, ind_true h1, List.length_nil, Rat.pow_zero, Rat.mul_one]; rfl
  | cons q U =>
    rw [(stage_start h g).count U.length rfl, List.length_cons, List.length_nil, List.length_cons, Rat.pow_succ]
    have : ((0 + 1 : Nat) : Rat) = 1 := rfl
    rw [this]; grind

/-- Cayley's formula: a proportion of `1 / n` of all functions leads to `t`. -/
theorem cayley {n t : Nat} (ht : t < n) (g : Nat → Nat) :
    (n : Rat) * cnt (fun _ => List.range n) (Ok n t) (List.range n) g = (n : Rat) ^ n := by
  have h := perm_front ht
  have hl : ((List.range n).erase t).length = n - 1 := by rw [List.length_erase_of_mem (List.mem_range.2 ht), List.length_range]
  rw [cnt_perm _ _ h List.nodup_range, cnt, ← sl_mul, sl_congr fun v _ => count_rest h.symm _, sl_const, List.length_range, hl]
  have : (n : Rat) ^ n = (n : Rat) ^ (n - 1) * n := by rw [← Rat.pow_succ]; congr 1; omega
  rw [this]; grind

/-- The proportion with one given value is at most `2 / n ^ 2`. -/
theorem cayley_one {n t i v : Nat} (ht : t < n) (hi : i < n) (hv : v < n) (g : Nat → Nat) {U : List Nat} (hU : (i :: U).Perm (List.range n)) :
    (n : Rat) * ((n : Rat) * cnt (fun _ => List.range n) (Ok n t) U (upd g i v)) ≤ 2 * (n : Rat) ^ n := by
  have hn : (n : Rat) ^ n = (n : Rat) ^ (n - 1) * n := by rw [← Rat.pow_succ]; congr 1; omega
  have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hpos : (0 : Rat) ≤ (n : Rat) ^ n := Rat.pow_nonneg hnn
  have hUl : U.length = n - 1 := by have := hU.length_eq; simp at this; omega
  by_cases hit : i = t
  · subst hit
    rw [count_rest hU, hUl]
    grind
  · have hnd : (i :: U).Nodup := hU.nodup_iff.2 List.nodup_range
    have htU : t ∈ U := (List.mem_cons.1 (hU.mem_iff.2 (List.mem_range.2 ht))).resolve_left fun e => hit e.symm
    have hU' := List.perm_cons_erase htU
    have hn2 : 2 ≤ n := by omega
    have hl : (U.erase t).length = n - 2 := by rw [List.length_erase_of_mem htU, hUl]; omega
    have hpn : (n : Rat) ^ n = (n : Rat) ^ (n - 2) * n * n := by rw [← Rat.pow_succ, ← Rat.pow_succ]; congr 1; omega
    have hp2 : (0 : Rat) ≤ (n : Rat) ^ (n - 2) := Rat.pow_nonneg hnn
    have hperm : (t :: i :: U.erase t).Perm (List.range n) := (List.Perm.swap _ _ _).trans ((hU'.symm.cons i).trans hU)
    -- every value at `t` gives the same number
    have key : ∀ w, (n : Rat) * cnt (fun _ => List.range n) (Ok n t) (U.erase t) (upd (upd g i v) t w) ≤ 2 * (n : Rat) ^ (n - 2) := by
      intro w
      rw [upd_comm g v w hit]
      have hst := stage_start hperm (upd g t w)
      have hvm : v ∈ [t] ++ [i] ++ U.erase t := hst.perm.mem_iff.2 (List.mem_range.2 hv)
      rcases List.mem_append.1 hvm with hvm | hvm
      · rcases List.mem_append.1 hvm with hvm | hvm
        · generalize hW : U.erase t = W at hst hl
          cases W with
          | nil =>
            have : n = 2 := by simp at hl; omega
            subst this
            have h1 : ((2 : Nat) : Rat) = 2 := rfl
            rw [cnt, ind_true (hst.last hvm), show 2 - 2 = 0 from rfl, Rat.pow_zero, h1]; exact Rat.le_refl
          | cons q W =>
            rw [(hst.nextS hvm).count W.length rfl]
            have h1 : (([t] ++ [i] : List Nat).length : Rat) = 2 := rfl
            have h2 : (n : Rat) ^ (n - 2) = (n : Rat) ^ W.length * n := by rw [← Rat.pow_succ]; congr 1; simp at hl; omega
            rw [h1, h2]; grind
        · rw [hst.nextP hvm]; grind
      · rw [cnt_perm _ _ (List.perm_cons_erase hvm) (List.nodup_append.1 hst.nodup).2.1, (hst.nextU hvm).count _ rfl]
        have h1 : (([t] : List Nat).length : Rat) = 1 := rfl
        have h2 : (n : Rat) ^ (n - 2) = (n : Rat) ^ ((U.erase t).erase v).length * n := by
          rw [← Rat.pow_succ]; congr 1
          have := List.length_pos_of_mem hvm
          rw [List.length_erase_of_mem hvm]; omega
        rw [h1, h2]; rw [h2] at hp2; grind
    have h3 : (n : Rat) * cnt (fun _ => List.range n) (Ok n t) U (upd g i v) ≤ n * (2 * (n : Rat) ^ (n - 2)) := by
      rw [cnt_perm _ _ hU' (List.nodup_cons.1 hnd).2, cnt, ← sl_mul]
      refine Rat.le_trans (sl_mono fun w _ => key w) ?_
      rw [sl_const, List.length_range]; exact Rat.le_refl
    have h4 := Rat.mul_le_mul_of_nonneg_left h3 hnn
    rw [hpn]; grind

section
variable {α : Type}

/-! ### Products -/

/-- The product of `f` over a list. -/
def pl : List α → (α → Rat) → Rat
  | [], _ => 1
  | a :: l, f => f a * pl l f

theorem pl_congr {f g : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → pl l f = pl l g
  | [], _ => rfl
  | a :: l, h => by
    rw [pl, pl, h a List.mem_cons_self, pl_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem pl_perm {l m : List α} (h : l.Perm m) (f : α → Rat) : pl l f = pl m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [pl, pl, ih]
  | swap a b l => rw [pl, pl, pl, pl]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

theorem pl_nonneg {f : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, 0 ≤ f a) → 0 ≤ pl l f
  | [], _ => by rw [pl]; decide
  | a :: l, h => Rat.mul_nonneg (h a List.mem_cons_self) (pl_nonneg fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem pl_mul (f g : α → Rat) : ∀ l : List α, pl l (fun a => f a * g a) = pl l f * pl l g
  | [] => by simp [pl]
  | a :: l => by rw [pl, pl, pl, pl_mul f g l]; grind

theorem pl_const (c : Rat) : ∀ l : List α, pl l (fun _ => c) = c ^ l.length
  | [] => by simp [pl]
  | a :: l => by rw [pl, pl_const c l, List.length_cons, Rat.pow_succ]; grind

theorem pl_mono {f g : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, 0 ≤ f a) → (∀ a ∈ l, f a ≤ g a) → pl l f ≤ pl l g
  | [], _, _ => Rat.le_refl
  | a :: l, h0, h => by
    have h1 := pl_mono (l := l) (fun b hb => h0 b (List.mem_cons_of_mem _ hb)) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h0 a List.mem_cons_self
    have h3 := h a List.mem_cons_self
    have h4 : 0 ≤ pl l f := pl_nonneg fun b hb => h0 b (List.mem_cons_of_mem _ hb)
    rw [pl, pl]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h3 h4) (Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_trans h2 h3))

theorem fac_pos : ∀ n, 0 < fac n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fac_pos n)

theorem fac_succ (n : Nat) : (fac (n + 1) : Rat) = (n + 1 : Nat) * fac n := by rw [fac, Rat.natCast_mul]

theorem fac_pred {d : Nat} (h : 0 < d) : (fac d : Rat) = d * fac (d - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact fac_succ e

/-! ### Numbers of places -/

theorem co_mem {x : Nat} : ∀ {u : List Nat}, co x u = 0 ↔ x ∉ u
  | [] => by simp [co]
  | y :: u => by
    have h1 := co_nonneg x u
    have ih := co_mem (x := x) (u := u)
    rw [co]
    by_cases h : y = x
    · rw [ind_true h]
      constructor
      · intro h'; grind
      · intro h'; exact absurd (by rw [h]; exact List.mem_cons_self) h'
    · rw [ind_false h, Rat.zero_add, ih]
      constructor
      · intro h' h''; exact (List.mem_cons.1 h'').elim (fun e => h e.symm) h'
      · intro h' h''; exact h' (List.mem_cons_of_mem _ h'')

theorem co_one {x : Nat} : ∀ {u : List Nat}, x ∈ u → 1 ≤ co x u
  | y :: u, h => by
    have h1 := co_nonneg x u
    rw [co]
    by_cases hy : y = x
    · rw [ind_true hy]; grind
    · have := co_one ((List.mem_cons.1 h).resolve_left fun e => hy e.symm)
      rw [ind_false hy]; grind

theorem co_erase {x y : Nat} {u : List Nat} (h : x ∈ u) : co y u = ind (x = y) + co y (u.erase x) :=
  co_perm y _ _ (List.perm_cons_erase h)

/-! ### Trails -/

/-- The number of trails with a given number of arcs that start at `y` and use each arc of `L` at most once. The arcs that leave
`i` lead to the places in the list `L i`. -/
def tr : Nat → (Nat → List Nat) → Nat → Rat
  | 0, _, _ => 1
  | K + 1, L, y => sl (L y) fun x => tr K (upd L y ((L y).erase x)) x

theorem tr_nonneg : ∀ (K : Nat) (L : Nat → List Nat) (y : Nat), 0 ≤ tr K L y
  | 0, _, _ => by rw [tr]; decide
  | K + 1, L, y => sl_nonneg fun _ _ => tr_nonneg K _ _

/-- The numbers of arcs that enter and leave each place are those of a trail from `y` to `t`. -/
def Bal (n : Nat) (L : Nat → List Nat) (y t : Nat) : Prop :=
  ∀ i, i < n → sl (List.range n) (fun j => co i (L j)) + ind (i = y) = (L i).length + ind (i = t)

/-- The lists contain each place at most once, and only places below `n`. -/
structure Arcs (n : Nat) (L : Nat → List Nat) : Prop where
  nodup : ∀ j, j < n → (L j).Nodup
  lt : ∀ j, j < n → ∀ x, x ∈ L j → x < n

/-- The number of arcs. -/
def tot (n : Nat) (L : Nat → List Nat) : Rat := sl (List.range n) fun j => (L j).length

section
variable {n : Nat} {L : Nat → List Nat} {x y t : Nat}

theorem range_front (hy : y < n) (f : Nat → Rat) : sl (List.range n) f = f y + sl ((List.range n).erase y) f :=
  sl_perm (perm_front hy) f

theorem mem_rest {i : Nat} (hi : i ∈ (List.range n).erase y) : i < n ∧ i ≠ y := by
  have := List.nodup_range (n := n).mem_erase_iff.1 hi
  exact ⟨List.mem_range.1 this.2, this.1⟩

theorem rest_upd {γ : Type} (L : Nat → γ) (v : γ) (f : Nat → γ → Rat) :
    sl ((List.range n).erase y) (fun j => f j (upd L y v j)) = sl ((List.range n).erase y) fun j => f j (L j) :=
  sl_congr fun j hj => by rw [upd_ne _ _ (mem_rest hj).2]

theorem Arcs.erase (h : Arcs n L) (hy : y < n) : Arcs n (upd L y ((L y).erase x)) where
  nodup := fun j hj => by
    by_cases e : j = y
    · subst e; rw [upd_self]; exact (h.nodup _ hy).erase x
    · rw [upd_ne _ _ e]; exact h.nodup j hj
  lt := fun j hj z hz => by
    by_cases e : j = y
    · subst e; rw [upd_self] at hz; exact h.lt _ hy z (List.mem_of_mem_erase hz)
    · rw [upd_ne _ _ e] at hz; exact h.lt j hj z hz

theorem length_erase (hx : x ∈ L y) : ((L y).length : Rat) = ((L y).erase x).length + 1 := by
  rw [(List.perm_cons_erase hx).length_eq, List.length_cons, Rat.natCast_add]; rfl

theorem tot_erase (hy : y < n) (hx : x ∈ L y) : tot n L = tot n (upd L y ((L y).erase x)) + 1 := by
  rw [tot, tot, range_front hy, range_front hy, rest_upd L _ fun _ l => (l.length : Rat), upd_self, length_erase hx]
  grind

theorem in_erase (hy : y < n) (hx : x ∈ L y) (i : Nat) :
    sl (List.range n) (fun j => co i (L j)) = sl (List.range n) (fun j => co i (upd L y ((L y).erase x) j)) + ind (x = i) := by
  rw [range_front hy, range_front hy, rest_upd L _ fun _ l => co i l, upd_self, co_erase hx]
  grind

/-- Removing the first arc of a trail. -/
theorem bal_erase (hy : y < n) (hx : x ∈ L y) : Bal n (upd L y ((L y).erase x)) x t ↔ Bal n L y t := by
  have key : ∀ i, sl (List.range n) (fun j => co i (L j)) + ind (i = y) - (L i).length =
      sl (List.range n) (fun j => co i (upd L y ((L y).erase x) j)) + ind (i = x) - (upd L y ((L y).erase x) i).length := by
    intro i
    have h1 := in_erase hy hx i
    have h2 : ind (x = i) = ind (i = x) := ind_congr eq_comm
    by_cases e : i = y
    · have h3 := length_erase hx
      rw [ind_true e, e, upd_self]; rw [e] at h1 h2; grind
    · rw [ind_false e, upd_ne _ _ e]; grind
  constructor
  · intro h i hi; have h1 := h i hi; have h2 := key i; grind
  · intro h i hi; have h1 := h i hi; have h2 := key i; grind

/-- A trail that uses all arcs has the right numbers of arcs at each place. -/
theorem bal_of_tr : ∀ (K : Nat) (L : Nat → List Nat) (y : Nat), y < n → Arcs n L → tot n L = K → tr K L y ≠ 0 → ∃ t, t < n ∧ Bal n L y t
  | 0, L, y, hy, _, hK, _ => by
    have h0 : ∀ j, j < n → ((L j).length : Rat) = 0 := fun j hj => by
      have h1 := sl_le_of_mem (f := fun j => ((L j).length : Rat)) (fun _ _ => Rat.natCast_nonneg) (List.mem_range.2 hj)
      have h2 : (0 : Rat) ≤ ((L j).length : Rat) := Rat.natCast_nonneg
      have h3 : tot n L = 0 := hK
      rw [tot] at h3; grind
    refine ⟨y, hy, fun i hi => ?_⟩
    rw [h0 i hi, sl_congr (g := fun _ => 0), sl_zero]
    intro j hj
    have h1 := h0 j (List.mem_range.1 hj)
    have h2 : (L j).length = 0 := by exact_mod_cast h1
    rw [List.length_eq_zero_iff.1 h2]; rfl
  | K + 1, L, y, hy, hL, hK, h => by
    have : ∃ x, x ∈ L y ∧ tr K (upd L y ((L y).erase x)) x ≠ 0 := by
      refine Classical.byContradiction fun hne => h ?_
      rw [tr, sl_congr (g := fun _ => 0), sl_zero]
      intro x hx
      exact Classical.byContradiction fun h' => hne ⟨x, hx, h'⟩
    obtain ⟨x, hx, hne⟩ := this
    have h1 := tot_erase hy hx
    have h2 : ((K + 1 : Nat) : Rat) = K + 1 := by rw [Rat.natCast_add]; rfl
    obtain ⟨t, ht, hb⟩ := bal_of_tr K _ x (hL.lt y hy x hx) (hL.erase hy) (by rw [hK, h2] at h1; grind) hne
    exact ⟨t, ht, (bal_erase hy hx).1 hb⟩

end

/-! ### The number of trails that use all arcs -/

/-- An empty list of choices is replaced by the place `t`. -/
def fill (t : Nat) : List Nat → List Nat
  | [] => [t]
  | x :: l => x :: l

theorem fill_of_ne {t : Nat} : ∀ {l : List Nat}, l ≠ [] → fill t l = l
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem cnt_choices {C D : Nat → List Nat} {P : (Nat → Nat) → Prop} : ∀ {U : List Nat}, (∀ i, i ∈ U → C i = D i) → ∀ g, cnt C P U g = cnt D P U g
  | [], _, _ => rfl
  | i :: U, h, g => by
    rw [cnt, cnt, h i List.mem_cons_self]
    exact sl_congr fun v _ => cnt_choices (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

/-- A value that is not chosen can be moved into the condition. -/
theorem cnt_shift (C : Nat → List Nat) (P : (Nat → Nat) → Prop) {y : Nat} (v : Nat) : ∀ {U : List Nat}, y ∉ U → ∀ g,
    cnt C P U (upd g y v) = cnt C (fun g' => P (upd g' y v)) U g
  | [], _, _ => rfl
  | i :: U, h, g => by
    have hi : y ≠ i := fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [cnt, cnt]
    refine sl_congr fun w _ => ?_
    rw [upd_comm g v w hi, cnt_shift C P v (fun h' => h (List.mem_cons_of_mem _ h'))]

/-- Two functions that agree on a set lead to the same places from there. -/
theorem Reach.agree {g h : Nat → Nat} {t i : Nat} {Q : Nat → Prop} (hi : Reach g t i) (hQ : ∀ j, Q j → j ≠ t → Q (g j) ∧ h j = g j) :
    Q i → Reach h t i := by
  induction hi with
  | here => intro _; exact .here
  | @step i _ ih =>
    intro hq
    by_cases e : i = t
    · rw [e]; exact .here
    · refine .step ?_
      rw [(hQ i hq e).2]; exact ih (hQ i hq e).1

section
variable {n : Nat} {L : Nat → List Nat} {x y t : Nat}

/-- If only one arc leaves `y`, then its end does not matter. -/
theorem one_way (hL : Arcs n L) (hb : Bal n L y t) (ht : t < n) (hy : y < n) (hx : L y = [x]) (g : Nat → Nat) :
    cnt (fun i => fill t (L i)) (Ok n t) ((List.range n).erase y) (upd g y x) =
      cnt (fun i => fill t (L i)) (Ok n t) ((List.range n).erase y) (upd g y t) := by
  have hny : y ∉ (List.range n).erase y := fun h => (mem_rest h).2 rfl
  have hnd : ((List.range n).erase y).Nodup := List.nodup_range.erase y
  rw [cnt_shift _ _ _ hny, cnt_shift _ _ _ hny]
  refine cnt_congr hnd fun g' hg' => ?_
  by_cases hyt : y = t
  · subst hyt
    have h1 : ∀ v w, Ok n y (upd g' y v) → Ok n y (upd g' y w) := fun v w h i hi =>
      (h i hi).agree (Q := fun _ => True) (fun j _ hj => ⟨trivial, by rw [upd_ne _ _ hj, upd_ne _ _ hj]⟩) trivial
    exact ⟨h1 _ _, h1 _ _⟩
  · have hin : ∀ j, j < n → y ∉ L j := by
      have h1 := hb y hy
      rw [ind_true rfl, ind_false hyt, hx] at h1
      have h2 : (([x] : List Nat).length : Rat) = 1 := rfl
      rw [h2] at h1
      intro j hj
      have h3 := sl_le_of_mem (f := fun j => co y (L j)) (fun _ _ => co_nonneg _ _) (List.mem_range.2 hj)
      have h4 := co_nonneg y (L j)
      exact co_mem.1 (by grind)
    have hxn : x < n := hL.lt y hy x (by rw [hx]; exact List.mem_cons_self)
    have hxy : x ≠ y := fun e => hin y hy (by rw [hx, e]; exact List.mem_cons_self)
    have hval : ∀ j, j < n → j ≠ y → g' j < n ∧ g' j ≠ y := by
      intro j hj hjy
      have h1 := hg'.2 j ((List.nodup_range (n := n)).mem_erase_iff.2 ⟨hjy, List.mem_range.2 hj⟩)
      by_cases he : L j = []
      · have h2 : g' j ∈ fill t (L j) := h1
        rw [he] at h2
        rw [List.mem_singleton.1 h2]; exact ⟨ht, fun e => hyt e.symm⟩
      · have h2 : g' j ∈ fill t (L j) := h1
        rw [fill_of_ne he] at h2
        exact ⟨hL.lt j hj _ h2, fun e => hin j hj (by rw [← e]; exact h2)⟩
    have h1 : ∀ v w i, i < n → i ≠ y → Reach (upd g' y v) t i → Reach (upd g' y w) t i := fun v w i hi hiy h =>
      h.agree (Q := fun j => j < n ∧ j ≠ y) (fun j hj _ => by
        rw [upd_ne _ _ hj.2, upd_ne _ _ hj.2]; exact ⟨hval j hj.1 hj.2, rfl⟩) ⟨hi, hiy⟩
    constructor
    · intro h i hi
      by_cases e : i = y
      · rw [e]; refine .step ?_; rw [upd_self]; exact .here
      · exact h1 _ _ i hi e (h i hi)
    · intro h i hi
      by_cases e : i = y
      · rw [e]; refine .step ?_; rw [upd_self]; exact h1 _ _ x hxn hxy (h x hxn)
      · exact h1 _ _ i hi e (h i hi)

/-- If no arc leaves the current place, but there are arcs, then no choice leads to `t`. -/
theorem stuck_end (hL : Arcs n L) (hb : Bal n L y t) (hy : y < n) (hy0 : L y = []) {i : Nat} (hi : i < n) (hi0 : L i ≠ []) (g : Nat → Nat) :
    cnt (fun i => fill t (L i)) (Ok n t) (List.range n) g = 0 := by
  have h0 := hb y hy
  have h1 : 0 ≤ sl (List.range n) (fun j => co y (L j)) := sl_nonneg fun _ _ => co_nonneg _ _
  have hyt : y = t := Classical.byContradiction fun e => by
    rw [ind_true rfl, ind_false e, hy0] at h0
    have h2 : (([] : List Nat).length : Rat) = 0 := rfl
    rw [h2] at h0; grind
  subst hyt
  rw [ind_true rfl, hy0] at h0
  have h2 : (([] : List Nat).length : Rat) = 0 := rfl
  rw [h2] at h0
  have hin : ∀ j, j < n → y ∉ L j := by
    intro j hj
    have h3 := sl_le_of_mem (f := fun j => co y (L j)) (fun _ _ => co_nonneg _ _) (List.mem_range.2 hj)
    have h4 := co_nonneg y (L j)
    exact co_mem.1 (by grind)
  refine cnt_none List.nodup_range fun g' hg' hok => ?_
  refine (hok i hi).stuck (Q := fun j => j < n ∧ L j ≠ []) (fun j hj => ?_) (fun h => h.2 hy0) ⟨hi, hi0⟩
  have h3 : g' j ∈ fill y (L j) := hg'.2 j (List.mem_range.2 hj.1)
  rw [fill_of_ne hj.2] at h3
  have h4 := hL.lt j hj.1 _ h3
  refine ⟨h4, fun e => ?_⟩
  have h5 := hb _ h4
  have h6 := sl_le_of_mem (f := fun j' => co (g' j) (L j')) (fun _ _ => co_nonneg _ _) (List.mem_range.2 hj.1)
  have h7 := co_one h3
  rw [e, h2] at h5; grind

/-- The case without arcs. -/
theorem no_arcs (h0 : ∀ j, j < n → L j = []) : ∀ (U : List Nat) (g : Nat → Nat), (∀ i, i ∈ U → i < n) → (∀ i, i < n → i ∈ U ∨ g i = t) →
    cnt (fun i => fill t (L i)) (Ok n t) U g = 1
  | [], g, _, h => ind_true fun i hi => .step (by rw [(h i hi).resolve_left (by simp)]; exact .here)
  | j :: U, g, hU, h => by
    rw [cnt, h0 j (hU j List.mem_cons_self)]
    show sl [t] _ = 1
    rw [sl, sl, no_arcs h0 U _ (fun i hi => hU i (List.mem_cons_of_mem _ hi)), Rat.add_zero]
    intro i hi
    by_cases e : i = j
    · right; rw [e, upd_self]
    · rcases h i hi with h | h
      · exact .inl ((List.mem_cons.1 h).resolve_left e)
      · right; rw [upd_ne _ _ e]; exact h

/-- The theorem of van Aardenne-Ehrenfest and de Bruijn: the number of trails that use all arcs is the product of the
factorials `(d i - 1)!` and the number of ways to choose one arc at each place so that the chosen arcs lead to the last place. -/
theorem best (ht : t < n) : ∀ (K : Nat) (L : Nat → List Nat) (y : Nat), y < n → Arcs n L → tot n L = K → Bal n L y t → ∀ g,
    tr K L y = pl (List.range n) (fun i => (fac ((L i).length - 1) : Rat)) * cnt (fun i => fill t (L i)) (Ok n t) (List.range n) g
  | 0, L, y, hy, hL, hK, hb, g => by
    have h0 : ∀ j, j < n → L j = [] := fun j hj => by
      have h1 := sl_le_of_mem (f := fun j => ((L j).length : Rat)) (fun _ _ => Rat.natCast_nonneg) (List.mem_range.2 hj)
      have h2 : (0 : Rat) ≤ ((L j).length : Rat) := Rat.natCast_nonneg
      have h3 : tot n L = 0 := hK
      rw [tot] at h3
      have h4 : ((L j).length : Rat) = 0 := by grind
      exact List.length_eq_zero_iff.1 (by exact_mod_cast h4)
    rw [no_arcs h0 _ _ (fun i hi => List.mem_range.1 hi) (fun i hi => .inl (List.mem_range.2 hi)),
      pl_congr (g := fun _ => 1) fun i hi => by rw [h0 i (List.mem_range.1 hi)]; rfl]
    rw [pl_const, tr]
    have : ∀ m : Nat, (1 : Rat) ^ m = 1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [this, Rat.mul_one]
  | K + 1, L, y, hy, hL, hK, hb, g => by
    have hf := perm_front hy
    -- the factors and the choices at the other places
    let p : Rat := pl ((List.range n).erase y) fun i => (fac ((L i).length - 1) : Rat)
    let c : Nat → Rat := fun v => cnt (fun i => fill t (L i)) (Ok n t) ((List.range n).erase y) (upd g y v)
    have hrhs : pl (List.range n) (fun i => (fac ((L i).length - 1) : Rat)) * cnt (fun i => fill t (L i)) (Ok n t) (List.range n) g =
        fac ((L y).length - 1) * p * sl (fill t (L y)) c := by
      rw [pl_perm hf, cnt_perm _ _ hf List.nodup_range]; rfl
    have hstep : ∀ x, x ∈ L y → tr K (upd L y ((L y).erase x)) x = fac (((L y).erase x).length - 1) * p * sl (fill t ((L y).erase x)) c := by
      intro x hx
      have h1 := tot_erase hy hx
      have h2 : ((K + 1 : Nat) : Rat) = K + 1 := by rw [Rat.natCast_add]; rfl
      rw [best ht K _ x (hL.lt y hy x hx) (hL.erase hy) (by rw [hK, h2] at h1; grind) ((bal_erase hy hx).2 hb) g]
      rw [pl_perm hf, cnt_perm _ _ hf List.nodup_range, pl, cnt, upd_self]
      congr 1
      · congr 1
        exact pl_congr fun i hi => by rw [upd_ne _ _ (mem_rest hi).2]
      · exact sl_congr fun v _ => cnt_choices (fun i hi => by rw [upd_ne _ _ (mem_rest hi).2]) _
    rw [hrhs, tr, sl_congr hstep]
    match hLy : L y with
    | [] =>
      have : ∃ i, i < n ∧ L i ≠ [] := by
        refine Classical.byContradiction fun hne => ?_
        rw [tot, sl_congr (g := fun _ => 0), sl_zero] at hK
        · have h1 : (0 : Rat) = ((K + 1 : Nat) : Rat) := hK
          have h2 : 0 = K + 1 := by exact_mod_cast h1
          omega
        · intro i hi
          have h1 : L i = [] := Classical.byContradiction fun h' => hne ⟨i, List.mem_range.1 hi, h'⟩
          rw [h1]; rfl
      obtain ⟨i, hi, hi0⟩ := this
      have h1 := stuck_end hL hb hy hLy hi hi0 g
      rw [cnt_perm _ _ hf List.nodup_range, cnt, hLy] at h1
      have h2 : sl (fill t []) c = 0 := h1
      rw [h2, sl]; grind
    | [x] =>
      have h1 : c x = c t := one_way hL hb ht hy hLy g
      rw [sl, sl, List.erase_cons_head]
      show fac (0 - 1) * p * sl [t] c + 0 = fac (1 - 1) * p * sl [x] c
      rw [sl, sl, sl, sl, h1]
      have h2 : fac (0 - 1) = fac (1 - 1) := rfl
      rw [h2, Rat.add_zero]
    | a :: b :: l =>
      have hnd := hL.nodup y hy
      have h1 : ∀ x, x ∈ a :: b :: l → (fac (((a :: b :: l).erase x).length - 1) : Rat) * p * sl (fill t ((a :: b :: l).erase x)) c =
          fac l.length * p * (sl (a :: b :: l) c - c x) := by
        intro x hx
        have h2 : ((a :: b :: l).erase x).length = l.length + 1 := by rw [List.length_erase_of_mem hx]; rfl
        have h3 : (a :: b :: l).erase x ≠ [] := fun e => by rw [e] at h2; cases h2
        rw [h2, fill_of_ne h3, sl_perm (List.perm_cons_erase hx) c, sl, Nat.add_sub_cancel]
        grind
      rw [sl_congr h1, sl_mul]
      have h4 : sl (a :: b :: l) (fun x => sl (a :: b :: l) c - c x) = (l.length + 1 : Nat) * sl (a :: b :: l) c := by
        rw [sl_congr (g := fun x => sl (a :: b :: l) c + (-1) * c x) fun x _ => by grind]
        rw [sl_add (fun _ => sl (a :: b :: l) c), sl_mul, sl_const]
        have : ((a :: b :: l).length : Rat) = (l.length + 1 : Nat) + 1 := by rw [List.length_cons, List.length_cons, Rat.natCast_add]; rfl
        rw [this]; grind
      rw [h4]
      show _ = (fac (l.length + 1) : Rat) * p * sl (fill t (a :: b :: l)) c
      rw [fac_succ, fill]; grind

end

end

section
variable {α : Type}

theorem mul_pow (a b : Rat) : ∀ m : Nat, a ^ m * b ^ m = (a * b) ^ m
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.mul_one]
  | m + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ← mul_pow a b m]; grind

theorem natCast_succ (m : Nat) : ((m + 1 : Nat) : Rat) = m + 1 := by rw [Rat.natCast_add]; rfl

/-! ### Removing arcs -/

/-- The entries of `E` are pairs of places below `n`. -/
def On (n : Nat) (E : List (Nat × Nat)) : Prop := ∀ e, e ∈ E → e.1 < n ∧ e.2 < n

theorem On.tail {n : Nat} {e : Nat × Nat} {E : List (Nat × Nat)} (h : On n (e :: E)) : On n E := fun f hf => h f (List.mem_cons_of_mem _ hf)

/-- All arcs that are not in the list `E`. -/
def out (n : Nat) : List (Nat × Nat) → Nat → List Nat
  | [] => fun _ => List.range n
  | e :: E => upd (out n E) e.1 ((out n E e.1).erase e.2)

/-- The first and the second entries. -/
abbrev tails (E : List (Nat × Nat)) : List Nat := E.map Prod.fst
abbrev heads (E : List (Nat × Nat)) : List Nat := E.map Prod.snd

section
variable {n : Nat} {E : List (Nat × Nat)}

theorem out_arcs : ∀ {E : List (Nat × Nat)}, On n E → Arcs n (out n E)
  | [], _ => ⟨fun _ _ => List.nodup_range, fun _ _ _ hx => List.mem_range.1 hx⟩
  | e :: _, h => (out_arcs h.tail).erase (h e List.mem_cons_self).1

theorem mem_out : ∀ {E : List (Nat × Nat)}, On n E → ∀ {j x : Nat}, j < n → (x ∈ out n E j ↔ x < n ∧ (j, x) ∉ E)
  | [], _, j, x, _ => by simp [out]
  | e :: E, h, j, x, hj => by
    rw [out]
    by_cases hje : j = e.1
    · rw [hje, upd_self, ((out_arcs h.tail).nodup _ (h e List.mem_cons_self).1).mem_erase_iff, mem_out h.tail (h e List.mem_cons_self).1]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, fun h4 => ?_⟩
        rcases List.mem_cons.1 h4 with h4 | h4
        · exact h1 (by rw [← h4])
        · exact h3 h4
      · rintro ⟨h1, h2⟩
        exact ⟨fun h3 => h2 (by rw [h3]; exact List.mem_cons_self), h1, fun h3 => h2 (List.mem_cons_of_mem _ h3)⟩
    · rw [upd_ne _ _ hje, mem_out h.tail hj]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h3 => ?_⟩
        rcases List.mem_cons.1 h3 with h3 | h3
        · exact hje (by rw [← h3])
        · exact h2 h3
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (List.mem_cons_of_mem _ h3)⟩

theorem mem_out_head {e : Nat × Nat} (h : On n (e :: E)) (hn : (e :: E).Nodup) : e.2 ∈ out n E e.1 :=
  (mem_out h.tail (h e List.mem_cons_self).1).2 ⟨(h e List.mem_cons_self).2, (List.nodup_cons.1 hn).1⟩

theorem tot_out : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → tot n (out n E) + E.length = n * n
  | [], _, _ => by
    rw [tot, sl_congr (g := fun _ => (n : Rat)) fun j _ => by rw [out, List.length_range], sl_const, List.length_range]
    exact Rat.add_zero _
  | e :: E, h, hn => by
    have h1 := tot_out h.tail (List.nodup_cons.1 hn).2
    rw [tot_erase (h e List.mem_cons_self).1 (mem_out_head h hn)] at h1
    rw [out, List.length_cons, natCast_succ]; grind

theorem length_out : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → ∀ i, ((out n E i).length : Rat) + co i (tails E) = n
  | [], _, _, i => by rw [out, List.length_range]; exact Rat.add_zero _
  | e :: E, h, hn, i => by
    have h1 := length_out h.tail (List.nodup_cons.1 hn).2 i
    have h2 : co i (tails (e :: E)) = ind (e.1 = i) + co i (tails E) := rfl
    rw [out, h2]
    by_cases hi : i = e.1
    · subst hi
      rw [length_erase (mem_out_head h hn)] at h1
      rw [upd_self, ind_true rfl]; grind
    · rw [upd_ne _ _ hi, ind_false fun e' => hi e'.symm]; grind

theorem co_range {i : Nat} (hi : i < n) : co i (List.range n) = 1 := by
  have h : ∀ {l : List Nat}, l.Nodup → i ∈ l → co i l = 1 := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro hn h
      have hn' := List.nodup_cons.1 hn
      rw [co]
      by_cases ha : a = i
      · rw [ind_true ha, co_mem.2 (by rw [← ha]; exact hn'.1), Rat.add_zero]
      · rw [ind_false ha, ih hn'.2 ((List.mem_cons.1 h).resolve_left fun e => ha e.symm), Rat.zero_add]
  exact h List.nodup_range (List.mem_range.2 hi)

theorem in_out : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → ∀ {i}, i < n → sl (List.range n) (fun j => co i (out n E j)) + co i (heads E) = n
  | [], _, _, i, hi => by
    rw [sl_congr (g := fun _ => 1) fun j _ => by rw [out, co_range hi], sl_const, List.length_range, Rat.mul_one]
    exact Rat.add_zero _
  | e :: E, h, hn, i, hi => by
    have h1 := in_out h.tail (List.nodup_cons.1 hn).2 hi
    have h2 : co i (heads (e :: E)) = ind (e.2 = i) + co i (heads E) := rfl
    rw [in_erase (h e List.mem_cons_self).1 (mem_out_head h hn) i] at h1
    rw [out, h2]; grind

theorem co_count (x : Nat) : ∀ u : List Nat, co x u = (u.count x : Nat)
  | [] => rfl
  | y :: u => by
    rw [co, co_count x u, List.count_cons]
    by_cases h : y = x
    · rw [ind_true h, if_pos_eq h, natCast_succ, Rat.add_comm]
    · rw [ind_false h, if_neg_eq h, Rat.zero_add, Nat.add_zero]
where
  if_pos_eq {y x : Nat} (h : y = x) : (if (y == x) = true then 1 else 0) = 1 := by simp [h]
  if_neg_eq {y x : Nat} (h : ¬ y = x) : (if (y == x) = true then 1 else 0) = 0 := by simp [h]

theorem perm_iff_co {u v : List Nat} : u.Perm v ↔ ∀ x, co x u = co x v := by
  rw [List.perm_iff_count]
  constructor
  · intro h x; rw [co_count, co_count, h x]
  · intro h x
    have := h x
    rw [co_count, co_count] at this
    exact_mod_cast this

/-- The remaining arcs can form a trail from `s` to `t` only if the removed arcs and an arc from `t` to `s` are balanced. -/
theorem bal_out (h : On n E) (hn : E.Nodup) {s t : Nat} (hs : s < n) (ht : t < n) :
    Bal n (out n E) s t ↔ (s :: tails E).Perm (t :: heads E) := by
  rw [perm_iff_co]
  have h1 : ∀ i, ind (i = s) = ind (s = i) := fun i => ind_congr eq_comm
  have h2 : ∀ i, ind (i = t) = ind (t = i) := fun i => ind_congr eq_comm
  constructor
  · intro hb i
    by_cases hi : i < n
    · have h3 := hb i hi
      have h4 := length_out h hn i
      have h5 := in_out h hn hi
      rw [h1, h2] at h3
      show ind (s = i) + co i (tails E) = ind (t = i) + co i (heads E)
      grind
    · rw [co_mem.2, co_mem.2]
      · intro hm
        rcases List.mem_cons.1 hm with e | hm
        · omega
        · obtain ⟨f, hf, e⟩ := List.mem_map.1 hm
          have := (h f hf).2; omega
      · intro hm
        rcases List.mem_cons.1 hm with e | hm
        · omega
        · obtain ⟨f, hf, e⟩ := List.mem_map.1 hm
          have := (h f hf).1; omega
  · intro hp i hi
    have h3 : ind (s = i) + co i (tails E) = ind (t = i) + co i (heads E) := hp i
    have h4 := length_out h hn i
    have h5 := in_out h hn hi
    rw [h1, h2]; grind

theorem co_le (x : Nat) : ∀ u : List Nat, co x u ≤ u.length
  | [] => Rat.le_refl
  | y :: u => by
    have h1 := co_le x u
    have h2 := ind_le_one (y = x)
    rw [co, List.length_cons, natCast_succ]; grind

theorem sum_co : ∀ {u : List Nat}, (∀ x, x ∈ u → x < n) → sl (List.range n) (fun i => co i u) = u.length
  | [], _ => sl_zero _
  | y :: u, h => by
    have h1 : sl (List.range n) (fun i => ind (y = i)) = 1 := by
      rw [sl_congr (g := fun i => ind (i = y) * 1) fun i _ => by rw [Rat.mul_one]; exact ind_congr eq_comm]
      exact sl_eq List.nodup_range (List.mem_range.2 (h y List.mem_cons_self)) _
    rw [List.length_cons, natCast_succ, ← sum_co (u := u) fun x hx => h x (List.mem_cons_of_mem _ hx)]
    show sl (List.range n) (fun i => ind (y = i) + co i u) = _
    rw [sl_add, h1, Rat.add_comm]

/-! ### Upper bounds -/

theorem sl_sublist {f : α → Rat} {l m : List α} (h : l.Sublist m) : (∀ a, a ∈ m → 0 ≤ f a) → sl l f ≤ sl m f := by
  induction h with
  | slnil => intro _; exact Rat.le_refl
  | cons a _ ih =>
    intro h
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := h a List.mem_cons_self
    rw [sl]; grind
  | cons_cons a _ ih =>
    intro h
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [sl, sl]; grind

theorem cnt_sub {C D : Nat → List Nat} {P : (Nat → Nat) → Prop} : ∀ {U : List Nat}, (∀ i, i ∈ U → (C i).Sublist (D i)) → ∀ g, cnt C P U g ≤ cnt D P U g
  | [], _, _ => Rat.le_refl
  | i :: _, h, _ =>
    Rat.le_trans (sl_mono fun _ _ => cnt_sub (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)
      (sl_sublist (h i List.mem_cons_self) fun _ _ => cnt_nonneg _ _ _ _)

theorem out_sub : ∀ (E : List (Nat × Nat)) (i : Nat), (out n E i).Sublist (List.range n)
  | [], _ => List.Sublist.refl _
  | e :: E, i => by
    rw [out]
    by_cases hi : i = e.1
    · rw [hi, upd_self]; exact List.erase_sublist.trans (out_sub E _)
    · rw [upd_ne _ _ hi]; exact out_sub E i

/-- The product of the numbers of orders of the arcs at each place. -/
def facs (n : Nat) (L : Nat → List Nat) : Rat := pl (List.range n) fun i => (fac (L i).length : Rat)

theorem facs_erase {L : Nat → List Nat} {x y : Nat} (hy : y < n) (hx : x ∈ L y) :
    facs n L = (L y).length * facs n (upd L y ((L y).erase x)) := by
  have hf := perm_front hy
  rw [facs, facs, pl_perm hf, pl_perm hf, pl, pl, upd_self, fac_pred (List.length_pos_of_mem hx), List.length_erase_of_mem hx,
    pl_congr (l := (List.range n).erase y) (g := fun i => (fac (upd L y ((L y).erase x) i).length : Rat)) fun i hi => by
      rw [upd_ne _ _ (mem_rest hi).2]]
  grind

/-- The orders of the arcs at each place determine the trail. -/
theorem tr_le : ∀ (K : Nat) (L : Nat → List Nat) (y : Nat), y < n → Arcs n L → tr K L y ≤ facs n L
  | 0, L, y, _, _ => by
    rw [tr, facs]
    have h1 : pl (List.range n) (fun _ => (1 : Rat)) ≤ pl (List.range n) fun i => (fac (L i).length : Rat) :=
      pl_mono (fun _ _ => by decide) fun i _ => by
        have := Rat.natCast_le_natCast.2 (fac_pos (L i).length)
        exact this
    have h2 : ∀ l : List Nat, pl l (fun _ => (1 : Rat)) = 1 := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [pl, ih, Rat.mul_one]
    rw [h2] at h1; exact h1
  | K + 1, L, y, hy, hL => by
    have h1 : tr (K + 1) L y ≤ sl (L y) fun x => facs n (upd L y ((L y).erase x)) :=
      sl_mono fun x hx => tr_le K _ x (hL.lt y hy x hx) (hL.erase hy)
    match hLy : L y with
    | [] => rw [tr, hLy]; exact pl_nonneg fun _ _ => Rat.natCast_nonneg
    | a :: l =>
      have ha : a ∈ L y := by rw [hLy]; exact List.mem_cons_self
      have h2 : ∀ x, x ∈ L y → facs n (upd L y ((L y).erase x)) = facs n (upd L y ((L y).erase a)) := by
        intro x hx
        have h3 := facs_erase hy hx
        rw [facs_erase hy ha] at h3
        have h4 : (0 : Rat) < (L y).length := Rat.natCast_pos.2 (List.length_pos_of_mem hx)
        exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [h3]; exact Rat.le_refl) h4)
          (Rat.le_of_mul_le_mul_left (by rw [h3]; exact Rat.le_refl) h4)
      rw [sl_congr h2, sl_const, ← facs_erase hy ha] at h1
      exact h1

/-- A product of numbers slightly below `N`. -/
theorem prod_ge {N : Rat} (hN : 0 ≤ N) {a : α → Rat} : ∀ {l : List α}, (∀ i, i ∈ l → 0 ≤ a i ∧ a i ≤ N) →
    N ^ l.length * (N - sl l a) ≤ N * pl l fun i => N - a i
  | [], _ => by
    show N ^ 0 * (N - 0) ≤ N * 1
    rw [Rat.pow_zero]; grind
  | i :: l, h => by
    have ih := prod_ge hN (l := l) fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h1 := h i List.mem_cons_self
    have h2 : 0 ≤ sl l a := sl_nonneg fun j hj => (h j (List.mem_cons_of_mem _ hj)).1
    have h3 := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ N - a i by grind)
    have h4 : 0 ≤ N ^ l.length := Rat.pow_nonneg hN
    have h5 := Rat.mul_nonneg h4 (Rat.mul_nonneg h1.1 h2)
    rw [List.length_cons, Rat.pow_succ, sl, pl]
    grind

/-- The numbers of remaining arcs at each place are positive if fewer than `n` arcs are removed. -/
theorem out_pos (h : On n E) (hn : E.Nodup) (hk : E.length < n) (i : Nat) : 0 < (out n E i).length := by
  have h1 := length_out h hn i
  have h2 := co_le i (tails E)
  rw [List.length_map] at h2
  have h3 : (n : Rat) ≤ ((out n E i).length + E.length : Nat) := by rw [Rat.natCast_add]; grind
  have := Rat.natCast_le_natCast.1 h3; omega

/-- The number of trails with a given end, if fewer than `n` arcs are missing. -/
theorem tr_eq (h : On n E) (hn : E.Nodup) (hk : E.length < n) {K y t : Nat} (hK : K + E.length = n * n) (hy : y < n) (ht : t < n)
    (hb : Bal n (out n E) y t) (g : Nat → Nat) :
    tr K (out n E) y = pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) * cnt (out n E) (Ok n t) (List.range n) g := by
  have h1 := tot_out h hn
  have h2 : (K : Rat) + E.length = n * n := by rw [← Rat.natCast_add, hK, Rat.natCast_mul]
  rw [best ht K _ y hy (out_arcs h) (by grind) hb g]
  congr 1
  exact cnt_choices (fun i _ => fill_of_ne fun e => by have := out_pos h hn hk i; rw [e] at this; cases this) g

theorem tr_le_tree (h : On n E) (hn : E.Nodup) (hk : E.length < n) {K y t : Nat} (hK : K + E.length = n * n) (hy : y < n) (ht : t < n)
    (hb : Bal n (out n E) y t) : ((n : Rat) - E.length) * tr K (out n E) y ≤ facs n (out n E) := by
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hk' : (E.length : Rat) < n := Rat.natCast_lt_natCast.2 hk
  rw [tr_eq h hn hk hK hy ht hb id]
  have h1 := cayley ht id
  have h2 : cnt (out n E) (Ok n t) (List.range n) id ≤ cnt (fun _ => List.range n) (Ok n t) (List.range n) id := cnt_sub (fun i _ => out_sub E i) id
  have h3 := prod_ge (N := n) (Rat.le_of_lt hn0) (a := fun i => co i (tails E)) (l := List.range n) fun i _ => ⟨co_nonneg _ _, by
    have := co_le i (tails E); rw [List.length_map] at this; grind⟩
  rw [sum_co (fun x hx => by obtain ⟨f, hf, e⟩ := List.mem_map.1 hx; have := (h f hf).1; omega), List.length_map, List.length_range] at h3
  have h4 : facs n (out n E) = pl (List.range n) (fun i => (n : Rat) - co i (tails E)) * pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := by
    rw [← pl_mul, facs]
    refine pl_congr fun i _ => ?_
    have := length_out h hn i
    rw [fac_pred (out_pos h hn hk i)]; grind
  have h5 : 0 ≤ pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := pl_nonneg fun _ _ => Rat.natCast_nonneg
  generalize pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) = p at *
  generalize pl (List.range n) (fun i => (n : Rat) - co i (tails E)) = q at *
  generalize cnt (out n E) (Ok n t) (List.range n) id = c at *
  generalize cnt (fun _ => List.range n) (Ok n t) (List.range n) id = c' at *
  rw [h4]
  refine Rat.le_of_mul_le_mul_left ?_ hn0
  have h6 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn0) h5) (show 0 ≤ (n : Rat) - E.length by grind))
  have h7 := Rat.mul_le_mul_of_nonneg_left h3 h5
  rw [← h1] at h7
  grind

/-! ### The lower bound -/

/-- Removing arcs destroys at most a proportion of `2 / n` of the choices for each arc. -/
theorem cnt_out {t : Nat} (ht : t < n) (g : Nat → Nat) : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup →
    ((n : Rat) - 2 * E.length) * (n : Rat) ^ n ≤ n * (n * cnt (out n E) (Ok n t) (List.range n) g)
  | [], _, _ => by
    rw [show out n [] = fun _ => List.range n from rfl, cayley ht]
    have : ((([] : List (Nat × Nat)).length : Nat) : Rat) = 0 := rfl
    rw [this]; grind
  | e :: E, h, hn => by
    have ih := cnt_out ht g h.tail (List.nodup_cons.1 hn).2
    have he := h e List.mem_cons_self
    have hf := perm_front he.1
    have hm := mem_out_head h hn
    let c : Nat → Rat := fun v => cnt (out n E) (Ok n t) ((List.range n).erase e.1) (upd g e.1 v)
    have h1 : cnt (out n E) (Ok n t) (List.range n) g = c e.2 + sl ((out n E e.1).erase e.2) c := by
      rw [cnt_perm _ _ hf List.nodup_range, cnt, sl_perm (List.perm_cons_erase hm)]; rfl
    have h2 : cnt (out n (e :: E)) (Ok n t) (List.range n) g = sl ((out n E e.1).erase e.2) c := by
      rw [cnt_perm _ _ hf List.nodup_range, cnt, out, upd_self]
      exact sl_congr fun v _ => cnt_choices (fun i hi => by rw [upd_ne _ _ (mem_rest hi).2]) _
    have h3 : c e.2 ≤ cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase e.1) (upd g e.1 e.2) := cnt_sub (fun i _ => out_sub E i) _
    have h4 := cayley_one ht he.1 he.2 g hf.symm
    have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h5 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h3 hn0) hn0
    rw [h2, List.length_cons, natCast_succ]
    rw [h1] at ih
    grind

theorem facs_pred_ge : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → E.length < n →
    (fac n : Rat) ^ n ≤ (n : Rat) ^ E.length * (n : Rat) ^ n * pl (List.range n) fun i => (fac ((out n E i).length - 1) : Rat)
  | [], _, _, hk => by
    have h1 : pl (List.range n) (fun i => (fac ((out n [] i).length - 1) : Rat)) = (fac (n - 1) : Rat) ^ n := by
      rw [pl_congr (g := fun _ => (fac (n - 1) : Rat)) fun i _ => by rw [out, List.length_range], pl_const, List.length_range]
    have h2 : (n : Rat) ^ n * (fac (n - 1) : Rat) ^ n = (fac n : Rat) ^ n := by
      rw [mul_pow, ← fac_pred (d := n) (by simpa using hk)]
    rw [h1, List.length_nil, Rat.pow_zero, Rat.one_mul, h2]; exact Rat.le_refl
  | e :: E, h, hn, hk => by
    have hk' : E.length + 1 < n := by simpa using hk
    have hn' := (List.nodup_cons.1 hn).2
    have ih := facs_pred_ge h.tail hn' (by omega)
    have he := h e List.mem_cons_self
    have hf := perm_front he.1
    have hm := mem_out_head h hn
    have hl1 := List.length_erase_of_mem hm
    have hl2 := out_pos h hn hk e.1
    rw [out, upd_self, hl1] at hl2
    have h1 : pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) =
        ((out n E e.1).length - 1 : Nat) * pl (List.range n) (fun i => (fac ((out n (e :: E) i).length - 1) : Rat)) := by
      have hc : pl ((List.range n).erase e.1) (fun i => (fac ((out n (e :: E) i).length - 1) : Rat)) =
          pl ((List.range n).erase e.1) fun i => (fac ((out n E i).length - 1) : Rat) :=
        pl_congr fun i hi => by rw [out, upd_ne _ _ (mem_rest hi).2]
      rw [pl_perm hf, pl_perm hf, pl, pl, hc, out, upd_self, hl1, fac_pred hl2]
      grind
    have h2 : (((out n E e.1).length - 1 : Nat) : Rat) ≤ n := by
      have h3 := length_out h.tail hn' e.1
      have h4 := co_nonneg e.1 (tails E)
      have h5 : ((out n E e.1).length : Rat) ≤ n := by grind
      have h6 := Rat.natCast_le_natCast.1 h5
      exact Rat.natCast_le_natCast.2 (by omega)
    have h3 : 0 ≤ pl (List.range n) (fun i => (fac ((out n (e :: E) i).length - 1) : Rat)) := pl_nonneg fun _ _ => Rat.natCast_nonneg
    have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h4 := Rat.mul_nonneg (Rat.pow_nonneg (n := E.length) hn0) (Rat.pow_nonneg (n := n) hn0)
    have h5 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h2 h3) h4
    rw [h1] at ih
    rw [List.length_cons, Rat.pow_succ]
    refine Rat.le_trans ih (Rat.le_trans h5 ?_)
    grind

/-- The number of trails from below. -/
theorem tr_ge (h : On n E) (hn : E.Nodup) (hk : 2 * E.length < n) {K y t : Nat} (hK : K + E.length = n * n) (hy : y < n) (ht : t < n)
    (hb : Bal n (out n E) y t) : ((n : Rat) - 2 * E.length) * (fac n : Rat) ^ n ≤ n * (n * ((n : Rat) ^ E.length * tr K (out n E) y)) := by
  rw [tr_eq h hn (by omega) hK hy ht hb id]
  have h1 := cnt_out ht id h hn
  have h2 := facs_pred_ge h hn (by omega)
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h3 : (0 : Rat) ≤ (n : Rat) - 2 * E.length := by
    have := Rat.natCast_le_natCast.2 (Nat.le_of_lt hk)
    rw [Rat.natCast_mul] at this
    have h4 : ((2 : Nat) : Rat) = 2 := rfl
    rw [h4] at this; grind
  have h5 : 0 ≤ pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := pl_nonneg fun _ _ => Rat.natCast_nonneg
  have h6 : 0 ≤ (n : Rat) ^ E.length := Rat.pow_nonneg hn0
  have h7 := Rat.mul_le_mul_of_nonneg_left h2 h3
  have h8 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg h6 h5)
  refine Rat.le_trans h7 ?_
  generalize pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) = p at *
  generalize cnt (out n E) (Ok n t) (List.range n) id = c at *
  grind

end

end

section
variable {α : Type}

/-! ### Words and missing arcs -/

/-- The pairs of neighbouring letters of a word, from left to right. -/
def pairs : List Nat → List (Nat × Nat)
  | x :: y :: u => (x, y) :: pairs (y :: u)
  | _ => []

/-- All pairs of letters. -/
def arcs (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun a => (List.range n).map fun b => (a, b)

/-- The number of words with `K + 1` letters in which no pair of neighbouring letters occurs twice. -/
noncomputable def T (n K : Nat) : Rat := sw (List.range n) (K + 1) fun w => ind (pairs w).Nodup

theorem mem_arcs {n : Nat} {e : Nat × Nat} : e ∈ arcs n ↔ e.1 < n ∧ e.2 < n := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨List.mem_range.1 ha, List.mem_range.1 hb⟩
  · intro h
    exact ⟨e.1, List.mem_range.2 h.1, List.mem_map.2 ⟨e.2, List.mem_range.2 h.2, rfl⟩⟩

theorem nodup_arcs (n : Nat) : (arcs n).Nodup := by
  have h : ∀ {l : List Nat}, l.Nodup → (l.flatMap fun a => (List.range n).map fun b => (a, b)).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a l ih =>
      intro hn
      have hn' := List.nodup_cons.1 hn
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hn'.2, ?_⟩
      · refine List.Pairwise.map _ (fun x y hxy h => hxy ?_) List.nodup_range
        exact (Prod.mk.inj h).2
      · intro x hx y hy hxy
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hy
        obtain ⟨d, _, rfl⟩ := List.mem_map.1 h
        exact hn'.1 (by rw [(Prod.mk.inj hxy).1]; exact hc)
  exact h List.nodup_range

theorem length_arcs (n : Nat) : (arcs n).length = n * n := by
  have h : ∀ l : List Nat, (l.flatMap fun a => (List.range n).map fun b => (a, b)).length = l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [arcs, h, List.length_range]

theorem on_of_word {n k : Nat} {E : List (Nat × Nat)} (h : IsWord (arcs n) k E) : On n E := fun e he => mem_arcs.1 (h.2 e he)

theorem sum_mem {A : List α} (hA : A.Nodup) : ∀ {D : List α}, D.Nodup → (∀ d, d ∈ D → d ∈ A) → sl A (fun e => ind (e ∈ D)) = D.length
  | [], _, _ => by rw [sl_congr (g := fun _ => 0) fun a _ => ind_false (by simp), sl_zero]; rfl
  | d :: D, hD, h => by
    have hD' := List.nodup_cons.1 hD
    have ih := sum_mem hA hD'.2 fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 : ∀ a, a ∈ A → ind (a ∈ d :: D) = ind (a = d) * 1 + ind (a ∈ D) := by
      intro a _
      by_cases ha : a = d
      · rw [ind_true ha, ind_true (by rw [ha]; exact List.mem_cons_self), ind_false (by rw [ha]; exact hD'.1), Rat.mul_one, Rat.add_zero]
      · rw [ind_false ha, ind_congr (q := a ∈ D) (by simp [ha])]; grind
    rw [sl_congr h1, sl_add, sl_eq hA (h d List.mem_cons_self), ih, List.length_cons, natCast_succ, Rat.add_comm]

theorem sum_not_mem {A : List α} (hA : A.Nodup) {D : List α} (hD : D.Nodup) (h : ∀ d, d ∈ D → d ∈ A) :
    sl A (fun e => ind (e ∉ D)) + D.length = A.length := by
  rw [← sum_mem hA hD h, ← sl_add, sl_congr (g := fun _ => 1), sl_const, Rat.mul_one]
  intro a _
  by_cases ha : a ∈ D
  · rw [ind_true ha, ind_false (by simp [ha]), Rat.zero_add]
  · rw [ind_false ha, ind_true ha, Rat.add_zero]

/-- The number of orders of the letters that are not in `D`. -/
theorem orders {A : List α} (hA : A.Nodup) : ∀ (j : Nat) (D : List α), D.Nodup → (∀ d, d ∈ D → d ∈ A) → D.length + j = A.length →
    sw A j (fun E => ind (D ++ E).Nodup) = fac j
  | 0, D, hD, _, _ => by rw [sw, List.append_nil, ind_true hD]; rfl
  | j + 1, D, hD, h, hl => by
    have h1 : ∀ e, e ∈ A → sw A j (fun E => ind (D ++ e :: E).Nodup) = fac j * ind (e ∉ D) := by
      intro e he
      by_cases hm : e ∈ D
      · rw [ind_false (by simp [hm]), Rat.mul_zero, ← sw_zero A j]
        refine sw_congr fun E _ => ind_false fun hn => ?_
        exact (List.nodup_append.1 hn).2.2 e hm e List.mem_cons_self rfl
      · rw [ind_true hm, Rat.mul_one, ← orders hA j (D ++ [e]) ?_ ?_ ?_]
        · refine sw_congr fun E _ => ?_
          rw [List.append_assoc]; rfl
        · rw [List.nodup_append]
          refine ⟨hD, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb hab => hm ?_⟩
          rw [← List.mem_singleton.1 hb, ← hab]; exact ha
        · intro d hd
          rcases List.mem_append.1 hd with hd | hd
          · exact h d hd
          · rw [List.mem_singleton.1 hd]; exact he
        · rw [List.length_append]
          have : [e].length = 1 := rfl
          omega
    have h2 := sum_not_mem hA hD h
    rw [← hl, Rat.natCast_add] at h2
    have h3 : sl A (fun e => ind (e ∉ D)) = (j + 1 : Nat) := by grind
    rw [sw, sl_congr h1, sl_mul, h3, fac_succ, Rat.mul_comm]

theorem nodup_of_mem {l : List α} (hl : l.Nodup) {m : List α} (hm : m.Nodup) (h : ∀ x, x ∈ l → x ∈ m) (F : α → Rat) :
    sl l F = sl m fun x => ind (x ∈ l) * F x := by
  induction l generalizing m with
  | nil => rw [sl_congr (l := m) (g := fun _ => 0) fun a _ => by rw [ind_false (by simp)]; grind, sl_zero, sl]
  | cons a l ih =>
    have hl' := List.nodup_cons.1 hl
    have h1 : ∀ x, x ∈ m → ind (x ∈ a :: l) * F x = ind (x = a) * F x + ind (x ∈ l) * F x := by
      intro x _
      by_cases hx : x = a
      · rw [ind_true hx, ind_true (by rw [hx]; exact List.mem_cons_self), ind_false (by rw [hx]; exact hl'.1)]; grind
      · rw [ind_false hx, ind_congr (q := x ∈ l) (by simp [hx])]; grind
    rw [sl, sl_congr h1, sl_add, sl_eq hm (h a List.mem_cons_self), ← ih hl'.2 hm fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Words that start with `y` and avoid the pairs in `E`, and trails. -/
theorem words_tr {n : Nat} : ∀ (K : Nat) {E : List (Nat × Nat)}, On n E → E.Nodup → ∀ {y : Nat}, y < n →
    sw (List.range n) K (fun u => ind (pairs (y :: u) ++ E).Nodup) = tr K (out n E) y
  | 0, E, _, hn, y, _ => by rw [sw, tr]; exact ind_true hn
  | K + 1, E, h, hn, y, hy => by
    have hstep : ∀ x, x ∈ List.range n → sw (List.range n) K (fun u => ind (pairs (y :: x :: u) ++ E).Nodup) =
        ind (x ∈ out n E y) * tr K (out n ((y, x) :: E)) x := by
      intro x hx
      have hx' := List.mem_range.1 hx
      have h1 : ∀ u, ind (pairs (y :: x :: u) ++ E).Nodup = ind (pairs (x :: u) ++ (y, x) :: E).Nodup := fun u =>
        ind_congr (List.perm_middle.symm.nodup_iff)
      rw [sw_congr fun u _ => h1 u]
      by_cases hm : (y, x) ∈ E
      · rw [ind_false fun h2 => ((mem_out h hy).1 h2).2 hm, Rat.zero_mul, ← sw_zero (List.range n) K]
        refine sw_congr fun u _ => ind_false fun h2 => ?_
        exact (List.nodup_cons.1 (List.nodup_append.1 h2).2.1).1 hm
      · rw [ind_true ((mem_out h hy).2 ⟨hx', hm⟩), Rat.one_mul]
        refine words_tr K (fun e he => ?_) (List.nodup_cons.2 ⟨hm, hn⟩) hx'
        rcases List.mem_cons.1 he with e' | he
        · rw [e']; exact ⟨hy, hx'⟩
        · exact h e he
    rw [sw, sl_congr hstep, tr]
    exact (nodup_of_mem ((out_arcs h).nodup y hy) List.nodup_range (fun x hx => List.mem_range.2 ((out_arcs h).lt y hy x hx)) _).symm

theorem pairs_mem {n : Nat} : ∀ {w : List Nat}, (∀ x, x ∈ w → x < n) → ∀ e, e ∈ pairs w → e.1 < n ∧ e.2 < n
  | [], _, _, he => by cases he
  | [_], _, _, he => by cases he
  | x :: y :: u, h, e, he => by
    rcases List.mem_cons.1 he with e' | he
    · rw [e']; exact ⟨h x List.mem_cons_self, h y (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact pairs_mem (fun z hz => h z (List.mem_cons_of_mem _ hz)) e he

theorem length_pairs : ∀ (w : List Nat), (pairs w).length = w.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: u => by rw [pairs, List.length_cons, length_pairs (y :: u)]; rfl

/-- The words without a repeated pair are counted by the lists of the missing pairs and the first letters. -/
theorem words_missing {n K k : Nat} (h : K + k = n * n) :
    fac k * T n K = sw (arcs n) k fun E => ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y := by
  have h1 : ∀ w, IsWord (List.range n) (K + 1) w → fac k * ind (pairs w).Nodup = sw (arcs n) k fun E => ind (pairs w ++ E).Nodup := by
    intro w hw
    by_cases hn : (pairs w).Nodup
    · rw [ind_true hn, Rat.mul_one, orders (nodup_arcs n) k (pairs w) hn
        (fun e he => mem_arcs.2 (pairs_mem (fun x hx => List.mem_range.1 (hw.2 x hx)) e he))
        (by rw [length_pairs, hw.1, length_arcs]; omega)]
    · rw [ind_false hn, Rat.mul_zero, ← sw_zero (arcs n) k]
      exact sw_congr fun E _ => (ind_false fun h' => hn (List.nodup_append.1 h').1).symm
  rw [T, ← sw_mul, sw_congr h1, sw_sw]
  refine sw_congr fun E hE => ?_
  by_cases hn : E.Nodup
  · rw [ind_true hn, Rat.one_mul, sw]
    exact sl_congr fun y hy => words_tr K (on_of_word hE) hn (List.mem_range.1 hy)
  · rw [ind_false hn, Rat.zero_mul, ← sw_zero (List.range n) (K + 1)]
    exact sw_congr fun w _ => ind_false fun h' => hn (List.nodup_append.1 h').2.1

/-! ### Rearrangements -/

/-- The reciprocal of the product of the factorials of the numbers of places of the letters. -/
noncomputable def wt : List Nat → Rat
  | [] => 1
  | x :: u => wt u * (co x u + 1)⁻¹

theorem co_succ_pos (x : α) (u : List α) : 0 < co x u + 1 := by have := co_nonneg x u; grind

theorem wt_pos : ∀ u, 0 < wt u
  | [] => by rw [wt]; decide
  | x :: u => Rat.mul_pos (wt_pos u) (Rat.inv_pos.2 (co_succ_pos x u))

theorem wt_cons (x : Nat) (u : List Nat) : (co x u + 1) * wt (x :: u) = wt u := by
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt (co_succ_pos x u))
  rw [wt]; grind

/-- The number of words that are a rearrangement of `w`. -/
noncomputable def an (n : Nat) (w : List Nat) : Rat := sw (List.range n) w.length fun v => ind (w.Perm v)

theorem an_sym (w : List Nat) : Sym fun v : List Nat => ind (w.Perm v) := fun _ _ h =>
  ind_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

theorem an_eq {n : Nat} : ∀ {w : List Nat}, (∀ x, x ∈ w → x < n) → an n w = fac w.length * wt w
  | [], _ => by rw [an, List.length_nil, sw, ind_true (List.Perm.refl _), wt, Rat.mul_one]; rfl
  | x :: u, h => by
    have ih := an_eq fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := List.mem_range.2 (h x List.mem_cons_self)
    have h1 := sw_count List.nodup_range hx u.length _ (an_sym (x :: u))
    have h2 : sw (List.range n) (u.length + 1) (fun v => co x v * ind ((x :: u).Perm v)) = co x (x :: u) * an n (x :: u) := by
      rw [an, List.length_cons, ← sw_mul]
      refine sw_congr fun v _ => ?_
      rw [Rat.mul_comm, Rat.mul_comm (co x (x :: u))]
      exact ind_mul_congr fun hp => co_perm x _ _ hp.symm
    have h3 : sw (List.range n) u.length (fun v => ind ((x :: u).Perm (x :: v))) = an n u :=
      sw_congr fun v _ => ind_congr (List.perm_cons x)
    rw [h2, h3, ih, co, ind_true rfl, Rat.add_comm, ← wt_cons x u] at h1
    have h4 := co_succ_pos x u
    rw [List.length_cons, fac_succ]
    refine Rat.le_antisymm (Rat.le_of_mul_le_mul_left ?_ h4) (Rat.le_of_mul_le_mul_left ?_ h4) <;> rw [h1] <;> grind

end

section
variable {α : Type}

/-! ### Words with a given number of missing pairs -/

/-- `1 / (n - c)`, or zero if no place is left. -/
def dv (n : Nat) (c : Rat) : Rat := if c < n then ((n : Rat) - c)⁻¹ else 0

theorem dv_nonneg (n : Nat) (c : Rat) : 0 ≤ dv n c := by
  rw [dv]; split
  · exact Rat.le_of_lt (Rat.inv_pos.2 (by grind))
  · exact Rat.le_refl

theorem dv_eq {n : Nat} {c : Rat} (h : c < n) : ((n : Rat) - c) * dv n c = 1 := by
  have h1 : dv n c = ((n : Rat) - c)⁻¹ := by rw [dv]; simp [h]
  rw [h1]; exact Rat.mul_inv_cancel _ (by grind)

/-- The product of the numbers `(n - c)! / n!` over all letters, where `c` is the number of places of the letter. -/
noncomputable def eta (n : Nat) : List Nat → Rat
  | [] => 1
  | x :: u => eta n u * dv n (co x u)

theorem eta_nonneg (n : Nat) : ∀ u, 0 ≤ eta n u
  | [] => by rw [eta]; decide
  | x :: u => Rat.mul_nonneg (eta_nonneg n u) (dv_nonneg n _)

theorem facs_out {n : Nat} : ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → facs n (out n E) = (fac n : Rat) ^ n * eta n (tails E)
  | [], _, _ => by
    rw [facs, pl_congr (g := fun _ => (fac n : Rat)) fun i _ => by rw [out, List.length_range], pl_const, List.length_range]
    exact (Rat.mul_one _).symm
  | e :: E, h, hn => by
    have he := h e List.mem_cons_self
    have hm := mem_out_head h hn
    have h1 := facs_erase he.1 hm
    have h2 := length_out h.tail (List.nodup_cons.1 hn).2 e.1
    have h3 : (0 : Rat) < (out n E e.1).length := Rat.natCast_pos.2 (List.length_pos_of_mem hm)
    have h4 := dv_eq (n := n) (c := co e.1 (tails E)) (by grind)
    rw [facs_out h.tail (List.nodup_cons.1 hn).2] at h1
    have h5 : ((out n E e.1).length : Rat) = n - co e.1 (tails E) := by grind
    show facs n (upd (out n E) e.1 ((out n E e.1).erase e.2)) = (fac n : Rat) ^ n * (eta n (tails E) * dv n (co e.1 (tails E)))
    rw [h5] at h1
    generalize facs n (upd (out n E) e.1 ((out n E e.1).erase e.2)) = a at *
    have h6 : (fac n : Rat) ^ n * (eta n (tails E) * dv n (co e.1 (tails E))) = (n - co e.1 (tails E)) * a * dv n (co e.1 (tails E)) := by
      rw [← h1]; grind
    rw [h6]; grind

/-- The number of pairs of a first letter `y` and a last letter `t` for which the removed arcs `E` are balanced. -/
noncomputable def bl (n : Nat) (E : List (Nat × Nat)) : Rat :=
  sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E))

theorem bl_nonneg (n : Nat) (E : List (Nat × Nat)) : 0 ≤ bl n E := sl_nonneg fun _ _ => sl_nonneg fun _ _ => ind_nonneg _

section
variable {n K k : Nat} {E : List (Nat × Nat)}

theorem trails_le (hE : IsWord (arcs n) k E) (hK : K + k = n * n) {c : Rat}
    (hc : E.Nodup → ∀ y t, y < n → t < n → Bal n (out n E) y t → c * tr K (out n E) y ≤ facs n (out n E)) :
    c * (ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y) ≤ (fac n : Rat) ^ n * (eta n (tails E) * bl n E) := by
  have hr : 0 ≤ (fac n : Rat) ^ n * (eta n (tails E) * bl n E) :=
    Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.mul_nonneg (eta_nonneg n _) (bl_nonneg n E))
  by_cases hn : E.Nodup
  · have hon := on_of_word hE
    rw [ind_true hn, Rat.one_mul, ← sl_mul, ← Rat.mul_assoc, ← facs_out hon hn, bl, ← sl_mul]
    refine sl_mono fun y hy => ?_
    have hy' := List.mem_range.1 hy
    have hf : 0 ≤ facs n (out n E) := pl_nonneg fun _ _ => Rat.natCast_nonneg
    by_cases h0 : tr K (out n E) y = 0
    · rw [h0, Rat.mul_zero]; exact Rat.mul_nonneg hf (sl_nonneg fun _ _ => ind_nonneg _)
    · have h1 := tot_out hon hn
      have h2 : (K : Rat) + E.length = n * n := by rw [← Rat.natCast_add, hE.1, hK, Rat.natCast_mul]
      obtain ⟨t, ht, hb⟩ := bal_of_tr K _ y hy' (out_arcs hon) (by grind) h0
      have h3 := sl_le_of_mem (f := fun t => ind ((y :: tails E).Perm (t :: heads E))) (fun _ _ => ind_nonneg _) (List.mem_range.2 ht)
      have h4 : ind ((y :: tails E).Perm (t :: heads E)) = 1 := ind_true ((bal_out hon hn hy' ht).1 hb)
      have h5 : (1 : Rat) ≤ sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) := by rw [← h4]; exact h3
      have h6 := Rat.mul_le_mul_of_nonneg_left h5 hf
      rw [Rat.mul_one] at h6
      exact Rat.le_trans (hc hn y t hy' ht hb) h6
  · rw [ind_false hn, Rat.zero_mul, Rat.mul_zero]; exact hr

theorem trails_ge (hE : IsWord (arcs n) k E) (hK : K + k = n * n) (hk : 2 * k < n) :
    ((n : Rat) - 2 * k) * (fac n : Rat) ^ n * (ind E.Nodup * bl n E) ≤
      n * (n * ((n : Rat) ^ k * (ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y))) := by
  by_cases hn : E.Nodup
  · have hon := on_of_word hE
    have h1 : ∀ y, y ∈ List.range n → ((n : Rat) - 2 * k) * (fac n : Rat) ^ n * (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E))) ≤
        n * (n * ((n : Rat) ^ k * tr K (out n E) y)) := by
      intro y hy
      have hy' := List.mem_range.1 hy
      by_cases h : ∃ t, t < n ∧ (y :: tails E).Perm (t :: heads E)
      · obtain ⟨t, ht, hp⟩ := h
        have h2 : ∀ t', t' ∈ List.range n → ind ((y :: tails E).Perm (t' :: heads E)) = ind (t' = t) * 1 := by
          intro t' _
          rw [Rat.mul_one]
          refine ind_congr ⟨fun h' => ?_, fun e => by rw [e]; exact hp⟩
          have h3 := (perm_iff_co.1 (h'.symm.trans hp)) t'
          have h4 : ind (t' = t') + co t' (heads E) = ind (t = t') + co t' (heads E) := h3
          rw [ind_true rfl] at h4
          refine Classical.byContradiction fun hne => ?_
          rw [ind_false fun e => hne e.symm] at h4; grind
        have h5 := tr_ge hon hn (by rw [hE.1]; exact hk) (by rw [hE.1]; exact hK) hy' ht ((bal_out hon hn hy' ht).2 hp)
        rw [hE.1] at h5
        rw [sl_congr h2, sl_eq List.nodup_range (List.mem_range.2 ht) (fun _ => (1 : Rat)), Rat.mul_one]; exact h5
      · have h0 : (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E))) = 0 := by
          rw [sl_congr (g := fun _ => 0) fun t ht => ind_false fun h' => h ⟨t, List.mem_range.1 ht, h'⟩, sl_zero]
        rw [h0, Rat.mul_zero]
        have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
        exact Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (Rat.mul_nonneg (Rat.pow_nonneg hn0) (tr_nonneg K _ _)))
    rw [ind_true hn, Rat.one_mul, Rat.one_mul, bl, ← sl_mul]
    refine Rat.le_trans (sl_mono h1) ?_
    rw [sl_mul, sl_mul, sl_mul]; exact Rat.le_refl
  · rw [ind_false hn]
    simp only [Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl

/-- The sum over the lists of removed arcs in terms of rearrangements of the word `y :: u`, where `u` contains the starts of the
arcs. -/
theorem sum_bl (n k : Nat) (φ : List Nat → Rat) : sw (arcs n) k (fun E => φ (tails E) * bl n E) =
    sw (List.range n) k fun u => φ u * sl (List.range n) fun y => an n (y :: u) := by
  rw [arcs, sw_zip]
  refine sw_congr fun u hu => ?_
  have h1 : ∀ v, IsWord (List.range n) k v → φ (tails (u.zip v)) * bl n (u.zip v) =
      φ u * sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: u).Perm (t :: v)) := by
    intro v hv
    have h2 : tails (u.zip v) = u := List.map_fst_zip (by rw [hu.1, hv.1]; exact Nat.le_refl k)
    have h3 : heads (u.zip v) = v := List.map_snd_zip (by rw [hu.1, hv.1]; exact Nat.le_refl k)
    rw [bl, h2, h3]
  rw [sw_congr h1, sw_mul, sw_sl]
  congr 1
  refine sl_congr fun y _ => ?_
  rw [an, List.length_cons, hu.1, sw, sw_sl]

theorem an_cons {u : List Nat} (hu : IsWord (List.range n) k u) {y : Nat} (hy : y ∈ List.range n) : an n (y :: u) = fac (k + 1) * wt (y :: u) := by
  rw [an_eq fun x hx => List.mem_range.1 ((hu.cons hy).2 x hx), List.length_cons, hu.1]

theorem inv_succ_le (x : Nat) (u : List Nat) : (co x u + 1)⁻¹ ≤ 1 := by
  have h1 := co_succ_pos x u
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt h1)
  have h3 := Rat.le_of_lt (Rat.inv_pos.2 h1)
  have h4 := Rat.mul_nonneg (co_nonneg x u) h3
  grind

theorem wt_cons_le (x : Nat) (u : List Nat) : wt (x :: u) ≤ wt u := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (inv_succ_le x u) (Rat.le_of_lt (wt_pos u))
  rw [Rat.mul_one] at h1; exact h1

/-- The sum of the weights of the words of length `k`. -/
noncomputable def hh (n k : Nat) : Rat := sw (List.range n) k fun u => eta n u * wt u

/-- An upper bound for the number of words with `k` missing pairs. -/
theorem T_le_of (hK : K + k = n * n) {c : Rat} (hc : ∀ E, IsWord (arcs n) k E → E.Nodup → ∀ y t, y < n → t < n → Bal n (out n E) y t →
    c * tr K (out n E) y ≤ facs n (out n E)) : c * T n K ≤ (fac n : Rat) ^ n * ((k + 1 : Nat) * (n * hh n k)) := by
  have hf : (0 : Rat) < fac k := Rat.natCast_pos.2 (fac_pos k)
  refine Rat.le_of_mul_le_mul_left ?_ hf
  have h1 : (fac k : Rat) * (c * T n K) = c * sw (arcs n) k fun E => ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y := by
    rw [← words_missing hK]; grind
  rw [h1, ← sw_mul]
  refine Rat.le_trans (sw_mono fun E hE => trails_le hE hK (hc E hE)) ?_
  rw [sw_mul, sum_bl]
  have h2 : (sw (List.range n) k fun u => eta n u * sl (List.range n) fun y => an n (y :: u)) ≤ fac (k + 1) * n * hh n k := by
    rw [hh, ← sw_mul]
    refine sw_mono fun u hu => ?_
    have h3 : (sl (List.range n) fun y => an n (y :: u)) ≤ sl (List.range n) fun _ => fac (k + 1) * wt u := sl_mono fun y hy => by
      rw [an_cons hu hy]; exact Rat.mul_le_mul_of_nonneg_left (wt_cons_le y u) Rat.natCast_nonneg
    rw [sl_const, List.length_range] at h3
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 (eta_nonneg n u)) ?_
    grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.pow_nonneg (n := n) (a := (fac n : Rat)) Rat.natCast_nonneg)
  refine Rat.le_trans h4 ?_
  rw [fac_succ]; grind

theorem T_le (hK : K + k = n * n) : T n K ≤ (fac n : Rat) ^ n * ((k + 1 : Nat) * (n * hh n k)) := by
  have h := T_le_of (c := 1) hK fun E hE _ y t hy _ _ => by rw [Rat.one_mul]; exact tr_le K _ y hy (out_arcs (on_of_word hE))
  rwa [Rat.one_mul] at h

theorem T_le_tree (hK : K + k = n * n) (hk : k < n) : ((n : Rat) - k) * T n K ≤ (fac n : Rat) ^ n * ((k + 1 : Nat) * (n * hh n k)) :=
  T_le_of hK fun E hE hn y t hy ht hb => by
    have h := tr_le_tree (on_of_word hE) hn (by rw [hE.1]; exact hk) (by rw [hE.1]; exact hK) hy ht hb
    rwa [hE.1] at h

/-- The sum of the weights `wt`. -/
noncomputable def gg (n m : Nat) : Rat := sw (List.range n) m wt

/-- The number of lists of `k` arcs with a repeated entry, and two letters, that are balanced. -/
noncomputable def Q (n k : Nat) : Rat := sw (arcs n) k fun E => ind (¬ E.Nodup) * bl n E

/-- A lower bound for the number of words with `k` missing pairs. -/
theorem T_ge (hK : K + k = n * n) (hk : 2 * k < n) :
    ((n : Rat) - 2 * k) * (fac n : Rat) ^ n * (fac (k + 1) * gg n (k + 1) - Q n k) ≤ n * (n * ((n : Rat) ^ k * (fac k * T n K))) := by
  have h1 : sw (arcs n) k (fun E => ind E.Nodup * bl n E) + Q n k = fac (k + 1) * gg n (k + 1) := by
    rw [Q, ← sw_add, sw_congr (G := fun E => 1 * bl n E) fun E _ => ?_, sum_bl n k fun _ => 1]
    · rw [gg, sw, ← sl_mul, sw_congr (G := fun u => sl (List.range n) fun y => fac (k + 1) * wt (y :: u)) fun u hu => by
        rw [Rat.one_mul]; exact sl_congr fun y hy => an_cons hu hy]
      rw [sw_sl]
      exact sl_congr fun y _ => sw_mul _ _ _
    · by_cases hn : E.Nodup
      · rw [ind_true hn, ind_false (by simp [hn]), Rat.zero_mul, Rat.add_zero]
      · rw [ind_false hn, ind_true hn, Rat.zero_mul, Rat.zero_add]
  have h2 : (fac (k + 1) : Rat) * gg n (k + 1) - Q n k = sw (arcs n) k fun E => ind E.Nodup * bl n E := by grind
  rw [h2, ← sw_mul, words_missing hK, ← sw_mul, ← sw_mul, ← sw_mul]
  exact sw_mono fun E hE => trails_ge hE hK hk

end

end

section
variable {α : Type}

/-! ### Repeated arcs -/

theorem cancel {a b c : Rat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [h]; exact Rat.le_refl) hc) (Rat.le_of_mul_le_mul_left (by rw [h]; exact Rat.le_refl) hc)

theorem co_int (x : α) : ∀ u : List α, co x u = 0 ∨ 1 ≤ co x u
  | [] => .inl rfl
  | y :: u => by
    have h1 := co_int x u
    have h2 := co_nonneg x u
    by_cases h : y = x
    · right; rw [co, ind_true h]; grind
    · rw [co, ind_false h, Rat.zero_add]; exact h1

theorem two_places (x : α) (u : List α) : 0 ≤ co x u * (co x u - 1) := by
  rcases co_int x u with h | h
  · rw [h, Rat.zero_mul]; exact Rat.le_refl
  · exact Rat.mul_nonneg (by grind) (by grind)

theorem co_self {x : α} : ∀ {u : List α}, x ∈ u → 1 ≤ co x u
  | y :: u, h => by
    have h1 := co_nonneg x u
    rw [co]
    by_cases hy : y = x
    · rw [ind_true hy]; grind
    · have := co_self ((List.mem_cons.1 h).resolve_left fun e => hy e.symm)
      rw [ind_false hy]; grind

theorem exists_twice : ∀ {u : List α}, ¬ u.Nodup → ∃ x, x ∈ u ∧ 2 ≤ co x u
  | [], h => absurd List.nodup_nil h
  | y :: u, h => by
    by_cases hy : y ∈ u
    · refine ⟨y, List.mem_cons_self, ?_⟩
      have := co_self hy
      rw [co, ind_true rfl]; grind
    · obtain ⟨x, hx, h2⟩ := exists_twice (u := u) fun h' => h (List.nodup_cons.2 ⟨hy, h'⟩)
      refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
      have := ind_nonneg (y = x)
      rw [co]; grind

/-- The words with a repeated letter. -/
theorem repeated_le {A : List α} (hA : A.Nodup) (m : Nat) {F : List α → Rat} (hF : Sym F) (h0 : ∀ u, 0 ≤ F u) :
    2 * sw A (m + 2) (fun u => ind (¬ u.Nodup) * F u) ≤
      (m + 2 : Nat) * ((m + 1 : Nat) * sl A fun e => sw A m fun u => F (e :: e :: u)) := by
  have h1 : (m + 2 : Nat) * ((m + 1 : Nat) * sl A fun e => sw A m fun u => F (e :: e :: u)) =
      sw A (m + 2) fun u => (sl A fun e => co e u * (co e u - 1)) * F u := by
    rw [← sl_mul, ← sl_mul, sl_congr fun e he => (sw_count_two hA he m F hF).symm, ← sw_sl]
    exact sw_congr fun u _ => sl_mul_right _ _ _
  rw [h1, ← sw_mul]
  refine sw_mono fun u hu => ?_
  have h2 : 2 * ind (¬ u.Nodup) ≤ sl A fun e => co e u * (co e u - 1) := by
    by_cases hn : u.Nodup
    · rw [ind_false (by simp [hn]), Rat.mul_zero]; exact sl_nonneg fun e _ => two_places e u
    · obtain ⟨x, hx, h2⟩ := exists_twice hn
      have h3 := sl_le_of_mem (f := fun e => co e u * (co e u - 1)) (fun e _ => two_places e u) (hu.2 x hx)
      have h4 := Rat.mul_le_mul_of_nonneg_right (c := co x u - 1) h2 (by grind)
      rw [ind_true hn]; grind
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (h0 u)
  rw [← Rat.mul_assoc]; exact h3

theorem wt_sym : Sym wt := by
  intro u v h
  induction h with
  | nil => rfl
  | cons a h ih => rw [wt, wt, ih, co_perm a _ _ h]
  | swap a b l =>
    rw [wt, wt, wt, wt, co, co]
    by_cases hab : a = b
    · subst hab; rfl
    · rw [ind_false hab, ind_false fun e => hab e.symm, Rat.zero_add, Rat.zero_add]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

/-- The number of ordered pairs of different places with the same letter. -/
noncomputable def xx (n : Nat) (u : List Nat) : Rat := sl (List.range n) fun b => co b u * (co b u - 1)

theorem xx_sym (n : Nat) : Sym (xx n) := fun u v h => sl_congr fun b _ => by rw [co_perm b u v h]

theorem xx_nonneg (n : Nat) (u : List Nat) : 0 ≤ xx n u := sl_nonneg fun b _ => two_places b u

theorem xx_two {n a : Nat} (ha : a ∈ List.range n) (u : List Nat) : xx n (a :: a :: u) = xx n u + 4 * co a u + 2 := by
  have h : ∀ b, b ∈ List.range n → co b (a :: a :: u) * (co b (a :: a :: u) - 1) = co b u * (co b u - 1) + ind (b = a) * (4 * co b u + 2) := by
    intro b _
    rw [co, co]
    by_cases hb : a = b
    · rw [ind_true hb, ind_true hb.symm]; grind
    · rw [ind_false hb, ind_false fun e => hb e.symm]; grind
  rw [xx, sl_congr h, sl_add, sl_eq List.nodup_range ha fun b => 4 * co b u + 2, xx]; grind

section
variable {n : Nat}

/-- The number of ways to choose a letter `b` and a rearrangement of `w` that starts with `b` twice. -/
theorem twice_eq {w : List Nat} {j : Nat} (hw : IsWord (List.range n) (j + 2) w) :
    (sl (List.range n) fun b => sw (List.range n) j fun v => ind (w.Perm (b :: b :: v))) = fac j * (xx n w * wt w) := by
  have h1 : ∀ b, b ∈ List.range n → sw (List.range n) j (fun v => ind (w.Perm (b :: b :: v))) = fac j * wt w * (co b w * (co b w - 1)) := by
    intro b hb
    have h2 := sw_count_two List.nodup_range hb j _ (an_sym w)
    have h3 : sw (List.range n) (j + 2) (fun v => co b v * (co b v - 1) * ind (w.Perm v)) = co b w * (co b w - 1) * an n w := by
      rw [an, hw.1, ← sw_mul]
      refine sw_congr fun v _ => ?_
      rw [Rat.mul_comm, Rat.mul_comm (co b w * (co b w - 1))]
      exact ind_mul_congr fun hp => by rw [co_perm b _ _ hp]
    rw [h3, an_eq fun x hx => List.mem_range.1 (hw.2 x hx), hw.1, fac_succ, fac_succ] at h2
    have h4 : (0 : Rat) < (j + 1 : Nat) := Rat.natCast_pos.2 (Nat.succ_pos j)
    have h5 : (0 : Rat) < (j + 1 + 1 : Nat) := Rat.natCast_pos.2 (Nat.succ_pos (j + 1))
    have h6 := Rat.mul_pos h5 h4
    refine cancel h6 ?_
    rw [Rat.mul_assoc]
    exact h2.symm.trans (by grind)
  rw [sl_congr h1, sl_mul, xx]; grind

theorem bl_sym (n : Nat) : Sym (bl n) := fun E F h => by
  refine sl_congr fun y _ => sl_congr fun t _ => ind_congr ?_
  have h1 : (y :: tails E).Perm (y :: tails F) := (h.map _).cons y
  have h2 : (t :: heads E).Perm (t :: heads F) := (h.map _).cons t
  exact ⟨fun h' => (h1.symm.trans h').trans h2, fun h' => (h1.trans h').trans h2.symm⟩

/-- The weights of two equal letters in front of a word. -/
theorem two_front (u : List Nat) :
    (sl (List.range n) fun a => xx n (a :: a :: u) * wt (a :: a :: u)) ≤ n * (xx n u / 2 + 1) * wt u := by
  have h1 : ∀ a, a ∈ List.range n → xx n (a :: a :: u) * wt (a :: a :: u) ≤ (xx n u / 2 + 1) * wt u := by
    intro a ha
    have h2 := wt_cons a u
    have h3 := wt_cons a (a :: u)
    rw [co, ind_true rfl] at h3
    have h4 := co_nonneg a u
    have h5 := two_places a u
    have h6 := Rat.le_of_lt (wt_pos (a :: a :: u))
    have h7 := xx_nonneg n u
    rw [xx_two ha, ← h2, ← h3]
    generalize co a u = c at *
    generalize xx n u = x at *
    generalize wt (a :: a :: u) = w at *
    have h8 := Rat.mul_nonneg h7 (Rat.mul_nonneg h4 (show 0 ≤ c + 3 by grind))
    have h9 := Rat.mul_nonneg (show 0 ≤ x * (c * (c + 3)) / 2 + c * (c - 1) by grind) h6
    grind
  refine Rat.le_trans (sl_mono h1) ?_
  rw [sl_const, List.length_range]; grind

/-- The sum of the weights times the numbers of pairs of places with the same letter. -/
noncomputable def yy (n m : Nat) : Rat := sw (List.range n) m fun u => xx n u * wt u

theorem balanced_twice (n m : Nat) : (sl (arcs n) fun e => sw (arcs n) m fun E => bl n (e :: e :: E)) ≤
    fac (m + 1) * (n * (yy n (m + 1) / 2 + gg n (m + 1))) := by
  have h1 : ∀ a, a ∈ List.range n → (sl (List.range n) fun b => sw (arcs n) m fun E => bl n ((a, b) :: (a, b) :: E)) =
      fac (m + 1) * sw (List.range n) (m + 1) fun v => xx n (a :: a :: v) * wt (a :: a :: v) := by
    intro a ha
    have h2 : ∀ b, b ∈ List.range n → sw (arcs n) m (fun E => bl n ((a, b) :: (a, b) :: E)) =
        sw (List.range n) m fun u => sl (List.range n) fun y => sw (List.range n) (m + 1) fun v => ind ((y :: a :: a :: u).Perm (b :: b :: v)) := by
      intro b _
      rw [arcs, sw_zip]
      refine sw_congr fun u hu => ?_
      have h3 : ∀ v, IsWord (List.range n) m v → bl n ((a, b) :: (a, b) :: u.zip v) =
          sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: a :: a :: u).Perm (b :: b :: t :: v)) := by
        intro v hv
        have h4 : tails (u.zip v) = u := List.map_fst_zip (by rw [hu.1, hv.1]; exact Nat.le_refl m)
        have h5 : heads (u.zip v) = v := List.map_snd_zip (by rw [hu.1, hv.1]; exact Nat.le_refl m)
        refine sl_congr fun y _ => sl_congr fun t _ => ind_congr ?_
        show (y :: a :: a :: tails (u.zip v)).Perm (t :: b :: b :: heads (u.zip v)) ↔ _
        rw [h4, h5]
        have h6 : (t :: b :: b :: v).Perm (b :: b :: t :: v) := (List.Perm.swap b t (b :: v)).trans ((List.Perm.swap b t v).cons b)
        exact ⟨fun h => h.trans h6, fun h => h.trans h6.symm⟩
      rw [sw_congr h3, sw_sl]
      exact sl_congr fun y _ => sw_sl _ _ _
    rw [sl_congr h2, ← sw_sl, sw_congr (G := fun u => sl (List.range n) fun y => fac (m + 1) * (xx n (a :: a :: y :: u) * wt (a :: a :: y :: u))) fun u hu => ?_]
    · rw [sw_sl, sw, ← sl_mul]
      exact sl_congr fun y _ => sw_mul _ _ _
    · rw [← sl_comm]
      refine sl_congr fun y hy => ?_
      rw [twice_eq (((hu.cons ha).cons ha).cons hy)]
      have h7 : (y :: a :: a :: u).Perm (a :: a :: y :: u) := (List.Perm.swap a y (a :: u)).trans ((List.Perm.swap a y u).cons a)
      rw [xx_sym n _ _ h7, wt_sym _ _ h7]
  have h8 : (sl (arcs n) fun e => sw (arcs n) m fun E => bl n (e :: e :: E)) =
      sl (List.range n) fun a => sl (List.range n) fun b => sw (arcs n) m fun E => bl n ((a, b) :: (a, b) :: E) := by
    have h9 : ∀ G : Nat × Nat → Rat, sl (arcs n) G = sl (List.range n) fun a => sl (List.range n) fun b => G (a, b) := fun G => by
      rw [arcs, sl_flatMap]; exact sl_congr fun a _ => sl_map _ _ _
    exact h9 _
  rw [h8, sl_congr h1, sl_mul, ← sw_sl]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  refine Rat.le_trans (sw_mono fun u _ => two_front u) ?_
  rw [sw_congr (G := fun u => (n / 2 : Rat) * (xx n u * wt u) + n * wt u) fun u _ => by grind, sw_add, sw_mul, sw_mul, ← yy, ← gg]
  grind

/-- The lists of arcs with a repeated entry are rare. -/
theorem Q_le (n m : Nat) : 2 * Q n (m + 2) ≤
    (m + 1 : Nat) * (fac (m + 2) * (n * (yy n (m + 1) / 2 + gg n (m + 1)))) := by
  refine Rat.le_trans (repeated_le (nodup_arcs n) m (bl_sym n) (bl_nonneg n)) ?_
  have h1 := Rat.mul_le_mul_of_nonneg_left (balanced_twice n m)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  rw [Rat.mul_assoc] at h1
  refine Rat.le_trans h1 ?_
  rw [fac_succ (m + 1)]; grind

theorem Q_small (n : Nat) {k : Nat} (hk : k < 2) : Q n k = 0 := by
  rw [Q, ← sw_zero (arcs n) k]
  refine sw_congr fun E hE => ?_
  have : E.Nodup := by
    match E, hE.1 with
    | [], _ => exact List.nodup_nil
    | [e], _ => exact List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
    | _ :: _ :: _, h => simp at h; omega
  rw [ind_false (by simp [this]), Rat.zero_mul]

theorem yy_small (n : Nat) {m : Nat} (hm : m < 2) : yy n m = 0 := by
  rw [yy, ← sw_zero (List.range n) m]
  refine sw_congr fun u hu => ?_
  have h0 : xx n u = 0 := by
    rw [xx, ← sl_zero (List.range n)]
    refine sl_congr fun b _ => ?_
    have h1 := co_le b u
    rw [hu.1] at h1
    have h2 : (m : Rat) ≤ (1 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h3 : ((1 : Nat) : Rat) = 1 := rfl
    rcases co_int b u with h | h
    · rw [h, Rat.zero_mul]
    · have : co b u = 1 := by grind
      rw [this]; grind
  rw [h0, Rat.zero_mul]

theorem wt_two (a : Nat) (u : List Nat) : 2 * wt (a :: a :: u) ≤ wt u := by
  have h2 := wt_cons a u
  have h3 := wt_cons a (a :: u)
  rw [co, ind_true rfl] at h3
  have h4 := co_nonneg a u
  have h6 := Rat.le_of_lt (wt_pos (a :: a :: u))
  have h7 := Rat.mul_nonneg h4 h6
  have h8 := Rat.mul_nonneg h4 h7
  rw [← h2, ← h3]; grind

theorem yy_le (n m : Nat) : 2 * yy n (m + 2) ≤ (m + 2 : Nat) * ((m + 1 : Nat) * (n * gg n m)) := by
  have h1 : yy n (m + 2) = (m + 2 : Nat) * ((m + 1 : Nat) * sl (List.range n) fun b => sw (List.range n) m fun u => wt (b :: b :: u)) := by
    rw [← sl_mul, ← sl_mul, sl_congr fun b hb => (sw_count_two List.nodup_range hb m wt wt_sym).symm, ← sw_sl, yy]
    exact sw_congr fun u _ => (sl_mul_right _ _ _).symm
  have h2 : 2 * (sl (List.range n) fun b => sw (List.range n) m fun u => wt (b :: b :: u)) ≤ n * gg n m := by
    rw [← sl_mul]
    refine Rat.le_trans (sl_mono (g := fun _ => gg n m) fun b _ => ?_) (by rw [sl_const, List.length_range]; exact Rat.le_refl)
    rw [← sw_mul, gg]; exact sw_mono fun u _ => wt_two b u
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  rw [h1]; grind

end

end

/-! ### Recurrences for the sums of the weights -/

theorem two_le_cast {n : Nat} (h : 2 ≤ n) : (2 : Rat) ≤ n := by
  have := Rat.natCast_le_natCast.2 h
  exact this

theorem dv_zero {n : Nat} {c : Rat} (h : (n : Rat) ≤ c) : dv n c = 0 := by
  have : ¬ c < n := by grind
  rw [dv]; simp [this]

/-- The factor of the weight `eta n u * wt u` for an additional letter. -/
def qq (n : Nat) (c : Rat) : Rat := dv n c * (c + 1)⁻¹

theorem inv_eq {c : Rat} (h : 0 ≤ c) : (c + 1) * (c + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)

theorem qq_nonneg (n : Nat) {c : Rat} (h : 0 ≤ c) : 0 ≤ qq n c :=
  Rat.mul_nonneg (dv_nonneg n c) (Rat.le_of_lt (Rat.inv_pos.2 (by grind)))

theorem qq_eq {n : Nat} {c : Rat} (h : 0 ≤ c) (hc : c < n) : ((n : Rat) - c) * (c + 1) * qq n c = 1 := by
  have h1 := dv_eq hc
  have h2 := inv_eq h
  have h3 : ((n : Rat) - c) * (c + 1) * qq n c = ((n - c) * dv n c) * ((c + 1) * (c + 1)⁻¹) := by rw [qq]; grind
  rw [h3, h1, h2, Rat.mul_one]

theorem qq_le {n m : Nat} : (n : Rat) * qq n (m : Rat) ≤ 1 := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  by_cases hm : m < n
  · have h1 := qq_eq h0 (Rat.natCast_lt_natCast.2 hm)
    have h2 : (m : Rat) + 1 ≤ n := by rw [← natCast_succ]; exact Rat.natCast_le_natCast.2 hm
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ (n : Rat) - m - 1 by grind)) (qq_nonneg n h0)
    rw [← h1]; grind
  · have h1 : qq n (m : Rat) = 0 := by rw [qq, dv_zero (Rat.natCast_le_natCast.2 (by omega)), Rat.zero_mul]
    rw [h1, Rat.mul_zero]; decide

theorem inv_ge (m : Nat) : 1 - (m : Rat) / 2 ≤ ((m : Rat) + 1)⁻¹ := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have h1 := inv_eq h0
  have h2 : 0 < (m : Rat) + 1 := by grind
  refine Rat.le_of_mul_le_mul_left ?_ h2
  rw [h1]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have : ((0 : Nat) : Rat) = 0 := rfl
    rw [this]; grind
  · have h3 : ((1 : Nat) : Rat) ≤ m := Rat.natCast_le_natCast.2 h
    have h4 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h4] at h3
    have := Rat.mul_nonneg h0 (show 0 ≤ (m : Rat) - 1 by grind)
    grind

theorem qq_ge {n : Nat} (hn : 2 ≤ n) (m : Nat) : 1 - (m : Rat) / 2 ≤ (n : Rat) * qq n (m : Rat) := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  by_cases hm : m < n
  · have hc := Rat.natCast_lt_natCast.2 hm
    have h1 : ((n : Rat) - m) * qq n (m : Rat) = ((m : Rat) + 1)⁻¹ := by
      rw [qq, ← Rat.mul_assoc, dv_eq hc, Rat.one_mul]
    have h2 := Rat.mul_nonneg h0 (qq_nonneg n h0)
    have h3 := inv_ge m
    rw [← h1] at h3; grind
  · have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (qq_nonneg n h0)
    have h2 := two_le_cast (show 2 ≤ m by omega)
    grind

/-- The precise upper bound for small numbers of places. -/
theorem qq_le' {n m : Nat} (h : 2 * m ≤ n) (hn : 0 < n) :
    (n : Rat) * (n * qq n (m : Rat)) ≤ n - (n - 2) * ((m : Rat) / 2 - (m : Rat) * (m - 1) / 6) := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have hc : (m : Rat) < n := Rat.natCast_lt_natCast.2 (by omega)
  have h1 := qq_eq h0 hc
  have h2 : (2 : Rat) * m ≤ n := by
    have := Rat.natCast_le_natCast.2 h
    rw [Rat.natCast_mul] at this; exact this
  -- multiply by the positive number `(n - m) (m + 1)`
  have h3 : 0 < ((n : Rat) - m) * (m + 1) := Rat.mul_pos (by grind) (by grind)
  refine Rat.le_of_mul_le_mul_left ?_ h3
  have h4 : ((n : Rat) - m) * (m + 1) * (n * (n * qq n (m : Rat))) = n * n := by
    have : ((n : Rat) - m) * (m + 1) * (n * (n * qq n (m : Rat))) = n * n * (((n : Rat) - m) * (m + 1) * qq n (m : Rat)) := by grind
    rw [this, h1, Rat.mul_one]
  rw [h4]
  -- the case distinction by the number of places
  have h5 : 0 ≤ (m : Rat) * (((m : Rat) - 1) * (m - 2)) := by
    match m with
    | 0 => rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact Rat.le_refl
    | 1 => rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
    | m + 2 =>
      have h6 : ((m + 2 : Nat) : Rat) = m + 2 := by rw [Rat.natCast_add]; rfl
      have h7 : (0 : Rat) ≤ m := Rat.natCast_nonneg
      rw [h6]; exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))
  -- `m (m - 1) (m - 2) (n - m) (n - 2) / 6 + m (n - 2 m)` is the difference
  by_cases h2n : 2 ≤ n
  · have h8 := two_le_cast h2n
    have h9 := Rat.mul_nonneg (Rat.mul_nonneg h5 (show 0 ≤ (n : Rat) - m by grind)) (show 0 ≤ (n : Rat) - 2 by grind)
    have h10 := Rat.mul_nonneg h0 (show 0 ≤ (n : Rat) - 2 * m by grind)
    grind
  · have hm0 : m = 0 := by omega
    have hn1 : n = 1 := by omega
    subst hm0; subst hn1
    rw [show ((0 : Nat) : Rat) = 0 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]; grind

section
variable {n : Nat}

/-- The weight of a word. -/
noncomputable def om (n : Nat) (u : List Nat) : Rat := eta n u * wt u

theorem om_cons (x : Nat) (u : List Nat) : om n (x :: u) = om n u * qq n (co x u) := by rw [om, om, eta, wt, qq]; grind

theorem om_nonneg (n : Nat) (u : List Nat) : 0 ≤ om n u := Rat.mul_nonneg (eta_nonneg n u) (Rat.le_of_lt (wt_pos u))

theorem om_sym (n : Nat) : Sym (om n) := by
  intro u v h
  induction h with
  | nil => rfl
  | cons a h ih => rw [om_cons, om_cons, ih, co_perm a _ _ h]
  | swap a b l =>
    rw [om_cons, om_cons, om_cons, om_cons, co, co]
    by_cases hab : a = b
    · subst hab; rfl
    · rw [ind_false hab, ind_false fun e => hab e.symm, Rat.zero_add, Rat.zero_add]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

theorem hh_zero (n : Nat) : hh n 0 = 1 := by rw [hh, sw, eta, wt, Rat.mul_one]

theorem hh_nonneg (n k : Nat) : 0 ≤ hh n k := sw_nonneg fun u _ => om_nonneg n u

theorem hh_succ (n k : Nat) : hh n (k + 1) = sw (List.range n) k fun u => om n u * sl (List.range n) fun x => qq n (co x u) := by
  rw [hh, sw, ← sw_sl]
  refine sw_congr fun u _ => ?_
  rw [← sl_mul]; exact sl_congr fun x _ => om_cons x u

theorem hh_mul (n k : Nat) : (n : Rat) * hh n (k + 1) = sw (List.range n) k fun u => om n u * sl (List.range n) fun x => n * qq n (co x u) := by
  rw [hh_succ, ← sw_mul]
  refine sw_congr fun u _ => ?_
  rw [sl_mul]; grind

theorem hh_anti (hn : 0 < n) (k : Nat) : hh n (k + 1) ≤ hh n k := by
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  refine Rat.le_of_mul_le_mul_left ?_ hn0
  rw [hh_mul, hh, ← sw_mul]
  refine sw_mono fun u _ => ?_
  have h1 : (sl (List.range n) fun x => (n : Rat) * qq n (co x u)) ≤ sl (List.range n) fun _ => 1 := sl_mono fun x _ => by
    rw [co_count]; exact qq_le
  rw [sl_const, List.length_range, Rat.mul_one] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (om_nonneg n u)
  rw [om] at h2 ⊢; grind

/-- The sum of `1 - c / 2`. -/
theorem sum_half {k : Nat} {u : List Nat} (hu : IsWord (List.range n) k u) : (sl (List.range n) fun x => 1 - co x u / 2) = n - (k : Rat) / 2 := by
  rw [sl_congr (g := fun x => 1 + (-1 / 2) * co x u) fun x _ => by grind, sl_add, sl_mul, sl_const, List.length_range,
    sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1]
  grind

theorem hh_ge (hn : 2 ≤ n) (k : Nat) : ((n : Rat) - (k : Rat) / 2) * hh n k ≤ n * hh n (k + 1) := by
  rw [hh_mul, hh, ← sw_mul]
  refine sw_mono fun u hu => ?_
  have h1 : (sl (List.range n) fun x => 1 - co x u / 2) ≤ sl (List.range n) fun x => (n : Rat) * qq n (co x u) := sl_mono fun x _ => by
    rw [co_count]; exact qq_ge hn _
  rw [sum_half hu] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (om_nonneg n u)
  rw [om] at h2 ⊢; grind

/-- The sum of the weights times the numbers of pairs of places with the same letter. -/
noncomputable def zz (n k : Nat) : Rat := sw (List.range n) k fun u => xx n u * om n u

theorem hh_le (hn : 0 < n) {k : Nat} (hk : 2 * k ≤ n) :
    (n : Rat) * (n * hh n (k + 1)) ≤ n * (n * hh n k) - (n - 2) * ((k : Rat) / 2 * hh n k - zz n k / 6) := by
  have h1 : ∀ u, IsWord (List.range n) k u → n * (om n u * sl (List.range n) fun x => (n : Rat) * qq n (co x u)) ≤
      (n * n - (n - 2) * ((k : Rat) / 2)) * om n u + (n - 2) / 6 * (xx n u * om n u) := by
    intro u hu
    have h2 : (sl (List.range n) fun x => (n : Rat) * (n * qq n (co x u))) ≤
        sl (List.range n) fun x => ((n : Rat) + (-(n - 2) / 2) * co x u) + (n - 2) / 6 * (co x u * (co x u - 1)) := sl_mono fun x _ => by
      have h3 := co_le x u
      rw [hu.1, co_count] at h3
      have h4 := Rat.natCast_le_natCast.1 h3
      rw [co_count]
      refine Rat.le_trans (qq_le' (m := u.count x) (by omega) hn) ?_
      grind
    rw [sl_add, sl_add, sl_mul, sl_mul, sl_mul, sl_mul, sl_const, List.length_range, sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1,
      show (sl (List.range n) fun x => co x u * (co x u - 1)) = xx n u from rfl] at h2
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 (om_nonneg n u)
    rw [sl_mul]; grind
  rw [hh_mul, ← sw_mul]
  refine Rat.le_trans (sw_mono h1) ?_
  rw [sw_add, sw_mul, sw_mul, ← zz]
  have : (sw (List.range n) k fun u => om n u) = hh n k := rfl
  rw [this]; grind

theorem zz_small (n : Nat) {k : Nat} (hk : k < 2) : zz n k = 0 := by
  have h := yy_small n hk
  rw [zz, ← sw_zero (List.range n) k]
  refine sw_congr fun u hu => ?_
  have h0 : xx n u = 0 := by
    rw [xx, ← sl_zero (List.range n)]
    refine sl_congr fun b _ => ?_
    have h1 := co_le b u
    rw [hu.1] at h1
    have h2 : (k : Rat) ≤ (1 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h3 : ((1 : Nat) : Rat) = 1 := rfl
    rcases co_int b u with h | h
    · rw [h, Rat.zero_mul]
    · have : co b u = 1 := by grind
      rw [this]; grind
  rw [h0, Rat.zero_mul]

theorem zz_le (hn : 0 < n) (m : Nat) : n * zz n (m + 2) ≤ (m + 2 : Nat) * ((m + 1 : Nat) * hh n m) := by
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h1 : zz n (m + 2) = (m + 2 : Nat) * ((m + 1 : Nat) * sl (List.range n) fun b => sw (List.range n) m fun u => om n (b :: b :: u)) := by
    rw [← sl_mul, ← sl_mul, sl_congr fun b hb => (sw_count_two List.nodup_range hb m (om n) (om_sym n)).symm, ← sw_sl, zz]
    exact sw_congr fun u _ => (sl_mul_right _ _ _).symm
  have h2 : n * (sl (List.range n) fun b => sw (List.range n) m fun u => om n (b :: b :: u)) ≤ hh n m := by
    refine Rat.le_of_mul_le_mul_left ?_ hn0
    rw [← sl_mul, ← sl_mul]
    refine Rat.le_trans (sl_mono (g := fun _ => hh n m) fun b _ => ?_) (by rw [sl_const, List.length_range]; exact Rat.le_refl)
    rw [← sw_mul, ← sw_mul, hh]
    refine sw_mono fun u _ => ?_
    have h3 : (n : Rat) * qq n (co b u) ≤ 1 := by rw [co_count]; exact qq_le
    have h4 : (n : Rat) * qq n (co b (b :: u)) ≤ 1 := by rw [co_count]; exact qq_le
    have h5 := Rat.mul_nonneg (Rat.le_of_lt hn0) (qq_nonneg n (co_nonneg b u))
    have h6 := Rat.mul_nonneg h5 (show 0 ≤ 1 - (n : Rat) * qq n (co b (b :: u)) by grind)
    have h7 := Rat.mul_nonneg (om_nonneg n u) (show 0 ≤ 1 - (n : Rat) * qq n (co b u) * (n * qq n (co b (b :: u))) by grind)
    rw [om_cons, om_cons]
    show _ ≤ om n u
    grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  rw [h1]; grind

/-! ### The sums of the weights `wt` -/

theorem gg_zero (n : Nat) : gg n 0 = 1 := rfl

theorem gg_nonneg (n m : Nat) : 0 ≤ gg n m := sw_nonneg fun u _ => Rat.le_of_lt (wt_pos u)

theorem gg_ge (m : Nat) : ((n : Rat) - (m : Rat) / 2) * gg n m ≤ gg n (m + 1) := by
  rw [gg, gg, sw, ← sw_sl, ← sw_mul]
  refine sw_mono fun u hu => ?_
  have h1 : (sl (List.range n) fun x => 1 - co x u / 2) ≤ sl (List.range n) fun x => (co x u + 1)⁻¹ := sl_mono fun x _ => by
    rw [co_count]; exact inv_ge _
  rw [sum_half hu] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (wt_pos u))
  rw [← sl_mul] at h2
  rw [Rat.mul_comm]; exact h2

theorem eta_ge (hn : 0 < n) : ∀ {u : List Nat}, u.length ≤ n → 1 ≤ (n : Rat) ^ u.length * eta n u
  | [], _ => by rw [List.length_nil, Rat.pow_zero, eta, Rat.mul_one]; exact Rat.le_refl
  | x :: u, h => by
    have h' : u.length + 1 ≤ n := h
    have ih := eta_ge hn (u := u) (by omega)
    have h1 := co_le x u
    have h2 : (u.length : Rat) < n := Rat.natCast_lt_natCast.2 (by omega)
    have h3 := dv_eq (n := n) (c := co x u) (by grind)
    have h4 := Rat.mul_nonneg (co_nonneg x u) (dv_nonneg n (co x u))
    have h5 : 1 ≤ (n : Rat) * dv n (co x u) := by rw [← h3]; grind
    have h6 := Rat.mul_nonneg (show 0 ≤ (n : Rat) ^ u.length * eta n u - 1 by grind) (show 0 ≤ (n : Rat) * dv n (co x u) - 1 by grind)
    rw [List.length_cons, Rat.pow_succ, eta]; grind

theorem gg_le (hn : 0 < n) {m : Nat} (hm : m ≤ n) : gg n m ≤ (n : Rat) ^ m * hh n m := by
  rw [gg, hh, ← sw_mul]
  refine sw_mono fun u hu => ?_
  have h1 := eta_ge hn (u := u) (by rw [hu.1]; exact hm)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (wt_pos u))
  rw [hu.1, Rat.one_mul] at h2
  rw [← Rat.mul_assoc]; exact h2

end

/-! ### Sums over the number of missing pairs -/

/-- The sum of `f k` for `k < K`. -/
def su : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | K + 1, f => su K f + f K

theorem su_mono {f g : Nat → Rat} : ∀ {K : Nat}, (∀ k, k < K → f k ≤ g k) → su K f ≤ su K g
  | 0, _ => Rat.le_refl
  | K + 1, h => by
    have h1 := su_mono (K := K) fun k hk => h k (by omega)
    have h2 := h K (by omega)
    rw [su, su]; grind

theorem su_add (f g : Nat → Rat) : ∀ K, su K (fun k => f k + g k) = su K f + su K g
  | 0 => (Rat.add_zero 0).symm
  | K + 1 => by rw [su, su, su, su_add f g K]; grind

theorem su_mul (c : Rat) (f : Nat → Rat) : ∀ K, su K (fun k => c * f k) = c * su K f
  | 0 => (Rat.mul_zero c).symm
  | K + 1 => by rw [su, su, su_mul c f K]; grind

theorem su_zero : ∀ K, su K (fun _ => 0) = 0
  | 0 => rfl
  | K + 1 => by rw [su, su_zero K, Rat.add_zero]

theorem su_nonneg {f : Nat → Rat} {K : Nat} (h : ∀ k, k < K → 0 ≤ f k) : 0 ≤ su K f := by
  rw [← su_zero K]; exact su_mono h

theorem su_const (c : Rat) : ∀ K : Nat, su K (fun _ => c) = K * c
  | 0 => by rw [su]; exact (Rat.zero_mul c).symm
  | K + 1 => by rw [su, su_const c K, natCast_succ]; grind

theorem su_tele (a : Nat → Rat) : ∀ K, su K (fun k => a k - a (k + 1)) = a 0 - a K
  | 0 => by rw [su]; grind
  | K + 1 => by rw [su, su_tele a K]; grind

/-- Summation by parts. -/
theorem su_abel (a : Nat → Rat) : ∀ K : Nat, su K (fun k => (k : Rat) * (a k - a (k + 1))) + K * a K = su K fun k => a (k + 1)
  | 0 => by rw [su, su, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | K + 1 => by rw [su, su, ← su_abel a K, natCast_succ]; grind

theorem su_split (f : Nat → Rat) (K : Nat) : ∀ J, su (K + J) f = su K f + su J fun j => f (K + j)
  | 0 => by rw [su, Rat.add_zero]; rfl
  | J + 1 => by rw [← Nat.add_assoc, su, su, su_split f K J]; grind

section
variable {n : Nat}

theorem hh_mono (hn : 0 < n) {k m : Nat} (h : k ≤ m) : hh n m ≤ hh n k := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans (hh_anti hn _) ih

theorem hh_one (hn : 0 < n) (k : Nat) : hh n k ≤ 1 := by rw [← hh_zero n]; exact hh_mono hn (Nat.zero_le k)

theorem half_cast {k : Nat} (h : 2 * k ≤ n) : (2 : Rat) * k ≤ n := by
  have := Rat.natCast_le_natCast.2 h
  rw [Rat.natCast_mul] at this; exact this

/-- Neighbouring terms differ by a bounded factor. -/
theorem hh_near (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : 3 * hh n k ≤ 4 * hh n (k + 1) := by
  have h1 := hh_ge hn k
  have h2 := half_cast hk
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  refine Rat.le_of_mul_le_mul_left ?_ hn0
  have h3 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 2 * k by grind) (hh_nonneg n k)
  grind

theorem zz_small_part (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : n * zz n k ≤ 2 * ((k : Rat) * (k * hh n k)) := by
  match k with
  | 0 => rw [zz_small n (by omega), show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | 1 =>
    rw [zz_small n (by omega), show ((1 : Nat) : Rat) = 1 from rfl]
    have := hh_nonneg n 1; grind
  | m + 2 =>
    have h1 := zz_le (show 0 < n by omega) m
    have h2 := hh_near hn (k := m) (by omega)
    have h3 := hh_near hn (k := m + 1) (by omega)
    have h4 : hh n m ≤ 2 * hh n (m + 2) := by
      have := hh_nonneg n (m + 2)
      have h5 : hh n (m + 1 + 1) = hh n (m + 2) := rfl
      rw [h5] at h3; grind
    have h5 : (0 : Rat) ≤ (m + 2 : Nat) := Rat.natCast_nonneg
    have h6 : ((m + 1 : Nat) : Rat) ≤ (m + 2 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h6 (hh_nonneg n m)) h5
    have h8 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h4 h5) h5
    refine Rat.le_trans h1 (Rat.le_trans h7 (Rat.le_trans h8 ?_))
    grind

/-- The decrease of the sequence, precisely. -/
theorem decrease (hn : 6 ≤ n) {k : Nat} (hk : 2 * k ≤ n) :
    (k : Rat) * hh n k ≤ (2 * n + 6) * (hh n k - hh n (k + 1)) + 2 / (3 * n) * (k * (k * hh n k)) := by
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn6 : (6 : Rat) ≤ n := by have := Rat.natCast_le_natCast.2 hn; exact this
  have h1 := hh_le (show 0 < n by omega) hk
  have h2 := zz_small_part (show 2 ≤ n by omega) hk
  have h3 := hh_anti (show 0 < n by omega) k
  have h4 : (n : Rat) * (2 / (3 * n)) = 2 / 3 := by
    have := Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt hn0)
    grind
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize zz n k = z at *
  generalize (2 / (3 * n) : Rat) = c at *
  have hp : (0 : Rat) < n * (n - 2) := Rat.mul_pos hn0 (by grind)
  refine Rat.le_of_mul_le_mul_left ?_ hp
  have h5 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n : Rat) - 2 by grind)
  have h6 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hn0)
  -- `n ^ 2 ≤ (n + 3) (n - 2)`
  have h7 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn0) (show 0 ≤ (n : Rat) - 6 by grind)) (show 0 ≤ a - b by grind)
  have h8 : (n : Rat) * (n - 2) * (c * (k * (k * a))) = (n - 2) * (n * c) * (k * (k * a)) := by grind
  rw [Rat.mul_add, h8, h4]
  grind

/-- The decrease of the sequence, roughly. -/
theorem decrease_rough (hn : 24 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : (k : Rat) * hh n k ≤ 4 * n * (hh n k - hh n (k + 1)) := by
  have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn24 : (24 : Rat) ≤ n := by have := Rat.natCast_le_natCast.2 hn; exact this
  have h1 := decrease (show 6 ≤ n by omega) hk
  have h2 := half_cast hk
  have h3 := hh_anti (show 0 < n by omega) k
  have h5 : 2 / (3 * (n : Rat)) * n = 2 / 3 := by
    have := Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt hn0)
    grind
  have h6 : (0 : Rat) ≤ 2 / (3 * n) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.2 (by grind)))
  have hk0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have h7 := Rat.mul_nonneg (Rat.mul_nonneg h6 (Rat.mul_nonneg hk0 (hh_nonneg n k))) (show 0 ≤ (n : Rat) - 2 * k by grind)
  have h8 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 24 by grind) (show 0 ≤ hh n k - hh n (k + 1) by grind)
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize (2 / (3 * n) : Rat) = c at *
  -- `c k² a ≤ c n k a / 2 = k a / 3`
  have h9 : c * (k * (k * a)) * 2 ≤ 2 / 3 * (k * a) := by
    have h10 : 2 / 3 * (k * a) - c * (k * (k * a)) * 2 = c * (k * a) * (n - 2 * k) := by
      rw [← h5]; clear h1 h2 h3 h5 h6 h7 h8; grind
    rw [← h10] at h7; grind
  grind

/-- The moments of the sequence. -/
noncomputable def s0 (n K : Nat) : Rat := su K (hh n)
noncomputable def s1 (n K : Nat) : Rat := su K fun k => k * hh n k
noncomputable def s2 (n K : Nat) : Rat := su K fun k => k * (k * hh n k)

theorem s1_rough (hn : 24 ≤ n) {K : Nat} (hK : ∀ k, k < K → 2 * k ≤ n) : s1 n K ≤ 4 * n := by
  have h1 : s1 n K ≤ su K fun k => 4 * n * (hh n k - hh n (k + 1)) := su_mono fun k hk => decrease_rough hn (hK k hk)
  rw [su_mul, su_tele, hh_zero] at h1
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (hh_nonneg n K)
  grind

theorem s0_rough (hn : 24 ≤ n) {K r : Nat} (hK : ∀ k, k < K → 2 * k ≤ n) (hr : r * r ≤ n) : (r : Rat) * s0 n K ≤ 5 * n := by
  have h1 : ∀ k, k < K → (r : Rat) * hh n k ≤ k * hh n k + if k < r then (r : Rat) else 0 := by
    intro k _
    have h2 := hh_nonneg n k
    have h3 := hh_one (show 0 < n by omega) k
    have h4 : (0 : Rat) ≤ r := Rat.natCast_nonneg
    have h5 : (0 : Rat) ≤ k := Rat.natCast_nonneg
    by_cases h : k < r
    · have h6 := Rat.mul_nonneg h4 (show 0 ≤ 1 - hh n k by grind)
      have h7 := Rat.mul_nonneg h5 h2
      simp only [h, ite_true]; grind
    · have h6 := Rat.mul_nonneg (show 0 ≤ (k : Rat) - r by have := Rat.natCast_le_natCast.2 (Nat.not_lt.1 h); grind) h2
      simp only [h, ite_false]; grind
  have h2 : ∀ J, su J (fun k => if k < r then (r : Rat) else 0) ≤ (min J r : Nat) * r := by
    intro J
    induction J with
    | zero => rw [su, Nat.zero_min]; rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact Rat.le_refl
    | succ J ih =>
      rw [su]
      by_cases h : J < r
      · rw [Nat.min_eq_left (Nat.le_of_lt h)] at ih
        rw [Nat.min_eq_left h, natCast_succ]
        simp only [h, ite_true]; grind
      · rw [Nat.min_eq_right (Nat.not_lt.1 h)] at ih
        rw [Nat.min_eq_right (by omega)]
        simp only [h, ite_false]; grind
  have h3 := su_mono h1
  rw [su_mul, su_add] at h3
  have h4 := h2 K
  have h5 : ((min K r : Nat) : Rat) * r ≤ n := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.mul_le_mul_right r (Nat.min_le_right K r)) hr)
  have h6 := s1_rough hn hK
  rw [s1] at h6
  rw [s0]; grind

theorem s2_le (hn : 24 ≤ n) {K : Nat} (hK : ∀ k, k < K → 2 * k ≤ n) : s2 n K ≤ 4 * n * s0 n K := by
  have h1 : s2 n K ≤ su K fun k => 4 * n * (k * (hh n k - hh n (k + 1))) := su_mono fun k hk => by
    have := Rat.mul_le_mul_of_nonneg_left (decrease_rough hn (hK k hk)) (Rat.natCast_nonneg (a := k))
    grind
  have h2 := su_abel (hh n) K
  have h3 : su K (fun k => hh n (k + 1)) ≤ s0 n K := su_mono fun k _ => hh_anti (by omega) k
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (hh_nonneg n K)
  rw [su_mul] at h1
  have h5 := Rat.mul_le_mul_of_nonneg_left (show su K (fun k => (k : Rat) * (hh n k - hh n (k + 1))) ≤ s0 n K by grind)
    (show (0 : Rat) ≤ 4 * n by have := Rat.natCast_nonneg (a := n); grind)
  exact Rat.le_trans h1 h5

theorem s1_le (hn : 24 ≤ n) {K : Nat} (hK : ∀ k, k < K → 2 * k ≤ n) : s1 n K ≤ 2 * n + 6 + 2 / (3 * n) * s2 n K := by
  have h1 := su_mono fun k hk => decrease (show 6 ≤ n by omega) (hK k hk)
  rw [su_add, su_mul, su_mul, su_tele, hh_zero] at h1
  have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ 2 * n + 6 by have := Rat.natCast_nonneg (a := n); grind) (hh_nonneg n K)
  rw [s1, s2]; grind

/-! ### The tail -/

theorem pow_small : ∀ j : Nat, (15 / 16 : Rat) ^ j * (15 + j) ≤ 15
  | 0 => by rw [Rat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | j + 1 => by
    have ih := pow_small j
    have h1 : (0 : Rat) ≤ (15 / 16 : Rat) ^ j := Rat.pow_nonneg (by grind)
    have h2 := Rat.mul_nonneg h1 (Rat.natCast_nonneg (a := j))
    rw [Rat.pow_succ, natCast_succ]; grind

theorem hh_exp (hn : 24 ≤ n) {a : Nat} (ha : n ≤ 4 * a) : ∀ j, 2 * (a + j) ≤ n + 2 → hh n (a + j) ≤ (15 / 16 : Rat) ^ j
  | 0, _ => by rw [Rat.pow_zero]; exact hh_one (by omega) _
  | j + 1, hj => by
    have ih := hh_exp hn ha j (by omega)
    have h1 := decrease_rough hn (k := a + j) (by omega)
    have hn0 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
    have h2 : (n : Rat) ≤ 4 * (a + j : Nat) := by
      have := Rat.natCast_le_natCast.2 (show n ≤ 4 * (a + j) by omega)
      rw [Rat.natCast_mul] at this; exact this
    have h3 := Rat.mul_nonneg (show 0 ≤ 4 * ((a + j : Nat) : Rat) - n by grind) (hh_nonneg n (a + j))
    have h4 : (n : Rat) * hh n (a + j + 1) ≤ n * (15 / 16 * hh n (a + j)) := by grind
    have h5 := Rat.le_of_mul_le_mul_left h4 hn0
    rw [Rat.pow_succ, ← Nat.add_assoc]
    refine Rat.le_trans h5 ?_
    grind

theorem pow_five (a : Rat) : ∀ j : Nat, a ^ (5 * j) = (a ^ j) ^ 5
  | 0 => by
    have h : ∀ m : Nat, (1 : Rat) ^ m = 1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [Nat.mul_zero, Rat.pow_zero, h]
  | j + 1 => by
    have h1 : a ^ (5 * (j + 1)) = a ^ (5 * j) * a ^ 5 := by
      rw [show 5 * (j + 1) = 5 * j + 5 by omega]; simp only [Rat.pow_succ, Rat.pow_zero]; grind
    rw [h1, pow_five a j, mul_pow, ← Rat.pow_succ]

theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : ∀ m : Nat, a ^ m ≤ b ^ m
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | m + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow_mono ha h m) ha) (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans ha h)))

/-- The term in the middle is small. -/
theorem hh_middle (hn : 40 ≤ n) {K : Nat} (hK : K = n / 2) : (n : Rat) ^ 5 * hh n K ≤ 300 ^ 5 := by
  let M := n / 20
  have hM : 20 * M ≤ n ∧ n < 20 * M + 20 := by constructor <;> (simp only [M]; omega)
  have hM2 : 2 ≤ M := by omega
  have h1 := hh_exp (n := n) (by omega) (a := 5 * M + 5) (by omega) (5 * (M - 1)) (by omega)
  have h2 : hh n K ≤ hh n (5 * M + 5 + 5 * (M - 1)) := hh_mono (by omega) (by omega)
  have h3 := pow_small (M - 1)
  have h4 : ((M - 1 : Nat) : Rat) + 1 = M := by rw [← natCast_succ]; congr 1; omega
  have h5 : (n : Rat) ≤ 20 * M + 20 := by
    have := Rat.natCast_le_natCast.2 (Nat.le_of_lt hM.2)
    rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this
  have hq : (0 : Rat) ≤ (15 / 16 : Rat) ^ (M - 1) := Rat.pow_nonneg (by grind)
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 hq
  have h9 : (15 / 16 : Rat) ^ (M - 1) * (14 + M) ≤ 15 := by rw [← h4]; grind
  have h7 : (n : Rat) * (15 / 16 : Rat) ^ (M - 1) ≤ 300 := by grind
  have h8 := pow_mono (Rat.mul_nonneg hn0 hq) h7 5
  rw [← mul_pow, ← pow_five] at h8
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h2 h1) (Rat.pow_nonneg hn0)) h8

end

/-! ### Bounds for one number of missing pairs -/

section
variable {n : Nat}

theorem big_pos (n : Nat) : (0 : Rat) < (fac n : Rat) ^ n := Rat.pow_pos (Rat.natCast_pos.2 (fac_pos n))

theorem nat_sq (k : Nat) : (k : Rat) ≤ k * k := by
  rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 (Nat.le_mul_self k)

theorem inv_mul (hn : 0 < n) (c : Rat) : (n : Rat) * (c / n) = c := by
  have := Rat.mul_inv_cancel (n : Rat) (Rat.ne_of_gt (Rat.natCast_pos.2 hn))
  rw [Rat.div_def]; grind

/-- The upper bound for small numbers of missing pairs. -/
theorem T_upper (hn : 0 < n) {K k : Nat} (hK : K + k = n * n) (hk : 2 * k < n) :
    T n K ≤ (fac n : Rat) ^ n * (k * hh n k + hh n k + 4 / n * (k * (k * hh n k))) := by
  have h1 := T_le_tree hK (by omega)
  have h2 := half_cast (show 2 * k ≤ n by omega)
  have h3 : (0 : Rat) < n - k := by
    have := Rat.natCast_lt_natCast.2 (show k < n by omega); grind
  have h4 := nat_sq k
  have h5 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have h6 := hh_nonneg n k
  have h7 := inv_mul hn 4
  have hB := Rat.le_of_lt (big_pos n)
  rw [natCast_succ] at h1
  generalize hh n k = a at *
  generalize (fac n : Rat) ^ n = B at *
  generalize (4 / n : Rat) = c at *
  have hc : 0 ≤ c := by
    refine Rat.le_of_mul_le_mul_left ?_ (Rat.natCast_pos.2 hn)
    rw [h7]; grind
  refine Rat.le_of_mul_le_mul_left (Rat.le_trans h1 ?_) h3
  have h8 : 0 ≤ ((n : Rat) - k) * (k * a + a + c * (k * (k * a))) - (k + 1) * (n * a) := by
    -- the difference is `4 k² - c k³ - k² - k` times `a`
    have e1 : ((n : Rat) - k) * (k * a + a + c * (k * (k * a))) - (k + 1) * (n * a) =
        (n * c) * (k * (k * a)) - c * (k * (k * (k * a))) - k * (k * a) - k * a := by clear h7; grind
    rw [e1, h7]
    have h9 := Rat.mul_nonneg (Rat.mul_nonneg hc (Rat.mul_nonneg h5 (Rat.mul_nonneg h5 h6))) (show 0 ≤ (n : Rat) - 2 * k by grind)
    have e2 : c * (k * (k * a)) * ((n : Rat) - 2 * k) = (n * c) * (k * (k * a)) - 2 * (c * (k * (k * (k * a)))) := by clear h7; grind
    rw [e2, h7] at h9
    have h10 := Rat.mul_nonneg (show 0 ≤ (k : Rat) * k - k by grind) h6
    grind
  have h9 := Rat.mul_nonneg hB h8
  grind

/-- The weights `wt`, scaled. -/
noncomputable def gn (n m : Nat) : Rat := gg n m * ((n : Rat) ^ m)⁻¹

theorem pow_pos' (hn : 0 < n) (m : Nat) : (0 : Rat) < (n : Rat) ^ m := Rat.pow_pos (Rat.natCast_pos.2 hn)

theorem gn_eq (hn : 0 < n) (m : Nat) : gg n m = (n : Rat) ^ m * gn n m := by
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (pow_pos' hn m))
  rw [gn]; grind

theorem gn_le (hn : 0 < n) {m : Nat} (hm : m ≤ n) : gn n m ≤ hh n m :=
  Rat.le_of_mul_le_mul_left (by rw [← gn_eq hn]; exact gg_le hn hm) (pow_pos' hn m)

theorem gn_ge (hn : 0 < n) (m : Nat) : ((n : Rat) - (m : Rat) / 2) * gn n m ≤ n * gn n (m + 1) := by
  have h := gg_ge (n := n) m
  rw [gn_eq hn m, gn_eq hn (m + 1), Rat.pow_succ] at h
  refine Rat.le_of_mul_le_mul_left ?_ (pow_pos' hn m)
  grind

theorem gn_zero (n : Nat) : gn n 0 = 1 := by
  rw [gn, gg_zero, Rat.pow_zero, Rat.one_mul]
  have := Rat.mul_inv_cancel (1 : Rat) (by decide)
  rwa [Rat.one_mul] at this

/-- Lists with a repeated arc contribute little. -/
theorem Q_bound (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : Q n k ≤ 2 * (k * (k * (fac k * ((n : Rat) ^ k * hh n k)))) := by
  have h0 : ∀ m : Nat, (0 : Rat) ≤ m := fun m => Rat.natCast_nonneg
  have hr : 0 ≤ (k : Rat) * (k * (fac k * ((n : Rat) ^ k * hh n k))) :=
    Rat.mul_nonneg (h0 _) (Rat.mul_nonneg (h0 _) (Rat.mul_nonneg (h0 _) (Rat.mul_nonneg (Rat.pow_nonneg (h0 _)) (hh_nonneg _ _))))
  match k with
  | 0 => rw [Q_small n (by omega)]; grind
  | 1 => rw [Q_small n (by omega)]; grind
  | m + 2 =>
    have hn0 : 0 < n := by omega
    have h1 := Q_le n m
    have h2 := gg_le hn0 (m := m + 1) (by omega)
    have h3 := hh_near hn (k := m + 1) (by omega)
    have hp : (0 : Rat) ≤ (n : Rat) ^ (m + 1) := Rat.pow_nonneg (h0 _)
    -- the weights `yy`
    have h4 : 8 * (n * yy n (m + 1)) ≤ 6 * ((m + 2 : Nat) * ((n : Rat) ^ (m + 2) * hh n (m + 2))) := by
      match m with
      | 0 =>
        rw [yy_small n (by omega), Rat.mul_zero, Rat.mul_zero]
        exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (h0 _) (Rat.mul_nonneg (Rat.pow_nonneg (h0 _)) (hh_nonneg _ _)))
      | j + 1 =>
        have h5 := yy_le n j
        have h6 := gg_le hn0 (m := j) (by omega)
        have h7 := hh_near hn (k := j) (by omega)
        have h8 := hh_near hn (k := j + 1) (by omega)
        have h9 := hh_near hn (k := j + 1 + 1) (by omega)
        have h10 : hh n j ≤ 3 * hh n (j + 3) := by
          have e : hh n (j + 1 + 1 + 1) = hh n (j + 3) := rfl
          rw [e] at h9; have := hh_nonneg n (j + 3); grind
        have h11 := half_cast hk
        have hq : (0 : Rat) ≤ (n : Rat) ^ j := Rat.pow_nonneg (h0 _)
        have h12 : gg n j ≤ 3 * ((n : Rat) ^ j * hh n (j + 3)) :=
          Rat.le_trans h6 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h10 hq) (by grind))
        have h13 : ((j + 2 : Nat) : Rat) * (j + 1 : Nat) ≤ (j + 3 : Nat) * (j + 3 : Nat) := by
          rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega))
        have hx : 0 ≤ (n : Rat) ^ j * hh n (j + 3) := Rat.mul_nonneg hq (hh_nonneg _ _)
        have h14 : 2 * yy n (j + 2) ≤ (j + 3 : Nat) * (j + 3 : Nat) * (n * (3 * ((n : Rat) ^ j * hh n (j + 3)))) := by
          refine Rat.le_trans h5 ?_
          rw [← Rat.mul_assoc]
          have h15 := Rat.mul_le_mul_of_nonneg_left h12 (h0 n)
          have h16 := Rat.mul_nonneg (h0 (j + 3)) (h0 (j + 3))
          have h17 : 0 ≤ (n : Rat) * gg n j := Rat.mul_nonneg (h0 _) (gg_nonneg _ _)
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h13 h17) (Rat.mul_le_mul_of_nonneg_left h15 h16)
        have e3 : (n : Rat) ^ (j + 1 + 2) = (n : Rat) ^ j * n * n * n := by
          rw [show j + 1 + 2 = j + 1 + 1 + 1 from rfl, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]
        have e4 : yy n (j + 1 + 1) = yy n (j + 2) := rfl
        have e5 : hh n (j + 1 + 2) = hh n (j + 3) := rfl
        have e6 : ((j + 1 + 2 : Nat) : Rat) = (j + 3 : Nat) := rfl
        rw [e3, e4, e5, e6]; rw [e6] at h11
        have hl := h0 (j + 3)
        generalize yy n (j + 2) = y at *
        generalize ((j + 3 : Nat) : Rat) = l at *
        generalize hh n (j + 3) = a at *
        generalize (n : Rat) ^ j = p at *
        have h18 := Rat.mul_le_mul_of_nonneg_left h14 (h0 n)
        have h19 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hl (Rat.mul_nonneg (h0 n) (h0 n))) hx) (show 0 ≤ (n : Rat) - 2 * l by grind)
        grind
    have h5 : (n : Rat) * gg n (m + 1) ≤ 2 * ((n : Rat) ^ (m + 2) * hh n (m + 2)) := by
      have e : (n : Rat) ^ (m + 2) = (n : Rat) ^ (m + 1) * n := Rat.pow_succ _ _
      have h6 : hh n (m + 1) ≤ 2 * hh n (m + 2) := by
        have e' : hh n (m + 1 + 1) = hh n (m + 2) := rfl
        rw [e'] at h3; have := hh_nonneg n (m + 2); grind
      have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left h6 hp)) (h0 n)
      rw [e]; grind
    have hm : ((m + 1 : Nat) : Rat) ≤ (m + 2 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have hm2 : (2 : Rat) ≤ (m + 2 : Nat) := two_le_cast (by omega)
    generalize ((m + 2 : Nat) : Rat) = l at *
    have hx : 0 ≤ (n : Rat) ^ (m + 2) * hh n (m + 2) := Rat.mul_nonneg (Rat.pow_nonneg (h0 _)) (hh_nonneg _ _)
    generalize (n : Rat) ^ (m + 2) * hh n (m + 2) = x at *
    have hf : (0 : Rat) ≤ fac (m + 2) := h0 _
    generalize (fac (m + 2) : Rat) = f at *
    have h6 : (n : Rat) * (yy n (m + 1) / 2 + gg n (m + 1)) ≤ 2 * (l * x) := by
      have h7 := Rat.mul_nonneg (show 0 ≤ l - 2 by grind) hx
      grind
    have h7 : 0 ≤ l * x := Rat.mul_nonneg (by grind) hx
    have h8 : ((m + 1 : Nat) : Rat) * (f * (n * (yy n (m + 1) / 2 + gg n (m + 1)))) ≤ l * (f * (2 * (l * x))) := by
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h6 hf) (h0 _)) ?_
      exact Rat.mul_le_mul_of_nonneg_right hm (Rat.mul_nonneg hf (by grind))
    have h9 := Rat.le_trans h1 h8
    have h10 := Rat.mul_nonneg (show 0 ≤ l by grind) (Rat.mul_nonneg hf h7)
    grind

/-- The lower bound for small numbers of missing pairs. -/
theorem T_lower (hn : 2 ≤ n) {K k : Nat} (hK : K + k = n * n) (hk : 2 * k < n) :
    (fac n : Rat) ^ n * ((k + 1 : Nat) * gn n (k + 1) - 6 / n * (k * (k * hh n k))) ≤ T n K := by
  have hn0 : 0 < n := by omega
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn0
  have h1 := T_ge hK hk
  have h2 := Q_bound hn (show 2 * k ≤ n by omega)
  have h3 := half_cast (show 2 * k ≤ n by omega)
  have h4 : gn n (k + 1) ≤ hh n k := Rat.le_trans (gn_le hn0 (by omega)) (hh_anti hn0 k)
  have h5 : 0 ≤ gn n (k + 1) := Rat.mul_nonneg (gg_nonneg _ _) (Rat.le_of_lt (Rat.inv_pos.2 (pow_pos' hn0 _)))
  have h6 := inv_mul hn0 6
  have h7 := nat_sq k
  have h8 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hB := Rat.le_of_lt (big_pos n)
  have hF : (0 : Rat) < fac k := Rat.natCast_pos.2 (fac_pos k)
  have hP := pow_pos' hn0 k
  rw [gn_eq hn0, fac_succ, Rat.pow_succ] at h1
  rw [natCast_succ] at h1 ⊢
  generalize hh n k = a at *
  generalize gn n (k + 1) = g at *
  generalize (fac n : Rat) ^ n = B at *
  generalize (fac k : Rat) = F at *
  generalize (n : Rat) ^ k = P at *
  generalize Q n k = q at *
  generalize T n K = t at *
  generalize (6 / n : Rat) = c at *
  have hc : (0 : Rat) < n * n * (F * P) := Rat.mul_pos (Rat.mul_pos hn1 hn1) (Rat.mul_pos hF hP)
  refine Rat.le_of_mul_le_mul_left ?_ hc
  have hw : 0 ≤ (n : Rat) - 2 * k := by grind
  -- replace the number of lists with a repeated arc by its bound
  have h9 : ((n : Rat) - 2 * k) * B * ((k + 1) * F * (P * n * g) - 2 * (k * (k * (F * (P * a))))) ≤ n * (n * (P * (F * t))) := by
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.mul_nonneg hw hB)) h1
    grind
  have h10 : n * n * (F * P) * t = n * (n * (P * (F * t))) := by clear h6; grind
  rw [h10]
  refine Rat.le_trans ?_ h9
  have e1 : n * n * (F * P) * (B * ((k + 1) * g - c * (k * (k * a)))) = F * P * B * (n * (n * ((k + 1) * g)) - (n * c) * (n * (k * (k * a)))) := by
    clear h6; grind
  have e2 : ((n : Rat) - 2 * k) * B * ((k + 1) * F * (P * n * g) - 2 * (k * (k * (F * (P * a))))) =
      F * P * B * ((n - 2 * k) * ((k + 1) * (n * g) - 2 * (k * (k * a)))) := by clear h6; grind
  rw [e1, e2, h6]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hF) (Rat.le_of_lt hP)) hB)
  have ha : 0 ≤ a := Rat.le_trans h5 h4
  have h11 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h8 (show 0 ≤ (k : Rat) + 1 by grind)) (Rat.le_of_lt hn1)) (show 0 ≤ a - g by grind)
  have h12 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (k : Rat) * k - k by grind) (Rat.le_of_lt hn1)) ha
  have h13 := Rat.mul_nonneg h8 (Rat.mul_nonneg h8 (Rat.mul_nonneg h8 ha))
  grind

end

/-! ### The words -/

theorem mem_words {n : Nat} : ∀ {m : Nat} {w : List Nat}, w ∈ words n m ↔ w.length = m ∧ ∀ x ∈ w, x < n
  | 0, w => by
    rw [words, List.mem_singleton]
    constructor
    · intro h; rw [h]; exact ⟨rfl, by simp⟩
    · intro h; exact List.length_eq_zero_iff.1 h.1
  | m + 1, w => by
    rw [words, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      have hu' := mem_words.1 hu
      refine ⟨by rw [List.length_cons, hu'.1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with e | hy
      · rw [e]; exact List.mem_range.1 hx
      · exact hu'.2 y hy
    · rintro ⟨h, h'⟩
      match w, h with
      | x :: u, h =>
        refine ⟨x, List.mem_range.2 (h' x List.mem_cons_self), List.mem_map.2 ⟨u, mem_words.2 ⟨by simpa using h, fun y hy => h' y (List.mem_cons_of_mem _ hy)⟩, rfl⟩⟩

/-- The first two letters of the rest of a word at a place are the pair at this place. -/
theorem pair_at : ∀ (i : Nat) (w : List Nat), i + 1 < w.length → ∃ a b, (w.drop i).take 2 = [a, b] ∧ (pairs w)[i]? = some (a, b)
  | 0, x :: y :: u, _ => ⟨x, y, rfl, rfl⟩
  | i + 1, x :: y :: u, h => by
    obtain ⟨a, b, h1, h2⟩ := pair_at i (y :: u) (by simpa using h)
    exact ⟨a, b, by simpa using h1, by rw [pairs, List.getElem?_cons_succ]; exact h2⟩
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h

/-- A word has no repeated factor of length at least two if no pair of neighbouring letters occurs twice. -/
theorem noRepeat_iff (w : List Nat) : NoRepeat w ↔ (pairs w).Nodup := by
  have hl := length_pairs w
  rw [List.Nodup, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij he
    obtain ⟨a, b, h1, h2⟩ := pair_at i w (by omega)
    obtain ⟨c, d, h3, h4⟩ := pair_at j w (by omega)
    rw [List.getElem?_eq_getElem hi] at h2
    rw [List.getElem?_eq_getElem hj] at h4
    rw [he, h4] at h2
    have h5 := Prod.mk.inj (Option.some.inj h2)
    exact h i j 2 hij (Nat.le_refl 2) (by omega) (by rw [h1, h3, h5.1, h5.2])
  · intro h i j l hij hl2 hjl he
    obtain ⟨a, b, h1, h2⟩ := pair_at i w (by omega)
    obtain ⟨c, d, h3, h4⟩ := pair_at j w (by omega)
    have h5 : (w.drop i).take 2 = (w.drop j).take 2 := by
      have h6 := congrArg (List.take 2) he
      rwa [List.take_take, List.take_take, Nat.min_eq_left hl2] at h6
    rw [h1, h3] at h5
    have hi : i < (pairs w).length := by omega
    have hj : j < (pairs w).length := by omega
    rw [List.getElem?_eq_getElem hi] at h2
    rw [List.getElem?_eq_getElem hj] at h4
    refine h i j hi hj hij (Option.some.inj ?_)
    rw [h2, h4]
    have h7 := List.cons.inj h5
    rw [h7.1, (List.cons.inj h7.2).1]

theorem nodup_length {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hl, h => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    have hl' := List.nodup_cons.1 hl
    have := nodup_length (l := l) (m := s ++ t) hl'.2 fun x hx => by
      have h1 := h x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.1 h1 with h1 | h1
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.1 h1 with e | h1
        · exact absurd hx (by rw [e]; exact hl'.1)
        · exact List.mem_append_right _ h1
    simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- The list `good n` contains exactly the words in question. -/
theorem mem_good {n : Nat} {w : List Nat} : w ∈ good n ↔ (∀ x ∈ w, x < n) ∧ NoRepeat w := by
  rw [good, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨m, _, h⟩, h'⟩
    exact ⟨(mem_words.1 h).2, by simpa using h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨w.length, List.mem_range.2 ?_, mem_words.2 ⟨rfl, h⟩⟩, by simpa using h'⟩
    have h1 := nodup_length ((noRepeat_iff w).1 h') fun e he => mem_arcs.2 (pairs_mem h e he)
    rw [length_pairs, length_arcs] at h1; omega

theorem nodup_flatMap {α β : Type} (f : α → List β) (hf : ∀ a, (f a).Nodup) (hd : ∀ a b x, x ∈ f a → x ∈ f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h' := List.nodup_cons.1 h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, nodup_flatMap f hf hd h'.2, fun x hx y hy hxy => ?_⟩
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hy
    exact h'.1 (by rw [hd a b x hx (by rw [hxy]; exact hy)]; exact hb)

theorem nodup_words (n : Nat) : ∀ m, (words n m).Nodup
  | 0 => List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | m + 1 => by
    refine nodup_flatMap _ (fun x => ?_) (fun x y w hx hy => ?_) List.nodup_range
    · exact List.Pairwise.map _ (fun u v huv h => huv (List.cons.inj h).2) (nodup_words n m)
    · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, _, h⟩ := List.mem_map.1 hy
      exact (List.cons.inj h).1.symm

theorem nodup_good (n : Nat) : (good n).Nodup := by
  refine List.Pairwise.filter _ (nodup_flatMap _ (nodup_words n) (fun a b w ha hb => ?_) List.nodup_range)
  rw [← (mem_words.1 ha).1, ← (mem_words.1 hb).1]

/-! ### The number of words as a sum -/

theorem sl_words (n : Nat) (F : List Nat → Rat) : ∀ m, sl (words n m) F = sw (List.range n) m F := by
  intro m
  induction m generalizing F with
  | zero => rw [words, sl, sl, sw, Rat.add_zero]
  | succ m ih => rw [words, sl_flatMap, sw]; exact sl_congr fun x _ => by rw [sl_map]; exact ih _

theorem length_filter {α : Type} (p : α → Bool) (l : List α) : ((l.filter p).length : Rat) = sl l fun a => ind (p a = true) := by
  have h := sl_filter p (fun _ => 1) l
  rw [sl_const, Rat.mul_one] at h
  rw [h]; exact sl_congr fun a _ => Rat.mul_one _

theorem sl_range (f : Nat → Rat) : ∀ N, sl (List.range N) f = su N f
  | 0 => rfl
  | N + 1 => by rw [List.range_succ, sl_append, sl_range f N, su, sl, sl, Rat.add_zero]

theorem su_head (f : Nat → Rat) : ∀ N, su (N + 1) f = f 0 + su N fun k => f (k + 1)
  | 0 => by rw [su, su, su, Rat.add_comm]
  | N + 1 => by rw [su, su_head f N, su]; grind

theorem su_rev : ∀ (N : Nat) (f : Nat → Rat), su (N + 1) (fun k => f (N - k)) = su (N + 1) f
  | 0, _ => rfl
  | N + 1, f => by
    have h := su_mono_eq (f := fun k => f (N + 1 - (k + 1))) (g := fun k => f (N - k)) (K := N + 1) fun k _ => by rw [Nat.add_sub_add_right]
    rw [su_head, h, su_rev N f]
    show f (N + 1) + su (N + 1) f = su (N + 1) f + f (N + 1)
    exact Rat.add_comm _ _
where
  su_mono_eq {f g : Nat → Rat} {K : Nat} (h : ∀ k, k < K → f k = g k) : su K f = su K g :=
    Rat.le_antisymm (su_mono fun k hk => by rw [h k hk]; exact Rat.le_refl) (su_mono fun k hk => by rw [h k hk]; exact Rat.le_refl)

open Classical in
/-- The number of words with their numbers of missing pairs. -/
theorem A_eq (n : Nat) : (A n : Rat) = 1 + su (n * n + 1) fun k => T n (n * n - k) := by
  have h1 : ∀ m, sl (words n m) (fun w => ind ((decide (NoRepeat w)) = true)) = sw (List.range n) m fun w => ind (pairs w).Nodup := fun m => by
    rw [sl_words]; exact sw_congr fun w _ => ind_congr (by rw [decide_eq_true_iff]; exact noRepeat_iff w)
  rw [A, good, length_filter, sl_flatMap, sl_congr fun m _ => h1 m, sl_range, su_head, su_rev (n * n) (T n)]
  congr 1
  exact ind_true List.nodup_nil

/-! ### The number of words -/

section
variable {n : Nat}

theorem T_nonneg (n K : Nat) : 0 ≤ T n K := sw_nonneg fun _ _ => ind_nonneg _

theorem s0_nonneg (n K : Nat) : 0 ≤ s0 n K := su_nonneg fun k _ => hh_nonneg n k

/-- A bound for the middle term with a natural number. -/
theorem middle (hn : 40 ≤ n) {K : Nat} (hK : n / 2 ≤ K) : (n : Rat) ^ 5 * hh n K ≤ 300 ^ 5 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hh_mono (by omega) hK) (Rat.pow_nonneg Rat.natCast_nonneg)) (hh_middle hn rfl)

theorem pow5 (x : Rat) : x ^ 5 = x * x * x * x * x := by simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

/-- The upper bound for the number of words. -/
theorem A_upper (hn : 40 ≤ n) {r : Nat} (hr : r * r ≤ n) :
    (r : Rat) * A n ≤ (fac n : Rat) ^ n * (2 * n * r + (4 * 300 ^ 5 + 106) * n) := by
  have hn0 : 0 < n := by omega
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn0
  let K := (n + 1) / 2
  have hK : ∀ k, k < K → 2 * k < n := fun k hk => by simp only [K] at hk; omega
  have hK' : ∀ k, k < K → 2 * k ≤ n := fun k hk => Nat.le_of_lt (hK k hk)
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hKn : K ≤ n := by simp only [K]; omega
  have hK2 : n / 2 ≤ K := by simp only [K]; omega
  have hB := big_pos n
  have h0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
  have hrn : (r : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.le_mul_self r) hr)
  -- the terms with few missing pairs
  have h1 : su K (fun k => T n (n * n - k)) ≤ (fac n : Rat) ^ n * (s1 n K + s0 n K + 4 / n * s2 n K) := by
    refine Rat.le_trans (su_mono (g := fun k => (fac n : Rat) ^ n * (k * hh n k + hh n k + 4 / n * (k * (k * hh n k)))) fun k hk => ?_) ?_
    · have := hK k hk
      exact T_upper hn0 (by omega) this
    · rw [su_mul, su_add, su_add, su_mul]; exact Rat.le_refl
  -- the other terms
  have h2 : su (n * n + 1 - K) (fun j => T n (n * n - (K + j))) ≤ (fac n : Rat) ^ n * (4 * 300 ^ 5) := by
    have h3 : ∀ j, j < n * n + 1 - K → T n (n * n - (K + j)) ≤ (fac n : Rat) ^ n * (2 * (n * n) * (n * hh n K)) := fun j hj => by
      refine Rat.le_trans (T_le (n := n) (k := K + j) (by omega)) (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.le_of_lt hB))
      have h4 : ((K + j + 1 : Nat) : Rat) ≤ 2 * (n * n) := by
        have h5 : ((K + j + 1 : Nat) : Rat) ≤ (2 * (n * n) : Nat) := Rat.natCast_le_natCast.2 (by omega)
        rw [Rat.natCast_mul, Rat.natCast_mul] at h5; exact h5
      have h5 : (n : Rat) * hh n (K + j) ≤ n * hh n K := Rat.mul_le_mul_of_nonneg_left (hh_mono hn0 (Nat.le_add_right K j)) (Rat.le_of_lt hn1)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h5 Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_right h4 (Rat.mul_nonneg (Rat.le_of_lt hn1) (hh_nonneg _ _)))
    refine Rat.le_trans (su_mono h3) ?_
    rw [su_const]
    have h4 : ((n * n + 1 - K : Nat) : Rat) ≤ 2 * (n * n) := by
      have h5 : ((n * n + 1 - K : Nat) : Rat) ≤ (2 * (n * n) : Nat) := Rat.natCast_le_natCast.2 (by omega)
      rw [Rat.natCast_mul, Rat.natCast_mul] at h5; exact h5
    have h5 := middle hn hK2
    have h6 := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide) (Rat.mul_nonneg (Rat.le_of_lt hn1) (Rat.le_of_lt hn1)))
      (Rat.mul_nonneg (Rat.le_of_lt hn1) (hh_nonneg n K))
    have h7 := Rat.mul_le_mul_of_nonneg_right h4 (Rat.mul_nonneg (Rat.le_of_lt hB) h6)
    have h8 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt hB)
    rw [pow5] at h8
    refine Rat.le_trans h7 ?_
    generalize (300 : Rat) ^ 5 = z at *
    grind
  -- together
  have h3 : (A n : Rat) ≤ (fac n : Rat) ^ n * (s1 n K + s0 n K + 4 / n * s2 n K + 4 * 300 ^ 5 + 1) := by
    have h4 : (1 : Rat) ≤ (fac n : Rat) ^ n := by
      rw [← Rat.natCast_pow]
      have := Rat.natCast_le_natCast.2 (show 1 ≤ fac n ^ n from Nat.pow_pos (fac_pos n))
      exact this
    have h5 := su_split (fun k => T n (n * n - k)) K (n * n + 1 - K)
    rw [show K + (n * n + 1 - K) = n * n + 1 by omega] at h5
    rw [A_eq, h5]
    generalize (300 : Rat) ^ 5 = z at *
    grind
  -- the sums
  have h4 := s1_le (n := n) (by omega) hK'
  have h5 := s2_le (n := n) (by omega) hK'
  have h6 := s0_rough (n := n) (by omega) hK' hr
  have h7 := s0_nonneg n K
  have hi := inv_mul hn0 1
  have hi0 : (0 : Rat) ≤ 1 / n := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hn1)
  have e1 : (4 / n : Rat) = 4 * (1 / n) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have e2 : (2 / (3 * n) : Rat) = 2 / 3 * (1 / n) := by grind
  rw [e1] at h3; rw [e2] at h4
  generalize (1 / n : Rat) = c at *
  have h8 := Rat.mul_le_mul_of_nonneg_left h5 hi0
  have h9 : c * (4 * n * s0 n K) = 4 * s0 n K := by
    have : c * (4 * n * s0 n K) = 4 * (n * c) * s0 n K := by clear hi; grind
    rw [this, hi, Rat.mul_one]
  rw [h9] at h8
  -- `s1 + s0 + 4 c s2 ≤ 2 n + 6 + 59 / 3 s0`
  have h10 : s1 n K + s0 n K + 4 * c * s2 n K + 4 * 300 ^ 5 + 1 ≤ 2 * n + 7 + 59 / 3 * s0 n K + 4 * 300 ^ 5 := by
    generalize (300 : Rat) ^ 5 = z at *
    grind
  have h11 := Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left h10 (Rat.le_of_lt hB))
  have h12 := Rat.mul_le_mul_of_nonneg_left h11 h0
  refine Rat.le_trans h12 ?_
  have h13 : (r : Rat) * (2 * n + 7 + 59 / 3 * s0 n K + 4 * 300 ^ 5) ≤ 2 * n * r + (4 * 300 ^ 5 + 106) * n := by
    have hz : (0 : Rat) ≤ 300 ^ 5 := Rat.pow_nonneg (by decide)
    generalize (300 : Rat) ^ 5 = z at *
    have h14 := Rat.mul_nonneg hz (show 0 ≤ (n : Rat) - r by grind)
    grind
  have h14 := Rat.mul_le_mul_of_nonneg_left h13 (Rat.le_of_lt hB)
  generalize (300 : Rat) ^ 5 = z at *
  grind

/-- The lower bound for the number of words. -/
theorem A_lower (hn : 40 ≤ n) {r : Nat} (hr : r * r ≤ n) :
    (fac n : Rat) ^ n * (2 * n * r - (2 * 300 ^ 5 + 120) * n) ≤ (r : Rat) * A n := by
  have hn0 : 0 < n := by omega
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn0
  let K := (n + 1) / 2
  have hK : ∀ k, k < K → 2 * k < n := fun k hk => by simp only [K] at hk; omega
  have hK' : ∀ k, k < K → 2 * k ≤ n := fun k hk => Nat.le_of_lt (hK k hk)
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hKn : K + 1 ≤ n := by simp only [K]; omega
  have hK2 : n / 2 ≤ K + 1 := by simp only [K]; omega
  have hB := big_pos n
  have h0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
  have hrn : (r : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.le_mul_self r) hr)
  have h1 : (fac n : Rat) ^ n * (su K (fun k => (k + 1 : Nat) * gn n (k + 1)) - 6 / n * s2 n K) ≤ su K (fun k => T n (n * n - k)) := by
    refine Rat.le_trans ?_ (su_mono (f := fun k => (fac n : Rat) ^ n * ((k + 1 : Nat) * gn n (k + 1) - 6 / n * (k * (k * hh n k)))) fun k hk => ?_)
    · have e : (fun k : Nat => (k + 1 : Nat) * gn n (k + 1) - 6 / n * (k * (k * hh n k))) =
          fun k : Nat => (k + 1 : Nat) * gn n (k + 1) + -(6 / n) * (k * (k * hh n k)) := by
        funext k; rw [Rat.sub_eq_add_neg, Rat.neg_mul]
      rw [su_mul, e, su_add, su_mul, s2]
      refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.le_of_lt hB)
      rw [Rat.sub_eq_add_neg, Rat.neg_mul]; exact Rat.le_refl
    · have := hK k hk
      exact T_lower (by omega) (by omega) this
  -- the main sum
  have h2 : 2 * n * (1 - gn n (K + 1)) ≤ su K fun k => (k + 1 : Nat) * gn n (k + 1) := by
    have h3 := su_mono (K := K) (f := fun k => 2 * n * (gn n (k + 1) - gn n (k + 1 + 1))) (g := fun k => (k + 1 : Nat) * gn n (k + 1)) fun k _ => by
      have := gn_ge hn0 (k + 1); grind
    rw [su_mul, su_tele fun k => gn n (k + 1)] at h3
    have h4 := gn_ge hn0 0
    rw [gn_zero, show ((0 : Nat) : Rat) = 0 from rfl] at h4
    have h5 : (1 : Rat) ≤ gn n (0 + 1) := Rat.le_of_mul_le_mul_left (by grind) hn1
    have h6 := Rat.mul_le_mul_of_nonneg_left (show 1 - gn n (K + 1) ≤ gn n (0 + 1) - gn n (K + 1) by grind) (show (0 : Rat) ≤ 2 * n by grind)
    exact Rat.le_trans h6 h3
  have h3 : (n : Rat) * gn n (K + 1) ≤ 300 ^ 5 := by
    have h4 := middle hn hK2
    have h5 := Rat.mul_le_mul_of_nonneg_left (gn_le hn0 hKn) (Rat.le_of_lt hn1)
    have h6 : (n : Rat) * hh n (K + 1) ≤ n ^ 5 * hh n (K + 1) := by
      refine Rat.mul_le_mul_of_nonneg_right ?_ (hh_nonneg _ _)
      have h7 := Rat.natCast_le_natCast.2 (Nat.le_self_pow (show 5 ≠ 0 by decide) n)
      rw [Rat.natCast_pow] at h7; exact h7
    exact Rat.le_trans h5 (Rat.le_trans h6 h4)
  have h4 : su K (fun k => T n (n * n - k)) ≤ A n := by
    have h5 := su_split (fun k => T n (n * n - k)) K (n * n + 1 - K)
    rw [show K + (n * n + 1 - K) = n * n + 1 by omega] at h5
    have h6 : 0 ≤ su (n * n + 1 - K) (fun j => T n (n * n - (K + j))) := su_nonneg fun _ _ => T_nonneg _ _
    rw [A_eq, h5]; grind
  have h5 := s2_le (n := n) (by omega) hK'
  have h6 := s0_rough (n := n) (by omega) hK' hr
  have hi := inv_mul hn0 6
  have hi0 : (0 : Rat) ≤ 6 / n := by rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.2 hn1))
  have h7 := Rat.mul_le_mul_of_nonneg_left h5 hi0
  generalize (6 / n : Rat) = c at *
  have h9 : c * (4 * n * s0 n K) = 24 * s0 n K := by
    have : c * (4 * n * s0 n K) = 4 * (n * c) * s0 n K := by clear hi; grind
    rw [this, hi]; grind
  rw [h9] at h7
  have h10 : 2 * n - 2 * 300 ^ 5 - 24 * s0 n K ≤ su K (fun k => (k + 1 : Nat) * gn n (k + 1)) - c * s2 n K := by
    generalize (300 : Rat) ^ 5 = z at *
    grind
  have h11 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h10 (Rat.le_of_lt hB)) (Rat.le_trans h1 h4)
  have h12 := Rat.mul_le_mul_of_nonneg_left h11 h0
  refine Rat.le_trans ?_ h12
  have h13 : 2 * n * r - (2 * 300 ^ 5 + 120) * n ≤ (r : Rat) * (2 * n - 2 * 300 ^ 5 - 24 * s0 n K) := by
    have hz : (0 : Rat) ≤ 300 ^ 5 := Rat.pow_nonneg (by decide)
    generalize (300 : Rat) ^ 5 = z at *
    have h14 := Rat.mul_nonneg hz (show 0 ≤ (n : Rat) - r by grind)
    grind
  have h14 := Rat.mul_le_mul_of_nonneg_left h13 (Rat.le_of_lt hB)
  generalize (300 : Rat) ^ 5 = z at *
  grind

end

/-- Finitely many numbers have an upper bound. -/
theorem exists_bound (f : Nat → Rat) : ∀ N : Nat, ∃ C : Nat, ∀ n, n < N → f n ≤ C
  | 0 => ⟨0, fun n h => absurd h (Nat.not_lt_zero n)⟩
  | N + 1 => by
    obtain ⟨C, hC⟩ := exists_bound f N
    refine ⟨C + (f N).ceil.toNat, fun n hn => ?_⟩
    have h1 : f N ≤ ((f N).ceil.toNat : Rat) := by
      refine Rat.le_trans Rat.le_ceil ?_
      have : ((f N).ceil : Rat) ≤ (((f N).ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
      exact this
    have h2 : (0 : Rat) ≤ ((f N).ceil.toNat : Rat) := Rat.natCast_nonneg
    have h3 : (0 : Rat) ≤ C := Rat.natCast_nonneg
    rw [Rat.natCast_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
    · have := hC n h; grind
    · rw [h]; grind

/-- **Theorem.** The number `A n` of words over `n` letters in which no factor of length at least two occurs
twice satisfies `A n = 2 n (n!) ^ n (1 + O(1 / √n))`. Here `r` stands for the integer part of `√n`. -/
theorem number_of_words : ∃ C : Nat, ∀ n r : Nat, 0 < n → r * r ≤ n →
    (r : Rat) * ((A n : Rat) - 2 * n * (fac n : Rat) ^ n).abs ≤ C * (n * (fac n : Rat) ^ n) := by
  obtain ⟨C, hC⟩ := exists_bound (fun n => (n : Rat) * ((A n : Rat) - 2 * n * (fac n : Rat) ^ n).abs) 40
  refine ⟨C + (4 * 300 ^ 5 + 120), fun n r hn hr => ?_⟩
  have hrn : (r : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.le_mul_self r) hr)
  have h0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
  have hC0 : (0 : Rat) ≤ C := Rat.natCast_nonneg
  have h1 : (1 : Rat) ≤ n * (fac n : Rat) ^ n := by
    have h2 := Rat.natCast_le_natCast.2 (show 1 ≤ n * fac n ^ n from Nat.mul_pos hn (Nat.pow_pos (fac_pos n)))
    rw [Rat.natCast_mul, Rat.natCast_pow] at h2; exact h2
  have e : ((C + (4 * 300 ^ 5 + 120) : Nat) : Rat) = C + (4 * 300 ^ 5 + 120) := by
    rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow]; rfl
  have hz : (0 : Rat) ≤ 300 ^ 5 := Rat.pow_nonneg (by decide)
  rw [e]
  by_cases h40 : n < 40
  · have h2 := hC n h40
    have h3 := Rat.mul_le_mul_of_nonneg_right hrn (Rat.abs_nonneg (x := (A n : Rat) - 2 * n * (fac n : Rat) ^ n))
    have h4 := Rat.mul_nonneg hC0 (show 0 ≤ n * (fac n : Rat) ^ n - 1 by grind)
    have h5 := Rat.mul_nonneg (show (0 : Rat) ≤ 4 * 300 ^ 5 + 120 by grind) (show 0 ≤ n * (fac n : Rat) ^ n by grind)
    refine Rat.le_trans h3 (Rat.le_trans h2 ?_)
    grind
  · have h2 := A_upper (n := n) (by omega) hr
    have h3 := A_lower (n := n) (by omega) hr
    have h4 := Rat.mul_nonneg hC0 (show 0 ≤ n * (fac n : Rat) ^ n by grind)
    have h5 := Rat.mul_nonneg hz (show 0 ≤ n * (fac n : Rat) ^ n by grind)
    generalize (300 : Rat) ^ 5 = z at *
    generalize (fac n : Rat) ^ n = B at *
    rcases Rat.le_total (a := 0) (b := (A n : Rat) - 2 * n * B) with h | h
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos h]; grind

/-- The same theorem as a limit: `A n / (2 n (n!) ^ n)` tends to one. -/
theorem number_of_words_limit (e : Rat) (he : 0 < e) : ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ((A n : Rat) - 2 * n * (fac n : Rat) ^ n).abs ≤ e * (2 * n * (fac n : Rat) ^ n) := by
  obtain ⟨C, hC⟩ := number_of_words
  -- a natural number `r > 0` with `C ≤ 2 e r`
  let r := (C * e⁻¹).ceil.toNat + 1
  have hr : (C : Rat) ≤ e * r := by
    have h1 : (C : Rat) * e⁻¹ ≤ ((C * e⁻¹).ceil.toNat : Rat) := by
      refine Rat.le_trans Rat.le_ceil ?_
      have : ((C * e⁻¹ : Rat).ceil : Rat) ≤ (((C * e⁻¹ : Rat).ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
      exact this
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt he)
    have h3 := Rat.mul_inv_cancel e (Rat.ne_of_gt he)
    have h4 : (r : Rat) = ((C * e⁻¹ : Rat).ceil.toNat : Rat) + 1 := natCast_succ _
    rw [h4]
    have h5 : e * (C * e⁻¹) = C := by
      have : e * (C * e⁻¹) = (e * e⁻¹) * C := by clear h3; grind
      rw [this, h3, Rat.one_mul]
    rw [h5] at h2; grind
  refine ⟨r * r, fun n hn => ?_⟩
  have hr0 : 0 < r := Nat.succ_pos _
  have h1 := hC n r (Nat.lt_of_lt_of_le (Nat.mul_pos hr0 hr0) hn) hn
  have h2 : (0 : Rat) < r := Rat.natCast_pos.2 hr0
  have h3 : 0 ≤ (n : Rat) * (fac n : Rat) ^ n := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (big_pos n))
  refine Rat.le_of_mul_le_mul_left (Rat.le_trans h1 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hr h3) ?_)) h2
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt he) (Rat.le_of_lt h2)) h3
  grind

/-- There are exactly `(n!) ^ n` words that contain every pair of letters exactly once. -/
theorem all_pairs {n : Nat} (hn : 0 < n) : T n (n * n) = (fac n : Rat) ^ n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h1 := T_le_tree (n := n) (K := n * n) (k := 0) (Nat.add_zero _) hn
  have h2 := T_ge (n := n) (K := n * n) (k := 0) (Nat.add_zero _) (by omega)
  have h3 : gg n 1 = n := by
    rw [gg, sw, sl_congr (g := fun _ => 1) fun x _ => ?_, sl_const, List.length_range, Rat.mul_one]
    rw [sw, wt, wt, co, Rat.zero_add, Rat.one_mul]
    have := Rat.mul_inv_cancel (1 : Rat) (by decide)
    rwa [Rat.one_mul] at this
  have e0 : ((0 : Nat) : Rat) = 0 := rfl
  have e1 : ((0 + 1 : Nat) : Rat) = 1 := rfl
  have e2 : (fac 0 : Rat) = 1 := rfl
  have e3 : (fac (0 + 1) : Rat) = 1 := rfl
  rw [Q_small n (by omega), show gg n (0 + 1) = n from h3, e0, e2, e3, Rat.pow_zero] at h2
  rw [hh_zero, e0, e1] at h1
  refine Rat.le_antisymm (Rat.le_of_mul_le_mul_left ?_ hn1) (Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos hn1 hn1))
  · grind
  · grind

open Classical in
/-- The number of words in question with exactly `n * n + 1` letters, which is the largest possible length. -/
theorem longest_words {n : Nat} (hn : 0 < n) :
    (((good n).filter fun w => w.length = n * n + 1).length : Rat) = (fac n : Rat) ^ n := by
  have h1 : ∀ m, sl (words n m) (fun w => ind (decide (NoRepeat w) = true) * ind (decide (w.length = n * n + 1) = true)) =
      ind (m = n * n + 1) * sw (List.range n) m fun w => ind (pairs w).Nodup := fun m => by
    rw [sl_words, ← sw_mul]
    refine sw_congr fun w hw => ?_
    rw [ind_congr (p := decide (NoRepeat w) = true) (q := (pairs w).Nodup) (by rw [decide_eq_true_iff]; exact noRepeat_iff w),
      ind_congr (p := decide (w.length = n * n + 1) = true) (q := m = n * n + 1) (by rw [decide_eq_true_iff, hw.1])]
    exact Rat.mul_comm _ _
  rw [length_filter, good, sl_filter, sl_flatMap, sl_congr fun m _ => h1 m, sl_range, su,
    su_rev.su_mono_eq (g := fun _ => 0) fun m hm => by rw [ind_false (show ¬ m = n * n + 1 by omega), Rat.zero_mul],
    su_zero, Rat.zero_add, ind_true rfl, Rat.one_mul]
  exact all_pairs hn

/-- The definition in a form that can be evaluated. -/
theorem A_count (n : Nat) : A n = (((List.range (n * n + 2)).flatMap (words n)).filter fun w => decide (pairs w).Nodup).length := by
  rw [A, good]; congr 2; funext w; exact decide_eq_decide.2 (noRepeat_iff w)

theorem A_one : A 1 = 3 := by rw [A_count]; decide
theorem A_two : A 2 = 25 := by rw [A_count]; decide

end Pairs

#print axioms Pairs.mem_good
#print axioms Pairs.nodup_good
#print axioms Pairs.number_of_words
#print axioms Pairs.number_of_words_limit
#print axioms Pairs.longest_words
