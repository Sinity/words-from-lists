/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
Words without a repeated pair of neighbouring letters: their number and the law of the number of missing pairs.
-/

/-!
Let `A n` be the number of words over `n` letters in which no factor of length at least two occurs at two different places. Let `M` be the
number of the `n ^ 2` pairs of letters that do not occur as neighbours in a random nonempty word of this kind (`missing`). Put
`z n = 4 ^ n / C(2 n, n)`. By the product of Wallis (`z_wallis`) this is `√(π n) (1 + O(1 / n))`.

* `number_of_words`: `A n / (n!) ^ n = 2 n + z n / 3 + O(1)`.
* `limit_law`: the probability of `M ≥ m` is `(1 - 1 / (4 n)) ^ (m ^ 2) + O(1 / √n)`, uniformly in `m`. If `m / √n` tends to `x`, this
  tends to `exp (-x ^ 2 / 4)`.
* `moments`: the `j`th moment of `M` is `mu n j (1 + O(1 / √n))` for every `j`. Here `mu n 0 = 1`, `mu n 1 = z n` and
  `mu n (j + 2) = 2 (j + 2) n mu n j`. So all moments of `M / √n` tend to those of the limit law.
* `longest_words`: exactly `(n!) ^ n` of these words have the largest possible length `n ^ 2 + 1`.

Errors of the order `1 / √n` are stated as bounds for `n` times the square of the error.

Outline. A word of this kind is a trail in the complete digraph on the letters, with loops. Fix the `k` arcs that it does not use.
By the theorem of van Aardenne-Ehrenfest and de Bruijn (`best`) the number of these trails is a number of trees times factorials. The
number of trees that contain one or two given arcs is known exactly (`complete`, `two_le`, `one_le`, `one_ge`). So we know the number of
trees that avoid the missing arcs up to a relative error `O(k ^ 2 / n ^ 2)` and terms for missing loops and for missing arcs into the last
letter (`trees_ge`, `trees_le`). The first letters and the second letters of the missing arcs form two words that are rearrangements of each
other up to one letter. So the sum over all sets of `k` missing arcs is close to `k + 1` times a sum `hh n (k + 1)` over all words with
`k + 1` letters (`T_fine_upper`, `T_fine_lower`). Removing the last letter gives a recursion for `h k = hh n k` to second order
(`fine_upper`, `fine_lower`), which is close to `h (k + 1) = (1 - k / (2 n)) h k`. Summation by parts gives the sums of `k ^ j * h k`
(`Ord.hm_two`, `Ord.hm_one`). The numbers `2 ^ k * C(2 n - k, n) / C(2 n, n)` satisfy a recursion of the same form and have the sum `z n`
(`qm_sum`). So the sum of the `h k` is `z n + O(1)` (`Hm_near`). For the limit law `h k` is compared with `(1 - 1 / (4 n)) ^ (k ^ 2)`
(`di_le`). All numbers are rational.
-/
namespace Pairs

/-! ## Definitions -/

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

/-- The words without the empty word. -/
noncomputable def nonempty (n : Nat) : List (List Nat) := (good n).filter fun w => decide (w ≠ [])

/-- The pairs of neighbouring letters of a word, from left to right. -/
def pairs : List Nat → List (Nat × Nat)
  | x :: y :: u => (x, y) :: pairs (y :: u)
  | _ => []

/-- All pairs of letters. -/
def arcs (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun a => (List.range n).map fun b => (a, b)

/-- The number of the pairs of letters `(a, b)` with `a, b < n` that do not occur as neighbours in the word. -/
def missing (n : Nat) (w : List Nat) : Nat := ((arcs n).filter fun e => decide (e ∉ pairs w)).length

/-- The part of the nonempty words that have at least `m` missing pairs. -/
noncomputable def share (n m : Nat) : Rat := ((nonempty n).filter fun w => decide (m ≤ missing n w)).length / (nonempty n).length

/-- The mean of the `j`th powers of the numbers of missing pairs over all nonempty words. -/
noncomputable def mean (n j : Nat) : Rat := (((nonempty n).map fun w => missing n w ^ j).sum : Nat) / (nonempty n).length

/-- The factorial. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

/-- The number `4 ^ n / C(2 n, n)`. By the formula of Wallis it is `√(π n) (1 + O(1 / n))`. -/
def z (n : Nat) : Rat := 4 ^ n * ((fac n : Rat) * fac n) / fac (2 * n)

/-- The product of Wallis. The factor on the right tends to `π / 2`. -/
def wallis : Nat → Rat
  | 0 => 1
  | n + 1 => wallis n * (4 * ((n : Rat) + 1) * (n + 1) / (4 * ((n : Rat) + 1) * (n + 1) - 1))

/-- The moments of the limit law, with `z n` in place of `√(π n)`. -/
def mu (n : Nat) : Nat → Rat
  | 0 => 1
  | 1 => z n
  | j + 2 => 2 * (j + 2 : Nat) * n * mu n j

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

/-- A set that is mapped to itself and does not contain `t` does not lead to `t`. -/
theorem Reach.stuck {g : Nat → Nat} {t i : Nat} {Q : Nat → Prop} (h : Reach g t i) (hQ : ∀ j, Q j → Q (g j)) (ht : ¬ Q t) : ¬ Q i := by
  induction h with
  | here => exact ht
  | step _ ih => exact fun h => ih (hQ _ h)

/-- Following `g` leads from every place to `t`. -/
def Ok (n t : Nat) (g : Nat → Nat) : Prop := ∀ i, i < n → Reach g t i

/-- Following `g` from `i` leads to `q`, the first place in `U` on this way. -/
inductive Lead (g : Nat → Nat) (U : List Nat) (q : Nat) : Nat → Prop
  | here : q ∈ U → Lead g U q q
  | step {i : Nat} : i ∉ U → Lead g U q (g i) → Lead g U q i

section
variable {n t : Nat} {U W : List Nat} {g : Nat → Nat}

theorem not_mem_cons {a b : Nat} {l : List Nat} (h : a ∉ b :: l) : a ≠ b ∧ a ∉ l :=
  ⟨fun e => h (by rw [e]; exact List.mem_cons_self), fun e => h (List.mem_cons_of_mem _ e)⟩

theorem Lead.mem {q i : Nat} (h : Lead g U q i) : q ∈ U := by
  induction h with
  | here h => exact h
  | step _ _ ih => exact ih

theorem Lead.next {q i : Nat} (h : Lead g U q i) (hi : i ∉ U) : Lead g U q (g i) := by
  cases h with
  | here h => exact absurd h hi
  | step _ h => exact h

theorem Lead.unique {q q' i : Nat} (h : Lead g U q i) (h' : Lead g U q' i) : q = q' := by
  induction h with
  | here h1 =>
    cases h' with
    | here _ => rfl
    | step h2 _ => exact absurd h1 h2
  | step h1 _ ih => exact ih (h'.next h1)

theorem Lead.self {q i : Nat} (h : Lead g U q i) (hi : i ∈ U) : q = i := h.unique (.here hi)

theorem Lead.reach {q i : Nat} (h : Lead g U q i) : Reach g q i := by
  induction h with
  | here _ => exact .here
  | step _ _ ih => exact .step ih

/-- Fix the value at `q`. Places that led to another place still do so. -/
theorem Lead.keep {q r v i : Nat} (h : Lead g (q :: W) r i) (hr : r ≠ q) : Lead (upd g q v) W r i := by
  induction h with
  | here h1 => exact .here ((List.mem_cons.1 h1).resolve_left hr)
  | @step i h1 _ ih =>
    have h2 := not_mem_cons h1
    exact .step h2.2 (by rw [upd_ne _ _ h2.1]; exact ih)

/-- Places that led to `q` now lead to the same place as the new value. -/
theorem Lead.via {q r v i : Nat} (hU : (q :: W).Nodup) (h : Lead g (q :: W) q i) (hv : Lead (upd g q v) W r v) : Lead (upd g q v) W r i := by
  induction h with
  | here _ => exact .step (List.nodup_cons.1 hU).1 (by rw [upd_self]; exact hv)
  | step h1 _ ih =>
    have h2 := not_mem_cons h1
    exact .step h2.2 (by rw [upd_ne _ _ h2.1]; exact ih)

/-- The number of places that lead to `q`. -/
noncomputable def cl (n : Nat) (g : Nat → Nat) (U : List Nat) (q : Nat) : Rat := sl (List.range n) fun i => ind (Lead g U q i)

/-- Every place leads to a place in `U`. -/
def All (n : Nat) (g : Nat → Nat) (U : List Nat) : Prop := (∀ i, i < n → ∃ q, Lead g U q i) ∧ ∀ q, q ∈ U → q < n

/-- The number of ways to choose the values at the places in `W` such that all places lead to `t`. The number `cl n g (t :: W) t` counts
the places that already lead to `t`. -/
theorem complete : ∀ (W : List Nat) (g : Nat → Nat), (t :: W).Nodup → All n g (t :: W) →
    n * cnt (fun _ => List.range n) (Ok n t) W g = cl n g (t :: W) t * (n : Rat) ^ W.length
  | [], g, _, ha => by
    have h1 : ∀ i, i < n → Lead g [t] t i := fun i hi => by
      obtain ⟨q, hq⟩ := ha.1 i hi
      have := List.mem_singleton.1 hq.mem
      rwa [this] at hq
    rw [cnt, ind_true (show Ok n t g from fun i hi => (h1 i hi).reach), cl, sl_congr (g := fun _ => 1) fun i hi => ind_true (h1 i (List.mem_range.1 hi)), sl_const,
      List.length_range, List.length_nil, Rat.pow_zero, Rat.mul_one, Rat.mul_one]
  | q :: W, g, hn, ha => by
    have hp : (q :: t :: W).Perm (t :: q :: W) := List.Perm.swap _ _ _
    have hq : (q :: t :: W).Nodup := hp.nodup_iff.2 hn
    have htq : t ≠ q := fun e => (List.nodup_cons.1 hn).1 (by rw [e]; exact List.mem_cons_self)
    have hn' : (t :: W).Nodup := (List.nodup_cons.1 hq).2
    -- the order of the places in `U` does not matter
    have hL : ∀ r i, Lead g (t :: q :: W) r i → Lead g (q :: t :: W) r i := fun r i h => by
      induction h with
      | here h => exact .here (hp.mem_iff.2 h)
      | step h _ ih => exact .step (fun h' => h (hp.mem_iff.1 h')) ih
    have hL' : ∀ r i, Lead g (q :: t :: W) r i → Lead g (t :: q :: W) r i := fun r i h => by
      induction h with
      | here h => exact .here (hp.mem_iff.1 h)
      | step h _ ih => exact .step (fun h' => h (hp.mem_iff.2 h')) ih
    have hc : ∀ r, cl n g (t :: q :: W) r = cl n g (q :: t :: W) r := fun r => sl_congr fun i _ => ind_congr ⟨hL r i, hL' r i⟩
    have hqn : q < n := ha.2 q (List.mem_cons_of_mem _ List.mem_cons_self)
    let x := cl n g (q :: t :: W) t
    let y := cl n g (q :: t :: W) q
    let p := (n : Rat) ^ W.length
    -- the number of completions for each value
    have key : ∀ v, v ∈ List.range n → n * cnt (fun _ => List.range n) (Ok n t) W (upd g q v) =
        x * p + ind (Lead g (q :: t :: W) t v) * (y * p) - ind (Lead g (q :: t :: W) q v) * (x * p) := by
      intro v hv
      obtain ⟨r, hr⟩ := ha.1 v (List.mem_range.1 hv)
      have hr := hL r v hr
      by_cases hrq : r = q
      · subst hrq
        have h1 : cnt (fun _ => List.range n) (Ok n t) W (upd g r v) = 0 := by
          refine cnt_none (List.nodup_cons.1 hn').2 fun g' hg' hok => ?_
          refine (hok r hqn).stuck (Q := fun i => Lead g (r :: t :: W) r i) (fun j hj => ?_) (fun h => htq (h.self (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
            (.here List.mem_cons_self)
          have hjW : j ∉ W := fun h' => by
            have := hj.self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
            exact (List.nodup_cons.1 hq).1 (List.mem_cons_of_mem _ (by rw [this]; exact h'))
          rw [hg'.1 j hjW]
          by_cases hjr : j = r
          · rw [hjr, upd_self]; exact hr
          · rw [upd_ne _ _ hjr]
            refine hj.next fun h' => ?_
            rcases List.mem_cons.1 h' with e | h'
            · exact hjr e
            · rcases List.mem_cons.1 h' with e | h'
              · exact htq (by rw [← e]; exact (hj.self (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)).symm)
              · exact hjW h'
        rw [h1, ind_true hr, ind_false fun h => htq (h.unique hr)]; grind
      · have hnew : ∀ i r', Lead g (q :: t :: W) r' i → r' ≠ q → Lead (upd g q v) (t :: W) r' i := fun i r' h h' => h.keep h'
        have hva : ∀ i, Lead g (q :: t :: W) q i → Lead (upd g q v) (t :: W) r i := fun i h => h.via hq (hnew v r hr hrq)
        have hall : All n (upd g q v) (t :: W) := by
          refine ⟨fun i hi => ?_, fun r' hr' => ha.2 r' (hp.mem_iff.1 (List.mem_cons_of_mem _ hr'))⟩
          obtain ⟨r', hr'⟩ := ha.1 i hi
          have hr' := hL r' i hr'
          by_cases h : r' = q
          · subst h; exact ⟨r, hva i hr'⟩
          · exact ⟨r', hnew i r' hr' h⟩
        rw [complete W (upd g q v) hn' hall, ind_false (p := Lead g (q :: t :: W) q v) fun h => hrq (hr.unique h)]
        have h2 : cl n (upd g q v) (t :: W) t = x + ind (r = t) * y := by
          show _ = cl n g (q :: t :: W) t + ind (r = t) * cl n g (q :: t :: W) q
          rw [cl, cl, cl, ← sl_mul, ← sl_add]
          refine sl_congr fun i hi => ?_
          obtain ⟨r', hr'⟩ := ha.1 i (List.mem_range.1 hi)
          have hr' := hL r' i hr'
          by_cases h : r' = q
          · subst h
            rw [ind_congr (p := Lead (upd g r' v) (t :: W) t i) (q := r = t) ⟨fun h' => (hva i hr').unique h', fun h' => h' ▸ hva i hr'⟩,
              ind_false (p := Lead g (r' :: t :: W) t i) fun h' => htq (h'.unique hr'), ind_true hr']; grind
          · rw [ind_congr (p := Lead (upd g q v) (t :: W) t i) (q := Lead g (q :: t :: W) t i)
              ⟨fun h' => (hnew i r' hr' h).unique h' ▸ hr', fun h' => hnew i t h' htq⟩,
              ind_false (p := Lead g (q :: t :: W) q i) fun h' => h (hr'.unique h')]; grind
        rw [h2, ind_congr (p := Lead g (q :: t :: W) t v) (q := r = t) ⟨fun h => hr.unique h, fun h => h ▸ hr⟩]
        show (x + ind (r = t) * y) * p = _
        grind
    rw [cnt, ← sl_mul, sl_congr key, hc t]
    have h3 : (sl (List.range n) fun v => x * p + ind (Lead g (q :: t :: W) t v) * (y * p) - ind (Lead g (q :: t :: W) q v) * (x * p)) =
        n * (x * p) + x * (y * p) - y * (x * p) := by
      rw [sl_congr (g := fun v => (x * p + ind (Lead g (q :: t :: W) t v) * (y * p)) + ind (Lead g (q :: t :: W) q v) * (-(x * p))) fun v _ => by grind,
        sl_add, sl_add, sl_const, List.length_range, sl_mul_right, sl_mul_right]
      show n * (x * p) + x * (y * p) + y * -(x * p) = _
      grind
    rw [h3, List.length_cons, Rat.pow_succ]
    show n * (x * p) + x * (y * p) - y * (x * p) = x * (p * n)
    grind

end

/-! ### Cayley's formula -/

theorem perm_front {n i : Nat} (hi : i < n) : (List.range n).Perm (i :: (List.range n).erase i) :=
  List.perm_cons_erase (List.mem_range.2 hi)

/-- The functions without a value at `t` that lead to `t`. -/
theorem count_rest {n t : Nat} {U : List Nat} (h : (t :: U).Perm (List.range n)) (g : Nat → Nat) :
    (n : Rat) * cnt (fun _ => List.range n) (Ok n t) U g = (n : Rat) ^ U.length := by
  have hn : (t :: U).Nodup := h.nodup_iff.2 List.nodup_range
  have ha : All n g (t :: U) := ⟨fun i hi => ⟨i, .here (h.mem_iff.2 (List.mem_range.2 hi))⟩, fun q hq => List.mem_range.1 (h.mem_iff.1 hq)⟩
  have h1 : cl n g (t :: U) t = 1 := by
    rw [cl, sl_congr (g := fun i => ind (i = t) * 1) fun i hi => ?_, sl_eq List.nodup_range (h.mem_iff.1 List.mem_cons_self) fun _ => (1 : Rat)]
    rw [Rat.mul_one]
    refine ind_congr ⟨fun h' => (h'.self (h.mem_iff.2 hi)).symm, fun e => ?_⟩
    rw [e]; exact .here List.mem_cons_self
  rw [complete U g hn ha, h1, Rat.one_mul]

/-- Cayley's formula: a proportion of `1 / n` of all functions leads to `t`. -/
theorem cayley {n t : Nat} (ht : t < n) (g : Nat → Nat) :
    (n : Rat) * cnt (fun _ => List.range n) (Ok n t) (List.range n) g = (n : Rat) ^ n := by
  have h := perm_front ht
  have hl : ((List.range n).erase t).length = n - 1 := by rw [List.length_erase_of_mem (List.mem_range.2 ht), List.length_range]
  rw [cnt_perm _ _ h List.nodup_range, cnt, ← sl_mul, sl_congr fun v _ => count_rest h.symm _, sl_const, List.length_range, hl]
  have : (n : Rat) ^ n = (n : Rat) ^ (n - 1) * n := by rw [← Rat.pow_succ]; congr 1; omega
  rw [this]; grind

/-- If the values at the places in `F` are given and the other places are free, then the number of places that lead to `t` is at
most the number of the given places plus one. -/
theorem cl_le {n t : Nat} {F U : List Nat} {g : Nat → Nat} (h : ∀ i, i < n → i ∈ F ∨ i ∈ t :: U) (hF : ∀ i, i ∈ F → i < n) (hFn : F.Nodup) (ht : t < n) :
    cl n g (t :: U) t ≤ F.length + 1 := by
  have h1 : cl n g (t :: U) t ≤ sl (List.range n) fun i => ind (i ∈ F) * 1 + ind (i = t) * 1 := sl_mono fun i hi => by
    rw [Rat.mul_one, Rat.mul_one]
    by_cases hL : Lead g (t :: U) t i
    · rw [ind_true hL]
      rcases h i (List.mem_range.1 hi) with h' | h'
      · rw [ind_true h']; have := ind_nonneg (i = t); grind
      · rw [ind_true (hL.self h').symm]; have := ind_nonneg (i ∈ F); grind
    · rw [ind_false hL]; have := ind_nonneg (i = t); have := ind_nonneg (i ∈ F); grind
  rw [sl_add, sl_eq List.nodup_range (List.mem_range.2 ht) fun _ => (1 : Rat)] at h1
  have h2 : ∀ {l : List Nat}, l.Nodup → (∀ i, i ∈ l → i < n) → (sl (List.range n) fun i => ind (i ∈ l) * 1) = l.length := by
    intro l
    induction l with
    | nil => intro _ _; rw [sl_congr (g := fun _ => 0) fun i _ => by rw [ind_false (by simp), Rat.zero_mul], sl_zero]; rfl
    | cons a l ih =>
      intro hl hm
      have hl' := List.nodup_cons.1 hl
      rw [sl_congr (g := fun i => ind (i = a) * 1 + ind (i ∈ l) * 1) fun i _ => ?_, sl_add, ih hl'.2 fun i hi => hm i (List.mem_cons_of_mem _ hi),
        sl_eq List.nodup_range (List.mem_range.2 (hm a List.mem_cons_self)) fun _ => (1 : Rat), List.length_cons, Rat.natCast_add]
      · exact Rat.add_comm _ _
      · by_cases hi : i = a
        · rw [ind_true hi, ind_true (by rw [hi]; exact List.mem_cons_self), ind_false (by rw [hi]; exact hl'.1)]; grind
        · rw [ind_false hi, ind_congr (p := i ∈ a :: l) (q := i ∈ l) (by simp [hi])]; grind
  rw [h2 hFn hF] at h1; exact h1

/-! ### Functions with one or two given values -/

section
variable {n t : Nat}

/-- If some place leads neither to `t` nor to a place in `W`, then no choice of the values at the places in `W` is good. -/
theorem no_way {W : List Nat} {g : Nat → Nat} (hn : (t :: W).Nodup) {i : Nat} (hi : i < n) (h : ¬ ∃ q, Lead g (t :: W) q i) :
    cnt (fun _ => List.range n) (Ok n t) W g = 0 := by
  refine cnt_none (List.nodup_cons.1 hn).2 fun g' hg' hok => ?_
  refine (hok i hi).stuck (Q := fun j => ¬ ∃ q, Lead g (t :: W) q j) (fun j hj => ?_) (fun h' => h' ⟨t, .here List.mem_cons_self⟩) h
  have hjW : j ∉ t :: W := fun h' => hj ⟨j, .here h'⟩
  rw [hg'.1 j (not_mem_cons hjW).2]
  exact fun ⟨q, hq⟩ => hj ⟨q, .step hjW hq⟩

theorem cl_nonneg (n : Nat) (g : Nat → Nat) (U : List Nat) (q : Nat) : 0 ≤ cl n g U q := sl_nonneg fun _ _ => ind_nonneg _

theorem complete_le {W : List Nat} {g : Nat → Nat} (hn : (t :: W).Nodup) (hq : ∀ q, q ∈ t :: W → q < n) {c : Rat} (hc : cl n g (t :: W) t ≤ c) :
    n * cnt (fun _ => List.range n) (Ok n t) W g ≤ c * (n : Rat) ^ W.length := by
  have hp : (0 : Rat) ≤ (n : Rat) ^ W.length := Rat.pow_nonneg Rat.natCast_nonneg
  by_cases h : ∀ i, i < n → ∃ q, Lead g (t :: W) q i
  · rw [complete W g hn ⟨h, hq⟩]; exact Rat.mul_le_mul_of_nonneg_right hc hp
  · have : ∃ i, i < n ∧ ¬ ∃ q, Lead g (t :: W) q i := Classical.byContradiction fun h' =>
      h fun i hi => Classical.byContradiction fun h'' => h' ⟨i, hi, h''⟩
    obtain ⟨i, hi, h'⟩ := this
    rw [no_way hn hi h', Rat.mul_zero]
    exact Rat.mul_nonneg (Rat.le_trans (cl_nonneg _ _ _ _) hc) hp

/-- Choosing the value at `t` first. -/
theorem cnt_at {U : List Nat} (hU : U.Nodup) (ht : t ∈ U) (g : Nat → Nat) :
    n * cnt (fun _ => List.range n) (Ok n t) U g = sl (List.range n) fun w => n * cnt (fun _ => List.range n) (Ok n t) (U.erase t) (upd g t w) := by
  rw [cnt_perm _ _ (List.perm_cons_erase ht) hU, cnt, ← sl_mul]

theorem given_le {F U : List Nat} (h : (F ++ U).Perm (List.range n)) (ht : t < n) (g : Nat → Nat) :
    n * cnt (fun _ => List.range n) (Ok n t) U g ≤ (F.length + 1) * (n : Rat) ^ U.length := by
  have hnd := h.nodup_iff.2 List.nodup_range
  have hF := (List.nodup_append.1 hnd).1
  have hU := (List.nodup_append.1 hnd).2.1
  have hFn : ∀ i, i ∈ F → i < n := fun i hi => List.mem_range.1 (h.mem_iff.1 (List.mem_append_left _ hi))
  have hUn : ∀ i, i ∈ U → i < n := fun i hi => List.mem_range.1 (h.mem_iff.1 (List.mem_append_right _ hi))
  have hall : ∀ i, i < n → i ∈ F ∨ i ∈ U := fun i hi => List.mem_append.1 (h.mem_iff.2 (List.mem_range.2 hi))
  by_cases htU : t ∈ U
  · have hp := List.perm_cons_erase htU
    have hl : (n : Rat) ^ U.length = (n : Rat) ^ (U.erase t).length * n := by
      rw [← Rat.pow_succ, List.length_erase_of_mem htU]
      congr 1; have := List.length_pos_of_mem htU; omega
    rw [cnt_at hU htU]
    refine Rat.le_trans (sl_mono (g := fun _ => (F.length + 1) * (n : Rat) ^ (U.erase t).length) fun w _ => ?_) ?_
    · refine complete_le (hp.nodup_iff.1 hU) (fun q hq => hUn q (hp.mem_iff.2 hq)) (cl_le (fun i hi => ?_) hFn hF ht)
      exact (hall i hi).imp id fun h' => hp.mem_iff.1 h'
    · rw [sl_const, List.length_range, hl]; grind
  · exact complete_le (List.nodup_cons.2 ⟨htU, hU⟩) (fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ ht) (hUn q))
      (cl_le (fun i hi => (hall i hi).imp id fun h' => List.mem_cons_of_mem _ h') hFn hF ht)

variable {a b c : Nat}

theorem len_rest (ha : a < n) : ((List.range n).erase a).length + 1 = n := by
  rw [List.length_erase_of_mem (List.mem_range.2 ha), List.length_range]; omega

theorem pow_rest (ha : a < n) : (n : Rat) ^ n = (n : Rat) ^ ((List.range n).erase a).length * n := by
  rw [← Rat.pow_succ, len_rest ha]

/-- At most a proportion of `3 / n ^ 3` of all functions has two given values and leads to `t`. -/
theorem two_le (ht : t < n) (ha : a < n) (hc : c < n) (hac : c ≠ a) (g : Nat → Nat) :
    n * (n * (n * cnt (fun _ => List.range n) (Ok n t) (((List.range n).erase a).erase c) g)) ≤ 3 * (n : Rat) ^ n := by
  have hm : c ∈ (List.range n).erase a := (List.nodup_range (n := n)).mem_erase_iff.2 ⟨hac, List.mem_range.2 hc⟩
  have h1 : ([a, c] ++ ((List.range n).erase a).erase c).Perm (List.range n) :=
    ((List.perm_cons_erase hm).symm.cons a).trans (perm_front ha).symm
  have h2 := given_le h1 ht g
  have h3 : (n : Rat) ^ n = (n : Rat) ^ (((List.range n).erase a).erase c).length * n * n := by
    have h6 : ((List.range n).erase a).length = (((List.range n).erase a).erase c).length + 1 := by
      rw [List.length_erase_of_mem hm]; have := List.length_pos_of_mem hm; omega
    rw [pow_rest ha, h6, Rat.pow_succ]
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h2 hn0) hn0
  have h5 : (([a, c] : List Nat).length : Rat) = 2 := rfl
  rw [h5] at h4; rw [h3]
  refine Rat.le_trans h4 ?_
  grind

/-- A function with a fixed point different from `t` does not lead to `t`. -/
theorem loop_zero (ha : a < n) (hat : a ≠ t) (g : Nat → Nat) :
    cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a a) = 0 := by
  refine cnt_none (List.nodup_range.erase a) fun g' hg' hok => ?_
  refine (hok a ha).stuck (Q := (· = a)) (fun j hj => ?_) (fun e => hat e.symm) rfl
  rw [hj, hg'.1 a fun h => ((List.nodup_range (n := n)).mem_erase_iff.1 h).1 rfl, upd_self]

/-- The functions that lead to `t` and have a given value. -/
theorem one_le (ht : t < n) (ha : a < n) (hb : b < n) (g : Nat → Nat) :
    n * (n * cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a b)) ≤ (1 + ind (b = t)) * (n : Rat) ^ n := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hi := ind_nonneg (b = t)
  have hr : 0 ≤ (1 + ind (b = t)) * (n : Rat) ^ n := Rat.mul_nonneg (by grind) (Rat.pow_nonneg hn0)
  by_cases hat : a = t
  · subst hat
    rw [count_rest (perm_front ha).symm, pow_rest ha]
    have := Rat.mul_nonneg hi (Rat.mul_nonneg (Rat.pow_nonneg (n := ((List.range n).erase a).length) hn0) hn0)
    grind
  · by_cases hab : a = b
    · subst hab; rw [loop_zero ha hat, Rat.mul_zero, Rat.mul_zero]; exact hr
    · have hnd := (List.nodup_range (n := n)).erase a
      have htU : t ∈ (List.range n).erase a := (List.nodup_range (n := n)).mem_erase_iff.2 ⟨fun e => hat e.symm, List.mem_range.2 ht⟩
      have hp := List.perm_cons_erase htU
      have hl : (n : Rat) ^ ((List.range n).erase a).length = (n : Rat) ^ (((List.range n).erase a).erase t).length * n := by
        rw [← Rat.pow_succ, List.length_erase_of_mem htU]
        congr 1; have := List.length_pos_of_mem htU; omega
      have h1 : n * cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a b) ≤
          n * ((1 + ind (b = t)) * (n : Rat) ^ (((List.range n).erase a).erase t).length) := by
        rw [cnt_at hnd htU]
        refine Rat.le_trans (sl_mono fun w _ => complete_le (c := 1 + ind (b = t)) (hp.nodup_iff.1 hnd)
          (fun q hq => List.mem_range.1 (List.mem_of_mem_erase (hp.mem_iff.2 hq))) ?_) (by rw [sl_const, List.length_range]; exact Rat.le_refl)
        have h2 : cl n (upd (upd g a b) t w) (t :: ((List.range n).erase a).erase t) t ≤ sl (List.range n) fun i => ind (i = t) * 1 + ind (i = a) * ind (b = t) := by
          refine sl_mono fun i hi => ?_
          have h3 := ind_nonneg (i = a)
          have h4 := ind_nonneg (i = t)
          have h5 := Rat.mul_nonneg h3 (ind_nonneg (b = t))
          by_cases hL : Lead (upd (upd g a b) t w) (t :: ((List.range n).erase a).erase t) t i
          · rw [ind_true hL]
            by_cases hia : i = a
            · subst hia
              have h6 := hL.next fun h => ((List.nodup_range (n := n)).mem_erase_iff.1 (hp.mem_iff.2 h)).1 rfl
              rw [upd_ne _ _ hat, upd_self] at h6
              have h7 := h6.self (hp.mem_iff.1 ((List.nodup_range (n := n)).mem_erase_iff.2 ⟨fun e => hab e.symm, List.mem_range.2 hb⟩))
              rw [ind_true (p := i = i) rfl, ind_true h7.symm]; grind
            · rw [ind_true (p := i = t) (hL.self (hp.mem_iff.1 ((List.nodup_range (n := n)).mem_erase_iff.2 ⟨hia, hi⟩))).symm]; grind
          · rw [ind_false hL]; grind
        rw [sl_add, sl_eq List.nodup_range (List.mem_range.2 ht) fun _ => (1 : Rat), sl_eq List.nodup_range (List.mem_range.2 ha) fun _ => ind (b = t)] at h2
        exact h2
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hn0
      refine Rat.le_trans h2 ?_
      rw [pow_rest ha, hl]; grind

theorem one_ge (ht : t < n) (ha : a < n) (hb : b < n) (g : Nat → Nat) :
    (1 - ind (a = b)) * (n : Rat) ^ n ≤ n * (n * cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a b)) := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  by_cases hab : a = b
  · rw [ind_true hab]
    have := Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (cnt_nonneg (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a b)))
    grind
  · rw [ind_false hab]
    by_cases hat : a = t
    · subst hat
      rw [count_rest (perm_front ha).symm, pow_rest ha]; grind
    · have hnd := (List.nodup_range (n := n)).erase a
      have htU : t ∈ (List.range n).erase a := (List.nodup_range (n := n)).mem_erase_iff.2 ⟨fun e => hat e.symm, List.mem_range.2 ht⟩
      have hp := List.perm_cons_erase htU
      have hl : (n : Rat) ^ ((List.range n).erase a).length = (n : Rat) ^ (((List.range n).erase a).erase t).length * n := by
        rw [← Rat.pow_succ, List.length_erase_of_mem htU]
        congr 1; have := List.length_pos_of_mem htU; omega
      have hm : ∀ i, i < n → i ≠ a → i ∈ t :: ((List.range n).erase a).erase t := fun i hi hia =>
        hp.mem_iff.1 ((List.nodup_range (n := n)).mem_erase_iff.2 ⟨hia, List.mem_range.2 hi⟩)
      have h1 : n * (n : Rat) ^ (((List.range n).erase a).erase t).length ≤
          n * cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase a) (upd g a b) := by
        rw [cnt_at hnd htU]
        refine Rat.le_trans ?_ (sl_mono (f := fun _ => (n : Rat) ^ (((List.range n).erase a).erase t).length) fun w _ => ?_)
        · rw [sl_const, List.length_range]; exact Rat.le_refl
        · rw [complete _ _ (hp.nodup_iff.1 hnd) ⟨fun i hi => ?_, fun q hq => List.mem_range.1 (List.mem_of_mem_erase (hp.mem_iff.2 hq))⟩]
          · have h2 : (1 : Rat) ≤ cl n (upd (upd g a b) t w) (t :: ((List.range n).erase a).erase t) t := by
              have h3 := sl_le_of_mem (f := fun i => ind (Lead (upd (upd g a b) t w) (t :: ((List.range n).erase a).erase t) t i)) (fun _ _ => ind_nonneg _) (List.mem_range.2 ht)
              rwa [ind_true (.here List.mem_cons_self)] at h3
            have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.pow_nonneg (n := (((List.range n).erase a).erase t).length) hn0)
            rwa [Rat.one_mul] at h3
          · by_cases hia : i = a
            · subst hia
              refine ⟨b, .step (fun h => ((List.nodup_range (n := n)).mem_erase_iff.1 (hp.mem_iff.2 h)).1 rfl) ?_⟩
              rw [upd_ne _ _ hat, upd_self]; exact .here (hm b hb fun e => hab e.symm)
            · exact ⟨i, .here (hm i hi hia)⟩
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hn0
      refine Rat.le_trans ?_ h2
      rw [pow_rest ha, hl]; grind

end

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

/-! ### Trees that avoid the removed arcs -/

/-- The functions that use the arc `e`, and those that do not. -/
theorem cnt_out_step {P : (Nat → Nat) → Prop} {U : List Nat} (hU : U.Nodup) {e : Nat × Nat} (h : On n (e :: E)) (hn : (e :: E).Nodup)
    (he : e.1 ∈ U) (g : Nat → Nat) :
    cnt (out n E) P U g = cnt (out n E) P (U.erase e.1) (upd g e.1 e.2) + cnt (out n (e :: E)) P U g := by
  have hf := List.perm_cons_erase he
  have hm := mem_out_head h hn
  have h1 : cnt (out n (e :: E)) P U g = sl ((out n E e.1).erase e.2) fun v => cnt (out n E) P (U.erase e.1) (upd g e.1 v) := by
    rw [cnt_perm _ _ hf hU, cnt, out, upd_self]
    refine sl_congr fun v _ => cnt_choices (fun i hi => ?_) _
    rw [upd_ne _ _ fun e' => (hU.mem_erase_iff.1 hi).1 e']
  rw [h1, cnt_perm _ _ hf hU, cnt, sl_perm (List.perm_cons_erase hm)]; rfl

/-- Removing arcs destroys at most the functions that use one of them. -/
theorem cnt_out_ge {P : (Nat → Nat) → Prop} {B : Nat × Nat → Rat} {U : List Nat} (hU : U.Nodup) {g : Nat → Nat} :
    ∀ {E : List (Nat × Nat)}, On n E → E.Nodup → (∀ e, e ∈ E → 0 ≤ B e) →
    (∀ e, e ∈ E → e.1 ∈ U → cnt (fun _ => List.range n) P (U.erase e.1) (upd g e.1 e.2) ≤ B e) →
    cnt (fun _ => List.range n) P U g ≤ cnt (out n E) P U g + sl E B
  | [], _, _, _, _ => by rw [sl, Rat.add_zero]; exact Rat.le_refl
  | e :: E, h, hn, h0, hB => by
    have ih := cnt_out_ge hU (E := E) h.tail (List.nodup_cons.1 hn).2 (fun f hf => h0 f (List.mem_cons_of_mem _ hf))
      fun f hf => hB f (List.mem_cons_of_mem _ hf)
    have h1 := h0 e List.mem_cons_self
    rw [sl]
    by_cases he : e.1 ∈ U
    · have h2 := hB e List.mem_cons_self he
      have h3 := cnt_sub (C := out n E) (D := fun _ => List.range n) (P := P) (U := U.erase e.1) (fun i _ => out_sub E i) (upd g e.1 e.2)
      rw [cnt_out_step hU h hn he g] at ih
      grind
    · have h2 : cnt (out n (e :: E)) P U g = cnt (out n E) P U g :=
        cnt_choices (fun i hi => by rw [out, upd_ne _ _ fun e' => he (by rw [← e']; exact hi)]) g
      rw [h2]; grind

/-- An upper bound for the number of functions that do not use the removed arcs. -/
theorem cnt_out_le {P : (Nat → Nat) → Prop} {Y : Rat} (hY : 0 ≤ Y) {g : Nat → Nat}
    (h2 : ∀ a b c d, a < n → c < n → c ≠ a → cnt (fun _ => List.range n) P (((List.range n).erase a).erase c) (upd (upd g a b) c d) ≤ Y) :
    ∀ {E : List (Nat × Nat)}, On n E → E.Nodup →
    cnt (out n E) P (List.range n) g + sl E (fun e => cnt (fun _ => List.range n) P ((List.range n).erase e.1) (upd g e.1 e.2)) ≤
      cnt (fun _ => List.range n) P (List.range n) g + E.length * E.length * Y
  | [], _, _ => by
    rw [sl, show ((([] : List (Nat × Nat)).length : Nat) : Rat) = 0 from rfl]
    show cnt (fun _ => List.range n) P (List.range n) g + 0 ≤ _
    grind
  | e :: E, h, hn => by
    have ih := cnt_out_le hY h2 h.tail (List.nodup_cons.1 hn).2
    have he := (h e List.mem_cons_self).1
    have hs := cnt_out_step (P := P) List.nodup_range h hn (List.mem_range.2 he) g
    have h3 := cnt_out_ge (P := P) (B := fun _ => Y) (List.nodup_range.erase e.1) (g := upd g e.1 e.2) h.tail (List.nodup_cons.1 hn).2 (fun _ _ => hY)
      fun f hf hfU => h2 e.1 e.2 f.1 f.2 he (h f (List.mem_cons_of_mem _ hf)).1 ((List.nodup_range (n := n)).mem_erase_iff.1 hfU).1
    rw [sl_const] at h3
    rw [sl, List.length_cons, natCast_succ]
    have h4 : 0 ≤ (E.length : Rat) * Y := Rat.mul_nonneg Rat.natCast_nonneg hY
    grind

/-- The number of loops in a list of arcs. -/
noncomputable def loops (E : List (Nat × Nat)) : Rat := sl E fun e => ind (e.1 = e.2)

theorem loops_nonneg (E : List (Nat × Nat)) : 0 ≤ loops E := sl_nonneg fun _ _ => ind_nonneg _

theorem sl_heads (t : Nat) : ∀ E : List (Nat × Nat), sl E (fun e => ind (e.2 = t)) = co t (heads E)
  | [] => rfl
  | e :: E => by rw [sl, sl_heads t E]; rfl

theorem trees_ge {t : Nat} (ht : t < n) (h : On n E) (hn : E.Nodup) (g : Nat → Nat) :
    ((n : Rat) - E.length - co t (heads E)) * (n : Rat) ^ n ≤ n * (n * cnt (out n E) (Ok n t) (List.range n) g) := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h1 := cnt_out_ge (P := Ok n t) (B := fun e => cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase e.1) (upd g e.1 e.2))
    List.nodup_range (g := g) h hn (fun _ _ => cnt_nonneg _ _ _ _) fun _ _ _ => Rat.le_refl
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h1 hn0) hn0
  have h3 : n * (n * sl E fun e => cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase e.1) (upd g e.1 e.2)) ≤
      (E.length + co t (heads E)) * (n : Rat) ^ n := by
    rw [← sl_mul, ← sl_mul]
    refine Rat.le_trans (sl_mono fun e he => one_le ht (h e he).1 (h e he).2 g) ?_
    rw [sl_mul_right, sl_add, sl_const, sl_heads, Rat.mul_one]; exact Rat.le_refl
  rw [cayley ht] at h2
  grind

theorem trees_le {t : Nat} (ht : t < n) (h : On n E) (hn : E.Nodup) (g : Nat → Nat) :
    n * (n * (n * cnt (out n E) (Ok n t) (List.range n) g)) ≤ (n * n - n * E.length + n * loops E + 3 * (E.length * E.length)) * (n : Rat) ^ n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have hn3 : (0 : Rat) < n * n * n := Rat.mul_pos (Rat.mul_pos hn1 hn1) hn1
  have hN : (0 : Rat) ≤ (n : Rat) ^ n := Rat.pow_nonneg hn0
  -- the bound for two given values
  let Y : Rat := 3 * (n : Rat) ^ n * ((n : Rat) * n * n)⁻¹
  have hY : 0 ≤ Y := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.2 hn3))
  have hY3 : (n : Rat) * n * n * Y = 3 * (n : Rat) ^ n := by
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hn3)
    show (n : Rat) * n * n * (3 * (n : Rat) ^ n * ((n : Rat) * n * n)⁻¹) = _
    generalize ((n : Rat) * n * n)⁻¹ = z at *; grind
  have h1 := cnt_out_le (P := Ok n t) hY (g := g) (fun a b c d ha hc hac => by
    refine Rat.le_of_mul_le_mul_left ?_ hn3
    rw [hY3]
    have := two_le ht ha hc hac (upd (upd g a b) c d)
    grind) h hn
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hn3)
  have h3 : (n * E.length - n * loops E) * (n : Rat) ^ n ≤
      n * (n * (n * sl E fun e => cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase e.1) (upd g e.1 e.2))) := by
    rw [← sl_mul, ← sl_mul]
    have h4 := sl_mono (f := fun e => (1 - ind (e.1 = e.2)) * (n : Rat) ^ n) fun e he => one_ge ht (h e he).1 (h e he).2 g
    have h5 := Rat.mul_le_mul_of_nonneg_left h4 hn0
    refine Rat.le_trans ?_ h5
    rw [sl_mul_right, sl_congr (g := fun e => 1 + (-1) * ind (e.1 = e.2)) fun e _ => by grind, sl_add, sl_mul, sl_const, ← loops]
    grind
  have h4 := cayley ht g
  generalize cnt (fun _ => List.range n) (Ok n t) (List.range n) g = c0 at *
  generalize cnt (out n E) (Ok n t) (List.range n) g = c at *
  generalize (sl E fun e => cnt (fun _ => List.range n) (Ok n t) ((List.range n).erase e.1) (upd g e.1 e.2)) = s at *
  have h5 : (n : Rat) * n * n * (c0 + E.length * E.length * Y) = n * n * (n * c0) + E.length * E.length * (n * n * n * Y) := by
    clear hY3 h4; grind
  rw [h5, h4, hY3] at h2
  grind

/-- A product of numbers slightly below `N`, from above. -/
theorem prod_le {N : Rat} (hN : 0 ≤ N) {a : α → Rat} : ∀ {l : List α}, (∀ i, i ∈ l → 0 ≤ a i ∧ a i ≤ N) →
    (N + sl l a) * (pl l fun i => N - a i) ≤ N * N ^ l.length
  | [], _ => by
    show (N + 0) * 1 ≤ N * N ^ 0
    rw [Rat.pow_zero]; grind
  | i :: l, h => by
    have ih := prod_le hN (l := l) fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h1 := h i List.mem_cons_self
    have h2 : 0 ≤ sl l a := sl_nonneg fun j hj => (h j (List.mem_cons_of_mem _ hj)).1
    have h3 : 0 ≤ pl l fun i => N - a i := pl_nonneg fun j hj => by have := h j (List.mem_cons_of_mem _ hj); grind
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg h1.1 (show 0 ≤ a i + sl l a by grind)) h3
    have h5 := Rat.mul_le_mul_of_nonneg_left ih hN
    rw [List.length_cons, Rat.pow_succ, sl, pl]
    generalize (pl l fun i => N - a i) = p at *
    generalize sl l a = s at *
    generalize N ^ l.length = q at *
    grind

/-- The numbers of remaining arcs at each place. -/
theorem out_counts (E : List (Nat × Nat)) (i : Nat) : 0 ≤ co i (tails E) ∧ co i (tails E) ≤ E.length :=
  ⟨co_nonneg _ _, by have := co_le i (tails E); rwa [List.length_map] at this⟩

theorem facs_split (h : On n E) (hn : E.Nodup) (hk : E.length < n) :
    facs n (out n E) = pl (List.range n) (fun i => (n : Rat) - co i (tails E)) * pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := by
  rw [← pl_mul, facs]
  refine pl_congr fun i _ => ?_
  have := length_out h hn i
  rw [fac_pred (out_pos h hn hk i)]; grind

theorem sum_tails (h : On n E) : sl (List.range n) (fun i => co i (tails E)) = E.length := by
  rw [sum_co (fun x hx => by obtain ⟨f, hf, e⟩ := List.mem_map.1 hx; have := (h f hf).1; omega), List.length_map]

/-- The number of trails from above. -/
theorem tr_upper (h : On n E) (hn : E.Nodup) (hk : 2 * E.length < n) {K y t : Nat} (hK : K + E.length = n * n) (hy : y < n) (ht : t < n)
    (hb : Bal n (out n E) y t) :
    n * (n * (n * tr K (out n E) y)) ≤ facs n (out n E) * (n * n + 2 * (n * loops E) + 6 * (E.length * E.length)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have hk' : 2 * (E.length : Rat) ≤ n := by
    have := Rat.natCast_le_natCast.2 (Nat.le_of_lt hk)
    rw [Rat.natCast_mul] at this; exact this
  have hk0 : (0 : Rat) ≤ E.length := Rat.natCast_nonneg
  rw [tr_eq h hn (by omega) hK hy ht hb id, facs_split h hn (by omega)]
  have h1 := trees_le ht h hn id
  have h2 := prod_ge (N := n) hn0 (a := fun i => co i (tails E)) (l := List.range n) fun i _ => ⟨(out_counts E i).1, by have := (out_counts E i).2; grind⟩
  rw [sum_tails h, List.length_range] at h2
  have h3 : 0 ≤ pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := pl_nonneg fun _ _ => Rat.natCast_nonneg
  have h4 := loops_nonneg E
  have hN : (0 : Rat) ≤ (n : Rat) ^ n := Rat.pow_nonneg hn0
  generalize pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) = p at *
  generalize pl (List.range n) (fun i => (n : Rat) - co i (tails E)) = q at *
  generalize cnt (out n E) (Ok n t) (List.range n) id = c at *
  generalize (E.length : Rat) = k at *
  generalize loops E = L at *
  generalize (n : Rat) ^ n = N at *
  have hw : 0 ≤ (n : Rat) * n + 2 * (n * L) + 6 * (k * k) := by
    have := Rat.mul_nonneg hn0 hn0; have := Rat.mul_nonneg hn0 h4; have := Rat.mul_nonneg hk0 hk0; grind
  have h5 := Rat.mul_le_mul_of_nonneg_right h2 hw
  have h6 := Rat.mul_le_mul_of_nonneg_left h1 hn0
  have h7 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n : Rat) - 2 * k by grind) (show 0 ≤ n * L + 3 * (k * k) by
    have := Rat.mul_nonneg hn0 h4; have := Rat.mul_nonneg hk0 hk0; grind)) hN
  have h8 : n * (n * (n * (n * c))) ≤ n * (q * (n * n + 2 * (n * L) + 6 * (k * k))) := by grind
  have h9 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_mul_le_mul_left h8 hn1) h3
  grind

/-- The number of trails from below. -/
theorem tr_lower (h : On n E) (hn : E.Nodup) (hk : E.length < n) {K y t : Nat} (hK : K + E.length = n * n) (hy : y < n) (ht : t < n)
    (hb : Bal n (out n E) y t) :
    facs n (out n E) * (n * n - E.length * E.length - 2 * (n * co t (heads E))) ≤ n * (n * (n * tr K (out n E) y)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have hk' : (E.length : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_of_lt hk)
  have hk0 : (0 : Rat) ≤ E.length := Rat.natCast_nonneg
  have h1 := trees_ge ht h hn id
  have h0 := Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (tr_nonneg K (out n E) y)))
  rw [tr_eq h hn hk hK hy ht hb id] at h0 ⊢
  rw [facs_split h hn hk]
  have h2 := prod_le (N := n) hn0 (a := fun i => co i (tails E)) (l := List.range n) fun i _ => ⟨(out_counts E i).1, by have := (out_counts E i).2; grind⟩
  rw [sum_tails h, List.length_range] at h2
  have h3 : 0 ≤ pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) := pl_nonneg fun _ _ => Rat.natCast_nonneg
  have h3' : 0 ≤ pl (List.range n) (fun i => (n : Rat) - co i (tails E)) := pl_nonneg fun i _ => by have := (out_counts E i).2; grind
  have h4 := co_nonneg t (heads E)
  generalize pl (List.range n) (fun i => (fac ((out n E i).length - 1) : Rat)) = p at *
  generalize pl (List.range n) (fun i => (n : Rat) - co i (tails E)) = q at *
  generalize cnt (out n E) (Ok n t) (List.range n) id = c at *
  generalize (E.length : Rat) = k at *
  generalize co t (heads E) = I at *
  generalize (n : Rat) ^ n = N at *
  by_cases hI : 0 ≤ (n : Rat) - k - I
  · have h5 := Rat.mul_le_mul_of_nonneg_right h2 hI
    have h6 := Rat.mul_le_mul_of_nonneg_left h1 hn0
    have h7 := Rat.mul_nonneg (Rat.mul_nonneg h3' h4) (show 0 ≤ (n : Rat) - k by grind)
    have h8 : q * (n * n - k * k - 2 * (n * I)) ≤ n * (n * (n * c)) := by grind
    have h9 := Rat.mul_le_mul_of_nonneg_left h8 h3
    grind
  · -- the left side is not positive
    have h5 := Rat.mul_nonneg hn0 (show 0 ≤ I - ((n : Rat) - k) by grind)
    have h6 := sq_nonneg ((n : Rat) - k)
    have h7 := Rat.mul_nonneg (Rat.mul_nonneg h3' h3) (show 0 ≤ -((n : Rat) * n - k * k - 2 * (n * I)) by grind)
    grind
where
  sq_nonneg (x : Rat) : 0 ≤ x * x := by
    rcases Rat.le_total (a := 0) (b := x) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

end

end

section
variable {α : Type}

/-! ### Words and missing arcs -/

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

theorem eq_le {a b : Rat} (h : a = b) : a ≤ b := by rw [h]; exact Rat.le_refl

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

theorem trails_le (hE : IsWord (arcs n) k E) (hK : K + k = n * n) {c w : Rat} (hw : 0 ≤ w)
    (hc : E.Nodup → ∀ y t, y < n → t < n → Bal n (out n E) y t → c * tr K (out n E) y ≤ facs n (out n E) * w) :
    c * (ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y) ≤ (fac n : Rat) ^ n * (w * (eta n (tails E) * bl n E)) := by
  have hr : 0 ≤ (fac n : Rat) ^ n * (w * (eta n (tails E) * bl n E)) :=
    Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.mul_nonneg hw (Rat.mul_nonneg (eta_nonneg n _) (bl_nonneg n E)))
  by_cases hn : E.Nodup
  · have hon := on_of_word hE
    have h0 : (fac n : Rat) ^ n * (w * (eta n (tails E) * bl n E)) = facs n (out n E) * w * bl n E := by rw [facs_out hon hn]; grind
    rw [h0, ind_true hn, Rat.one_mul, ← sl_mul, bl, ← sl_mul]
    refine sl_mono fun y hy => ?_
    have hy' := List.mem_range.1 hy
    have hf : 0 ≤ facs n (out n E) * w := Rat.mul_nonneg (pl_nonneg fun _ _ => Rat.natCast_nonneg) hw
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

/-- The number of the same pairs `y`, `t`, each of them counted with the number of removed arcs that end in `t`. -/
noncomputable def bw (n : Nat) (E : List (Nat × Nat)) : Rat :=
  sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) * co t (heads E)

theorem bw_nonneg (n : Nat) (E : List (Nat × Nat)) : 0 ≤ bw n E :=
  sl_nonneg fun _ _ => sl_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (co_nonneg _ _)

theorem trails_ge (hE : IsWord (arcs n) k E) (hK : K + k = n * n) (hk : k < n) :
    (fac n : Rat) ^ n * (ind E.Nodup * (eta n (tails E) * ((n * n - k * k) * bl n E - 2 * (n * bw n E)))) ≤
      n * (n * (n * (ind E.Nodup * sl (List.range n) fun y => tr K (out n E) y))) := by
  by_cases hn : E.Nodup
  · have hon := on_of_word hE
    have h1 : ∀ y, y ∈ List.range n → (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) *
        (facs n (out n E) * (n * n - k * k - 2 * (n * co t (heads E))))) ≤ n * (n * (n * tr K (out n E) y)) := by
      intro y hy
      have hy' := List.mem_range.1 hy
      by_cases h : ∃ t, t < n ∧ (y :: tails E).Perm (t :: heads E)
      · obtain ⟨t, ht, hp⟩ := h
        have h2 : ∀ t', t' ∈ List.range n → ind ((y :: tails E).Perm (t' :: heads E)) * (facs n (out n E) * (n * n - k * k - 2 * (n * co t' (heads E)))) =
            ind (t' = t) * (facs n (out n E) * (n * n - k * k - 2 * (n * co t' (heads E)))) := by
          intro t' _
          congr 1
          refine ind_congr ⟨fun h' => ?_, fun e => by rw [e]; exact hp⟩
          have h3 := (perm_iff_co.1 (h'.symm.trans hp)) t'
          have h4 : ind (t' = t') + co t' (heads E) = ind (t = t') + co t' (heads E) := h3
          rw [ind_true rfl] at h4
          refine Classical.byContradiction fun hne => ?_
          rw [ind_false fun e => hne e.symm] at h4; grind
        have h5 := tr_lower hon hn (by rw [hE.1]; exact hk) (by rw [hE.1]; exact hK) hy' ht ((bal_out hon hn hy' ht).2 hp)
        rw [hE.1] at h5
        rw [sl_congr h2, sl_eq List.nodup_range (List.mem_range.2 ht) (fun t' => facs n (out n E) * (n * n - k * k - 2 * (n * co t' (heads E))))]; exact h5
      · rw [sl_congr (g := fun _ => 0) fun t ht => by rw [ind_false fun h' => h ⟨t, List.mem_range.1 ht, h'⟩, Rat.zero_mul], sl_zero]
        have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
        exact Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 (tr_nonneg K _ _)))
    rw [ind_true hn, Rat.one_mul, Rat.one_mul]
    have h2 : (fac n : Rat) ^ n * (eta n (tails E) * ((n * n - k * k) * bl n E - 2 * (n * bw n E))) =
        sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) *
          (facs n (out n E) * (n * n - k * k - 2 * (n * co t (heads E)))) := by
      have h3 : ∀ y, y ∈ List.range n → (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) *
          (facs n (out n E) * (n * n - k * k - 2 * (n * co t (heads E))))) =
          facs n (out n E) * (n * n - k * k) * (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E))) +
          -(2 * n * facs n (out n E)) * (sl (List.range n) fun t => ind ((y :: tails E).Perm (t :: heads E)) * co t (heads E)) := fun y _ => by
        rw [← sl_mul, ← sl_mul, ← sl_add]; exact sl_congr fun t _ => by grind
      rw [sl_congr h3, sl_add, sl_mul, sl_mul, ← bl, ← bw, facs_out hon hn]; grind
    rw [h2]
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

/-- The sum over `y` that belongs to the first letter of the word. -/
noncomputable def Hb (n k : Nat) : Rat := sw (List.range n) k fun u => eta n u * sl (List.range n) fun y => wt (y :: u)

theorem sum_eta_bl (n k : Nat) : sw (arcs n) k (fun E => eta n (tails E) * bl n E) = fac (k + 1) * Hb n k := by
  rw [sum_bl, Hb, ← sw_mul]
  refine sw_congr fun u hu => ?_
  rw [sl_congr fun y hy => an_cons hu hy, sl_mul]; grind

/-- An upper bound for the number of words with `k` missing pairs, for all `k`. -/
theorem T_le (hK : K + k = n * n) : T n K ≤ (fac n : Rat) ^ n * ((k + 1 : Nat) * (n * hh n k)) := by
  have hf : (0 : Rat) < fac k := Rat.natCast_pos.2 (fac_pos k)
  refine Rat.le_of_mul_le_mul_left ?_ hf
  rw [words_missing hK]
  have h1 := sw_mono (A := arcs n) (m := k) fun E hE => trails_le (c := 1) (w := 1) hE hK (by decide) fun _ y t hy _ _ => by
    rw [Rat.one_mul, Rat.mul_one]; exact tr_le K _ y hy (out_arcs (on_of_word hE))
  rw [sw_mul, sw_mul, Rat.one_mul] at h1
  refine Rat.le_trans h1 ?_
  rw [sw_congr (G := fun E => eta n (tails E) * bl n E) fun E _ => Rat.one_mul _, sum_eta_bl]
  have h2 : Hb n k ≤ n * hh n k := by
    rw [hh, Hb, ← sw_mul]
    refine sw_mono fun u hu => ?_
    have h3 : (sl (List.range n) fun y => wt (y :: u)) ≤ sl (List.range n) fun _ => wt u := sl_mono fun y _ => wt_cons_le y u
    rw [sl_const, List.length_range] at h3
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 (eta_nonneg n u)) ?_
    grind
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := fac (k + 1))))
    (Rat.pow_nonneg (n := n) (a := (fac n : Rat)) Rat.natCast_nonneg)
  refine Rat.le_trans h4 ?_
  rw [fac_succ]; grind

/-- The weighted number of loops in the lists of `k` arcs that are balanced. -/
noncomputable def Lo (n k : Nat) : Rat := sw (arcs n) k fun E => loops E * (eta n (tails E) * bl n E)

/-- The weighted number of lists of `k` arcs with a repeated entry that are balanced. -/
noncomputable def Q (n k : Nat) : Rat := sw (arcs n) k fun E => ind (¬ E.Nodup) * (eta n (tails E) * bl n E)

/-- The weighted number of arcs that end in the last letter. -/
noncomputable def R (n k : Nat) : Rat := sw (arcs n) k fun E => eta n (tails E) * bw n E

theorem T_le_sums (hK : K + k = n * n) (hk : 2 * k < n) :
    n * (n * (n * (fac k * T n K))) ≤ (fac n : Rat) ^ n * ((n * n + 6 * (k * k)) * (fac (k + 1) * Hb n k) + 2 * (n * Lo n k)) := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h1 := sw_mono (A := arcs n) (m := k) fun E hE => trails_le (c := n * (n * n)) (w := n * n + 2 * (n * loops E) + 6 * (k * k)) hE hK (by
      have := Rat.mul_nonneg hn0 hn0; have := Rat.mul_nonneg hn0 (loops_nonneg E)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.natCast_nonneg (a := k)); grind) fun hn y t hy ht hb => by
    have h := tr_upper (on_of_word hE) hn (by rw [hE.1]; exact hk) (by rw [hE.1]; exact hK) hy ht hb
    rw [hE.1] at h
    refine Rat.le_trans (eq_le ?_) h
    grind
  rw [sw_mul, sw_mul, ← words_missing hK] at h1
  have h2 : (sw (arcs n) k fun E => (n * n + 2 * (n * loops E) + 6 * (k * k)) * (eta n (tails E) * bl n E)) =
      (n * n + 6 * (k * k)) * (fac (k + 1) * Hb n k) + 2 * (n * Lo n k) := by
    rw [← sum_eta_bl, Lo, ← sw_mul, ← sw_mul, ← sw_mul, ← sw_add]
    exact sw_congr fun E _ => by grind
  rw [h2] at h1
  refine Rat.le_trans (eq_le ?_) h1
  grind

theorem T_ge_sums (hK : K + k = n * n) (hk : k < n) :
    (fac n : Rat) ^ n * ((n * n - k * k) * (fac (k + 1) * Hb n k - Q n k) - 2 * (n * R n k)) ≤ n * (n * (n * (fac k * T n K))) := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h1 := sw_mono (A := arcs n) (m := k) fun E hE => trails_ge hE hK hk
  rw [sw_mul, sw_mul, sw_mul, sw_mul, ← words_missing hK] at h1
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg Rat.natCast_nonneg)) h1
  have h2 : (n * n - k * k) * (fac (k + 1) * Hb n k - Q n k) - 2 * (n * R n k) =
      sw (arcs n) k fun E => (n * n - k * k) * (eta n (tails E) * bl n E - ind (¬ E.Nodup) * (eta n (tails E) * bl n E)) - 2 * (n * (eta n (tails E) * bw n E)) := by
    rw [sw_congr (G := fun E => ((n * n - k * k) * (eta n (tails E) * bl n E) + -(n * n - k * k) * (ind (¬ E.Nodup) * (eta n (tails E) * bl n E))) +
      -(2 * n) * (eta n (tails E) * bw n E)) fun E _ => by grind, sw_add, sw_add, sw_mul, sw_mul, sw_mul, sum_eta_bl, ← Q, ← R]
    grind
  rw [h2]
  refine sw_mono fun E _ => ?_
  have h3 := Rat.mul_nonneg hn0 (Rat.mul_nonneg (eta_nonneg n (tails E)) (bw_nonneg n E))
  by_cases hn : E.Nodup
  · rw [ind_true hn, ind_false (by simp [hn])]; grind
  · rw [ind_false hn, ind_true hn]; grind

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

end

section
variable {α : Type}

/-! ### The weighted sums over lists of arcs -/

section
variable {n : Nat}

theorem dv_ge {c : Rat} (h0 : 0 ≤ c) (h : c < n) : 1 ≤ n * dv n c := by
  have h1 := dv_eq h
  have h2 := Rat.mul_nonneg h0 (dv_nonneg n c)
  grind

theorem co_word {k : Nat} {u : List Nat} (hu : IsWord (List.range n) k u) (y : Nat) : co y u ≤ k := by
  have := co_le y u; rwa [hu.1] at this

theorem eta_cons_ge {k : Nat} {u : List Nat} (hu : IsWord (List.range n) k u) (hk : k < n) (y : Nat) : eta n u ≤ n * eta n (y :: u) := by
  have h1 := co_word hu y
  have h2 := Rat.natCast_lt_natCast.2 hk
  have h3 := dv_ge (n := n) (co_nonneg y u) (by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (eta_nonneg n u)
  rw [eta]; grind

theorem hh_cons (n k : Nat) : hh n (k + 1) = sw (List.range n) k fun u => sl (List.range n) fun y => om n (y :: u) := by
  rw [sw_sl]; rfl

theorem Hb_le {k : Nat} (hk : k < n) : Hb n k ≤ n * hh n (k + 1) := by
  rw [Hb, hh_cons, ← sw_mul]
  refine sw_mono fun u hu => ?_
  rw [← sl_mul, ← sl_mul]
  refine sl_mono fun y _ => ?_
  have h1 := Rat.mul_le_mul_of_nonneg_right (eta_cons_ge hu hk y) (Rat.le_of_lt (wt_pos (y :: u)))
  rw [om, ← Rat.mul_assoc]; exact h1

theorem Hb_ge {k : Nat} (hk : k < n) : n * (n * hh n (k + 1)) ≤ n * Hb n k + k * hh n k := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  rw [Hb, hh_cons, hh, ← sw_mul, ← sw_mul, ← sw_mul, ← sw_mul, ← sw_add]
  refine sw_mono fun u hu => ?_
  have h0 : (k : Rat) = sl (List.range n) fun y => co y u := by rw [sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1]
  rw [h0, ← sl_mul, ← sl_mul, ← sl_mul, ← sl_mul, ← sl_mul_right, ← sl_add]
  refine sl_mono fun y _ => ?_
  have h1 := co_word hu y
  have h2 := Rat.natCast_lt_natCast.2 hk
  have h3 := dv_eq (n := n) (c := co y u) (by grind)
  have h4 : (n : Rat) * qq n (co y u) ≤ 1 := by rw [co_count]; exact qq_le
  have h5 := Rat.mul_le_mul_of_nonneg_left h4 (Rat.mul_nonneg (co_nonneg y u) (om_nonneg n u))
  have h6 : n * om n (y :: u) = eta n u * wt (y :: u) + co y u * om n (y :: u) := by
    have e : om n (y :: u) = eta n u * dv n (co y u) * wt (y :: u) := rfl
    rw [e]
    have : n * (eta n u * dv n (co y u) * wt (y :: u)) = (((n : Rat) - co y u) * dv n (co y u)) * (eta n u * wt (y :: u)) +
      co y u * (eta n u * dv n (co y u) * wt (y :: u)) := by clear h3; grind
    rw [this, h3, Rat.one_mul]
  rw [h6, om_cons]
  show _ ≤ n * (eta n u * wt (y :: u)) + co y u * om n u
  grind

/-- A sum over the letters of a word. -/
theorem sl_co {A : List α} (hA : A.Nodup) (g : α → Rat) : ∀ {u : List α}, (∀ x, x ∈ u → x ∈ A) → sl u g = sl A fun x => g x * co x u
  | [], _ => by rw [sl, sl_congr (g := fun _ => 0) fun x _ => by rw [co, Rat.mul_zero], sl_zero]
  | y :: u, h => by
    rw [sl, sl_co hA g fun x hx => h x (List.mem_cons_of_mem _ hx), ← sl_eq hA (h y List.mem_cons_self) g, ← sl_add]
    refine sl_congr fun x _ => ?_
    rw [co, ind_congr (p := x = y) (q := y = x) eq_comm]; grind

theorem sl_arcs (n : Nat) (G : Nat × Nat → Rat) : sl (arcs n) G = sl (List.range n) fun a => sl (List.range n) fun b => G (a, b) := by
  rw [arcs, sl_flatMap]; exact sl_congr fun a _ => sl_map _ _ _

theorem eta_sym (n : Nat) : Sym (eta n) := by
  intro u v h
  have h1 := om_sym n u v h
  rw [om, om, wt_sym u v h] at h1
  have h2 := wt_pos v
  exact cancel h2 (by rw [Rat.mul_comm, h1, Rat.mul_comm])

theorem etabl_sym (n : Nat) : Sym fun E : List (Nat × Nat) => eta n (tails E) * bl n E := fun E F h => by
  show eta n (tails E) * bl n E = eta n (tails F) * bl n F
  rw [bl_sym n E F h, eta_sym n _ _ (h.map Prod.fst)]

theorem bl_loop (n a : Nat) (E : List (Nat × Nat)) : bl n ((a, a) :: E) = bl n E := by
  refine sl_congr fun y _ => sl_congr fun t _ => ind_congr ?_
  show (y :: a :: tails E).Perm (t :: a :: heads E) ↔ _
  constructor
  · intro h; exact (List.perm_cons a).1 (((List.Perm.swap _ _ _).trans h).trans (List.Perm.swap _ _ _))
  · intro h; exact ((List.Perm.swap _ _ _).trans (h.cons a)).trans (List.Perm.swap _ _ _)

/-- Loops among the removed arcs are rare. -/
theorem Lo_le {m : Nat} (hm : m < n) : ((n : Rat) - m) * Lo n (m + 1) ≤ (m + 1 : Nat) * (n * (fac (m + 1) * Hb n m)) := by
  have h1 : Lo n (m + 1) = (m + 1 : Nat) * sl (List.range n) fun a => sw (arcs n) m fun E => dv n (co a (tails E)) * (eta n (tails E) * bl n E) := by
    have h2 : ∀ E, IsWord (arcs n) (m + 1) E → loops E * (eta n (tails E) * bl n E) =
        sl (arcs n) fun e => ind (e.1 = e.2) * (co e E * (eta n (tails E) * bl n E)) := fun E hE => by
      rw [loops, sl_co (nodup_arcs n) _ hE.2, ← sl_mul_right]; exact sl_congr fun e _ => by grind
    rw [Lo, sw_congr h2, sw_sl, sl_congr fun e he => (sw_mul (ind (e.1 = e.2)) _ _).trans
      (congrArg _ (sw_count (nodup_arcs n) he m _ (etabl_sym n))), sl_arcs, ← sl_mul]
    refine sl_congr fun a ha => ?_
    rw [sl_congr (g := fun b => ind (b = a) * ((m + 1 : Nat) * sw (arcs n) m fun E => eta n (a :: tails E) * bl n ((a, b) :: E))) fun b _ => ?_,
      sl_eq List.nodup_range ha fun b => (m + 1 : Nat) * sw (arcs n) m fun E => eta n (a :: tails E) * bl n ((a, b) :: E)]
    · congr 1
      refine sw_congr fun E _ => ?_
      rw [bl_loop, eta]; grind
    · rw [ind_congr (p := (a, b).1 = (a, b).2) (q := b = a) eq_comm]; rfl
  have hw : (m : Rat) < n := Rat.natCast_lt_natCast.2 hm
  have h2 : ((n : Rat) - m) * (sl (List.range n) fun a => sw (arcs n) m fun E => dv n (co a (tails E)) * (eta n (tails E) * bl n E)) ≤
      n * (fac (m + 1) * Hb n m) := by
    rw [← sl_mul]
    refine Rat.le_trans (sl_mono (g := fun _ => fac (m + 1) * Hb n m) fun a _ => ?_) (by rw [sl_const, List.length_range]; exact Rat.le_refl)
    rw [← sw_mul, ← sum_eta_bl]
    refine sw_mono fun E hE => ?_
    have h3 := (out_counts E a).2
    rw [hE.1] at h3
    have h4 := dv_eq (n := n) (c := co a (tails E)) (by grind)
    have h5 := Rat.mul_le_mul_of_nonneg_right (show ((n : Rat) - m) * dv n (co a (tails E)) ≤ 1 by
      rw [← h4]; exact Rat.mul_le_mul_of_nonneg_right (by grind) (dv_nonneg _ _)) (Rat.mul_nonneg (eta_nonneg n (tails E)) (bl_nonneg n E))
    rw [Rat.one_mul, Rat.mul_assoc] at h5; exact h5
  rw [h1]
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := m + 1))
  refine Rat.le_trans (eq_le ?_) h3
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm ((n : Rat) - m)]

theorem Lo_zero (n : Nat) : Lo n 0 = 0 := by rw [Lo, sw, loops, sl, Rat.zero_mul]

/-- Lists in which an arc occurs twice. -/
theorem balanced_twice (n m : Nat) (ψ : List Nat → Rat) : (sl (arcs n) fun e => sw (arcs n) m fun E => ψ (tails E) * bl n (e :: e :: E)) =
    fac (m + 1) * sw (List.range n) m fun u => ψ u * sl (List.range n) fun y => sl (List.range n) fun a => xx n (a :: a :: y :: u) * wt (a :: a :: y :: u) := by
  have h1 : ∀ a, a ∈ List.range n → (sl (List.range n) fun b => sw (arcs n) m fun E => ψ (tails E) * bl n ((a, b) :: (a, b) :: E)) =
      fac (m + 1) * sw (List.range n) m fun u => ψ u * sl (List.range n) fun y => xx n (a :: a :: y :: u) * wt (a :: a :: y :: u) := by
    intro a ha
    have h2 : ∀ b, b ∈ List.range n → sw (arcs n) m (fun E => ψ (tails E) * bl n ((a, b) :: (a, b) :: E)) =
        sw (List.range n) m fun u => ψ u * sl (List.range n) fun y => sw (List.range n) (m + 1) fun v => ind ((y :: a :: a :: u).Perm (b :: b :: v)) := by
      intro b _
      rw [arcs, sw_zip]
      refine sw_congr fun u hu => ?_
      have h3 : ∀ v, IsWord (List.range n) m v → ψ (tails (u.zip v)) * bl n ((a, b) :: (a, b) :: u.zip v) =
          ψ u * sl (List.range n) fun y => sl (List.range n) fun t => ind ((y :: a :: a :: u).Perm (b :: b :: t :: v)) := by
        intro v hv
        have h4 : tails (u.zip v) = u := List.map_fst_zip (by rw [hu.1, hv.1]; exact Nat.le_refl m)
        have h5 : heads (u.zip v) = v := List.map_snd_zip (by rw [hu.1, hv.1]; exact Nat.le_refl m)
        rw [h4]
        congr 1
        refine sl_congr fun y _ => sl_congr fun t _ => ind_congr ?_
        show (y :: a :: a :: tails (u.zip v)).Perm (t :: b :: b :: heads (u.zip v)) ↔ _
        rw [h4, h5]
        have h6 : (t :: b :: b :: v).Perm (b :: b :: t :: v) := (List.Perm.swap b t (b :: v)).trans ((List.Perm.swap b t v).cons b)
        exact ⟨fun h => h.trans h6, fun h => h.trans h6.symm⟩
      rw [sw_congr h3, sw_mul, sw_sl]
      congr 1
      exact sl_congr fun y _ => sw_sl _ _ _
    rw [sl_congr h2, ← sw_sl, ← sw_mul]
    refine sw_congr fun u hu => ?_
    rw [sl_mul, ← sl_comm]
    have h3 : (sl (List.range n) fun y => sl (List.range n) fun b => sw (List.range n) (m + 1) fun v => ind ((y :: a :: a :: u).Perm (b :: b :: v))) =
        fac (m + 1) * sl (List.range n) fun y => xx n (a :: a :: y :: u) * wt (a :: a :: y :: u) := by
      rw [← sl_mul]
      refine sl_congr fun y hy => ?_
      rw [twice_eq (((hu.cons ha).cons ha).cons hy)]
      have h7 : (y :: a :: a :: u).Perm (a :: a :: y :: u) := (List.Perm.swap a y (a :: u)).trans ((List.Perm.swap a y u).cons a)
      rw [xx_sym n _ _ h7, wt_sym _ _ h7]
    rw [h3]; grind
  rw [sl_arcs n fun e => sw (arcs n) m fun E => ψ (tails E) * bl n (e :: e :: E), sl_congr h1, sl_mul, ← sw_sl]
  congr 1
  refine sw_congr fun u _ => ?_
  rw [sl_mul, sl_comm]

theorem Q_le {m : Nat} (hm : 2 * (m + 2) ≤ n) : Q n (m + 2) ≤ 2 * ((m + 1 : Nat) * (fac (m + 2) * (zz n (m + 1) / 2 + hh n (m + 1)))) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have h1 := repeated_le (nodup_arcs n) m (etabl_sym n) fun E => Rat.mul_nonneg (eta_nonneg n _) (bl_nonneg n E)
  -- the weight of the repeated arc
  have h2 : n * (n * sl (arcs n) fun e => sw (arcs n) m fun E => eta n (tails (e :: e :: E)) * bl n (e :: e :: E)) ≤
      4 * sl (arcs n) fun e => sw (arcs n) m fun E => eta n (tails E) * bl n (e :: e :: E) := by
    rw [← sl_mul, ← sl_mul, ← sl_mul]
    refine sl_mono fun e _ => ?_
    rw [← sw_mul, ← sw_mul, ← sw_mul]
    refine sw_mono fun E hE => ?_
    have h3 := (out_counts E e.1).2
    rw [hE.1] at h3
    have h4 := co_nonneg e.1 (tails E)
    have h5 : (2 : Rat) * (m + 2) ≤ n := by
      have := Rat.natCast_le_natCast.2 hm
      rw [Rat.natCast_mul, Rat.natCast_add] at this; exact this
    have h6 := dv_eq (n := n) (c := co e.1 (tails E)) (by grind)
    have h7 := dv_eq (n := n) (c := co e.1 (tails E) + 1) (by grind)
    have h8 := dv_nonneg n (co e.1 (tails E))
    have h9 := dv_nonneg n (co e.1 (tails E) + 1)
    have e1 : eta n (tails (e :: e :: E)) = eta n (tails E) * dv n (co e.1 (tails E)) * dv n (co e.1 (tails E) + 1) := by
      show eta n (e.1 :: e.1 :: tails E) = _
      rw [eta, eta, co, ind_true rfl, Rat.add_comm 1]
    rw [e1]
    generalize co e.1 (tails E) = c at *
    generalize dv n c = d1 at *
    generalize dv n (c + 1) = d2 at *
    have h10 : n * d1 ≤ 2 := by
      have := Rat.mul_nonneg h8 (show 0 ≤ (n : Rat) - 2 * c by grind); grind
    have h11 : n * d2 ≤ 2 := by
      have := Rat.mul_nonneg h9 (show 0 ≤ (n : Rat) - 2 * (c + 1) by grind); grind
    have h12 : (n * d1) * (n * d2) ≤ 4 := by
      have h13 := Rat.mul_le_mul_of_nonneg_left h11 (Rat.mul_nonneg hn0 h8)
      grind
    have h13 := Rat.mul_le_mul_of_nonneg_right h12 (Rat.mul_nonneg (eta_nonneg n (tails E)) (bl_nonneg n (e :: e :: E)))
    clear h6 h7; grind
  rw [balanced_twice] at h2
  have h3 : (sw (List.range n) m fun u => eta n u * sl (List.range n) fun y => sl (List.range n) fun a => xx n (a :: a :: y :: u) * wt (a :: a :: y :: u)) ≤
      n * (n * (zz n (m + 1) / 2 + hh n (m + 1))) := by
    have e1 : zz n (m + 1) / 2 + hh n (m + 1) = sw (List.range n) m fun u => sl (List.range n) fun y => (xx n (y :: u) / 2 + 1) * om n (y :: u) := by
      rw [sw_sl, zz, hh, sw, sw]
      have : (sl (List.range n) fun x => sw (List.range n) m fun u => xx n (x :: u) * om n (x :: u)) / 2 =
          sl (List.range n) fun x => sw (List.range n) m fun u => 1 / 2 * (xx n (x :: u) * om n (x :: u)) := by
        rw [sl_congr fun x _ => sw_mul (1 / 2) m _, sl_mul]; grind
      rw [this, ← sl_add]
      refine sl_congr fun x _ => ?_
      rw [← sw_add]
      exact sw_congr fun u _ => by rw [om]; grind
    rw [e1, ← sw_mul, ← sw_mul]
    refine sw_mono fun u hu => ?_
    rw [← sl_mul, ← sl_mul, ← sl_mul]
    refine sl_mono fun y _ => ?_
    have h4 := Rat.mul_le_mul_of_nonneg_left (two_front (n := n) (y :: u)) (eta_nonneg n u)
    refine Rat.le_trans h4 ?_
    have h5 := xx_nonneg n (y :: u)
    have h6 := Rat.mul_le_mul_of_nonneg_right (eta_cons_ge hu (show m < n by omega) y)
      (Rat.mul_nonneg hn0 (Rat.mul_nonneg (show 0 ≤ xx n (y :: u) / 2 + 1 by grind) (Rat.le_of_lt (wt_pos (y :: u)))))
    rw [om]; grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := fac (m + 1)))
  have h5 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left h4 (show (0 : Rat) ≤ 4 by decide)))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  have h6 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hn0 hn0)
  rw [show (sw (arcs n) (m + 2) fun u => ind (¬ u.Nodup) * (eta n (tails u) * bl n u)) = Q n (m + 2) from rfl] at h6
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos hn1 hn1)
  rw [fac_succ (m + 1)]
  generalize (sl (arcs n) fun e => sw (arcs n) m fun E => eta n (tails (e :: e :: E)) * bl n (e :: e :: E)) = s at *
  generalize zz n (m + 1) / 2 + hh n (m + 1) = z at *
  generalize Q n (m + 2) = q at *
  have e2 : ((m + 1 + 1 : Nat) : Rat) = (m + 2 : Nat) := rfl
  rw [e2]
  grind

theorem Q_small (n : Nat) {k : Nat} (hk : k < 2) : Q n k = 0 := by
  rw [Q, ← sw_zero (arcs n) k]
  refine sw_congr fun E hE => ?_
  have : E.Nodup := by
    match E, hE.1 with
    | [], _ => exact List.nodup_nil
    | [e], _ => exact List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
    | _ :: _ :: _, h => simp at h; omega
  rw [ind_false (by simp [this]), Rat.zero_mul]

theorem R_zero (n : Nat) : R n 0 = 0 := by
  rw [R, sw, bw, sl_congr (g := fun _ => 0) fun y _ => ?_, sl_zero, Rat.mul_zero]
  rw [sl_congr (g := fun _ => 0) fun t _ => ?_, sl_zero]
  exact Rat.mul_zero _

/-- Few removed arcs end in the last letter. -/
theorem R_le {m : Nat} (hm : m + 1 < n) : R n (m + 1) ≤ fac (m + 1) * (n * zz n (m + 2)) := by
  have h1 : R n (m + 1) = fac (m + 1) * sw (List.range n) (m + 1) fun u => sl (List.range n) fun y => eta n u * (xx n (y :: u) * wt (y :: u)) := by
    rw [R, arcs, sw_zip, ← sw_mul]
    refine sw_congr fun u hu => ?_
    have h2 : ∀ v, IsWord (List.range n) (m + 1) v → eta n (tails (u.zip v)) * bw n (u.zip v) =
        eta n u * sl (List.range n) fun y => sl (List.range n) fun t => co t v * ind ((y :: u).Perm (t :: v)) := by
      intro v hv
      have h4 : tails (u.zip v) = u := List.map_fst_zip (by rw [hu.1, hv.1]; exact Nat.le_refl _)
      have h5 : heads (u.zip v) = v := List.map_snd_zip (by rw [hu.1, hv.1]; exact Nat.le_refl _)
      rw [bw, h4, h5]
      congr 1
      exact sl_congr fun y _ => sl_congr fun t _ => Rat.mul_comm _ _
    rw [sw_congr h2, sw_mul, sw_sl, ← sl_mul, ← sl_mul]
    refine sl_congr fun y hy => ?_
    rw [sw_sl, sl_congr fun t ht => sw_count List.nodup_range ht m (fun v => ind ((y :: u).Perm (t :: v))) ((an_sym (y :: u)).cons t), sl_mul,
      twice_eq (hu.cons hy), fac_succ m]
    grind
  rw [h1]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  have e : zz n (m + 2) = sw (List.range n) (m + 1) fun u => sl (List.range n) fun y => xx n (y :: u) * om n (y :: u) := by rw [sw_sl]; rfl
  rw [e, ← sw_mul]
  refine sw_mono fun u hu => ?_
  rw [← sl_mul]
  refine sl_mono fun y _ => ?_
  have h2 := Rat.mul_le_mul_of_nonneg_right (eta_cons_ge hu hm y) (Rat.mul_nonneg (xx_nonneg n (y :: u)) (Rat.le_of_lt (wt_pos (y :: u))))
  rw [om]; grind

end

end

section
variable {α : Type}

/-! ### The recursion to second order -/

theorem nat_two (m : Nat) : 0 ≤ (m : Rat) * (m - 1) := by
  match m with
  | 0 => rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact Rat.le_refl
  | m + 1 =>
    have h : (0 : Rat) ≤ m := Rat.natCast_nonneg
    rw [natCast_succ]; exact Rat.mul_nonneg (by grind) (by grind)

theorem nat_four (m : Nat) : 0 ≤ (m : Rat) * (m - 1) * (m - 2) * (m - 3) := by
  match m with
  | 0 => rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl
  | 1 => rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  | 2 => rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind
  | m + 3 =>
    have h : (0 : Rat) ≤ m := Rat.natCast_nonneg
    have e : ((m + 3 : Nat) : Rat) = m + 3 := by rw [Rat.natCast_add]; rfl
    rw [e]; exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)) (by grind)

/-- The first four terms of the expansion of `1 / (m + 1)` in binomial coefficients. -/
theorem inv_ge_three (m : Nat) : 1 - (m : Rat) / 2 + (m : Rat) * (m - 1) / 6 - (m : Rat) * (m - 1) * (m - 2) / 24 ≤ ((m : Rat) + 1)⁻¹ := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have h1 := inv_eq h0
  have h2 : 0 < (m : Rat) + 1 := by grind
  refine Rat.le_of_mul_le_mul_left ?_ h2
  rw [h1]
  have := nat_four m
  grind

theorem qq_inv {n : Nat} {c : Rat} (h0 : 0 ≤ c) (h : c < n) : (c + 1)⁻¹ ≤ n * qq n c := by
  have h1 := Rat.mul_le_mul_of_nonneg_right (dv_ge h0 h) (Rat.le_of_lt (Rat.inv_pos.2 (show 0 < c + 1 by grind)))
  rw [Rat.one_mul] at h1
  rw [qq, ← Rat.mul_assoc]; exact h1

/-- The factor for two equal letters, from below. -/
theorem qq_two_ge {n m : Nat} (h : m + 1 < n) : 1 / 2 - (m : Rat) / 3 ≤ (n * qq n (m : Rat)) * (n * qq n ((m : Rat) + 1)) := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have h1 : (m : Rat) + 1 < n := by rw [← natCast_succ]; exact Rat.natCast_lt_natCast.2 h
  have h2 := qq_inv (n := n) h0 (by grind)
  have h3 := qq_inv (n := n) (c := (m : Rat) + 1) (by grind) h1
  have h4 := inv_eq h0
  have h5 := inv_eq (c := (m : Rat) + 1) (by grind)
  have h6 := Rat.le_of_lt (Rat.inv_pos.2 (show 0 < (m : Rat) + 1 by grind))
  have h7 := Rat.le_of_lt (Rat.inv_pos.2 (show 0 < (m : Rat) + 1 + 1 by grind))
  have h8 : ((m : Rat) + 1)⁻¹ * ((m : Rat) + 1 + 1)⁻¹ ≤ (n * qq n (m : Rat)) * (n * qq n ((m : Rat) + 1)) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h2 h7) (Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_trans h6 h2))
  refine Rat.le_trans ?_ h8
  refine Rat.le_of_mul_le_mul_left ?_ (show 0 < ((m : Rat) + 1) * (m + 1 + 1) from Rat.mul_pos (by grind) (by grind))
  have e : ((m : Rat) + 1) * (m + 1 + 1) * (((m : Rat) + 1)⁻¹ * ((m : Rat) + 1 + 1)⁻¹) = 1 := by
    have : ((m : Rat) + 1) * (m + 1 + 1) * (((m : Rat) + 1)⁻¹ * ((m : Rat) + 1 + 1)⁻¹) =
        (((m : Rat) + 1) * ((m : Rat) + 1)⁻¹) * ((m + 1 + 1) * ((m : Rat) + 1 + 1)⁻¹) := by clear h4 h5; grind
    rw [this, h4, h5, Rat.one_mul]
  rw [e]
  have h9 := Rat.mul_nonneg (nat_two m) (show 0 ≤ 2 * (m : Rat) + 5 by grind)
  grind

/-- The factor for two equal letters, from above. -/
theorem qq_two_le {n m : Nat} (h : 2 * (m + 1) ≤ n) : n * ((n * qq n (m : Rat)) * (n * qq n ((m : Rat) + 1))) ≤ n / 2 + (m + 1) := by
  have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h1 : 2 * ((m : Rat) + 1) ≤ n := by
    have := Rat.natCast_le_natCast.2 h
    rw [Rat.natCast_mul, natCast_succ m] at this; exact this
  have h2 : (n : Rat) * qq n (m : Rat) ≤ 1 := qq_le
  have h3 := qq_eq (n := n) (c := (m : Rat) + 1) (by grind) (by grind)
  have h4 := qq_nonneg n (c := (m : Rat) + 1) (by grind)
  have h5 : n * (n * qq n ((m : Rat) + 1)) ≤ n / 2 + (m + 1) := by
    have hp : 0 < ((n : Rat) - (m + 1)) * (m + 1 + 1) := Rat.mul_pos (by grind) (by grind)
    refine Rat.le_of_mul_le_mul_left ?_ hp
    have e : ((n : Rat) - (m + 1)) * (m + 1 + 1) * (n * (n * qq n ((m : Rat) + 1))) = n * n := by
      have : ((n : Rat) - (m + 1)) * (m + 1 + 1) * (n * (n * qq n ((m : Rat) + 1))) = n * n * (((n : Rat) - (m + 1)) * (m + 1 + 1) * qq n ((m : Rat) + 1)) := by
        clear h3; grind
      rw [this, h3, Rat.mul_one]
    rw [e]
    have h6 := Rat.mul_nonneg h0 (Rat.mul_nonneg hn0 hn0)
    have h7 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (m : Rat) + 1 by grind) (show 0 ≤ (m : Rat) + 2 by grind)) (show 0 ≤ (n : Rat) - 2 * (m + 1) by grind)
    clear h2 h3 h4 e
    grind
  have h6 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 h4))
  refine Rat.le_trans (Rat.le_trans (eq_le ?_) h6) (by rw [Rat.one_mul]; exact h5)
  grind

/-- Marking three places with the letter `x`. -/
theorem sw_count_three {A : List α} (hA : A.Nodup) {x : α} (hx : x ∈ A) (m : Nat) (F : List α → Rat) (hF : Sym F) :
    sw A (m + 3) (fun u => co x u * (co x u - 1) * (co x u - 2) * F u) =
      (m + 3 : Nat) * ((m + 2 : Nat) * ((m + 1 : Nat) * sw A m (fun u => F (x :: x :: x :: u)))) := by
  have h1 := sw_count hA hx (m + 2) (fun u => (co x u - 1) * (co x u - 2) * F u) fun u v e => by
    show (co x u - 1) * (co x u - 2) * F u = (co x v - 1) * (co x v - 2) * F v
    rw [co_perm x u v e, hF u v e]
  have h2 := sw_count_two hA hx m (fun u => F (x :: u)) (hF.cons x)
  rw [sw_congr (G := fun u => co x u * ((co x u - 1) * (co x u - 2) * F u)) (fun u _ => by grind)]
  rw [h1, sw_congr (G := fun u => co x u * (co x u - 1) * F (x :: u)) (fun u _ => by rw [co, ind_true rfl]; grind), h2]

section
variable {n : Nat}

/-- The sum of the weights times the numbers of triples of places with the same letter. -/
noncomputable def z3 (n k : Nat) : Rat := sw (List.range n) k fun u => (sl (List.range n) fun b => co b u * (co b u - 1) * (co b u - 2)) * om n u

theorem zz_eq (n m : Nat) : zz n (m + 2) = (m + 2 : Nat) * ((m + 1 : Nat) * sw (List.range n) m fun u =>
    om n u * sl (List.range n) fun b => qq n (co b u) * qq n (co b u + 1)) := by
  have h : ∀ u, IsWord (List.range n) m u → (om n u * sl (List.range n) fun b => qq n (co b u) * qq n (co b u + 1)) =
      sl (List.range n) fun b => om n (b :: b :: u) := fun u _ => by
    rw [← sl_mul]; refine sl_congr fun b _ => ?_
    rw [om_cons, om_cons, co, ind_true rfl, Rat.add_comm 1, Rat.mul_assoc]
  rw [sw_congr h, sw_sl, ← sl_mul, ← sl_mul, sl_congr fun b hb => (sw_count_two List.nodup_range hb m (om n) (om_sym n)).symm, ← sw_sl, zz]
  exact sw_congr fun u _ => (sl_mul_right _ _ _).symm

theorem zz_lower {m : Nat} (hm : m + 1 < n) :
    (m + 2 : Nat) * ((m + 1 : Nat) * (((n : Rat) / 2 - m / 3) * hh n m)) ≤ n * (n * zz n (m + 2)) := by
  have h1 : ((n : Rat) / 2 - m / 3) * hh n m ≤ n * (n * sw (List.range n) m fun u =>
      om n u * sl (List.range n) fun b => qq n (co b u) * qq n (co b u + 1)) := by
    rw [hh, ← sw_mul, ← sw_mul, ← sw_mul]
    refine sw_mono fun u hu => ?_
    have h2 : (sl (List.range n) fun b => 1 / 2 + (-1 / 3) * co b u) ≤ sl (List.range n) fun b => n * (n * (qq n (co b u) * qq n (co b u + 1))) := sl_mono fun b _ => by
      have h3 := co_word hu b
      rw [co_count] at h3
      have h4 := Rat.natCast_le_natCast.1 h3
      have h5 := qq_two_ge (n := n) (m := u.count b) (by omega)
      rw [co_count]
      refine Rat.le_trans (Rat.le_trans (eq_le ?_) h5) (eq_le ?_) <;> grind
    rw [sl_add, sl_mul, sl_const, List.length_range, sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1, sl_mul, sl_mul] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (om_nonneg n u)
    show _ * om n u ≤ _
    grind
  rw [zz_eq]
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  grind

theorem zz_upper {m : Nat} (hm : 2 * (m + 1) ≤ n) :
    n * (n * zz n (m + 2)) ≤ (m + 2 : Nat) * ((m + 1 : Nat) * (((n : Rat) / 2 + 2) * hh n m)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hmn : (m : Rat) ≤ n := Rat.natCast_le_natCast.2 (by omega)
  have h1 : n * (n * sw (List.range n) m fun u => om n u * sl (List.range n) fun b => qq n (co b u) * qq n (co b u + 1)) ≤
      ((n : Rat) / 2 + 2) * hh n m := by
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    rw [hh, ← sw_mul, ← sw_mul, ← sw_mul, ← sw_mul, ← sw_mul]
    refine sw_mono fun u hu => ?_
    have h2 : (sl (List.range n) fun b => n * (n * (n * (qq n (co b u) * qq n (co b u + 1))))) ≤ sl (List.range n) fun b => ((n : Rat) / 2 + 1) + co b u := sl_mono fun b _ => by
      have h3 := co_word hu b
      rw [co_count] at h3
      have h4 := Rat.natCast_le_natCast.1 h3
      have h5 := qq_two_le (n := n) (m := u.count b) (by omega)
      rw [co_count]
      refine Rat.le_trans (Rat.le_trans (eq_le ?_) h5) (eq_le ?_) <;> grind
    rw [sl_add, sl_const, List.length_range, sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1, sl_mul, sl_mul, sl_mul] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h2 (show (n : Rat) * (n / 2 + 1) + m ≤ n * (n / 2 + 2) by grind)) (om_nonneg n u)
    show _ ≤ n * (_ * om n u)
    grind
  rw [zz_eq]
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1)))
  grind

theorem z3_le (hn : 0 < n) (m : Nat) : n * (n * z3 n (m + 3)) ≤ (m + 3 : Nat) * ((m + 2 : Nat) * ((m + 1 : Nat) * hh n m)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h1 : z3 n (m + 3) = (m + 3 : Nat) * ((m + 2 : Nat) * ((m + 1 : Nat) * sl (List.range n) fun b => sw (List.range n) m fun u => om n (b :: b :: b :: u))) := by
    rw [← sl_mul, ← sl_mul, ← sl_mul, sl_congr fun b hb => (sw_count_three List.nodup_range hb m (om n) (om_sym n)).symm, ← sw_sl, z3]
    exact sw_congr fun u _ => (sl_mul_right _ _ _).symm
  have h2 : n * (n * (sl (List.range n) fun b => sw (List.range n) m fun u => om n (b :: b :: b :: u))) ≤ hh n m := by
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    rw [← sl_mul, ← sl_mul, ← sl_mul]
    refine Rat.le_trans (sl_mono (g := fun _ => hh n m) fun b _ => ?_) (by rw [sl_const, List.length_range]; exact Rat.le_refl)
    rw [← sw_mul, ← sw_mul, ← sw_mul, hh]
    refine sw_mono fun u _ => ?_
    have h3 : (n : Rat) * qq n (co b u) ≤ 1 := by rw [co_count]; exact qq_le
    have h4 : (n : Rat) * qq n (co b (b :: u)) ≤ 1 := by rw [co_count]; exact qq_le
    have h5 : (n : Rat) * qq n (co b (b :: b :: u)) ≤ 1 := by rw [co_count]; exact qq_le
    have h6 := Rat.mul_nonneg (Rat.le_of_lt hn1) (qq_nonneg n (co_nonneg b u))
    have h7 := Rat.mul_nonneg (Rat.le_of_lt hn1) (qq_nonneg n (co_nonneg b (b :: u)))
    have h8 := Rat.mul_le_mul_of_nonneg_left h4 h6
    have h9 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.mul_nonneg h6 h7)
    have h10 := Rat.mul_le_mul_of_nonneg_left (show (n * qq n (co b u)) * (n * qq n (co b (b :: u))) * (n * qq n (co b (b :: b :: u))) ≤ 1 by grind) (om_nonneg n u)
    rw [om_cons, om_cons, om_cons]
    show _ ≤ om n u
    grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 3)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := m + 2)) (Rat.natCast_nonneg (a := m + 1))))
  rw [h1]; grind

theorem z3_small (n : Nat) {k : Nat} (hk : k < 3) : z3 n k = 0 := by
  rw [z3, ← sw_zero (List.range n) k]
  refine sw_congr fun u hu => ?_
  rw [sl_congr (g := fun _ => 0) fun b _ => ?_, sl_zero, Rat.zero_mul]
  have h1 := co_word hu b
  rw [co_count] at h1 ⊢
  have h2 := Rat.natCast_le_natCast.1 h1
  have h3 : u.count b = 0 ∨ u.count b = 1 ∨ u.count b = 2 := by omega
  rcases h3 with h | h | h <;> rw [h]
  · rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  · rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind

theorem hh_ge_three {k : Nat} (hk : k < n) : ((n : Rat) - (k : Rat) / 2) * hh n k + zz n k / 6 - z3 n k / 24 ≤ n * hh n (k + 1) := by
  have e : ((n : Rat) - (k : Rat) / 2) * hh n k + zz n k / 6 - z3 n k / 24 = sw (List.range n) k fun u =>
      om n u * (((n : Rat) - (k : Rat) / 2) + xx n u / 6 - (sl (List.range n) fun b => co b u * (co b u - 1) * (co b u - 2)) / 24) := by
    rw [sw_congr (G := fun u => (((n : Rat) - (k : Rat) / 2) * om n u + 1 / 6 * (xx n u * om n u)) +
      (-1 / 24) * ((sl (List.range n) fun b => co b u * (co b u - 1) * (co b u - 2)) * om n u)) fun u _ => by grind, sw_add, sw_add, sw_mul, sw_mul, sw_mul, ← zz, ← z3]
    have : (sw (List.range n) k fun u => om n u) = hh n k := rfl
    rw [this]; grind
  rw [e, hh_mul]
  refine sw_mono fun u hu => ?_
  refine Rat.mul_le_mul_of_nonneg_left ?_ (om_nonneg n u)
  have h1 : (sl (List.range n) fun b => ((1 + (-1 / 2) * co b u) + 1 / 6 * (co b u * (co b u - 1))) + (-1 / 24) * (co b u * (co b u - 1) * (co b u - 2))) ≤
      sl (List.range n) fun b => (n : Rat) * qq n (co b u) := sl_mono fun b _ => by
    have h2 := co_word hu b
    have h3 := qq_inv (n := n) (co_nonneg b u) (by have := Rat.natCast_lt_natCast.2 hk; grind)
    refine Rat.le_trans ?_ h3
    rw [co_count]
    refine Rat.le_trans (eq_le ?_) (inv_ge_three (u.count b))
    grind
  rw [sl_add, sl_add, sl_add, sl_mul, sl_mul, sl_mul, sl_const, List.length_range, sum_co fun x hx => List.mem_range.1 (hu.2 x hx), hu.1] at h1
  refine Rat.le_trans (eq_le ?_) h1
  rw [xx]; grind

end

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

/-! ### The tail -/

theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : ∀ m : Nat, a ^ m ≤ b ^ m
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | m + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow_mono ha h m) ha) (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans ha h)))

end

/-! ### The second-order recursion for small `k` -/

section
variable {n : Nat}

theorem nat_sq (k : Nat) : (k : Rat) ≤ k * k := by
  rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 (Nat.le_mul_self k)

theorem cast_add (m j : Nat) : ((m + j : Nat) : Rat) = m + j := Rat.natCast_add _ _

theorem zz_fine_lower (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : (k : Rat) * (k - 1) * ((n : Rat) / 2 - k / 3) * hh n k ≤ n * (n * zz n k) := by
  match k with
  | 0 => rw [zz_small n (by omega), show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | 1 => rw [zz_small n (by omega), show ((1 : Nat) : Rat) = 1 from rfl]; grind
  | m + 2 =>
    have h1 := zz_lower (n := n) (m := m) (by omega)
    have h2 := hh_mono (n := n) (by omega) (show m ≤ m + 2 by omega)
    have h3 := half_cast hk
    have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
    have h4 := hh_nonneg n (m + 2)
    refine Rat.le_trans ?_ h1
    have e1 : ((m + 2 : Nat) : Rat) = m + 2 := cast_add m 2
    have e2 : ((m + 1 : Nat) : Rat) = m + 1 := cast_add m 1
    rw [e1] at h3 ⊢; rw [e2]
    have h5 := Rat.mul_nonneg (show 0 ≤ (n : Rat) / 2 - m / 3 by grind) (show 0 ≤ hh n m - hh n (m + 2) by grind)
    have h6 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (m : Rat) + 2 by grind) (show 0 ≤ (m : Rat) + 1 by grind)) (show 0 ≤ ((n : Rat) / 2 - m / 3) * hh n m - ((n : Rat) / 2 - (m + 2) / 3) * hh n (m + 2) by grind)
    grind

theorem z3_fine (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : n * (n * z3 n k) ≤ 3 * ((k : Rat) * k * k) * hh n k := by
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  by_cases h : k < 3
  · rw [z3_small n h]
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0) (hh_nonneg n k); grind
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h1 := z3_le (n := n) (by omega) m
    have h2 := hh_near hn (k := m) (by omega)
    have h3 := hh_near hn (k := m + 1) (by omega)
    have h4 := hh_near hn (k := m + 2) (by omega)
    have h5 : hh n m ≤ 3 * hh n (m + 3) := by
      have := hh_nonneg n (m + 3)
      have e1 : hh n (m + 1 + 1) = hh n (m + 2) := rfl
      have e2 : hh n (m + 2 + 1) = hh n (m + 3) := rfl
      rw [e1] at h3; rw [e2] at h4; grind
    have h6 : ((m + 2 : Nat) : Rat) ≤ (m + 3 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h7 : ((m + 1 : Nat) : Rat) ≤ (m + 3 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h8 : (0 : Rat) ≤ (m + 1 : Nat) := Rat.natCast_nonneg
    refine Rat.le_trans h1 ?_
    have h9 := Rat.mul_le_mul_of_nonneg_right h7 (hh_nonneg n m)
    have h10 := Rat.mul_le_mul_of_nonneg_left h5 h0
    have h11 := Rat.mul_le_mul_of_nonneg_right h6 (Rat.mul_nonneg h8 (hh_nonneg n m))
    have h12 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h9 h10) h0
    have h13 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h11 h12) h0
    refine Rat.le_trans h13 (eq_le ?_)
    grind

theorem zz_fine_upper (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) : n * (n * zz n k) ≤ (k : Rat) * k * ((n : Rat) / 2 + k + 4) * hh n k := by
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  by_cases h : k < 2
  · rw [zz_small n h]
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) (show 0 ≤ (n : Rat) / 2 + k + 4 by grind)) (hh_nonneg n k); grind
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 := zz_upper (n := n) (m := m) (by omega)
    have h2 := hh_near hn (k := m) (by omega)
    have h3 := hh_near hn (k := m + 1) (by omega)
    have h4 := hh_ge hn m
    have h5 := hh_ge hn (m + 1)
    have h6 := hh_anti (n := n) (by omega) m
    have e1 : hh n (m + 1 + 1) = hh n (m + 2) := rfl
    have e2 : ((m + 2 : Nat) : Rat) = m + 2 := cast_add m 2
    have e3 : ((m + 1 : Nat) : Rat) = m + 1 := cast_add m 1
    rw [e1] at h3 h5; rw [e3] at h5 h1; rw [e2] at h1 h0 ⊢
    have hm : (0 : Rat) ≤ m := Rat.natCast_nonneg
    have ha := hh_nonneg n (m + 2)
    refine Rat.le_trans h1 ?_
    generalize hh n m = a at *
    generalize hh n (m + 1) = b at *
    generalize hh n (m + 2) = c at *
    have h7 : a ≤ 2 * c := by grind
    -- `n a ≤ (n + 2 (m + 2)) c`
    have h8 : n * a ≤ (n + 2 * (m + 2)) * c := by
      have h9 := Rat.mul_nonneg hm (show 0 ≤ 2 * c - a by grind)
      have h10 := Rat.mul_nonneg hm (show 0 ≤ a - b by grind)
      grind
    have h9 : ((n : Rat) / 2 + 2) * a ≤ ((n : Rat) / 2 + (m + 2) + 4) * c := by grind
    have h10 := Rat.mul_le_mul_of_nonneg_left h9 (Rat.mul_nonneg h0 (show 0 ≤ (m : Rat) + 1 by grind))
    have h11 := Rat.mul_nonneg (Rat.mul_nonneg h0 (Rat.mul_nonneg (show 0 ≤ (n : Rat) / 2 + (m + 2) + 4 by grind) ha)) (show (0 : Rat) ≤ 1 by decide)
    grind

/-- The recursion, from below. -/
theorem fine_upper (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) :
    n * (n * (n * (hh n k - hh n (k + 1)))) + n * (k * k) / 12 * hh n k ≤ n * n * k / 2 * hh n k + (n * k + k * k * k) * hh n k := by
  have h1 := hh_ge_three (n := n) (k := k) (by omega)
  have h2 := zz_fine_lower hn hk
  have h3 := z3_fine hn hk
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have ha := hh_nonneg n k
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h1 hn0) hn0
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg hn0 h0) ha
  have h6 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0) ha
  have h7 := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) ha
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize zz n k = z at *
  generalize z3 n k = z' at *
  grind

/-- The recursion, from above. -/
theorem fine_lower (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) :
    n * n * k / 2 * hh n k ≤ n * (n * (n * (hh n k - hh n (k + 1)))) + n * (k * k) / 12 * hh n k + (n * k + k * k * k) * hh n k := by
  have h1 := hh_le (n := n) (k := k) (by omega) hk
  have h2 := zz_fine_upper hn hk
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have ha := hh_nonneg n k
  have hz : 0 ≤ zz n k := sw_nonneg fun u _ => Rat.mul_nonneg (xx_nonneg n u) (om_nonneg n u)
  have h4 := Rat.mul_le_mul_of_nonneg_left h1 hn0
  have h5 := Rat.mul_nonneg hn0 hz
  have h6 := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ (k : Rat) * k - k by have := nat_sq k; grind)) ha
  have h7 := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) ha
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize zz n k = z at *
  grind

/-! ### The number of words with `k` missing pairs -/

theorem big_pos (n : Nat) : (0 : Rat) < (fac n : Rat) ^ n := Rat.pow_pos (Rat.natCast_pos.2 (fac_pos n))

theorem Lo_bound {k : Nat} (hn : 0 < n) (hk : 2 * k ≤ n) : Lo n k ≤ 2 * (k * (fac k * (n * hh n k))) := by
  match k with
  | 0 => rw [Lo_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | m + 1 =>
    have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
    have h1 := Lo_le (n := n) (m := m) (by omega)
    have h2 := Hb_le (n := n) (k := m) (by omega)
    have h3 := half_cast hk
    rw [natCast_succ] at h3
    have h4 : 0 ≤ Lo n (m + 1) := sw_nonneg fun E _ => Rat.mul_nonneg (loops_nonneg E) (Rat.mul_nonneg (eta_nonneg n _) (bl_nonneg n E))
    have h5 := Rat.mul_nonneg h4 (show 0 ≤ (n : Rat) - 2 * m by grind)
    have h6 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := fac (m + 1)))
    have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt hn1)) (Rat.natCast_nonneg (a := m + 1))
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    generalize ((m + 1 : Nat) : Rat) = j at *
    grind

theorem Q_bound {k : Nat} (hn : 2 ≤ n) (hk : 2 * k ≤ n) : n * Q n k ≤ 4 * (k * (fac k * ((k * k + n) * hh n (k + 1)))) := by
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  by_cases h : k < 2
  · rw [Q_small n h, Rat.mul_zero]
    exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg h0 (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by have := Rat.mul_nonneg h0 h0; grind) (hh_nonneg _ _))))
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 := Q_le (n := n) (m := m) (by omega)
    have h2 := zz_small_part hn (k := m + 1) (by omega)
    have h3 := hh_near hn (k := m + 1) (by omega)
    have h4 := hh_near hn (k := m + 2) (by omega)
    have h5 : hh n (m + 1) ≤ 2 * hh n (m + 2 + 1) := by
      have := hh_nonneg n (m + 2 + 1)
      have e1 : hh n (m + 1 + 1) = hh n (m + 2) := rfl
      rw [e1] at h3; grind
    have h6 : ((m + 1 : Nat) : Rat) ≤ (m + 2 : Nat) := Rat.natCast_le_natCast.2 (by omega)
    have h7 : (0 : Rat) ≤ (m + 1 : Nat) := Rat.natCast_nonneg
    have hf : (0 : Rat) ≤ fac (m + 2) := Rat.natCast_nonneg
    have ha := hh_nonneg n (m + 1)
    have h8 := Rat.mul_le_mul_of_nonneg_left h1 hn0
    generalize ((m + 1 : Nat) : Rat) = i at *
    generalize ((m + 2 : Nat) : Rat) = j at *
    generalize hh n (m + 1) = a at *
    generalize hh n (m + 2 + 1) = b at *
    generalize zz n (m + 1) = z at *
    generalize (fac (m + 2) : Rat) = f at *
    have h9 : i * i ≤ j * j := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h6 h7) (Rat.mul_le_mul_of_nonneg_right h6 h0)
    have h10 : n * (z / 2 + a) ≤ (j * j + n) * a := by
      have := Rat.mul_le_mul_of_nonneg_right h9 ha; grind
    have hj : 0 ≤ j * j + n := by have := Rat.mul_nonneg h0 h0; grind
    have h11 := Rat.le_trans h10 (Rat.mul_le_mul_of_nonneg_left h5 hj)
    have h12 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left h11 hf) h7
    have h13 := Rat.mul_le_mul_of_nonneg_right h6 (Rat.mul_nonneg hf (Rat.mul_nonneg hj (show 0 ≤ 2 * b by grind)))
    refine Rat.le_trans h8 ?_
    grind

theorem R_bound {k : Nat} (hn : 2 ≤ n) (hk : 2 * (k + 1) ≤ n) : R n k ≤ 2 * (fac k * ((k + 1 : Nat) * ((k + 1 : Nat) * hh n (k + 1)))) := by
  match k with
  | 0 =>
    rw [R_zero]
    exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (hh_nonneg _ _))))
  | m + 1 =>
    have h1 := R_le (n := n) (m := m) (by omega)
    have h2 := zz_small_part hn (k := m + 2) (by omega)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := fac (m + 1)))
    refine Rat.le_trans h1 (Rat.le_trans h3 (eq_le ?_))
    show _ = 2 * (fac (m + 1) * ((m + 2 : Nat) * ((m + 2 : Nat) * hh n (m + 2))))
    grind

/-- The upper bound for few missing pairs. -/
theorem T_fine_upper (hn : 2 ≤ n) {K k : Nat} (hK : K + k = n * n) (hk : 2 * (k + 1) ≤ n) :
    n * (n * T n K) ≤ (fac n : Rat) ^ n * ((n * n * (k + 1 : Nat) + 13 * ((k + 1 : Nat) * (k + 1 : Nat) * (k + 1 : Nat) + n * (k + 1 : Nat))) * hh n (k + 1)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hF : (0 : Rat) < fac k := Rat.natCast_pos.2 (fac_pos k)
  have h1 := T_le_sums hK (by omega)
  have h2 := Hb_le (n := n) (k := k) (by omega)
  have h3 := Lo_bound (n := n) (k := k) (by omega) (by omega)
  have h4 := hh_near hn (k := k) (by omega)
  have hb := hh_nonneg n (k + 1)
  have hB := Rat.le_of_lt (big_pos n)
  rw [fac_succ] at h1
  rw [natCast_succ] at h1 ⊢
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize Hb n k = H at *
  generalize Lo n k = L at *
  generalize (fac n : Rat) ^ n = B at *
  generalize (fac k : Rat) = F at *
  generalize T n K = t at *
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos hn1 hF)
  have hkk := Rat.mul_nonneg h0 h0
  have hw : 0 ≤ (n : Rat) * n + 6 * (k * k) := by have := Rat.mul_nonneg hn0 hn0; grind
  have h5 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg hw (Rat.mul_nonneg (show 0 ≤ (k : Rat) + 1 by grind) (Rat.le_of_lt hF)))
  have h6 := Rat.mul_le_mul_of_nonneg_left h3 hn0
  have h7 : (n * n + 6 * (k * k)) * ((k + 1) * F * H) + 2 * (n * L) ≤
      n * F * (((n * n + 6 * (k * k)) * (k + 1)) * b + 4 * (k * (n * a))) := by grind
  have h8 : ((n * n + 6 * (k * k)) * (k + 1)) * b + 4 * (k * (n * a)) ≤ (n * n * (k + 1) + 13 * ((k + 1) * (k + 1) * (k + 1) + n * (k + 1))) * b := by
    have h9 := Rat.mul_nonneg (Rat.mul_nonneg h0 hn0) (show 0 ≤ 4 * b - 3 * a by grind)
    have h10 := Rat.mul_nonneg hkk hb
    have h11 := Rat.mul_nonneg (Rat.mul_nonneg hkk h0) hb
    have h12 := Rat.mul_nonneg (Rat.mul_nonneg h0 hn0) hb
    have h13 := Rat.mul_nonneg hn0 hb
    have h14 := Rat.mul_nonneg h0 hb
    grind
  have h9 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h7 (Rat.mul_le_mul_of_nonneg_left h8 (Rat.mul_nonneg hn0 (Rat.le_of_lt hF)))) hB
  refine Rat.le_trans (Rat.le_trans (eq_le ?_) h1) (Rat.le_trans h9 (eq_le ?_)) <;> grind

/-- The lower bound for few missing pairs. -/
theorem T_fine_lower (hn : 2 ≤ n) {K k : Nat} (hK : K + k = n * n) (hk : 2 * (k + 1) ≤ n) :
    (fac n : Rat) ^ n * ((n * n * (k + 1 : Nat) - 13 * ((k + 1 : Nat) * (k + 1 : Nat) * (k + 1 : Nat) + n * (k + 1 : Nat))) * hh n (k + 1)) ≤ n * (n * T n K) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hn0 := Rat.le_of_lt hn1
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hF : (0 : Rat) < fac k := Rat.natCast_pos.2 (fac_pos k)
  have h1 := T_ge_sums hK (by omega)
  have h2 := Hb_ge (n := n) (k := k) (by omega)
  have h3 := Q_bound (n := n) (k := k) hn (by omega)
  have h3' := R_bound (n := n) (k := k) hn hk
  have h4 := hh_near hn (k := k) (by omega)
  have hkn := half_cast (n := n) (k := k) (by omega)
  have hb := hh_nonneg n (k + 1)
  have ha := hh_nonneg n k
  have hB := Rat.le_of_lt (big_pos n)
  rw [fac_succ] at h1
  rw [natCast_succ] at h1 h3' ⊢
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  generalize Hb n k = H at *
  generalize Q n k = q at *
  generalize R n k = r at *
  generalize (fac n : Rat) ^ n = B at *
  generalize (fac k : Rat) = F at *
  generalize T n K = t at *
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos (Rat.mul_pos hn1 hn1) hF)
  have hkk := Rat.mul_nonneg h0 h0
  have hF0 := Rat.le_of_lt hF
  -- `0 ≤ n² - k² ≤ n²`
  have hw : 0 ≤ (n : Rat) * n - k * k := by
    have h5 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - k by grind) (show 0 ≤ (n : Rat) + k by grind); grind
  have h5 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg hw (Rat.mul_nonneg (show 0 ≤ (k : Rat) + 1 by grind) hF0))
  have h6 := Rat.mul_le_mul_of_nonneg_left h3 hw
  have h7 := Rat.mul_le_mul_of_nonneg_left h3' (Rat.mul_nonneg hn0 hn0)
  -- the losses are at most `n²` times the terms with `k`
  have h8 := Rat.mul_nonneg hkk (Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (k : Rat) + 1 by grind) hF0) (Rat.mul_nonneg h0 ha))
  have h9 := Rat.mul_nonneg hkk (Rat.mul_nonneg h0 (Rat.mul_nonneg hF0 (Rat.mul_nonneg (show 0 ≤ (k : Rat) * k + n by grind) hb)))
  have h10 : (n * n) * F * (((n * n - k * k) * (k + 1)) * b - (k + 1) * (k * a) - 4 * (k * ((k * k + n) * b)) - 4 * ((k + 1) * ((k + 1) * b))) ≤
      n * ((n * n - k * k) * ((k + 1) * F * H - q) - 2 * (n * r)) := by
    clear h1 h4 hkn
    have e1 : n * ((n * n - k * k) * ((k + 1) * F * H - q) - 2 * (n * r)) =
        (n * n - k * k) * ((k + 1) * F) * (n * H) - (n * n - k * k) * (n * q) - 2 * (n * n * r) := by grind
    rw [e1]
    have h11 : (n * n - k * k) * ((k + 1) * F) * (n * (n * b)) - (n * n - k * k) * ((k + 1) * F) * (k * a) ≤ (n * n - k * k) * ((k + 1) * F) * (n * H) := by grind
    grind
  have h11 : (n * n * (k + 1) - 13 * ((k + 1) * (k + 1) * (k + 1) + n * (k + 1))) * b ≤
      ((n * n - k * k) * (k + 1)) * b - (k + 1) * (k * a) - 4 * (k * ((k * k + n) * b)) - 4 * ((k + 1) * ((k + 1) * b)) := by
    clear h1 h2 h3 h3' h5 h6 h7 h8 h9 h10 hw
    have h12 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (k : Rat) + 1 by grind) h0) (show 0 ≤ 4 * b - 3 * a by grind)
    have h13 := Rat.mul_nonneg hkk hb
    have h14 := Rat.mul_nonneg (Rat.mul_nonneg hkk h0) hb
    have h15 := Rat.mul_nonneg (Rat.mul_nonneg h0 hn0) hb
    have h16 := Rat.mul_nonneg hn0 hb
    have h17 := Rat.mul_nonneg h0 hb
    grind
  have h12 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h11 (Rat.mul_nonneg (Rat.mul_nonneg hn0 hn0) hF0)) h10) hB
  have h13 := Rat.mul_le_mul_of_nonneg_left h1 hn0
  refine Rat.le_trans (Rat.le_trans (eq_le ?_) h12) (Rat.le_trans (Rat.le_trans (eq_le ?_) h13) (eq_le ?_)) <;> (clear h1 h2 h3 h3' h4 h5 h6 h7 h8 h9 h10 h11 h12 h13; grind)

end

/-! ### Sequences that decrease like `exp (-k² / (4 n))` -/

/-- Summation by parts for a weight `w` with differences at most `d`. -/
theorem su_parts {w d a : Nat → Rat} (h0 : w 0 = 0) (hd0 : 0 ≤ d 0) (hd : ∀ k, w (k + 1) ≤ w k + d (k + 1)) (ha : ∀ k, 0 ≤ a k) :
    ∀ K, su K (fun k => w k * (a k - a (k + 1))) + w (K - 1) * a K ≤ su K fun k => d k * a k
  | 0 => by
    show 0 + w 0 * a 0 ≤ 0
    rw [h0]; grind
  | K + 1 => by
    have ih := su_parts h0 hd0 hd ha K
    have h1 : w K ≤ w (K - 1) + d K := by
      match K with
      | 0 => show w 0 ≤ w 0 + d 0; grind
      | K + 1 => exact hd K
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (ha K)
    rw [su, su, Nat.add_sub_cancel]; grind

/-- The sum of the `k ^ j * a k`. -/
def mo (a : Nat → Rat) (K j : Nat) : Rat := su K fun k => (k : Rat) ^ j * a k

theorem mo_nonneg {a : Nat → Rat} (ha : ∀ k, 0 ≤ a k) (K j : Nat) : 0 ≤ mo a K j :=
  su_nonneg fun k _ => Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (ha k)

theorem pow_upper (k : Nat) : ∀ j : Nat, ((k + 1 : Nat) : Rat) ^ (j + 1) ≤ (k : Rat) ^ (j + 1) + (j + 1 : Nat) * ((k + 1 : Nat) : Rat) ^ j
  | 0 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.pow_zero, natCast_succ, natCast_succ, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | j + 1 => by
    have h0 : (0 : Rat) ≤ (k + 1 : Nat) := Rat.natCast_nonneg
    have h1 := Rat.mul_le_mul_of_nonneg_right (pow_upper k j) h0
    have h2 := pow_mono (a := (k : Rat)) (b := (k + 1 : Nat)) Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (Nat.le_succ k)) (j + 1)
    rw [Rat.pow_succ ((k + 1 : Nat) : Rat) (j + 1), Rat.pow_succ (k : Rat) (j + 1), natCast_succ (j + 1)]
    rw [Rat.pow_succ ((k + 1 : Nat) : Rat) j] at h1 h2 ⊢
    have e : ((k + 1 : Nat) : Rat) = k + 1 := natCast_succ k
    generalize ((k + 1 : Nat) : Rat) ^ j = x at *
    generalize (k : Rat) ^ (j + 1) = y at *
    grind

theorem pow_lower (k : Nat) : ∀ j : Nat, (k : Rat) ^ (j + 1) + (j + 1 : Nat) * (k : Rat) ^ j ≤ ((k + 1 : Nat) : Rat) ^ (j + 1)
  | 0 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.pow_zero, natCast_succ, natCast_succ, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | j + 1 => by
    have h0 : (0 : Rat) ≤ (k + 1 : Nat) := Rat.natCast_nonneg
    have h1 := Rat.mul_le_mul_of_nonneg_right (pow_lower k j) h0
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := j + 1)) (Rat.pow_nonneg (Rat.natCast_nonneg (a := k)) (n := j))
    rw [Rat.pow_succ ((k + 1 : Nat) : Rat) (j + 1), Rat.pow_succ (k : Rat) (j + 1), natCast_succ (j + 1)]
    rw [Rat.pow_succ (k : Rat) j] at h1 ⊢
    have e : ((k + 1 : Nat) : Rat) = k + 1 := natCast_succ k
    generalize ((k + 1 : Nat) : Rat) ^ (j + 1) = x at *
    generalize (k : Rat) ^ j = y at *
    grind

/-- The sequence starts with one, is not negative and decreases fast enough. -/
structure Dec (c : Rat) (K : Nat) (a : Nat → Rat) : Prop where
  c0 : 0 ≤ c
  zero : a 0 = 1
  nonneg : ∀ k, 0 ≤ a k
  dec : ∀ k, k < K → k * a k ≤ c * (a k - a (k + 1))

section
variable {c : Rat} {K : Nat} {a : Nat → Rat}

theorem Dec.anti (h : Dec c K a) (hc : 0 < c) {k : Nat} (hk : k < K) : 0 ≤ a k - a (k + 1) := by
  have h1 := h.dec k hk
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (h.nonneg k)
  exact Rat.le_of_mul_le_mul_left (by rw [Rat.mul_zero]; grind) hc

theorem Dec.up (h : Dec c K a) {J : Nat} (hJ : J ≤ K) : Dec c J a := ⟨h.c0, h.zero, h.nonneg, fun k hk => h.dec k (by omega)⟩

theorem zero_pow (j : Nat) : ((0 : Nat) : Rat) ^ (j + 1) = 0 := by rw [Rat.pow_succ, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero]

/-- Summation by parts with powers. -/
theorem Dec.parts (h : Dec c K a) (j : Nat) :
    su K (fun k => (k : Rat) ^ (j + 1) * (a k - a (k + 1))) + ((K - 1 : Nat) : Rat) ^ (j + 1) * a K ≤ (j + 1 : Nat) * mo a K j := by
  have h1 := su_parts (w := fun k => (k : Rat) ^ (j + 1)) (d := fun k => (j + 1 : Nat) * (k : Rat) ^ j) (zero_pow j)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)) (fun k => pow_upper k j) h.nonneg K
  refine Rat.le_trans h1 (eq_le ?_)
  rw [mo, ← su_mul]; congr 1; funext k; exact Rat.mul_assoc _ _ _

theorem Dec.mo_one (h : Dec c K a) : mo a K 1 ≤ c := by
  have h1 := su_mono h.dec
  rw [su_mul, su_tele, h.zero] at h1
  have h2 := Rat.mul_nonneg h.c0 (h.nonneg K)
  have e : mo a K 1 = su K fun k => k * a k := by
    rw [mo]; congr 1; funext k; rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  rw [e]; grind

theorem Dec.mo_two (h : Dec c K a) (j : Nat) : mo a K (j + 2) ≤ c * ((j + 1 : Nat) * mo a K j) := by
  have h1 := h.parts j
  have h2 := Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg (a := K - 1)) (n := j + 1)) (h.nonneg K)
  have h3 : mo a K (j + 2) ≤ su K fun k => c * ((k : Rat) ^ (j + 1) * (a k - a (k + 1))) := su_mono fun k hk => by
    have := Rat.mul_le_mul_of_nonneg_left (h.dec k hk) (Rat.pow_nonneg (Rat.natCast_nonneg (a := k)) (n := j + 1))
    show (k : Rat) ^ (j + 1 + 1) * a k ≤ _
    rw [Rat.pow_succ (k : Rat) (j + 1)]
    generalize (k : Rat) ^ (j + 1) = x at *
    grind
  rw [su_mul] at h3
  exact Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left (by grind) h.c0)

/-- The last term. -/
theorem Dec.last (h : Dec c K a) (hc : 0 < c) (j : Nat) : ((K - 1 : Nat) : Rat) ^ (j + 1) * a K ≤ (j + 1 : Nat) * mo a K j := by
  have h1 := h.parts j
  have h2 : 0 ≤ su K (fun k => (k : Rat) ^ (j + 1) * (a k - a (k + 1))) :=
    su_nonneg fun k hk => Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (h.anti hc hk)
  grind

/-- Summation by parts from the other side. -/
theorem su_parts_ge {w d a : Nat → Rat} (hd0 : d 0 ≤ 0) (hd : ∀ k, w k + d (k + 1) ≤ w (k + 1)) (ha : ∀ k, 0 ≤ a k) (h0 : w 0 = 0) :
    ∀ K, su K (fun k => d k * a k) ≤ su K (fun k => w k * (a k - a (k + 1))) + w (K - 1) * a K
  | 0 => by
    show 0 ≤ 0 + w 0 * a 0
    rw [h0]; grind
  | K + 1 => by
    have ih := su_parts_ge hd0 hd ha h0 K
    have h1 : w (K - 1) + d K ≤ w K := by
      match K with
      | 0 => show w 0 + d 0 ≤ w 0; grind
      | K + 1 => exact hd K
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (ha K)
    rw [su, su, Nat.add_sub_cancel]; grind

theorem Dec.parts_zero (h : Dec c K a) (hK : 0 < K) :
    mo a K 0 - 1 ≤ su K (fun k => (k : Rat) ^ (0 + 1) * (a k - a (k + 1))) + ((K - 1 : Nat) : Rat) ^ (0 + 1) * a K := by
  have h1 := su_parts_ge (w := fun k => (k : Rat) ^ (0 + 1)) (d := fun k => if k = 0 then 0 else 1) (a := a) (by rw [ite_eq_left rfl]; exact Rat.le_refl)
    (fun k => by
      show (k : Rat) ^ (0 + 1) + (if k + 1 = 0 then 0 else 1) ≤ ((k + 1 : Nat) : Rat) ^ (0 + 1)
      rw [ite_eq_right (Nat.succ_ne_zero k), Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.pow_zero, natCast_succ]; grind) h.nonneg (zero_pow 0) K
  refine Rat.le_trans (eq_le ?_) h1
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have h2 : ∀ J, su (J + 1) (fun k => (if k = 0 then 0 else 1) * a k) = su (J + 1) (fun k => (k : Rat) ^ 0 * a k) - 1 := by
    intro J
    induction J with
    | zero => rw [su, su, su, su, ite_eq_left rfl, h.zero, Rat.pow_zero]; grind
    | succ J ih => rw [su, ih, su, ite_eq_right (Nat.succ_ne_zero J), Rat.pow_zero, su, su]; grind
  rw [h2, mo]

theorem Dec.parts_succ (h : Dec c K a) (j : Nat) :
    (j + 2 : Nat) * (mo a K (j + 1) - (j + 1 : Nat) * mo a K j) ≤
      su K (fun k => (k : Rat) ^ (j + 1 + 1) * (a k - a (k + 1))) + ((K - 1 : Nat) : Rat) ^ (j + 1 + 1) * a K := by
  have h1 := su_parts_ge (w := fun k => (k : Rat) ^ (j + 1 + 1)) (d := fun k => (j + 2 : Nat) * ((k : Rat) ^ (j + 1) - (j + 1 : Nat) * (k : Rat) ^ j)) (a := a)
    (by
      show ((j + 2 : Nat) : Rat) * (((0 : Nat) : Rat) ^ (j + 1) - (j + 1 : Nat) * ((0 : Nat) : Rat) ^ j) ≤ 0
      rw [zero_pow]
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j + 2)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := j + 1)) (Rat.pow_nonneg (Rat.natCast_nonneg (a := 0)) (n := j)))
      grind)
    (fun k => by
      show (k : Rat) ^ (j + 1 + 1) + (j + 2 : Nat) * (((k + 1 : Nat) : Rat) ^ (j + 1) - (j + 1 : Nat) * ((k + 1 : Nat) : Rat) ^ j) ≤ ((k + 1 : Nat) : Rat) ^ (j + 1 + 1)
      refine Rat.le_trans ?_ (pow_lower k (j + 1))
      have h2 := pow_upper k j
      have h3 := Rat.mul_le_mul_of_nonneg_left (show ((k + 1 : Nat) : Rat) ^ (j + 1) - (j + 1 : Nat) * ((k + 1 : Nat) : Rat) ^ j ≤ (k : Rat) ^ (j + 1) by grind) (Rat.natCast_nonneg (a := j + 2))
      show _ ≤ (k : Rat) ^ (j + 1 + 1) + (j + 2 : Nat) * (k : Rat) ^ (j + 1)
      grind) h.nonneg (zero_pow (j + 1)) K
  refine Rat.le_trans (eq_le ?_) h1
  have e : ∀ J, su J (fun k => (j + 2 : Nat) * ((k : Rat) ^ (j + 1) - (j + 1 : Nat) * (k : Rat) ^ j) * a k) =
      (j + 2 : Nat) * (su J (fun k => (k : Rat) ^ (j + 1) * a k) - (j + 1 : Nat) * su J fun k => (k : Rat) ^ j * a k) := by
    intro J
    induction J with
    | zero => rw [su, su, su]; grind
    | succ J ih => rw [su, ih, su, su]; grind
  rw [e, mo, mo]

theorem abs_le {x y : Rat} (h1 : x ≤ y) (h2 : -y ≤ x) : x.abs ≤ y := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]; exact h1
  · rw [Rat.abs_of_nonpos h]; grind

theorem le_abs (x : Rat) : x ≤ x.abs ∧ -x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

/-- The sum of the absolute values. -/
theorem su_abs {f g : Nat → Rat} (h : ∀ k, k < K → (f k).abs ≤ g k) : (su K f).abs ≤ su K g := by
  refine abs_le (su_mono fun k hk => Rat.le_trans (le_abs _).1 (h k hk)) ?_
  have h1 := su_mono (K := K) (f := fun k => -1 * f k) (g := g) fun k hk => by
    have h2 := (le_abs (f k)).2; have h3 := h k hk; grind
  rw [su_mul] at h1; grind

/-- The recursion for the sums of powers. The numbers `e` bound the deviations from `2 n (a k - a (k + 1)) = k a k`. -/
theorem mo_step {n : Nat} {e : Rat} (ha : ∀ k, k < K → (n * (2 * n * (a k - a (k + 1)) - k * a k)).abs ≤ e * (k * k) * a k) (j : Nat) :
    (n * (2 * n * su K (fun k => (k : Rat) ^ (j + 1) * (a k - a (k + 1))) - mo a K (j + 2))).abs ≤ e * mo a K (j + 3) := by
  have h1 := su_abs (K := K) (f := fun k => (k : Rat) ^ (j + 1) * (n * (2 * n * (a k - a (k + 1)) - k * a k)))
    (g := fun k => e * ((k : Rat) ^ (j + 3) * a k)) fun k hk => by
      have h0 : (0 : Rat) ≤ (k : Rat) ^ (j + 1) := Rat.pow_nonneg Rat.natCast_nonneg
      have h2 := ha k hk
      have h3 := le_abs (n * (2 * n * (a k - a (k + 1)) - k * a k))
      have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h3.1 h2) h0
      have h5 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h3.2 h2) h0
      have e1 : (k : Rat) ^ (j + 3) = (k : Rat) ^ (j + 1) * k * k := by
        rw [show j + 3 = j + 1 + 1 + 1 from rfl, Rat.pow_succ, Rat.pow_succ]
      rw [e1]
      generalize (k : Rat) ^ (j + 1) = x at *
      exact abs_le (by grind) (by grind)
  rw [su_mul] at h1
  refine Rat.le_trans (eq_le ?_) h1
  congr 1
  have e : ∀ J, su J (fun k => (k : Rat) ^ (j + 1) * (n * (2 * n * (a k - a (k + 1)) - k * a k))) =
      n * (2 * n * su J (fun k => (k : Rat) ^ (j + 1) * (a k - a (k + 1))) - su J fun k => (k : Rat) ^ (j + 2) * a k) := by
    intro J
    induction J with
    | zero => rw [su, su, su]; grind
    | succ J ih => rw [su, ih, su, su, show j + 2 = j + 1 + 1 from rfl, Rat.pow_succ (J : Rat) (j + 1)]; grind
  rw [e, mo]

theorem Dec.le_one (h : Dec c K a) (hc : 0 < c) : ∀ k, k ≤ K → a k ≤ 1
  | 0, _ => by rw [h.zero]; exact Rat.le_refl
  | k + 1, hk => by
    have h1 := h.le_one hc k (by omega)
    have h4 := h.anti hc hk
    grind

/-- The sum of the sequence has the order `√n`. -/
theorem Dec.m0_le (h : Dec c K a) (hc : 0 < c) {n r : Nat} (hr : r * r ≤ n) : (r : Rat) * mo a K 0 ≤ c + n := by
  have h1 : ∀ k, k < K → (r : Rat) * a k ≤ k * a k + if k < r then (r : Rat) else 0 := by
    intro k hk
    have h2 := h.nonneg k
    have h3 := h.le_one hc k (by omega)
    have h4 : (0 : Rat) ≤ r := Rat.natCast_nonneg
    have h5 : (0 : Rat) ≤ k := Rat.natCast_nonneg
    by_cases h : k < r
    · have h6 := Rat.mul_nonneg h4 (show 0 ≤ 1 - a k by grind)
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
  have e0 : mo a K 0 = su K a := by rw [mo]; congr 1; funext k; rw [Rat.pow_zero, Rat.one_mul]
  have e1 : mo a K 1 = su K fun k => k * a k := by rw [mo]; congr 1; funext k; rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  have h4 := h2 K
  have h5 : ((min K r : Nat) : Rat) * r ≤ n := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.mul_le_mul_right r (Nat.min_le_right K r)) hr)
  have h6 := h.mo_one
  rw [e1] at h6
  rw [e0]; grind

/-! ### Comparison of two sequences -/

variable {b : Nat → Rat}

/-- One step of the comparison. The numbers `e` bound the deviations from the recursion `2 n (a k - a (k + 1)) = k a k`. -/
theorem compare_step {n k : Nat} {e : Rat} (hk : k ≤ 2 * n)
    (ha : (n * (2 * n * (a k - a (k + 1)) - k * a k)).abs ≤ e * a k)
    (hb : (n * (2 * n * (b k - b (k + 1)) - k * b k)).abs ≤ e * b k) :
    n * (k * (a k - b k).abs) + 2 * (n * n) * (a (k + 1) - b (k + 1)).abs ≤ 2 * (n * n) * (a k - b k).abs + e * (a k + b k) := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hk' : 0 ≤ n * (2 * (n : Rat) - k) := by
    have := Rat.natCast_le_natCast.2 hk
    rw [Rat.natCast_mul] at this
    exact Rat.mul_nonneg hn0 (by have e : ((2 : Nat) : Rat) = 2 := rfl; rw [e] at this; grind)
  have h1 := le_abs (n * (2 * n * (a k - a (k + 1)) - k * a k))
  have h2 := le_abs (n * (2 * n * (b k - b (k + 1)) - k * b k))
  have h3 := le_abs (a k - b k)
  have h4 := Rat.mul_le_mul_of_nonneg_left h3.1 hk'
  have h5 := Rat.mul_le_mul_of_nonneg_left h3.2 hk'
  have h6 : 2 * (n * n) * (a (k + 1) - b (k + 1)).abs ≤ n * (2 * (n : Rat) - k) * (a k - b k).abs + e * (a k + b k) := by
    rcases Rat.le_total (a := 0) (b := a (k + 1) - b (k + 1)) with h | h
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos h]; grind
  grind

/-- The largest difference. -/
theorem compare_max {n : Nat} {e : Nat → Rat} (h0 : a 0 = b 0) (hK : K ≤ 2 * n)
    (ha : ∀ k, k < K → (n * (2 * n * (a k - a (k + 1)) - k * a k)).abs ≤ e k * a k)
    (hb : ∀ k, k < K → (n * (2 * n * (b k - b (k + 1)) - k * b k)).abs ≤ e k * b k) :
    2 * (n * n) * (a K - b K).abs ≤ su K fun k => e k * (a k + b k) := by
  induction K with
  | zero => rw [h0, su, Rat.sub_self, Rat.abs_of_nonneg Rat.le_refl]; grind
  | succ K ih =>
    have h1 := ih (by omega) (fun k hk => ha k (by omega)) fun k hk => hb k (by omega)
    have h2 := compare_step (n := n) (k := K) (by omega) (ha K (by omega)) (hb K (by omega))
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.abs_nonneg (x := a K - b K)))
    rw [su]; grind

/-- The sum of the differences. -/
theorem compare_sum {n : Nat} {e : Rat} (h1 : a 1 = b 1)
    (ha : ∀ k, k < K + 1 → k ≤ 2 * n) (ha' : ∀ k, k < K + 1 → (n * (2 * n * (a k - a (k + 1)) - k * a k)).abs ≤ e * (k * k) * a k)
    (hb : ∀ k, k < K + 1 → (n * (2 * n * (b k - b (k + 1)) - k * b k)).abs ≤ e * (k * k) * b k) :
    n * su K (fun j => (a (j + 1) - b (j + 1)).abs) + 2 * (n * n) * (((K : Nat) : Rat)⁻¹ * (a (K + 1) - b (K + 1)).abs) ≤
      e * su K fun j => (j + 1 : Nat) * (a (j + 1) + b (j + 1)) := by
  induction K with
  | zero =>
    rw [su, su, h1, Rat.sub_self, Rat.abs_of_nonneg Rat.le_refl]
    show n * 0 + 2 * (n * n) * (_ * 0) ≤ e * 0
    grind
  | succ K ih =>
    have ih := ih (fun k hk => ha k (by omega)) (fun k hk => ha' k (by omega)) fun k hk => hb k (by omega)
    have h2 := compare_step (n := n) (k := K + 1) (ha _ (by omega)) (ha' _ (by omega)) (hb _ (by omega))
    have hk : (0 : Rat) < (K + 1 : Nat) := Rat.natCast_pos.2 (Nat.succ_pos K)
    have hi := Rat.le_of_lt (Rat.inv_pos.2 hk)
    have h3 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hk)
    have h4 := Rat.mul_le_mul_of_nonneg_left h2 hi
    -- the reciprocals decrease
    have h5 : ((K + 1 : Nat) : Rat)⁻¹ * (a (K + 1) - b (K + 1)).abs ≤ ((K : Nat) : Rat)⁻¹ * (a (K + 1) - b (K + 1)).abs := by
      match K with
      | 0 => rw [show a (0 + 1) - b (0 + 1) = 0 by rw [show a (0 + 1) = b (0 + 1) from h1, Rat.sub_self], Rat.abs_of_nonneg Rat.le_refl, Rat.mul_zero, Rat.mul_zero]; exact Rat.le_refl
      | K + 1 =>
        refine Rat.mul_le_mul_of_nonneg_right ?_ Rat.abs_nonneg
        have hk' : (0 : Rat) < (K + 1 : Nat) := Rat.natCast_pos.2 (Nat.succ_pos K)
        have h6 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hk')
        have h7 := Rat.le_of_lt (Rat.inv_pos.2 hk')
        have h8 : ((K + 1 + 1 : Nat) : Rat) = (K + 1 : Nat) + 1 := natCast_succ _
        refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos hk hk')
        have e1 : ((K + 1 + 1 : Nat) : Rat) * (K + 1 : Nat) * ((K + 1 + 1 : Nat) : Rat)⁻¹ = (K + 1 : Nat) * (((K + 1 + 1 : Nat) : Rat) * ((K + 1 + 1 : Nat) : Rat)⁻¹) := by
          generalize ((K + 1 + 1 : Nat) : Rat)⁻¹ = x; grind
        have e2 : ((K + 1 + 1 : Nat) : Rat) * (K + 1 : Nat) * ((K + 1 : Nat) : Rat)⁻¹ = (K + 1 + 1 : Nat) * (((K + 1 : Nat) : Rat) * ((K + 1 : Nat) : Rat)⁻¹) := by
          generalize ((K + 1 : Nat) : Rat)⁻¹ = x; grind
        rw [e1, e2, h3, h6, h8]; grind
    have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.mul_nonneg (show (0 : Rat) ≤ 2 by decide) (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))))
    rw [su, su]
    generalize su K (fun j => (a (j + 1) - b (j + 1)).abs) = s at *
    generalize (su K fun j => (j + 1 : Nat) * (a (j + 1) + b (j + 1))) = s' at *
    generalize (a (K + 1) - b (K + 1)).abs = d at *
    generalize (a (K + 1 + 1) - b (K + 1 + 1)).abs = d' at *
    generalize ((K : Nat) : Rat)⁻¹ = i0 at *
    generalize ((K + 1 : Nat) : Rat)⁻¹ = i at *
    generalize ((K + 1 : Nat) : Rat) = k at *
    generalize a (K + 1) + b (K + 1) = x at *
    have h7 : i * (n * (k * d) + 2 * (n * n) * d') = (k * i) * (n * d) + 2 * (n * n) * (i * d') := by clear h3; grind
    have h8 : i * (2 * (n * n) * d + e * (k * k) * x) = 2 * (n * n) * (i * d) + (k * i) * (e * (k * x)) := by clear h3; grind
    rw [h7, h8, h3] at h4
    grind

end

/-! ### Finite sums -/

theorem su_congr {f g : Nat → Rat} {K : Nat} (h : ∀ k, k < K → f k = g k) : su K f = su K g :=
  Rat.le_antisymm (su_mono fun k hk => by rw [h k hk]; exact Rat.le_refl) (su_mono fun k hk => by rw [h k hk]; exact Rat.le_refl)

theorem su_head (f : Nat → Rat) : ∀ N, su (N + 1) f = f 0 + su N fun k => f (k + 1)
  | 0 => by rw [su, su, su, Rat.add_comm]
  | N + 1 => by rw [su, su_head f N, su]; grind

theorem su_rev : ∀ (N : Nat) (f : Nat → Rat), su (N + 1) (fun k => f (N - k)) = su (N + 1) f
  | 0, _ => rfl
  | N + 1, f => by
    have h := su_congr (f := fun k => f (N + 1 - (k + 1))) (g := fun k => f (N - k)) (K := N + 1) fun k _ => by rw [Nat.add_sub_add_right]
    rw [su_head, h, su_rev N f]
    show f (N + 1) + su (N + 1) f = su (N + 1) f + f (N + 1)
    exact Rat.add_comm _ _

/-! ### The sequence `hh` -/

section
variable {n : Nat}

theorem dec_h (hn : 24 ≤ n) {K : Nat} (hK : ∀ k, k < K → 2 * k ≤ n) : Dec (4 * n) K (hh n) where
  c0 := by have := Rat.natCast_nonneg (a := n); grind
  zero := hh_zero n
  nonneg := hh_nonneg n
  dec := fun k hk => decrease_rough hn (hK k hk)

theorem hh_first (hn : 2 ≤ n) : hh n 1 = 1 := by
  have h1 := hh_ge hn 0
  rw [hh_zero, show ((0 : Nat) : Rat) = 0 from rfl] at h1
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  exact Rat.le_antisymm (hh_one (by omega) 1) (Rat.le_of_mul_le_mul_left (by grind) hn1)

theorem near_h (hn : 2 ≤ n) {k : Nat} (hk : 2 * k ≤ n) :
    (n * (2 * n * (hh n k - hh n (k + 1)) - k * hh n k)).abs ≤ 4 * (k * k) * hh n k := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := fine_upper hn hk
  have h2 := fine_lower hn hk
  have h3 := half_cast hk
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have ha := hh_nonneg n k
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn1) (show 0 ≤ (k : Rat) * k - k by have := nat_sq k; grind)) ha
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) (show 0 ≤ (n : Rat) - 2 * k by grind)) ha
  have h6 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn1) (Rat.mul_nonneg h0 h0)) ha
  generalize hh n k = a at *
  generalize hh n (k + 1) = b at *
  refine abs_le (Rat.le_of_mul_le_mul_left ?_ hn1) (Rat.le_of_mul_le_mul_left ?_ hn1) <;> grind

/-! ### The matchbox sequence -/

/-- The binomial coefficient `C(i + j, i)`. -/
def bi : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | i + 1, j + 1 => bi i (j + 1) + bi (i + 1) j

theorem bi_zero : ∀ i, bi i 0 = 1
  | 0 => by rw [bi]
  | _ + 1 => by rw [bi]

theorem bi_symm : ∀ i j, bi i j = bi j i
  | 0, j => by rw [bi_zero, bi]
  | i + 1, 0 => by rw [bi_zero, bi]
  | i + 1, j + 1 => by rw [bi, bi, bi_symm i (j + 1), bi_symm (i + 1) j, Nat.add_comm]

theorem bi_fac : ∀ i j, bi i j * (fac i * fac j) = fac (i + j)
  | 0, j => by rw [bi, fac, Nat.one_mul, Nat.one_mul, Nat.zero_add]
  | i + 1, 0 => by rw [bi, Nat.one_mul, show fac 0 = 1 from rfl, Nat.mul_one, Nat.add_zero]
  | i + 1, j + 1 => by
    have h1 := bi_fac i (j + 1)
    have h2 := bi_fac (i + 1) j
    have e1 : i + (j + 1) = i + j + 1 := rfl
    have e2 : i + 1 + j = i + j + 1 := by omega
    have e3 : i + 1 + (j + 1) = i + j + 1 + 1 := by omega
    rw [e1] at h1; rw [e2] at h2
    have h3 : fac (i + 1) = (i + 1) * fac i := rfl
    have h4 : fac (j + 1) = (j + 1) * fac j := rfl
    have h5 : fac (i + j + 1 + 1) = (i + j + 1 + 1) * fac (i + j + 1) := rfl
    rw [e3, h5, bi]
    have h6 : (bi i (j + 1) + bi (i + 1) j) * (fac (i + 1) * fac (j + 1)) =
        (i + 1) * (bi i (j + 1) * (fac i * fac (j + 1))) + (j + 1) * (bi (i + 1) j * (fac (i + 1) * fac j)) := by
      rw [h3, h4]; grind
    rw [h6, h1, h2]; grind

theorem bi_pos (i j : Nat) : 0 < bi i j := by
  have h := bi_fac i j
  have h1 := fac_pos (i + j)
  rcases Nat.eq_zero_or_pos (bi i j) with h2 | h2
  · rw [h2, Nat.zero_mul] at h; omega
  · exact h2

theorem bi_step (i j : Nat) : (i + j + 1) * bi i j = (j + 1) * bi i (j + 1) := by
  have h1 := bi_fac i j
  have h2 := bi_fac i (j + 1)
  have h3 : 0 < fac i * fac j := Nat.mul_pos (fac_pos i) (fac_pos j)
  refine Nat.eq_of_mul_eq_mul_right h3 ?_
  have h4 : fac (j + 1) = (j + 1) * fac j := rfl
  have h5 : fac (i + (j + 1)) = (i + j + 1) * fac (i + j) := rfl
  rw [h4, h5] at h2
  rw [Nat.mul_assoc, h1, ← h2]; grind

/-- The sum of `2 ^ (m - j) * bi n j` for `j ≤ m`. -/
def vv (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => 2 * vv n m + bi n (m + 1)

theorem vv_succ (n : Nat) : ∀ m, vv (n + 1) m + bi (n + 1) m = 2 * vv n m
  | 0 => by rw [vv, vv, bi_zero]
  | m + 1 => by
    have ih := vv_succ n m
    rw [vv, vv, bi]; omega

theorem vv_diag : ∀ n, vv n n = 4 ^ n
  | 0 => rfl
  | n + 1 => by
    have h1 := vv_succ n (n + 1)
    have h2 := vv_diag n
    have h3 : bi (n + 1) (n + 1) = 2 * bi n (n + 1) := by rw [bi, bi_symm (n + 1) n]; omega
    rw [show vv n (n + 1) = 2 * vv n n + bi n (n + 1) from rfl, h2, h3] at h1
    rw [Nat.pow_succ]; omega

/-- The sequence from the matchbox problem of Banach. -/
def qm (n k : Nat) : Rat := 2 ^ k * (bi n (n - k) : Rat) * (bi n n : Rat)⁻¹

theorem bi_inv (n : Nat) : (bi n n : Rat) * (bi n n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.2 (bi_pos n n)))

theorem qm_nonneg (n k : Nat) : 0 ≤ qm n k :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (bi_pos n n))))

theorem qm_zero (n : Nat) : qm n 0 = 1 := by rw [qm, Rat.pow_zero, Rat.one_mul]; exact bi_inv n

theorem qm_step {k : Nat} (hk : k < n) : (2 * (n : Rat) - k) * qm n (k + 1) = (2 * (n : Rat) - 2 * k) * qm n k := by
  obtain ⟨j, hj⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
  have h1 : (((n + j + 1 : Nat) : Rat)) * bi n j = (j + 1 : Nat) * bi n (j + 1) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, bi_step]
  have e1 : n - (k + 1) = j := by omega
  have e2 : n - k = j + 1 := by omega
  have e3 : ((n + j + 1 : Nat) : Rat) = 2 * n - k := by
    have : ((n + j + 1 : Nat) : Rat) + k = 2 * n := by
      rw [← Rat.natCast_add, show n + j + 1 + k = 2 * n by omega, Rat.natCast_mul]; rfl
    grind
  have e4 : ((j + 1 : Nat) : Rat) = n - k := by
    have : ((j + 1 : Nat) : Rat) + k = n := by rw [← Rat.natCast_add, show j + 1 + k = n by omega]
    grind
  rw [e3, e4] at h1
  rw [qm, qm, e1, e2, Rat.pow_succ]
  generalize (bi n n : Rat)⁻¹ = i
  generalize (2 : Rat) ^ k = p
  grind

theorem qm_drop {k : Nat} (hk : k < n) : (2 * (n : Rat) - k) * (qm n k - qm n (k + 1)) = k * qm n k := by
  have := qm_step hk; grind

theorem qm_anti {k : Nat} (hk : k < n) : qm n (k + 1) ≤ qm n k := by
  have h1 := qm_drop hk
  have h2 : 0 < 2 * (n : Rat) - k := by
    have := Rat.natCast_lt_natCast.2 hk; have := Rat.natCast_nonneg (a := k); grind
  have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (qm_nonneg n k)
  have h4 : 0 ≤ qm n k - qm n (k + 1) := Rat.le_of_mul_le_mul_left (by rw [Rat.mul_zero, h1]; exact h3) h2
  grind

theorem dec_q (n : Nat) : Dec (2 * n) n (qm n) where
  c0 := by have := Rat.natCast_nonneg (a := n); grind
  zero := qm_zero n
  nonneg := qm_nonneg n
  dec := fun k hk => by
    have h1 := qm_drop hk
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ qm n k - qm n (k + 1) by have := qm_anti hk; grind)
    grind

theorem qm_first (hn : 0 < n) : qm n 1 = 1 := by
  have h1 := qm_step hn
  rw [qm_zero, show ((0 : Nat) : Rat) = 0 from rfl] at h1
  have hn1 : (0 : Rat) < 2 * n - 0 := by have := Rat.natCast_pos.2 hn; grind
  exact cancel hn1 (by show (2 * (n : Rat) - 0) * qm n (0 + 1) = _; rw [h1]; grind)

theorem near_q {k : Nat} (hk : k < n) : (n * (2 * n * (qm n k - qm n (k + 1)) - k * qm n k)).abs ≤ 4 * (k * k) * qm n k := by
  have h1 := qm_drop hk
  have h2 := qm_anti hk
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have h3 : (k : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_of_lt hk)
  have ha := qm_nonneg n k
  generalize qm n k = a at *
  generalize qm n (k + 1) = b at *
  have h4 : n * (2 * n * (a - b) - k * a) = k * (n * (a - b)) := by rw [← h1]; grind
  have h5 : n * (a - b) ≤ k * a := by
    have := Rat.mul_nonneg (show 0 ≤ (n : Rat) - k by grind) (show 0 ≤ a - b by grind); grind
  have h6 := Rat.mul_nonneg h0 (Rat.mul_nonneg hn0 (show 0 ≤ a - b by grind))
  have h7 := Rat.mul_le_mul_of_nonneg_left h5 h0
  have h8 := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) ha
  rw [h4, Rat.abs_of_nonneg h6]; grind

theorem qm_sum_aux (n : Nat) : ∀ m, su (m + 1) (fun k => 2 ^ k * (bi n (m - k) : Rat)) = vv n m
  | 0 => by
    rw [su, su, Rat.pow_zero, bi_zero]
    show 0 + 1 * ((1 : Nat) : Rat) = ((1 : Nat) : Rat)
    rw [Rat.one_mul, Rat.zero_add]
  | m + 1 => by
    rw [su_head, vv, Rat.natCast_add, Rat.natCast_mul, ← qm_sum_aux n m, ← su_mul, Rat.pow_zero, Rat.one_mul, Rat.add_comm]
    congr 1
    refine su_congr fun k _ => ?_
    rw [Nat.add_sub_add_right, Rat.pow_succ]
    show _ = (2 : Rat) * _
    grind

/-- The sum of the matchbox sequence. -/
theorem qm_sum (n : Nat) : su (n + 1) (qm n) = 4 ^ n * (bi n n : Rat)⁻¹ := by
  have h1 := qm_sum_aux n n
  rw [vv_diag, Rat.natCast_pow] at h1
  have h2 : su (n + 1) (qm n) = (bi n n : Rat)⁻¹ * su (n + 1) fun k => 2 ^ k * (bi n (n - k) : Rat) := by
    rw [← su_mul]; exact su_congr fun k _ => Rat.mul_comm _ _
  rw [h2, h1, Rat.mul_comm]; rfl

end

/-! ### Orders of growth -/

theorem div_mul_self {a b : Rat} (h : 0 < b) : b * (a / b) = a := by
  have h1 := Rat.mul_inv_cancel b (Rat.ne_of_gt h)
  rw [Rat.div_def]
  have : b * (a * b⁻¹) = a * (b * b⁻¹) := by clear h1; grind
  rw [this, h1, Rat.mul_one]

theorem fac_two_pos (n : Nat) : (0 : Rat) < fac (2 * n) := Rat.natCast_pos.2 (fac_pos _)

theorem z_zero : z 0 = 1 := by
  refine cancel (fac_two_pos 0) ?_
  rw [z, div_mul_self (fac_two_pos 0), Rat.pow_zero]
  show (1 : Rat) * (1 * 1) = 1 * 1
  rw [Rat.one_mul]

theorem z_step (n : Nat) : (2 * (n : Rat) + 1) * z (n + 1) = (2 * n + 2) * z n := by
  have h1 := div_mul_self (a := 4 ^ n * ((fac n : Rat) * fac n)) (fac_two_pos n)
  have h2 := div_mul_self (a := 4 ^ (n + 1) * ((fac (n + 1) : Rat) * fac (n + 1))) (fac_two_pos (n + 1))
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e1 : (fac (2 * (n + 1)) : Rat) = (2 * n + 2) * ((2 * n + 1) * fac (2 * n)) := by
    show (((2 * n + 1 + 1) * ((2 * n + 1) * fac (2 * n)) : Nat) : Rat) = _
    rw [Rat.natCast_mul, Rat.natCast_mul, natCast_succ, natCast_succ, Rat.natCast_mul]
    have : ((2 : Nat) : Rat) = 2 := rfl
    rw [this]; grind
  have e2 : (fac (n + 1) : Rat) = (n + 1) * fac n := by rw [fac_succ, natCast_succ]
  rw [show 4 ^ (n + 1) * ((fac (n + 1) : Rat) * fac (n + 1)) / fac (2 * (n + 1)) = z (n + 1) from rfl, Rat.pow_succ, e1, e2] at h2
  rw [show 4 ^ n * ((fac n : Rat) * fac n) / fac (2 * n) = z n from rfl] at h1
  refine cancel (Rat.mul_pos (fac_two_pos n) (show 0 < 2 * (n : Rat) + 2 by grind)) ?_
  generalize z (n + 1) = x at *
  generalize z n = y at *
  generalize (4 : Rat) ^ n = p at *
  generalize (fac (2 * n) : Rat) = f at *
  generalize (fac n : Rat) = g at *
  have e3 : f * (2 * (n : Rat) + 2) * ((2 * n + 1) * x) = p * 4 * ((n + 1) * g * ((n + 1) * g)) := by rw [← h2]; clear h1 h2; grind
  have e4 : f * (2 * (n : Rat) + 2) * ((2 * n + 2) * y) = (2 * n + 2) * (2 * n + 2) * (f * y) := by clear h1 h2 e3; grind
  rw [e3, e4, h1]; clear h1 h2 e3 e4; grind

theorem z_pos : ∀ n, 0 < z n
  | 0 => by rw [z_zero]; decide
  | n + 1 => by
    have h1 := z_step n
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h2 := Rat.mul_pos (show 0 < 2 * (n : Rat) + 2 by grind) (z_pos n)
    refine Rat.not_le.1 fun h => ?_
    have h3 := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (n : Rat) + 1 by grind)
    grind

theorem z_wallis : ∀ n : Nat, z n * z n = (2 * n + 1) * wallis n
  | 0 => by rw [z_zero, wallis, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | n + 1 => by
    have h1 := z_step n
    have ih := z_wallis n
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have hp : 0 < 4 * ((n : Rat) + 1) * (n + 1) - 1 := by have := Rat.mul_nonneg hn hn; grind
    have h2 := div_mul_self (a := 4 * ((n : Rat) + 1) * (n + 1)) hp
    rw [wallis, natCast_succ]
    have h3 : 0 < 2 * (n : Rat) + 1 := by grind
    refine cancel (Rat.mul_pos h3 h3) ?_
    generalize z (n + 1) = x at *
    generalize z n = y at *
    generalize wallis n = w at *
    generalize 4 * ((n : Rat) + 1) * (n + 1) / (4 * ((n : Rat) + 1) * (n + 1) - 1) = v at *
    have e1 : (2 * (n : Rat) + 1) * (2 * n + 1) * (x * x) = ((2 * n + 1) * x) * ((2 * n + 1) * x) := by clear h1 h2 ih; grind
    have e2 : (2 * (n : Rat) + 1) * (2 * n + 1) * ((2 * (n + 1) + 1) * (w * v)) = (2 * n + 1) * w * ((4 * ((n : Rat) + 1) * (n + 1) - 1) * v) := by clear h1 h2 ih; grind
    rw [e1, e2, h1, h2, ← ih]; clear h1 h2 ih e1 e2; grind

theorem z_sq_ge : ∀ n : Nat, 2 * (n : Rat) + 1 ≤ z n * z n
  | 0 => by rw [z_zero]; grind
  | n + 1 => by
    have h1 := z_step n
    have ih := z_sq_ge n
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h3 : 0 < 2 * (n : Rat) + 1 := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt (Rat.mul_pos (show 0 < 2 * (n : Rat) + 2 by grind) (show 0 < 2 * (n : Rat) + 2 by grind)))
    refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos h3 h3)
    have e1 : (2 * (n : Rat) + 1) * (2 * n + 1) * (z (n + 1) * z (n + 1)) = ((2 * n + 1) * z (n + 1)) * ((2 * n + 1) * z (n + 1)) := by clear h1; grind
    rw [e1, h1, natCast_succ]
    clear h1 e1; grind

theorem z_sq_le : ∀ n : Nat, z (n + 1) * z (n + 1) ≤ 4 * ((n : Rat) + 1)
  | 0 => by
    have h1 := z_step 0
    rw [z_zero, show ((0 : Nat) : Rat) = 0 from rfl] at h1
    have h2 : z (0 + 1) = 2 := by grind
    rw [h2]; grind
  | n + 1 => by
    have h1 := z_step (n + 1)
    have ih := z_sq_le n
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    rw [natCast_succ] at h1 ⊢
    have h3 : 0 < 2 * ((n : Rat) + 1) + 1 := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt (Rat.mul_pos (show 0 < 2 * ((n : Rat) + 1) + 2 by grind) (show 0 < 2 * ((n : Rat) + 1) + 2 by grind)))
    refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos h3 h3)
    have e1 : (2 * ((n : Rat) + 1) + 1) * (2 * (n + 1) + 1) * (z (n + 1 + 1) * z (n + 1 + 1)) = ((2 * (n + 1) + 1) * z (n + 1 + 1)) * ((2 * (n + 1) + 1) * z (n + 1 + 1)) := by clear h1; grind
    rw [e1, h1]
    clear h1 e1; have := Rat.mul_nonneg hn hn; grind

theorem z_upper {n : Nat} (hn : 0 < n) : z n * z n ≤ 4 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [natCast_succ]; exact z_sq_le m

theorem z_one_le (n : Nat) : 1 ≤ z n := by
  have h1 := z_sq_ge n
  have h2 := z_pos n
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  rcases Rat.le_total (a := 1) (b := z n) with h | h
  · exact h
  · have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h2); grind

theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h <;> rcases Rat.le_total (a := 0) (b := y) with h' | h'
  · rw [Rat.abs_of_nonneg h, Rat.abs_of_nonneg h', Rat.abs_of_nonneg (Rat.mul_nonneg h h')]
  · have := Rat.mul_nonneg h (show 0 ≤ -y by grind)
    rw [Rat.abs_of_nonneg h, Rat.abs_of_nonpos h', Rat.abs_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) h'
    rw [Rat.abs_of_nonpos h, Rat.abs_of_nonneg h', Rat.abs_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    rw [Rat.abs_of_nonpos h, Rat.abs_of_nonpos h', Rat.abs_of_nonneg (by grind)]; grind

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have h1 := le_abs x; have h2 := le_abs y
  exact abs_le (by grind) (by grind)

theorem one_le_pow {x : Rat} (h : 1 ≤ x) : ∀ j : Nat, 1 ≤ x ^ j
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | j + 1 => by
    have h1 := one_le_pow h j
    have h2 := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x ^ j by grind)
    rw [Rat.pow_succ]; grind

theorem pow_add (x : Rat) (i : Nat) : ∀ j : Nat, x ^ (i + j) = x ^ i * x ^ j
  | 0 => by rw [Rat.pow_zero, Rat.mul_one, Nat.add_zero]
  | j + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, pow_add x i j, Rat.mul_assoc]

/-- The function has the order `z ^ j`, that is `n ^ (j / 2)`. Only the numbers `n ≥ 24` count. -/
def Ord (f : Nat → Rat) (j : Nat) : Prop := ∃ C : Rat, 0 ≤ C ∧ ∀ n, 24 ≤ n → (f n).abs ≤ C * z n ^ j

namespace Ord
variable {f g : Nat → Rat} {i j : Nat}

theorem le (hg : Ord g j) (h : ∀ n, 24 ≤ n → (f n).abs ≤ g n) : Ord f j := by
  obtain ⟨C, h0, hC⟩ := hg
  exact ⟨C, h0, fun n hn => Rat.le_trans (h n hn) (Rat.le_trans (le_abs _).1 (hC n hn))⟩

theorem congr (hg : Ord g j) (h : ∀ n, 24 ≤ n → f n = g n) : Ord f j := by
  obtain ⟨C, h0, hC⟩ := hg
  exact ⟨C, h0, fun n hn => by rw [h n hn]; exact hC n hn⟩

theorem up (hf : Ord f i) (h : i ≤ j) : Ord f j := by
  obtain ⟨C, h0, hC⟩ := hf
  refine ⟨C, h0, fun n hn => Rat.le_trans (hC n hn) (Rat.mul_le_mul_of_nonneg_left ?_ h0)⟩
  have h1 := one_le_pow (z_one_le n) (j - i)
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg (Rat.le_of_lt (z_pos n)) (n := i))
  rw [← pow_add, Rat.mul_one, show i + (j - i) = j by omega] at h2; exact h2

theorem add (hf : Ord f j) (hg : Ord g j) : Ord (fun n => f n + g n) j := by
  obtain ⟨C, h0, hC⟩ := hf
  obtain ⟨D, h0', hD⟩ := hg
  exact ⟨C + D, by grind, fun n hn => Rat.le_trans (abs_add_le _ _) (by have := hC n hn; have := hD n hn; rw [Rat.add_mul]; grind)⟩

theorem mul (hf : Ord f i) (hg : Ord g j) : Ord (fun n => f n * g n) (i + j) := by
  obtain ⟨C, h0, hC⟩ := hf
  obtain ⟨D, h0', hD⟩ := hg
  refine ⟨C * D, Rat.mul_nonneg h0 h0', fun n hn => ?_⟩
  show (f n * g n).abs ≤ _
  rw [abs_mul, pow_add]
  have h1 := Rat.mul_le_mul_of_nonneg_right (hC n hn) (Rat.abs_nonneg (x := g n))
  have h2 := Rat.mul_le_mul_of_nonneg_left (hD n hn) (Rat.mul_nonneg h0 (Rat.pow_nonneg (Rat.le_of_lt (z_pos n)) (n := i)))
  refine Rat.le_trans h1 (Rat.le_trans h2 (eq_le ?_))
  grind

theorem const (c : Rat) : Ord (fun _ => c) 0 := ⟨c.abs, Rat.abs_nonneg, fun n _ => by rw [Rat.pow_zero, Rat.mul_one]; exact Rat.le_refl⟩

theorem const_mul (c : Rat) (hf : Ord f j) : Ord (fun n => c * f n) j := by
  have := (const c).mul hf; rw [Nat.zero_add] at this; exact this

theorem sub (hf : Ord f j) (hg : Ord g j) : Ord (fun n => f n - g n) j :=
  (hf.add (hg.const_mul (-1))).congr fun n _ => by grind

theorem abs (hf : Ord f j) : Ord (fun n => (f n).abs) j := by
  obtain ⟨C, h0, hC⟩ := hf
  exact ⟨C, h0, fun n hn => by rw [Rat.abs_of_nonneg (x := (f n).abs) Rat.abs_nonneg]; exact hC n hn⟩

theorem scale : Ord z 1 := ⟨1, by decide, fun n _ => by
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (z_pos n)), Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.one_mul]; exact Rat.le_refl⟩

theorem size : Ord (fun n => (n : Rat)) 2 := ⟨1, by decide, fun n _ => by
  have h1 := z_sq_ge n
  have h0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  rw [Rat.abs_of_nonneg h0, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind⟩

/-- Division by `n`. -/
theorem div (hf : Ord (fun n => n * f n) (j + 2)) : Ord f j := by
  obtain ⟨C, h0, hC⟩ := hf
  refine ⟨4 * C, by grind, fun n hn => ?_⟩
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 : (n * f n).abs ≤ C * z n ^ (j + 2) := hC n hn
  have h2 := z_upper (n := n) (by omega)
  rw [abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hn1), Rat.pow_succ, Rat.pow_succ] at h1
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg h0 (Rat.pow_nonneg (Rat.le_of_lt (z_pos n)) (n := j)))
  refine Rat.le_of_mul_le_mul_left (Rat.le_trans h1 (Rat.le_trans (eq_le ?_) (Rat.le_trans h3 (eq_le ?_)))) hn1 <;> grind

theorem div_pow : ∀ (p j : Nat) {f : Nat → Rat}, Ord (fun n => (n : Rat) ^ p * f n) (j + 2 * p) → Ord f j
  | 0, _, _, h => h.congr fun n _ => by rw [Rat.pow_zero, Rat.one_mul]
  | p + 1, j, f, h => by
    refine div (div_pow p (j + 2) (f := fun n => n * f n) ?_)
    refine Ord.congr (g := fun n => (n : Rat) ^ (p + 1) * f n) ?_ fun n _ => by rw [Rat.pow_succ, Rat.mul_assoc]
    rw [show j + 2 + 2 * p = j + 2 * (p + 1) by omega]; exact h

end Ord

/-! ### The sums of `k ^ j * hh n k` for `k ≤ n / 2` -/

noncomputable def Hm (n j : Nat) : Rat := mo (hh n) (n / 2 + 1) j

theorem pow_two' (x : Rat) : x ^ 2 = x * x := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
theorem pow_three' (x : Rat) : x ^ 3 = x * x * x := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
theorem pow_one' (x : Rat) : x ^ 1 = x := by rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

theorem half_lt {n k : Nat} (h : k < n / 2 + 1) : 2 * k ≤ n := by omega

theorem dec_half {n : Nat} (hn : 24 ≤ n) : Dec (4 * n) (n / 2 + 1) (hh n) := dec_h hn fun _ hk => half_lt hk

theorem Hm_nonneg (n j : Nat) : 0 ≤ Hm n j := mo_nonneg (hh_nonneg n) _ _

theorem mo_split (a : Nat → Rat) (K j : Nat) : mo a (K + 1) (j + 1) = su K fun k => ((k + 1 : Nat) : Rat) ^ (j + 1) * a (k + 1) := by
  rw [mo, su_head, zero_pow, Rat.zero_mul, Rat.zero_add]

theorem mo_head (a : Nat → Rat) (K : Nat) : mo a (K + 1) 0 = a 0 + su K fun k => a (k + 1) := by
  rw [mo, su_head, Rat.pow_zero, Rat.one_mul]; congr 1
  exact su_congr fun k _ => by rw [Rat.pow_zero, Rat.one_mul]

/-- The number of the terms is `√(π n)` up to a bounded error. -/
theorem Hm_near {n : Nat} (hn : 24 ≤ n) : (Hm n 0 - z n).abs ≤ 29 := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := compare_sum (n := n) (K := n / 2) (a := hh n) (b := qm n) (e := 4) (by rw [hh_first (by omega), qm_first (by omega)])
    (fun k hk => by omega) (fun k hk => near_h (by omega) (half_lt hk)) fun k hk => near_q (by omega)
  -- the right side
  have h2 : (su (n / 2) fun j => (j + 1 : Nat) * (hh n (j + 1) + qm n (j + 1))) ≤ 6 * n := by
    have h3 := (dec_half hn).mo_one
    have h4 := ((dec_q n).up (J := n / 2 + 1) (by omega)).mo_one
    have e : ∀ a : Nat → Rat, mo a (n / 2 + 1) 1 = su (n / 2) fun j => (j + 1 : Nat) * a (j + 1) := fun a => by
      rw [show (1 : Nat) = 0 + 1 from rfl, mo_split]
      exact su_congr fun k _ => by rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [e] at h3 h4
    rw [su_congr (g := fun j => (j + 1 : Nat) * hh n (j + 1) + (j + 1 : Nat) * qm n (j + 1)) fun j _ => Rat.mul_add _ _ _, su_add]
    grind
  have h3 : (su (n / 2) fun j => (hh n (j + 1) - qm n (j + 1)).abs) ≤ 24 := by
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    have h4 : 0 ≤ 2 * ((n : Rat) * n) * (((n / 2 : Nat) : Rat)⁻¹ * (hh n (n / 2 + 1) - qm n (n / 2 + 1)).abs) := by
      refine Rat.mul_nonneg (by have := Rat.mul_nonneg (Rat.le_of_lt hn1) (Rat.le_of_lt hn1); grind) (Rat.mul_nonneg ?_ Rat.abs_nonneg)
      exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (by omega)))
    grind
  -- the rest of the matchbox sequence
  have h5 : su (n - n / 2 - 1) (fun j => qm n (n / 2 + 1 + j)) ≤ 4 := by
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    have h6 : su (n - n / 2 - 1) (fun j => n * qm n (n / 2 + 1 + j)) ≤ su (n - n / 2 - 1) fun j => 2 * (((n / 2 + 1 + j : Nat) : Rat) ^ 1 * qm n (n / 2 + 1 + j)) := su_mono fun j _ => by
      have h7 : (n : Rat) ≤ 2 * (n / 2 + 1 + j : Nat) := by
        have := Rat.natCast_le_natCast.2 (show n ≤ 2 * (n / 2 + 1 + j) by omega)
        rw [Rat.natCast_mul] at this; exact this
      have h8 := Rat.mul_le_mul_of_nonneg_right h7 (qm_nonneg n (n / 2 + 1 + j))
      rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; grind
    rw [su_mul, su_mul] at h6
    have h7 := (dec_q n).mo_one
    have h8 := su_split (fun k => (k : Rat) ^ 1 * qm n k) (n / 2 + 1) (n - n / 2 - 1)
    rw [show n / 2 + 1 + (n - n / 2 - 1) = n by omega] at h8
    have h9 := mo_nonneg (qm_nonneg n) (n / 2 + 1) 1
    rw [mo] at h7 h9
    grind
  have h6 : qm n n ≤ 1 := (dec_q n).le_one (by grind) n (Nat.le_refl n)
  -- together
  have h7 : z n = mo (qm n) (n / 2 + 1) 0 + (su (n - n / 2 - 1) (fun j => qm n (n / 2 + 1 + j)) + qm n n) := by
    have e1 : z n = su (n + 1) (qm n) := by
      rw [qm_sum]
      have h8 := bi_fac n n
      have h9 : ((bi n n : Nat) : Rat) * (fac n * fac n) = fac (2 * n) := by
        rw [Nat.two_mul, ← h8, Rat.natCast_mul, Rat.natCast_mul]
      have h10 := bi_inv n
      refine cancel (fac_two_pos n) ?_
      rw [z, div_mul_self (fac_two_pos n), ← h9]
      generalize ((bi n n : Nat) : Rat)⁻¹ = i at *
      have : ((bi n n : Nat) : Rat) * (fac n * fac n) * (4 ^ n * i) = 4 ^ n * (fac n * fac n) * ((bi n n : Nat) * i) := by clear h8 h9 h10; grind
      rw [this, h10, Rat.mul_one]
    have h8 := su_split (qm n) (n / 2 + 1) (n - n / 2 - 1)
    rw [show n / 2 + 1 + (n - n / 2 - 1) = n by omega] at h8
    have e2 : mo (qm n) (n / 2 + 1) 0 = su (n / 2 + 1) (qm n) := by
      rw [mo]; exact su_congr fun k _ => by rw [Rat.pow_zero, Rat.one_mul]
    rw [e1, su, h8, e2]; grind
  have h8 : 0 ≤ su (n - n / 2 - 1) (fun j => qm n (n / 2 + 1 + j)) := su_nonneg fun j _ => qm_nonneg n _
  have h9 := qm_nonneg n n
  have h10 := su_abs (K := n / 2) (f := fun j => 1 * hh n (j + 1) + (-1) * qm n (j + 1)) (g := fun j => (hh n (j + 1) - qm n (j + 1)).abs)
    fun j _ => eq_le (by congr 1; grind)
  rw [su_add, su_mul, su_mul] at h10
  have h11 := le_abs (1 * su (n / 2) (fun k => hh n (k + 1)) + -1 * su (n / 2) fun k => qm n (k + 1))
  rw [h7, Hm, mo_head, mo_head, hh_zero, qm_zero]
  exact abs_le (by grind) (by grind)

namespace Ord

theorem hm_near : Ord (fun n => Hm n 0 - z n) 0 := ⟨29, by decide, fun n hn => by rw [Rat.pow_zero, Rat.mul_one]; exact Hm_near hn⟩

theorem hm : ∀ j, Ord (fun n => Hm n j) (j + 1)
  | 0 => ((hm_near.up (Nat.zero_le 1)).add scale).congr fun n _ => by grind
  | 1 => (size.const_mul 4).le fun n hn => by
    rw [Rat.abs_of_nonneg (Hm_nonneg n 1)]; exact (dec_half hn).mo_one
  | j + 2 => by
    refine Ord.le (g := fun n => (4 * (j + 1 : Nat)) * (n * Hm n j)) ?_ fun n hn => ?_
    · exact ((size.mul (hm j)).const_mul _).up (by omega)
    · rw [Rat.abs_of_nonneg (Hm_nonneg n _)]
      refine Rat.le_trans ((dec_half hn).mo_two j) (eq_le ?_)
      rw [Hm]; grind

/-- The terms in the middle are smaller than any power of `n`. -/
theorem middle (p : Nat) : Ord (fun n => (n : Rat) ^ p * hh n (n / 2)) 0 := by
  refine div_pow (p + 1) 0 (Ord.le (g := fun n => (2 * 3 ^ (2 * p + 1) * (2 * p + 1 : Nat)) * Hm n (2 * p)) (((hm (2 * p)).const_mul _).up (by omega)) fun n hn => ?_)
  have h1 := (dec_half hn).last (by have : (0 : Rat) < n := Rat.natCast_pos.2 (by omega); grind) (2 * p)
  rw [Nat.add_sub_cancel] at h1
  have h2 := hh_near (n := n) (by omega) (k := n / 2) (by omega)
  have h3 := hh_nonneg n (n / 2)
  have h4 : (n : Rat) ≤ 3 * (n / 2 : Nat) := by
    have := Rat.natCast_le_natCast.2 (show n ≤ 3 * (n / 2) by omega)
    rw [Rat.natCast_mul] at this; exact this
  have h5 := pow_mono Rat.natCast_nonneg h4 (2 * p + 1)
  rw [← mul_pow] at h5
  have h6 : (0 : Rat) ≤ (n : Rat) ^ (p + 1) * (n ^ p * hh n (n / 2)) := Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) h3)
  rw [Rat.abs_of_nonneg h6]
  have e : (n : Rat) ^ (p + 1) * (n ^ p * hh n (n / 2)) = (n : Rat) ^ (2 * p + 1) * hh n (n / 2) := by
    rw [← Rat.mul_assoc, ← pow_add, show p + 1 + p = 2 * p + 1 by omega]
  rw [e, Hm]
  have h7 : (0 : Rat) ≤ 3 ^ (2 * p + 1) := Rat.pow_nonneg (by decide)
  have h8 : (0 : Rat) ≤ ((n / 2 : Nat) : Rat) ^ (2 * p + 1) := Rat.pow_nonneg Rat.natCast_nonneg
  have h9 := Rat.mul_le_mul_of_nonneg_right h5 h3
  have h10 := Rat.mul_le_mul_of_nonneg_left (show hh n (n / 2) ≤ 2 * hh n (n / 2 + 1) by grind) (Rat.mul_nonneg h7 h8)
  have h11 := Rat.mul_le_mul_of_nonneg_left h1 h7
  generalize ((n / 2 : Nat) : Rat) ^ (2 * p + 1) = x at *
  generalize (3 : Rat) ^ (2 * p + 1) = y at *
  generalize (n : Rat) ^ (2 * p + 1) = w at *
  grind

theorem last (p : Nat) : Ord (fun n => (n : Rat) ^ p * hh n (n / 2 + 1)) 0 := (middle p).le fun n hn => by
  have h1 := Rat.pow_nonneg (Rat.natCast_nonneg (a := n)) (n := p)
  rw [Rat.abs_of_nonneg (Rat.mul_nonneg h1 (hh_nonneg _ _))]
  exact Rat.mul_le_mul_of_nonneg_left (hh_mono (by omega) (Nat.le_succ _)) h1

/-- The sums by parts. -/
theorem parts : ∀ j : Nat, Ord (fun n => su (n / 2 + 1) (fun k => (k : Rat) ^ (j + 1) * (hh n k - hh n (k + 1))) - (j + 1 : Nat) * Hm n j) j
  | 0 => by
    refine Ord.le (g := fun n => 1 + (n : Rat) ^ 1 * hh n (n / 2 + 1)) ((const 1).add (last 1)) fun n hn => ?_
    have h1 := (dec_half hn).parts 0
    have h2 := (dec_half hn).parts_zero (Nat.succ_pos _)
    have h3 := hh_nonneg n (n / 2 + 1)
    rw [Nat.add_sub_cancel] at h1 h2
    have h4 := Rat.mul_le_mul_of_nonneg_right (pow_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (show n / 2 ≤ n by omega)) (0 + 1)) h3
    have h5 := Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg (a := n / 2)) (n := 0 + 1)) h3
    have e1 : ((0 + 1 : Nat) : Rat) = 1 := rfl
    rw [Hm]; rw [e1] at h1 ⊢
    exact abs_le (by grind) (by grind)
  | j + 1 => by
    refine Ord.le (g := fun n => ((j + 2 : Nat) * (j + 1 : Nat)) * Hm n j + (n : Rat) ^ (j + 1 + 1) * hh n (n / 2 + 1)) ((hm j |>.const_mul _).add ((last _).up (Nat.zero_le _))) fun n hn => ?_
    have h1 := (dec_half hn).parts (j + 1)
    have h2 := (dec_half hn).parts_succ j
    have h3 := hh_nonneg n (n / 2 + 1)
    rw [Nat.add_sub_cancel] at h1 h2
    have h4 := Rat.mul_le_mul_of_nonneg_right (pow_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (show n / 2 ≤ n by omega)) (j + 1 + 1)) h3
    have h5 := Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg (a := n / 2)) (n := j + 1 + 1)) h3
    have h6 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := j + 2)) (Rat.natCast_nonneg (a := j + 1))) (Hm_nonneg n j)
    have e1 : ((j + 1 + 1 : Nat) : Rat) = (j + 2 : Nat) := rfl
    rw [Hm] at h6 ⊢; rw [Hm]; rw [e1] at h1 ⊢
    exact abs_le (by grind) (by grind)

/-- The recursion for the sums. -/
theorem hm_two (j : Nat) : Ord (fun n => Hm n (j + 2) - 2 * (n * ((j + 1 : Nat) * Hm n j))) (j + 2) := by
  have h1 : Ord (fun n => 2 * n * su (n / 2 + 1) (fun k => (k : Rat) ^ (j + 1) * (hh n k - hh n (k + 1))) - Hm n (j + 2)) (j + 2) :=
    div (Ord.le (g := fun n => 4 * Hm n (j + 3)) ((hm (j + 3)).const_mul 4) fun n hn => by
      have h2 := mo_step (n := n) (K := n / 2 + 1) (a := hh n) (e := 4) (fun k hk => near_h (by omega) (half_lt hk)) j
      rw [Hm, Hm]; exact h2)
  have h2 := (size.mul (parts j)).const_mul 2
  exact ((h2.up (by omega)).sub h1).congr fun n _ => by grind

/-- The first sum to second order. -/
theorem hm_one : Ord (fun n => Hm n 1 - (2 * n + z n / 3)) 0 := by
  have h1 : Ord (fun n => 6 * (n * (Hm n 1 - 2 * n)) - Hm n 2) 2 := by
    refine div (Ord.le (g := fun n => 12 * (n * Hm n 1 + Hm n 3) + 12 * ((n : Rat) ^ 3 * hh n (n / 2 + 1))) (Ord.add ?_ (((last 3).const_mul 12).up (Nat.zero_le _))) fun n hn => ?_)
    · exact (((size.mul (hm 1)).up (Nat.le_refl 4)).add (hm 3)).const_mul 12
    · have h2 := su_mono (K := n / 2 + 1) fun k hk => fine_upper (n := n) (by omega) (half_lt hk)
      have h3 := su_mono (K := n / 2 + 1) fun k hk => fine_lower (n := n) (by omega) (half_lt hk)
      have e1 : ∀ J, su J (fun k => n * (n * (n * (hh n k - hh n (k + 1)))) + n * (k * k) / 12 * hh n k) =
          n * (n * (n * (hh n 0 - hh n J))) + n / 12 * mo (hh n) J 2 := by
        intro J
        induction J with
        | zero => rw [su, mo, su]; grind
        | succ J ih =>
          rw [mo] at ih
          rw [su, ih, mo, su, pow_two' ((J : Nat) : Rat)]; grind
      have e2 : ∀ J, su J (fun k => n * n * k / 2 * hh n k + (n * k + k * k * k) * hh n k) =
          n * n / 2 * mo (hh n) J 1 + (n * mo (hh n) J 1 + mo (hh n) J 3) := by
        intro J
        induction J with
        | zero => rw [su, mo, su, mo, su]; grind
        | succ J ih =>
          rw [mo, mo] at ih
          rw [su, ih, mo, su, mo, su, pow_three' ((J : Nat) : Rat),
            pow_one' ((J : Nat) : Rat)]; grind
      have e3 : ∀ J, su J (fun k => n * n * k / 2 * hh n k) = n * n / 2 * mo (hh n) J 1 := by
        intro J
        induction J with
        | zero => rw [su, mo, su]; grind
        | succ J ih =>
          rw [mo] at ih
          rw [su, ih, mo, su, pow_one' ((J : Nat) : Rat)]; grind
      have e4 : ∀ J, su J (fun k => n * (n * (n * (hh n k - hh n (k + 1)))) + n * (k * k) / 12 * hh n k + (n * k + k * k * k) * hh n k) =
          n * (n * (n * (hh n 0 - hh n J))) + n / 12 * mo (hh n) J 2 + (n * mo (hh n) J 1 + mo (hh n) J 3) := by
        intro J
        have h4 := e1 J; have h5 := e2 J; have h6 := e3 J
        rw [su_add] at h5 ⊢; rw [h4]; grind
      rw [e1, e2, hh_zero] at h2
      rw [e3, e4, hh_zero] at h3
      have h4 := Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg (a := n)) (n := 3)) (hh_nonneg n (n / 2 + 1))
      have e5 : (n : Rat) ^ 3 = n * n * n := pow_three' _
      rw [e5] at h4 ⊢
      rw [Hm, Hm, Hm]
      generalize mo (hh n) (n / 2 + 1) 1 = x at *
      generalize mo (hh n) (n / 2 + 1) 2 = y at *
      generalize mo (hh n) (n / 2 + 1) 3 = w at *
      generalize hh n (n / 2 + 1) = a at *
      clear e1 e2 e3 e4 e5
      exact abs_le (by grind) (by grind)
  have h2 : Ord (fun n => 6 * (Hm n 1 - 2 * n) - 2 * Hm n 0) 0 := by
    refine div ((h1.add (hm_two 0)).congr fun n _ => ?_)
    have e : ((0 + 1 : Nat) : Rat) = 1 := rfl
    rw [e]; grind
  exact ((h2.add (hm_near.const_mul 2)).const_mul (1 / 6)).congr fun n _ => by grind

end Ord

/-! ### The numbers of words with `k` missing pairs, divided by `(n!) ^ n` -/

noncomputable def tt (n k : Nat) : Rat := T n (n * n - k) * ((fac n : Rat) ^ n)⁻¹

theorem big_inv (n : Nat) : (fac n : Rat) ^ n * ((fac n : Rat) ^ n)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (big_pos n))

theorem T_tt (n k : Nat) : T n (n * n - k) = (fac n : Rat) ^ n * tt n k := by
  have h := big_inv n
  rw [tt]
  have : (fac n : Rat) ^ n * (T n (n * n - k) * ((fac n : Rat) ^ n)⁻¹) = T n (n * n - k) * ((fac n : Rat) ^ n * ((fac n : Rat) ^ n)⁻¹) := by clear h; grind
  rw [this, h, Rat.mul_one]

theorem T_nonneg (n K : Nat) : 0 ≤ T n K := sw_nonneg fun _ _ => ind_nonneg _

theorem tt_nonneg (n k : Nat) : 0 ≤ tt n k := Rat.mul_nonneg (T_nonneg _ _) (Rat.le_of_lt (Rat.inv_pos.2 (big_pos n)))

theorem tt_le {n k : Nat} (hk : k ≤ n * n) : tt n k ≤ (k + 1 : Nat) * (n * hh n k) := by
  have h := T_le (n := n) (k := k) (K := n * n - k) (by omega)
  rw [T_tt] at h
  exact Rat.le_of_mul_le_mul_left h (big_pos n)

theorem tt_near {n k : Nat} (hn : 2 ≤ n) (hk : 2 * (k + 1) ≤ n) :
    (n * (n * (tt n k - (k + 1 : Nat) * hh n (k + 1)))).abs ≤
      13 * (((k + 1 : Nat) : Rat) ^ 3 * hh n (k + 1) + n * ((k + 1 : Nat) * hh n (k + 1))) := by
  have hkn : k ≤ n * n := Nat.le_trans (by omega) (Nat.le_mul_self n)
  have h1 := T_fine_upper (n := n) (k := k) (K := n * n - k) hn (by omega) hk
  have h2 := T_fine_lower (n := n) (k := k) (K := n * n - k) hn (by omega) hk
  rw [T_tt] at h1 h2
  have h3 : n * (n * tt n k) ≤ (n * n * (k + 1 : Nat) + 13 * ((k + 1 : Nat) * (k + 1 : Nat) * (k + 1 : Nat) + n * (k + 1 : Nat))) * hh n (k + 1) :=
    Rat.le_of_mul_le_mul_left (Rat.le_trans (eq_le (by grind)) h1) (big_pos n)
  have h4 : (n * n * (k + 1 : Nat) - 13 * ((k + 1 : Nat) * (k + 1 : Nat) * (k + 1 : Nat) + n * (k + 1 : Nat))) * hh n (k + 1) ≤ n * (n * tt n k) :=
    Rat.le_of_mul_le_mul_left (Rat.le_trans h2 (eq_le (by grind))) (big_pos n)
  rw [pow_three']
  clear h1 h2
  exact abs_le (by grind) (by grind)

/-- The error for the terms with few missing pairs. -/
noncomputable def er (j n : Nat) : Rat := 13 * (Hm n (j + 3) + n * Hm n (j + 1)) / ((n : Rat) * n)

/-- The error for the other terms. -/
noncomputable def ta (j n : Nat) : Rat := 2 ^ (j + 2) * ((n : Rat) ^ (2 * j + 5) * hh n (n / 2))

theorem Ord.er (j : Nat) : Ord (Pairs.er j) j := by
  refine Ord.div (Ord.div (Ord.congr (g := fun n => 13 * (Hm n (j + 3) + n * Hm n (j + 1))) ?_ fun n hn => ?_))
  · exact ((hm (j + 3)).add ((size.mul (hm (j + 1))).up (by omega))).const_mul 13
  · have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
    rw [Pairs.er, ← Rat.mul_assoc, div_mul_self (Rat.mul_pos hn1 hn1)]

theorem Ord.ta (j : Nat) : Ord (Pairs.ta j) 0 := (middle _).const_mul _

/-- The terms with many missing pairs. -/
theorem tail_le {n : Nat} (hn : 24 ≤ n) {j : Nat} {w : Nat → Rat} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ ((k + 1 : Nat) : Rat) ^ j) :
    su (n * n + 1 - n / 2) (fun i => w (n / 2 + i) * tt n (n / 2 + i)) ≤ ta j n := by
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hnn : n / 2 ≤ n * n := Nat.le_trans (Nat.div_le_self n 2) (Nat.le_mul_self n)
  have ha := hh_nonneg n (n / 2)
  have hN : ∀ i, i ≤ n * n + 1 → ((i : Nat) : Rat) ≤ 2 * (n * n) := fun i hi => by
    have h5 : ((i : Nat) : Rat) ≤ (2 * (n * n) : Nat) := Rat.natCast_le_natCast.2 (by have := Nat.mul_le_mul hn hn; omega)
    rw [Rat.natCast_mul, Rat.natCast_mul] at h5; exact h5
  have hM : (0 : Rat) ≤ 2 * (n * n) := by have := Rat.mul_nonneg hn0 hn0; grind
  have h1 : ∀ i, i < n * n + 1 - n / 2 → w (n / 2 + i) * tt n (n / 2 + i) ≤ (2 * (n * n)) ^ (j + 1) * (n * hh n (n / 2)) := fun i hi => by
    have h2 := tt_le (n := n) (k := n / 2 + i) (by omega)
    have h3 := hN (n / 2 + i + 1) (by omega)
    have h4 : (n : Rat) * hh n (n / 2 + i) ≤ n * hh n (n / 2) := Rat.mul_le_mul_of_nonneg_left (hh_mono (by omega) (Nat.le_add_right _ _)) hn0
    have h5 := Rat.le_trans h2 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h4 Rat.natCast_nonneg) (Rat.mul_le_mul_of_nonneg_right h3 (Rat.mul_nonneg hn0 ha)))
    have h6 := Rat.le_trans (hw (n / 2 + i)).2 (pow_mono Rat.natCast_nonneg h3 j)
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h5 (hw _).1) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h6 (Rat.mul_nonneg hM (Rat.mul_nonneg hn0 ha))) (eq_le ?_))
    rw [Rat.pow_succ]; grind
  refine Rat.le_trans (su_mono h1) ?_
  rw [su_const]
  have h2 := hN (n * n + 1 - n / 2) (by omega)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg (Rat.pow_nonneg hM) (Rat.mul_nonneg hn0 ha))) (eq_le ?_)
  have e : (2 * ((n : Rat) * n)) ^ (j + 2) = 2 ^ (j + 2) * (n : Rat) ^ (2 * j + 4) := by
    rw [← mul_pow]; congr 1
    have h3 : ∀ i : Nat, ((n : Rat) * n) ^ i = (n : Rat) ^ (2 * i) := fun i => by
      induction i with
      | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
      | succ i ih => rw [Rat.pow_succ, ih, show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
    rw [h3, show 2 * (j + 2) = 2 * j + 4 by omega]
  rw [ta, show 2 * j + 5 = 2 * j + 4 + 1 from rfl, Rat.pow_succ (n : Rat) (2 * j + 4)]
  have e2 : 2 * ((n : Rat) * n) * ((2 * (n * n)) ^ (j + 1) * (n * hh n (n / 2))) = (2 * ((n : Rat) * n)) ^ (j + 2) * (n * hh n (n / 2)) := by
    rw [show j + 2 = j + 1 + 1 from rfl, Rat.pow_succ (2 * ((n : Rat) * n)) (j + 1)]; grind
  rw [e2, e]; grind

/-- The sums over all numbers of missing pairs, with weights. -/
theorem weighted {n : Nat} (hn : 24 ≤ n) {j : Nat} {w : Nat → Rat} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ ((k + 1 : Nat) : Rat) ^ j) :
    (su (n * n + 1) (fun k => w k * tt n k) - su (n / 2) fun k => w k * ((k + 1 : Nat) * hh n (k + 1))).abs ≤ er j n + ta j n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hnn : n / 2 ≤ n * n := Nat.le_trans (Nat.div_le_self n 2) (Nat.le_mul_self n)
  have h1 := su_split (fun k => w k * tt n k) (n / 2) (n * n + 1 - n / 2)
  rw [show n / 2 + (n * n + 1 - n / 2) = n * n + 1 by omega] at h1
  have h2 := tail_le hn hw
  have h3 : 0 ≤ su (n * n + 1 - n / 2) (fun i => w (n / 2 + i) * tt n (n / 2 + i)) := su_nonneg fun i _ => Rat.mul_nonneg (hw _).1 (tt_nonneg _ _)
  have h4 := su_abs (K := n / 2) (f := fun k => (n * n) * (w k * tt n k) + -(n * n) * (w k * ((k + 1 : Nat) * hh n (k + 1))))
    (g := fun k => 13 * (((k + 1 : Nat) : Rat) ^ (j + 2 + 1) * hh n (k + 1)) + 13 * n * (((k + 1 : Nat) : Rat) ^ (j + 1) * hh n (k + 1))) fun k hk => by
      have h5 := tt_near (n := n) (k := k) (by omega) (by omega)
      have h6 := le_abs (n * (n * (tt n k - (k + 1 : Nat) * hh n (k + 1))))
      have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h6.1 h5) (hw k).1
      have h8 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h6.2 h5) (hw k).1
      have hb := hh_nonneg n (k + 1)
      have h9 : 0 ≤ 13 * (((k + 1 : Nat) : Rat) ^ 3 * hh n (k + 1) + n * ((k + 1 : Nat) * hh n (k + 1))) := by
        have h10 := Rat.mul_nonneg (Rat.pow_nonneg (Rat.natCast_nonneg (a := k + 1)) (n := 3)) hb
        have h11 := Rat.mul_nonneg (Rat.le_of_lt hn1) (Rat.mul_nonneg (Rat.natCast_nonneg (a := k + 1)) hb)
        grind
      have h10 := Rat.mul_le_mul_of_nonneg_right (hw k).2 h9
      have e1 : ((k + 1 : Nat) : Rat) ^ (j + 2 + 1) = ((k + 1 : Nat) : Rat) ^ j * ((k + 1 : Nat) : Rat) ^ 3 := by rw [show j + 2 + 1 = j + 3 from rfl, pow_add]
      have e2 : ((k + 1 : Nat) : Rat) ^ (j + 1) = ((k + 1 : Nat) : Rat) ^ j * (k + 1 : Nat) := Rat.pow_succ _ _
      rw [e1, e2]
      generalize ((k + 1 : Nat) : Rat) ^ 3 = y at *
      generalize ((k + 1 : Nat) : Rat) ^ j = x at *
      generalize hh n (k + 1) = b at *
      generalize ((k + 1 : Nat) : Rat) = l at *
      generalize tt n k = t at *
      generalize w k = v at *
      clear h1 h2 h3 h5 h6 hw e1 e2
      exact abs_le (by grind) (by grind)
  rw [su_add, su_add, su_mul, su_mul, su_mul, su_mul, ← mo_split, ← mo_split] at h4
  have h5 : (n * n) * er j n = 13 * (Hm n (j + 3) + n * Hm n (j + 1)) := div_mul_self (Rat.mul_pos hn1 hn1)
  have h6 : (su (n / 2) (fun k => w k * tt n k) - su (n / 2) fun k => w k * ((k + 1 : Nat) * hh n (k + 1))).abs ≤ er j n := by
    have h7 := le_abs (n * n * su (n / 2) (fun k => w k * tt n k) + -(n * n) * su (n / 2) fun k => w k * ((k + 1 : Nat) * hh n (k + 1)))
    have h8 : 13 * mo (hh n) (n / 2 + 1) (j + 2 + 1) + 13 * n * mo (hh n) (n / 2 + 1) (j + 1) = n * n * er j n := by
      rw [h5, Hm, Hm]; grind
    rw [h8] at h4
    have hp := Rat.mul_pos hn1 hn1
    exact abs_le (Rat.le_of_mul_le_mul_left (by grind) hp) (Rat.le_of_mul_le_mul_left (by grind) hp)
  have h7 := le_abs (su (n / 2) (fun k => w k * tt n k) - su (n / 2) fun k => w k * ((k + 1 : Nat) * hh n (k + 1)))
  rw [h1]
  exact abs_le (by grind) (by grind)

/-! ### Moments -/

/-- The sum of `k ^ j` over all words, where `k` is the number of missing pairs, divided by `(n!) ^ n`. The empty word is left out. -/
noncomputable def Mo (n j : Nat) : Rat := su (n * n + 1) fun k => (k : Rat) ^ j * tt n k

namespace Ord

theorem mo_zero : Ord (fun n => Mo n 0 - Hm n 1) 0 :=
  Ord.le (g := fun n => Pairs.er 0 n + Pairs.ta 0 n) ((Ord.er 0).add (Ord.ta 0)) fun n hn => by
    have h1 := weighted hn (j := 0) (w := fun k => (k : Rat) ^ 0) fun k => by rw [Rat.pow_zero, Rat.pow_zero]; exact ⟨by decide, Rat.le_refl⟩
    have e : Hm n 1 = su (n / 2) fun k => (k : Rat) ^ 0 * ((k + 1 : Nat) * hh n (k + 1)) := by
      rw [Hm, show (1 : Nat) = 0 + 1 from rfl, mo_split]
      exact su_congr fun k _ => by rw [Rat.pow_zero, Rat.one_mul, pow_one']
    rw [e]; exact h1

theorem mo_succ (j : Nat) : Ord (fun n => Mo n (j + 1) - Hm n (j + 2)) (j + 2) :=
  Ord.le (g := fun n => (Pairs.er (j + 1) n + Pairs.ta (j + 1) n) + (j + 1 : Nat) * Hm n (j + 1))
    ((((Ord.er (j + 1)).up (by omega)).add ((Ord.ta (j + 1)).up (by omega))).add ((hm (j + 1)).const_mul _)) fun n hn => by
    have h1 := weighted hn (j := j + 1) (w := fun k => (k : Rat) ^ (j + 1)) fun k =>
      ⟨Rat.pow_nonneg Rat.natCast_nonneg, pow_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (Nat.le_succ k)) _⟩
    have h2 : Hm n (j + 2) = su (n / 2) fun k => ((k + 1 : Nat) : Rat) ^ (j + 2) * hh n (k + 1) := mo_split _ _ _
    have h3 : Hm n (j + 1) = su (n / 2) fun k => ((k + 1 : Nat) : Rat) ^ (j + 1) * hh n (k + 1) := mo_split _ _ _
    have h4 : (su (n / 2) fun k => (k : Rat) ^ (j + 1) * ((k + 1 : Nat) * hh n (k + 1))) ≤ Hm n (j + 2) := by
      rw [h2]
      refine su_mono fun k _ => ?_
      have h5 := Rat.mul_le_mul_of_nonneg_right (pow_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 (Nat.le_succ k)) (j + 1))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := k + 1)) (hh_nonneg n (k + 1)))
      rw [show j + 2 = j + 1 + 1 from rfl, Rat.pow_succ _ (j + 1), Rat.mul_assoc]; exact h5
    have h5 : Hm n (j + 2) ≤ su (n / 2) (fun k => (k : Rat) ^ (j + 1) * ((k + 1 : Nat) * hh n (k + 1))) + (j + 1 : Nat) * Hm n (j + 1) := by
      rw [h2, h3, ← su_mul, ← su_add]
      refine su_mono fun k _ => ?_
      have h6 := Rat.mul_le_mul_of_nonneg_right (pow_upper k j) (Rat.mul_nonneg (Rat.natCast_nonneg (a := k + 1)) (hh_nonneg n (k + 1)))
      rw [show j + 2 = j + 1 + 1 from rfl, Rat.pow_succ _ (j + 1)]
      refine Rat.le_trans (Rat.le_trans (eq_le (Rat.mul_assoc _ _ _)) h6) (eq_le ?_)
      rw [Rat.pow_succ ((k + 1 : Nat) : Rat) j]
      generalize ((k + 1 : Nat) : Rat) ^ j = x
      grind
    have h6 := le_abs (su (n * n + 1) (fun k => (k : Rat) ^ (j + 1) * tt n k) - su (n / 2) fun k => (k : Rat) ^ (j + 1) * ((k + 1 : Nat) * hh n (k + 1)))
    rw [Mo]
    exact abs_le (by grind) (by grind)

/-- The number of words to second order. -/
theorem mo_count : Ord (fun n => Mo n 0 - (2 * n + z n / 3)) 0 := (mo_zero.add hm_one).congr fun n _ => by grind

theorem mo_first : Ord (fun n => Mo n 0 - 2 * n) 1 := ((mo_count.up (Nat.zero_le 1)).add (scale.const_mul (1 / 3))).congr fun n _ => by grind

theorem mu : ∀ j, Ord (fun n => Pairs.mu n j) j
  | 0 => const 1
  | 1 => scale
  | j + 2 => (((size.mul (mu j)).const_mul (2 * (j + 2 : Nat))).up (by omega)).congr fun n _ => by rw [Pairs.mu]; grind

theorem hm_mu : ∀ j, Ord (fun n => Hm n (j + 1) - 2 * n * Pairs.mu n j) (j + 1)
  | 0 => ((hm_one.up (Nat.zero_le 1)).add (scale.const_mul (1 / 3))).congr fun n _ => by rw [Pairs.mu]; grind
  | 1 => ((hm_two 0).add (((size.mul hm_near).const_mul 2).up (by omega))).congr fun n _ => by
    have e : ((0 + 1 : Nat) : Rat) = 1 := rfl
    rw [Pairs.mu, e]; grind
  | j + 2 => ((hm_two (j + 1)).add (((size.mul (hm_mu j)).const_mul (2 * (j + 2 : Nat))).up (by omega))).congr fun n _ => by
    have e : ((j + 1 + 1 : Nat) : Rat) = (j + 2 : Nat) := rfl
    rw [Pairs.mu, e]; grind

/-- All moments. -/
theorem moments : ∀ j, Ord (fun n => Mo n j - Pairs.mu n j * Mo n 0) (j + 1)
  | 0 => ((const 0).up (Nat.zero_le _)).congr fun n _ => by rw [Pairs.mu]; grind
  | j + 1 => (((mo_succ j).add (hm_mu (j + 1))).sub (((mu (j + 1)).mul mo_first).up (Nat.le_refl _))).congr fun n _ => by grind

end Ord

/-! ### The limit law -/

/-- The number `(1 - 1 / (4 n)) ^ (k ^ 2)`, which is close to `exp (-k ^ 2 / (4 n))`. -/
def ga (n k : Nat) : Rat := (1 - 1 / (4 * n)) ^ (k * k)

theorem pow_ge {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ m : Nat, 1 - m * x ≤ (1 - x) ^ m
  | 0 => by rw [Rat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | m + 1 => by
    have h2 := Rat.mul_le_mul_of_nonneg_right (pow_ge h0 h1 m) (show 0 ≤ 1 - x by grind)
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) h0) h0
    rw [Rat.pow_succ, natCast_succ]; grind

theorem pow_le {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ m : Nat, (1 - x) ^ m ≤ 1 - m * x + m * m / 2 * (x * x)
  | 0 => by rw [Rat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | m + 1 => by
    have h2 := Rat.mul_le_mul_of_nonneg_right (pow_le h0 h1 m) (show 0 ≤ 1 - x by grind)
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.natCast_nonneg (a := m))) (Rat.mul_nonneg h0 h0)) h0
    have h4 := Rat.mul_nonneg h0 h0
    rw [Rat.pow_succ, natCast_succ]; grind

section
variable {n : Nat}

theorem quarter (hn : 0 < n) : 4 * (n : Rat) * (1 / (4 * n)) = 1 ∧ (0 : Rat) ≤ 1 / (4 * n) ∧ 1 / (4 * (n : Rat)) ≤ 1 := by
  have hn1 : (1 : Rat) ≤ n := Rat.natCast_le_natCast.2 hn
  have hp : (0 : Rat) < 4 * n := by grind
  have h1 : 4 * (n : Rat) * (1 / (4 * n)) = 1 := div_mul_self hp
  have h2 : (0 : Rat) ≤ 1 / (4 * n) := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hp)
  refine ⟨h1, h2, Rat.le_of_mul_le_mul_left (c := 4 * (n : Rat)) ?_ hp⟩
  rw [h1]; grind

theorem ga_nonneg (hn : 0 < n) (k : Nat) : 0 ≤ ga n k := Rat.pow_nonneg (by have := quarter hn; grind)

theorem ga_zero (n : Nat) : ga n 0 = 1 := by rw [ga, Nat.zero_mul, Rat.pow_zero]

theorem ga_step (n k : Nat) : ga n (k + 1) = ga n k * (1 - 1 / (4 * n)) ^ (2 * k + 1) := by
  rw [ga, ga, ← pow_add]; congr 1; grind

/-- The recursion of this sequence. The deviation is at most one half from above. -/
theorem ga_drop (hn : 0 < n) (k : Nat) :
    2 * n * (ga n k - ga n (k + 1)) ≤ (k + 1 / 2) * ga n k ∧
    n * ((k + 1 / 2) * ga n k) ≤ n * (2 * n * (ga n k - ga n (k + 1))) + (2 * k + 1) * (2 * k + 1) / 16 * ga n k := by
  have hq := quarter hn
  have h1 := pow_ge hq.2.1 hq.2.2 (2 * k + 1)
  have h2 := pow_le hq.2.1 hq.2.2 (2 * k + 1)
  have hb := ga_nonneg hn k
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e : ((2 * k + 1 : Nat) : Rat) = 2 * k + 1 := by rw [natCast_succ, Rat.natCast_mul]; rfl
  rw [e] at h1 h2
  rw [ga_step]
  generalize (1 - 1 / (4 * (n : Rat))) ^ (2 * k + 1) = g at *
  generalize ga n k = b at *
  have hx := hq.1
  generalize 1 / (4 * (n : Rat)) = x at *
  clear hq
  have h3 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hn0 hb)
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg hn0 (Rat.mul_nonneg hn0 hb))
  have e1 : n * b * (1 - (2 * k + 1) * x) = n * b - (2 * k + 1) / 4 * b * (4 * n * x) := by clear h1 h2 h3 h4 hx; grind
  have e2 : n * (n * b) * (1 - (2 * k + 1) * x + (2 * k + 1) * (2 * k + 1) / 2 * (x * x)) =
      n * (n * b) - n * ((2 * k + 1) / 4 * b) * (4 * n * x) + (2 * k + 1) * (2 * k + 1) / 32 * b * ((4 * n * x) * (4 * n * x)) := by clear h1 h2 h3 h4 hx; grind
  rw [e1, hx] at h3
  rw [e2, hx] at h4
  clear h1 h2 e1 e2 hx
  constructor <;> grind

theorem ga_anti (hn : 0 < n) : ∀ {k m : Nat}, k ≤ m → ga n m ≤ ga n k := fun {k m} h => by
  have hq := quarter hn
  obtain ⟨i, hi⟩ : ∃ i, m * m = k * k + i := ⟨m * m - k * k, by have := Nat.mul_le_mul h h; omega⟩
  have h1 : (1 - 1 / (4 * (n : Rat))) ^ i ≤ 1 := by
    have h2 := pow_mono (a := 1 - 1 / (4 * (n : Rat))) (b := 1) (by grind) (by grind) i
    have h3 : ∀ i : Nat, (1 : Rat) ^ i = 1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [h3] at h2; exact h2
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ga_nonneg hn k)
  rw [ga, hi, pow_add]
  rw [Rat.mul_one] at h2; exact h2

theorem ga_near (hn : 0 < n) (k : Nat) :
    (n * (2 * n * (ga n k - ga n (k + 1)) - k * ga n k)).abs ≤ (n + 4 * (k * k)) * ga n k := by
  have h1 := ga_drop hn k
  have hb := ga_nonneg hn k
  have hn1 : (1 : Rat) ≤ n := Rat.natCast_le_natCast.2 hn
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have h2 := Rat.mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ (n : Rat) by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 1 by grind) hb
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) hb
  have h5 := Rat.mul_nonneg (show 0 ≤ (k : Rat) * k - k by have := nat_sq k; grind) hb
  have h6 := h1.2
  generalize ga n k = b at *
  generalize ga n (k + 1) = b' at *
  exact abs_le (by grind) (by grind)

theorem dec_ga (hn : 0 < n) : Dec (4 * n) (n / 2 + 1) (ga n) where
  c0 := by have := Rat.natCast_nonneg (a := n); grind
  zero := ga_zero n
  nonneg := ga_nonneg hn
  dec := fun k hk => by
    have h1 := (ga_drop hn k).2
    have hb := ga_nonneg hn k
    have hn1 : (1 : Rat) ≤ n := Rat.natCast_le_natCast.2 hn
    have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
    have h2 := half_cast (half_lt hk)
    refine Rat.le_of_mul_le_mul_left ?_ (show (0 : Rat) < n by grind)
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ (n : Rat) - 2 * k by grind)) hb
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ (n : Rat) by grind)) hb
    have h5 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 2 * k by grind) hb
    have h6 := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 1 by grind) hb
    generalize ga n k = b at *
    generalize ga n (k + 1) = b' at *
    grind

end

/-! ### Integer square roots -/

theorem exists_root : ∀ n : Nat, ∃ r : Nat, r * r ≤ n ∧ n < (r + 1) * (r + 1)
  | 0 => ⟨0, by decide, by decide⟩
  | n + 1 => by
    obtain ⟨r, h1, h2⟩ := exists_root n
    by_cases h : n + 1 < (r + 1) * (r + 1)
    · exact ⟨r, by omega, h⟩
    · refine ⟨r + 1, by omega, ?_⟩
      have : (r + 1 + 1) * (r + 1 + 1) = (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by grind
      omega

theorem sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  rcases Rat.le_total (a := x) (b := y) with h1 | h1
  · exact h1
  · have h2 : 0 ≤ (x - y) * (x - y) := Rat.mul_nonneg (by grind) (by grind)
    have h3 := Rat.mul_nonneg hy (show 0 ≤ x - y by grind)
    refine Rat.not_lt.1 fun h4 => ?_
    have h5 := Rat.mul_pos (show 0 < x - y by grind) (show 0 < x - y by grind)
    grind

/-- The scale `z n` is at most four times a natural number `r` with `r ^ 2 ≤ n`. -/
theorem root_scale {n : Nat} (hn : 0 < n) : ∃ r : Nat, 0 < r ∧ r * r ≤ n ∧ z n ≤ 4 * r := by
  obtain ⟨r, h1, h2⟩ := exists_root n
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at h2; omega
    · exact h
  refine ⟨r, hr, h1, ?_⟩
  have h3 := z_upper hn
  have h4 : (n : Rat) ≤ ((r + 1 : Nat) : Rat) * (r + 1 : Nat) := by rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 (Nat.le_of_lt h2)
  have hr1 : (1 : Rat) ≤ r := Rat.natCast_le_natCast.2 hr
  rw [natCast_succ] at h4
  refine Rat.le_trans (sq_le (y := 2 * ((r : Rat) + 1)) (by grind) ?_) (by grind)
  grind

namespace Ord

/-- The number of the terms of a fast decreasing sequence has the order `√n`. -/
theorem count {a : Nat → Nat → Rat} (h : ∀ n : Nat, 24 ≤ n → Dec (4 * n) (n / 2 + 1) (a n)) : Ord (fun n => mo (a n) (n / 2 + 1) 0) 1 :=
  ⟨10, by decide, fun n hn => by
    have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
    have h1 := mo_nonneg (h n hn).nonneg (n / 2 + 1) 0
    obtain ⟨r, hr, h2, h3⟩ := root_scale (n := n) (by omega)
    have h4 := (h n hn).m0_le (by grind) h2
    have h5 := z_sq_ge n
    have hz := z_pos n
    rw [Rat.abs_of_nonneg h1, pow_one']
    refine Rat.le_of_mul_le_mul_left ?_ hz
    have h6 := Rat.mul_le_mul_of_nonneg_right h3 h1
    grind⟩

theorem ga_zero : Ord (fun n => mo (ga n) (n / 2 + 1) 0) 1 := count fun n hn => dec_ga (by omega)

theorem ga_two : Ord (fun n => mo (ga n) (n / 2 + 1) 2) 3 :=
  Ord.le (g := fun n => 4 * (n * mo (ga n) (n / 2 + 1) 0)) (((size.mul ga_zero).const_mul 4).up (Nat.le_refl 3)) fun n hn => by
    rw [Rat.abs_of_nonneg (mo_nonneg (ga_nonneg (by omega)) _ _)]
    refine Rat.le_trans ((dec_ga (n := n) (by omega)).mo_two 0) (eq_le ?_)
    have e : ((0 + 1 : Nat) : Rat) = 1 := rfl
    rw [e]; grind

end Ord

/-- The bound for the distance of the two sequences, multiplied by `2 n`. -/
noncomputable def di (n : Nat) : Rat := (n * (Hm n 0 + mo (ga n) (n / 2 + 1) 0) + 4 * (Hm n 2 + mo (ga n) (n / 2 + 1) 2)) / n

theorem Ord.di : Ord Pairs.di 1 := by
  refine Ord.div (Ord.congr (g := fun n => n * (Hm n 0 + mo (ga n) (n / 2 + 1) 0) + 4 * (Hm n 2 + mo (ga n) (n / 2 + 1) 2)) ?_ fun n hn => ?_)
  · exact ((size.mul ((hm 0).add Ord.ga_zero)).up (Nat.le_refl 3)).add (((hm 2).add ga_two).const_mul 4)
  · rw [Pairs.di, div_mul_self (Rat.natCast_pos.2 (by omega))]

theorem di_le {n : Nat} (hn : 24 ≤ n) {m : Nat} (hm : m ≤ n / 2 + 1) : 2 * n * (hh n m - ga n m).abs ≤ di n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := compare_max (n := n) (K := m) (a := hh n) (b := ga n) (e := fun k => n + 4 * (k * k)) (by rw [hh_zero, ga_zero]) (by omega)
    (fun k hk => Rat.le_trans (near_h (by omega) (half_lt (by omega))) (by have := Rat.mul_nonneg (Rat.le_of_lt hn1) (hh_nonneg n k); grind))
    fun k _ => ga_near (by omega) k
  obtain ⟨i, hi⟩ : ∃ i, n / 2 + 1 = m + i := ⟨n / 2 + 1 - m, by omega⟩
  have hp : ∀ k : Nat, 0 ≤ (n + 4 * ((k : Rat) * k)) * (hh n k + ga n k) := fun k => by
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.natCast_nonneg (a := k))
    have h3 := hh_nonneg n k; have h4 := ga_nonneg (n := n) (by omega) k
    exact Rat.mul_nonneg (by grind) (by grind)
  have h2 := su_split (fun k => (n + 4 * ((k : Rat) * k)) * (hh n k + ga n k)) m i
  have h3 : 0 ≤ su i fun j => (n + 4 * (((m + j : Nat) : Rat) * (m + j : Nat))) * (hh n (m + j) + ga n (m + j)) := su_nonneg fun j _ => hp _
  rw [← hi] at h2
  have h4 : su (n / 2 + 1) (fun k => (n + 4 * ((k : Rat) * k)) * (hh n k + ga n k)) =
      n * (Hm n 0 + mo (ga n) (n / 2 + 1) 0) + 4 * (Hm n 2 + mo (ga n) (n / 2 + 1) 2) := by
    rw [Hm, Hm]
    generalize n / 2 + 1 = K
    clear h1 h2 h3 hi hm
    induction K with
    | zero => rw [mo, mo, mo, mo, su, su, su, su, su]; grind
    | succ K ih => rw [mo, mo, mo, mo] at ih ⊢; rw [su, ih, su, su, su, su, pow_two' (K : Rat), Rat.pow_zero]; grind
  have h5 : n * di n = n * (Hm n 0 + mo (ga n) (n / 2 + 1) 0) + 4 * (Hm n 2 + mo (ga n) (n / 2 + 1) 2) := div_mul_self hn1
  refine Rat.le_of_mul_le_mul_left ?_ hn1
  rw [h5, ← h4, h2]
  grind

/-! ### The number of words with at least `m` missing pairs -/

/-- The number of nonempty words with at least `m` missing pairs, divided by `(n!) ^ n`. -/
noncomputable def Wm (n m : Nat) : Rat := su (n * n + 1) fun k => (if m ≤ k then 1 else 0) * tt n k

theorem Wm_anti (n : Nat) {l m : Nat} (h : l ≤ m) : Wm n m ≤ Wm n l := su_mono fun k _ => by
  refine Rat.mul_le_mul_of_nonneg_right ?_ (tt_nonneg n k)
  by_cases h1 : m ≤ k
  · rw [ite_eq_left h1, ite_eq_left (Nat.le_trans h h1)]; exact Rat.le_refl
  · rw [ite_eq_right h1]
    by_cases h2 : l ≤ k
    · rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h2]; exact Rat.le_refl

theorem Wm_nonneg (n m : Nat) : 0 ≤ Wm n m := su_nonneg fun k _ => Rat.mul_nonneg (by split <;> decide) (tt_nonneg n k)

theorem tele_from (a : Nat → Rat) (m : Nat) : ∀ i, su (m + i) (fun k => (if m ≤ k then 1 else 0) * (a k - a (k + 1))) = a m - a (m + i)
  | 0 => by
    rw [su_congr (g := fun _ => 0) fun k hk => by rw [ite_eq_right (by omega), Rat.zero_mul], su_zero, Nat.add_zero, Rat.sub_self]
  | i + 1 => by rw [← Nat.add_assoc, su, tele_from a m i, ite_eq_left (Nat.le_add_right m i)]; grind

theorem Wm_first {n : Nat} (hn : 24 ≤ n) {m : Nat} (hm : m ≤ n / 2) :
    (Wm n m - 2 * n * hh n (m + 1)).abs ≤ er 0 n + ta 0 n + 4 * (Hm n 2 / n) + 2 * ((n : Rat) ^ 1 * hh n (n / 2 + 1)) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := weighted hn (j := 0) (w := fun k => if m ≤ k then 1 else 0) fun k => by
    rw [Rat.pow_zero]; constructor <;> (split <;> decide)
  have h2 := su_abs (K := n / 2) (f := fun k => (2 * (n * n)) * ((if m ≤ k then 1 else 0) * (hh n (k + 1) - hh n (k + 1 + 1))) + -n * ((if m ≤ k then 1 else 0) * ((k + 1 : Nat) * hh n (k + 1))))
    (g := fun k => 4 * (((k + 1 : Nat) : Rat) ^ (1 + 1) * hh n (k + 1))) fun k hk => by
      have h3 := near_h (n := n) (by omega) (k := k + 1) (by omega)
      by_cases h : m ≤ k
      · rw [ite_eq_left h, show 1 + 1 = 2 from rfl, pow_two']
        refine Rat.le_trans (Rat.le_trans (eq_le ?_) h3) (eq_le ?_)
        · congr 1; grind
        · grind
      · rw [ite_eq_right h, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.abs_of_nonneg Rat.le_refl]
        exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (hh_nonneg _ _))
  obtain ⟨i, hi⟩ : ∃ i, n / 2 = m + i := ⟨n / 2 - m, by omega⟩
  have h3 := tele_from (fun k => hh n (k + 1)) m i
  rw [← hi] at h3
  rw [su_add, su_mul, su_mul, su_mul, h3, ← mo_split] at h2
  have h4 : n * (Hm n 2 / n) = Hm n 2 := div_mul_self hn1
  have h5 : (su (n / 2) (fun k => (if m ≤ k then 1 else 0) * ((k + 1 : Nat) * hh n (k + 1))) - 2 * n * (hh n (m + 1) - hh n (n / 2 + 1))).abs ≤ 4 * (Hm n 2 / n) := by
    have h6 := le_abs (2 * (n * n) * (hh n (m + 1) - hh n (n / 2 + 1)) + -n * su (n / 2) fun k => (if m ≤ k then 1 else 0) * ((k + 1 : Nat) * hh n (k + 1)))
    have h7 : mo (hh n) (n / 2 + 1) (1 + 1) = n * (Hm n 2 / n) := by rw [h4, Hm]
    rw [h7] at h2
    exact abs_le (Rat.le_of_mul_le_mul_left (by grind) hn1) (Rat.le_of_mul_le_mul_left (by grind) hn1)
  have h6 := le_abs (su (n / 2) (fun k => (if m ≤ k then 1 else 0) * ((k + 1 : Nat) * hh n (k + 1))) - 2 * n * (hh n (m + 1) - hh n (n / 2 + 1)))
  have h7 := le_abs (su (n * n + 1) (fun k => (if m ≤ k then 1 else 0) * tt n k) - su (n / 2) fun k => (if m ≤ k then 1 else 0) * ((k + 1 : Nat) * hh n (k + 1)))
  have h8 := Rat.mul_nonneg (Rat.le_of_lt hn1) (hh_nonneg n (n / 2 + 1))
  rw [Wm, pow_one']
  exact abs_le (by grind) (by grind)

/-- One step of the comparison sequence. -/
theorem ga_one {n : Nat} (hn : 0 < n) {m : Nat} (hm : m ≤ n / 2) : 2 * n * (ga n m - ga n (m + 1)) ≤ 8 * z n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h1 := (ga_drop hn m).1
  have hb := ga_nonneg hn m
  have hd := (dec_ga hn).up (J := m) (by omega)
  have h2 := hd.last (by grind) 1
  have h3 := hd.mo_one
  have h4 : ga n m ≤ 1 := by rw [← ga_zero n]; exact ga_anti hn (Nat.zero_le m)
  have h5 := z_sq_ge n
  have hz := z_pos n
  have hz1 := z_one_le n
  have e1 : ((1 + 1 : Nat) : Rat) = 2 := rfl
  rw [show 1 + 1 = 2 from rfl, pow_two'] at h2
  rw [show ((2 : Nat) : Rat) = 2 from rfl] at h2
  have h6 : (m : Rat) * m ≤ 2 * (((m - 1 : Nat) : Rat) * (m - 1 : Nat)) + 2 := by
    match m with
    | 0 => rw [show ((0 - 1 : Nat) : Rat) = 0 from rfl]; grind
    | m + 1 =>
      rw [Nat.add_sub_cancel, natCast_succ]
      match m with
      | 0 => rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
      | m + 1 =>
        have h0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
        have := Rat.mul_nonneg h0 h0
        rw [natCast_succ]; grind
  have h7 := Rat.mul_le_mul_of_nonneg_right h6 hb
  have h8 : 0 ≤ (z n - m) * (z n - m) := by
    rcases Rat.le_total (a := 0) (b := z n - m) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -(z n - m) by grind) (show 0 ≤ -(z n - m) by grind); grind
  have h9 := Rat.mul_nonneg h8 hb
  have h10 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hz) (Rat.le_of_lt hz)) (show 0 ≤ 1 - ga n m by grind)
  have h11 := Rat.mul_nonneg (Rat.le_of_lt hz) (show 0 ≤ 1 - ga n m by grind)
  have h12 := Rat.mul_nonneg (Rat.le_of_lt hz) (show 0 ≤ z n - 1 by grind)
  refine Rat.le_of_mul_le_mul_left ?_ hz
  have h13 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hz)
  refine Rat.le_trans h13 ?_
  generalize mo (ga n) m 1 = q at *
  generalize ((m - 1 : Nat) : Rat) = l at *
  generalize ga n m = b at *
  generalize z n = y at *
  clear h1 h13 h6 h8 hd hm
  grind

/-- The error in the limit law. -/
noncomputable def li (n : Nat) : Rat := (er 0 n + ta 0 n + 4 * (Hm n 2 / n) + 2 * ((n : Rat) ^ 1 * hh n (n / 2 + 1))) + di n + 8 * z n

theorem Ord.li : Ord Pairs.li 1 := by
  refine ((((((Ord.er 0).up (Nat.zero_le 1)).add ((Ord.ta 0).up (Nat.zero_le 1))).add (Ord.const_mul 4 (Ord.div (Ord.congr (hm 2) fun n hn => ?_)))).add
    (((last 1).const_mul 2).up (Nat.zero_le 1))).add Ord.di).add (scale.const_mul 8)
  exact div_mul_self (Rat.natCast_pos.2 (by omega))

theorem Wm_near {n : Nat} (hn : 24 ≤ n) {m : Nat} (hm : m ≤ n / 2) : (Wm n m - 2 * n * ga n m).abs ≤ li n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := le_abs (Wm n m - 2 * n * hh n (m + 1))
  have h2 := Wm_first hn hm
  have h3 := di_le hn (m := m + 1) (by omega)
  have h4 := le_abs (hh n (m + 1) - ga n (m + 1))
  have h5 := ga_one (n := n) (by omega) hm
  have h6 := Rat.mul_nonneg (Rat.le_of_lt hn1) (show 0 ≤ ga n m - ga n (m + 1) by have := ga_anti (n := n) (by omega) (Nat.le_succ m); grind)
  have h7 := Rat.mul_le_mul_of_nonneg_left h4.1 (show 0 ≤ 2 * (n : Rat) by grind)
  have h8 := Rat.mul_le_mul_of_nonneg_left h4.2 (show 0 ≤ 2 * (n : Rat) by grind)
  have hz := z_pos n
  rw [li]
  generalize er 0 n + ta 0 n + 4 * (Hm n 2 / n) + 2 * ((n : Rat) ^ 1 * hh n (n / 2 + 1)) = E at *
  exact abs_le (by grind) (by grind)

/-- The limit law with an error of the order `√n` for all `m`. -/
theorem Wm_all {n : Nat} (hn : 24 ≤ n) (m : Nat) : (Wm n m - ga n m * Mo n 0).abs ≤ 3 * li n + 2 * (er 0 n + ta 0 n) + (Mo n 0 - 2 * n).abs := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have hb := ga_nonneg (n := n) (by omega) m
  have hb1 : ga n m ≤ 1 := by rw [← ga_zero n]; exact ga_anti (by omega) (Nat.zero_le m)
  have h1 : (Wm n m - 2 * n * ga n m).abs ≤ 3 * li n + 2 * (er 0 n + ta 0 n) := by
    have h2 := Wm_near hn (Nat.le_refl (n / 2))
    have h3 := le_abs (Wm n (n / 2) - 2 * n * ga n (n / 2))
    have h4 : Wm n (n / 2) ≤ er 0 n + ta 0 n := by
      have h5 := weighted hn (j := 0) (w := fun k => if n / 2 ≤ k then 1 else 0) fun k => by
        rw [Rat.pow_zero]; constructor <;> (split <;> decide)
      rw [su_congr (K := n / 2) (g := fun _ => 0) fun k hk => by rw [ite_eq_right (by omega), Rat.zero_mul], su_zero] at h5
      have h6 := (le_abs (su (n * n + 1) (fun k => (if n / 2 ≤ k then 1 else 0) * tt n k) - 0)).1
      rw [Wm]; grind
    have h5 := Wm_nonneg n (n / 2)
    have h8 := Wm_nonneg n m
    have h9 : 0 ≤ li n := Rat.le_trans Rat.abs_nonneg h2
    by_cases hm : m ≤ n / 2
    · refine Rat.le_trans (Wm_near hn hm) ?_; grind
    · have h6 := Wm_anti n (Nat.le_of_not_le hm)
      have h7 := Rat.mul_le_mul_of_nonneg_left (ga_anti (n := n) (by omega) (Nat.le_of_not_le hm)) (show 0 ≤ 2 * (n : Rat) by grind)
      have h10 := Rat.mul_nonneg (show 0 ≤ 2 * (n : Rat) by grind) hb
      exact abs_le (by grind) (by grind)
  have h2 := le_abs (Wm n m - 2 * n * ga n m)
  have h3 := le_abs (Mo n 0 - 2 * n)
  have h4 := Rat.mul_le_mul_of_nonneg_left h3.1 hb
  have h5 := Rat.mul_le_mul_of_nonneg_left h3.2 hb
  have h6 := Rat.mul_nonneg (show 0 ≤ 1 - ga n m by grind) (Rat.abs_nonneg (x := Mo n 0 - 2 * n))
  exact abs_le (by grind) (by grind)

theorem limit_ord : ∃ C : Rat, 0 ≤ C ∧ ∀ n m, 24 ≤ n → (Wm n m - ga n m * Mo n 0).abs ≤ C * z n := by
  obtain ⟨C, h0, hC⟩ := ((Ord.li.const_mul 3).add ((((Ord.er 0).add (Ord.ta 0)).const_mul 2).up (Nat.zero_le 1))).add Ord.mo_first.abs
  refine ⟨C, h0, fun n m hn => Rat.le_trans (Wm_all hn m) (Rat.le_trans (le_abs _).1 ?_)⟩
  have := hC n hn
  rw [pow_one'] at this; exact this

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

/-! ### Missing pairs -/

theorem length_split {α : Type} (p : α → Bool) : ∀ l : List α, l.length = (l.filter p).length + (l.filter fun a => !p a).length
  | [] => rfl
  | a :: l => by
    have ih := length_split p l
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases h : p a <;> simp <;> omega

theorem missing_eq {n : Nat} {w : List Nat} (h : ∀ x ∈ w, x < n) (h' : (pairs w).Nodup) : missing n w + (w.length - 1) = n * n := by
  have h1 : ((arcs n).filter fun e => decide (e ∈ pairs w)).length = (pairs w).length := by
    refine Nat.le_antisymm (nodup_length (List.Pairwise.filter _ (nodup_arcs n)) fun e he => ?_) (nodup_length h' fun e he => ?_)
    · exact of_decide_eq_true (List.mem_filter.1 he).2
    · exact List.mem_filter.2 ⟨mem_arcs.2 (pairs_mem h e he), decide_eq_true he⟩
  have h2 := length_split (fun e => decide (e ∈ pairs w)) (arcs n)
  rw [length_arcs, h1, length_pairs] at h2
  have h3 : (fun e => !decide (e ∈ pairs w)) = fun e => decide (e ∉ pairs w) := by funext e; exact (decide_not).symm
  rw [h3] at h2
  rw [missing]; omega

open Classical in
/-- Sums over the words as sums over the number of missing pairs. -/
theorem sl_nonempty (n : Nat) (F : Nat → Rat) : sl (nonempty n) (fun w => F (missing n w)) = su (n * n + 1) fun k => F k * T n (n * n - k) := by
  have h1 : ∀ K, K < n * n + 1 → sl (words n (K + 1)) (fun w => ind (decide (NoRepeat w) = true) * (ind (decide (w ≠ []) = true) * F (missing n w))) = F (n * n - K) * T n K := fun K hK => by
    rw [sl_words, T, ← sw_mul]
    refine sw_congr fun w hw => ?_
    have h2 : w ≠ [] := fun e => by have := hw.1; rw [e] at this; exact absurd this (by simp)
    rw [ind_congr (p := decide (NoRepeat w) = true) (q := (pairs w).Nodup) (by rw [decide_eq_true_iff]; exact noRepeat_iff w), ind_true (decide_eq_true h2), Rat.one_mul, Rat.mul_comm (F (n * n - K))]
    refine ind_mul_congr fun h3 => ?_
    have h4 := missing_eq (n := n) (fun x hx => List.mem_range.1 (hw.2 x hx)) h3
    rw [hw.1, Nat.add_sub_cancel] at h4
    rw [← h4, Nat.add_sub_cancel]
  rw [nonempty, sl_filter, good, sl_filter, sl_flatMap, sl_range, su_head, su_congr h1, words, sl, sl, ind_false (p := decide (([] : List Nat) ≠ []) = true) (by simp),
    Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.zero_add, ← su_rev (n * n) fun k => F k * T n (n * n - k)]
  exact su_congr fun K hK => by rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 hK)]

theorem length_nonempty (n : Nat) : ((nonempty n).length : Rat) = su (n * n + 1) fun k => T n (n * n - k) := by
  have h := sl_nonempty n fun _ => 1
  rw [sl_const, Rat.mul_one] at h
  rw [h]; exact su_congr fun k _ => Rat.one_mul _

theorem A_succ (n : Nat) : A n = (nonempty n).length + 1 := by
  have h1 := length_split (fun w => decide (w ≠ [])) (good n)
  have h2 : ((good n).filter fun w => !decide (w ≠ [])).length = 1 := by
    have h3 : (good n).filter (fun w => !decide (w ≠ [])) = [[]] := by
      have h4 := nodup_good n
      have h5 : [] ∈ good n := mem_good.2 ⟨by simp, fun i j l hij hl hj => by simp at hj; omega⟩
      obtain ⟨s, t, e⟩ := List.append_of_mem h5
      rw [e, List.nodup_append] at h4
      have h6 : ∀ l : List (List Nat), (∀ w ∈ l, w ≠ []) → l.filter (fun w => !decide (w ≠ [])) = [] := fun l hl =>
        List.filter_eq_nil_iff.2 fun w hw => by have := hl w hw; simp [this]
      rw [e, List.filter_append, h6 s fun w hw e' => h4.2.2 w hw [] List.mem_cons_self e', List.nil_append, List.filter_cons,
        h6 t fun w hw e' => (List.nodup_cons.1 h4.2.1).1 (by rw [← e']; exact hw)]
      simp
    rw [h3]; rfl
  rw [A, nonempty]; omega

/-! ### The theorems -/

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

theorem count_Mo (n : Nat) : ((nonempty n).length : Rat) = (fac n : Rat) ^ n * Mo n 0 := by
  rw [length_nonempty, Mo, ← su_mul]
  exact su_congr fun k _ => by rw [T_tt, Rat.pow_zero, Rat.one_mul]

/-- **The number of words.** The number `A n` of words over `n` letters in which no factor of length at least two occurs twice is
`(2 n + z n / 3 + O(1)) (n!) ^ n`, where `z n = 4 ^ n / C(2 n, n) = √(π n) (1 + O(1 / n))`. -/
theorem number_of_words : ∃ C : Rat, ∀ n : Nat, 0 < n → ((A n : Rat) / (fac n : Rat) ^ n - (2 * n + z n / 3)).abs ≤ C := by
  obtain ⟨C, h0, hC⟩ := Ord.mo_count
  obtain ⟨D, hD⟩ := exists_bound (fun n => ((A n : Rat) / (fac n : Rat) ^ n - (2 * n + z n / 3)).abs) 24
  have hD0 : (0 : Rat) ≤ D := Rat.natCast_nonneg
  refine ⟨C + 1 + D, fun n _ => ?_⟩
  by_cases hn : n < 24
  · have := hD n hn; grind
  · have h1 := hC n (by omega)
    rw [Rat.pow_zero, Rat.mul_one] at h1
    have hB := big_pos n
    have hB1 : (1 : Rat) ≤ (fac n : Rat) ^ n := by
      rw [← Rat.natCast_pow]; exact Rat.natCast_le_natCast.2 (show 1 ≤ fac n ^ n from Nat.pow_pos (fac_pos n))
    have h2 : (A n : Rat) / (fac n : Rat) ^ n = Mo n 0 + 1 / (fac n : Rat) ^ n := by
      refine cancel hB ?_
      rw [div_mul_self hB, Rat.mul_add, div_mul_self hB, A_succ, natCast_succ, count_Mo]
    have h3 : 0 ≤ 1 / (fac n : Rat) ^ n := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hB)
    have h4 : 1 / (fac n : Rat) ^ n ≤ 1 := Rat.le_of_mul_le_mul_left (by rw [div_mul_self hB]; grind) hB
    have h5 := le_abs (Mo n 0 - (2 * n + z n / 3))
    rw [h2]
    exact abs_le (by grind) (by grind)

theorem share_eq (n m : Nat) : (((nonempty n).filter fun w => decide (m ≤ missing n w)).length : Rat) = (fac n : Rat) ^ n * Wm n m := by
  rw [length_filter, sl_nonempty n fun k => ind (decide (m ≤ k) = true), Wm, ← su_mul]
  refine su_congr fun k _ => ?_
  rw [T_tt]
  by_cases h : m ≤ k
  · rw [ind_true (decide_eq_true h), ite_eq_left h]; grind
  · rw [ind_false (by simp [h]), ite_eq_right h]; grind

theorem sum_map (f : List Nat → Nat) : ∀ l : List (List Nat), (((l.map f).sum : Nat) : Rat) = sl l fun w => (f w : Rat)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.sum_cons, Rat.natCast_add, sum_map f l, sl]

theorem mean_eq (n j : Nat) : ((((nonempty n).map fun w => missing n w ^ j).sum : Nat) : Rat) = (fac n : Rat) ^ n * Mo n j := by
  rw [sum_map, sl_nonempty n fun k => ((k ^ j : Nat) : Rat), Mo, ← su_mul]
  exact su_congr fun k _ => by rw [T_tt, Rat.natCast_pow]; grind

/-- There are exactly `(n!) ^ n` words that contain every pair of letters exactly once. -/
theorem all_pairs {n : Nat} (hn : 0 < n) : T n (n * n) = (fac n : Rat) ^ n := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have h1 := T_le_sums (n := n) (K := n * n) (k := 0) (Nat.add_zero _) (by omega)
  have h2 := T_ge_sums (n := n) (K := n * n) (k := 0) (Nat.add_zero _) hn
  have h3 : hh n 1 = 1 := by
    have h4 := hh_mul n 0
    have h5 : (sl (List.range n) fun x => n * qq n (co x [])) = n := by
      rw [sl_congr (g := fun _ => 1) fun b _ => ?_, sl_const, List.length_range, Rat.mul_one]
      have h6 := qq_eq (n := n) (c := 0) Rat.le_refl hn1
      rw [co]; grind
    have h6 : om n [] = 1 := hh_zero n
    rw [show hh n (0 + 1) = hh n 1 from rfl, sw, h5, h6, Rat.one_mul] at h4
    exact cancel hn1 (by rw [h4, Rat.mul_one])
  have h4 := Hb_le (n := n) (k := 0) hn
  have h5 := Hb_ge (n := n) (k := 0) hn
  have e0 : ((0 : Nat) : Rat) = 0 := rfl
  have e1 : (fac 0 : Rat) = 1 := rfl
  have e2 : (fac (0 + 1) : Rat) = 1 := rfl
  rw [show hh n (0 + 1) = 1 from h3] at h4 h5
  rw [e0, e1, e2, Lo_zero] at h1
  rw [e0, e1, e2, Q_small n (by omega), R_zero] at h2
  rw [e0] at h5
  have hB := big_pos n
  have h6 : Hb n 0 = n := Rat.le_antisymm (by grind) (Rat.le_of_mul_le_mul_left (by grind) hn1)
  rw [h6] at h1 h2
  have hp := Rat.mul_pos hn1 (Rat.mul_pos hn1 hn1)
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) hp) (Rat.le_of_mul_le_mul_left (by grind) hp)

theorem Mo_ge {n : Nat} (hn : 0 < n) : 1 ≤ Mo n 0 := by
  have h1 : tt n 0 = 1 := by rw [tt, Nat.sub_zero, all_pairs hn]; exact big_inv n
  rw [Mo, su_head, Rat.pow_zero, Rat.one_mul, h1]
  have := su_nonneg (K := n * n) (f := fun k => ((k + 1 : Nat) : Rat) ^ 0 * tt n (k + 1)) fun k _ => Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (tt_nonneg _ _)
  grind

theorem quotient {n : Nat} (hn : 0 < n) (x : Rat) : (fac n : Rat) ^ n * x / (nonempty n).length = x / Mo n 0 := by
  have hB := big_pos n
  have hN : 0 < Mo n 0 := by have := Mo_ge hn; grind
  have hL : (0 : Rat) < (nonempty n).length := by rw [count_Mo]; exact Rat.mul_pos hB hN
  refine cancel hL ?_
  rw [div_mul_self hL, count_Mo, Rat.mul_assoc, div_mul_self hN]

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem sq_le_sq {x y : Rat} (h : x.abs ≤ y) : x * x ≤ y * y := by
  have h1 := le_abs x
  have h2 := Rat.mul_nonneg (show 0 ≤ y - x by grind) (show 0 ≤ y + x by grind)
  grind

/-- The step from an error of the order `√n` in the numbers of words to an error of the order `1 / √n` in their quotients. -/
theorem to_quotient {n : Nat} (hn : 24 ≤ n) {C : Rat} (hC : (Mo n 0 - 2 * n).abs ≤ C * z n) {D x : Rat} (hx : (Mo n 0 * x).abs ≤ D * z n) :
    n ≤ 4 * (C * C) ∨ n * (x * x) ≤ 4 * (D * D) := by
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 (by omega)
  have h1 := z_upper (n := n) (by omega)
  have h2 := le_abs (Mo n 0 - 2 * n)
  rcases Rat.le_total (a := (n : Rat)) (b := Mo n 0) with h | h
  · right
    have h3 := sq_le_sq hx
    have h4 := Rat.mul_le_mul_of_nonneg_left h1 (sq_nonneg' D)
    have h5 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hn1)) (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans (Rat.le_of_lt hn1) h))) (sq_nonneg' x)
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    grind
  · left
    have h3 : (n : Rat) ≤ C * z n := by grind
    have h4 := sq_le_sq (x := n) (y := C * z n) (by rw [Rat.abs_of_nonneg (Rat.le_of_lt hn1)]; exact h3)
    have h5 := Rat.mul_le_mul_of_nonneg_left h1 (sq_nonneg' C)
    refine Rat.le_of_mul_le_mul_left ?_ hn1
    grind

/-- **The limit law.** Let `M` be the number of missing pairs of a random nonempty word. The probability of `M ≥ m` is
`(1 - 1 / (4 n)) ^ (m ^ 2) + O(1 / √n)`, with the same constant for all `m`. If `m / √n` tends to `x`, the main term tends to `exp (-x ^ 2 / 4)`. -/
theorem limit_law : ∃ C : Rat, ∀ n m : Nat, 0 < n → n * (share n m - (1 - 1 / (4 * n)) ^ (m * m)) ^ 2 ≤ C := by
  obtain ⟨C, h0, hC⟩ := Ord.mo_first
  obtain ⟨D, h0', hD⟩ := limit_ord
  refine ⟨4 * (C * C) + 4 * (D * D) + 24, fun n m hn => ?_⟩
  have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have hN := Mo_ge hn
  have e : share n m = Wm n m / Mo n 0 := by rw [share, share_eq, quotient hn]
  have h1 := sq_nonneg' C
  have h2 := sq_nonneg' D
  have h3 : ((1 : Rat) - 1 / (4 * n)) ^ (m * m) = ga n m := rfl
  rw [h3, pow_two']
  have hs : 0 ≤ share n m ∧ share n m ≤ 1 := by
    have h4 : Wm n m ≤ Mo n 0 := su_mono fun k _ => by
      rw [Rat.pow_zero]
      exact Rat.mul_le_mul_of_nonneg_right (by split <;> decide) (tt_nonneg n k)
    have h5 : Mo n 0 * share n m = Wm n m := by rw [e, div_mul_self (by grind)]
    have h6 := Wm_nonneg n m
    exact ⟨Rat.le_of_mul_le_mul_left (c := Mo n 0) (by rw [h5]; grind) (by grind), Rat.le_of_mul_le_mul_left (c := Mo n 0) (by rw [h5]; grind) (by grind)⟩
  have hg := ga_nonneg hn m
  have hg1 : ga n m ≤ 1 := by rw [← ga_zero n]; exact ga_anti hn (Nat.zero_le m)
  have h4 : n * ((share n m - ga n m) * (share n m - ga n m)) ≤ n := by
    have h5 := sq_le_sq (x := share n m - ga n m) (y := 1) (abs_le (by grind) (by grind))
    have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt hn1)
    grind
  by_cases h24 : n < 24
  · have h5 : (n : Rat) ≤ 24 := Rat.natCast_le_natCast.2 (Nat.le_of_lt h24)
    grind
  · have h5 := hC n (by omega)
    have h6 := hD n m (by omega)
    rw [pow_one'] at h5
    have h7 : Mo n 0 * (share n m - ga n m) = Wm n m - ga n m * Mo n 0 := by
      rw [e]
      have h8 := div_mul_self (a := Wm n m) (b := Mo n 0) (by grind)
      grind
    rw [← h7] at h6
    rcases to_quotient (by omega) h5 h6 with h8 | h8 <;> grind

theorem mu_ge {n : Nat} (hn : 0 < n) : ∀ j, z n ^ j ≤ mu n j
  | 0 => by rw [Rat.pow_zero, mu]; exact Rat.le_refl
  | 1 => by rw [pow_one', mu]; exact Rat.le_refl
  | j + 2 => by
    have h1 := z_upper hn
    have hz := Rat.pow_nonneg (Rat.le_of_lt (z_pos n)) (n := j)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 hz
    have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h3 := Rat.mul_le_mul_of_nonneg_left (mu_ge hn j) (show 0 ≤ 4 * (n : Rat) by grind)
    have h4 : (2 : Rat) ≤ (j + 2 : Nat) := Rat.natCast_le_natCast.2 (Nat.le_add_left 2 j)
    have h5 := Rat.mul_nonneg (Rat.mul_nonneg hn0 (Rat.le_trans hz (mu_ge hn j))) (show 0 ≤ ((j + 2 : Nat) : Rat) - 2 by grind)
    rw [mu, show j + 2 = j + 1 + 1 from rfl, Rat.pow_succ, Rat.pow_succ]
    rw [show ((j + 1 + 1 : Nat) : Rat) = (j + 2 : Nat) from rfl]
    grind

/-- **The moments.** The quotient of the `j`th moment of `M` and of the number `mu n j` is `1 + O(1 / √n)`. Here `mu n 0 = 1`, `mu n 1 = z n`,
and `mu n (j + 2) = 2 (j + 2) n mu n j`. The moments of the limit law satisfy the same recursion. -/
theorem moments (j : Nat) : ∃ C : Rat, ∀ n : Nat, 0 < n → n * (mean n j / mu n j - 1) ^ 2 ≤ C := by
  obtain ⟨C, h0, hC⟩ := Ord.mo_first
  obtain ⟨D, h0', hD⟩ := Ord.moments j
  obtain ⟨N, hN⟩ := exists_bound (fun _ => 4 * (C * C)) 1
  have hN' : 4 * (C * C) ≤ N := hN 0 (by omega)
  obtain ⟨E, hE⟩ := exists_bound (fun n => n * (mean n j / mu n j - 1) ^ 2) (N + 25)
  have hE0 : (0 : Rat) ≤ E := Rat.natCast_nonneg
  have h2 := sq_nonneg' D
  refine ⟨4 * (D * D) + E, fun n hn => ?_⟩
  by_cases h24 : n < N + 25
  · have := hE n h24; grind
  · have hn1 : (0 : Rat) < n := Rat.natCast_pos.2 hn
    have hM := Mo_ge hn
    have h5 := hC n (by omega)
    have h6 : (Mo n j - mu n j * Mo n 0).abs ≤ D * z n ^ (j + 1) := hD n (by omega)
    have hz := z_pos n
    have hzj : 0 < z n ^ j := Rat.pow_pos hz
    have hm := mu_ge hn j
    have hmu : 0 < mu n j := by grind
    rw [pow_one'] at h5
    have e : mean n j = Mo n j / Mo n 0 := by rw [mean, mean_eq, quotient hn]
    have h7 : mu n j * (Mo n 0 * (mean n j / mu n j - 1)) = Mo n j - mu n j * Mo n 0 := by
      have h8 := div_mul_self (a := mean n j) hmu
      have h9 := div_mul_self (a := Mo n j) (b := Mo n 0) (by grind)
      rw [← e] at h9
      grind
    rw [← h7, abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hmu)] at h6
    have h8 : (Mo n 0 * (mean n j / mu n j - 1)).abs ≤ D * z n := by
      refine Rat.le_of_mul_le_mul_left (Rat.le_trans h6 ?_) hmu
      have h9 := Rat.mul_le_mul_of_nonneg_right hm (Rat.mul_nonneg h0' (Rat.le_of_lt hz))
      rw [Rat.pow_succ]; grind
    rw [pow_two']
    rcases to_quotient (by omega) h5 h8 with h9 | h9
    · have h10 : ((N + 25 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.2 (Nat.le_of_not_lt h24)
      rw [Rat.natCast_add] at h10
      have h11 : ((25 : Nat) : Rat) = 25 := rfl
      grind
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
    su_congr (g := fun _ => 0) fun m hm => by rw [ind_false (show ¬ m = n * n + 1 by omega), Rat.zero_mul],
    su_zero, Rat.zero_add, ind_true rfl, Rat.one_mul]
  exact all_pairs hn

/-- The definition in a form that can be evaluated. -/
theorem A_count (n : Nat) : A n = (((List.range (n * n + 2)).flatMap (words n)).filter fun w => decide (pairs w).Nodup).length := by
  rw [A, good]; congr 2; funext w; exact decide_eq_decide.2 (noRepeat_iff w)

theorem A_one : A 1 = 3 := by rw [A_count]; decide
theorem A_two : A 2 = 25 := by rw [A_count]; decide

end Pairs

#print axioms Pairs.number_of_words
#print axioms Pairs.limit_law
#print axioms Pairs.moments
#print axioms Pairs.longest_words
#print axioms Pairs.mem_good
#print axioms Pairs.nodup_good
#print axioms Pairs.z_wallis
#print axioms Pairs.A_one
#print axioms Pairs.A_two
