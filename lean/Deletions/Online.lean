module

public import Deletions.Words
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Dedup
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rule that keeps equal blocks far apart

`Online.uniform`: from offers of `k+2` letters one rule writes a sequence in which equal blocks of
length `r` start at distance at least `(k-1) r`. The word is stored with the newest letter first.
`V` adds a price for every pair of equal blocks that is still growing. In each band of distances at
most one pair can continue, so the sum over all next letters is at most `2 + 2 V`, and among four
new letters one keeps `V` below 1.
-/

namespace Online
open Finset

/-- A finite potential step, independent of the word problem. -/
lemma budget {α : Type} (S : Finset α) (h : 4 ≤ S.card) (v : ℚ) (hv : v < 1)
    (f : α → ℚ) (hf : ∑ x ∈ S, f x ≤ 2 + 2*v) : ∃ x ∈ S, f x < 1 := by
  by_contra! bad
  have a : ∑ _x ∈ S, (1 : ℚ) ≤ ∑ x ∈ S, f x := sum_le_sum bad
  simp at a
  have b : (4 : ℚ) ≤ S.card := by exact_mod_cast h
  linarith

lemma one_bill {α : Type} (S : Finset α) (f : α → ℚ) (b : ℚ) (hb : 0 ≤ b)
    (bound : ∀ x, f x ≤ b) (uniq : ∀ x y, f x ≠ 0 → f y ≠ 0 → x = y) :
    ∑ x ∈ S, f x ≤ b := by
  by_cases h : ∃ x ∈ S, f x ≠ 0
  · obtain ⟨x,hx,ne⟩ := h
    rw [sum_eq_single_of_mem x hx (fun y _ hy => by
      by_contra ny
      exact hy (uniq y x ny ne))]
    exact bound x
  push Not at h
  rwa [sum_eq_zero h]

variable {α : Type} [LinearOrder α]
def Sep (t : ℕ) (w : List α) : Prop :=
  ∀ i j : ℕ, i < j → j < w.length → j < i+t → w[i]? ≠ w[j]?

def Hit (t : ℕ) (w : List α) (m j : ℕ) : Prop :=
  ∃ p ∈ range w.length, p/t = m+1 ∧ p+j+2 ≤ w.length ∧
    ∀ i ∈ range (j+2), w[i]? = w[p+i]?

instance (t : ℕ) (w : List α) (m j : ℕ) : Decidable (Hit t w m j) := by
  unfold Hit
  infer_instance

def bill (t : ℕ) (w : List α) (m j : ℕ) : ℚ :=
  if Hit t w m j then 2^j / 2^m else 0

def V (t : ℕ) (w : List α) : ℚ :=
  ∑ m ∈ range w.length, ∑ j ∈ range w.length, bill t w m j

variable {t : ℕ} {w : List α} {m j : ℕ}
lemma nonneg (t : ℕ) (w : List α) (m j : ℕ) : 0 ≤ bill t w m j := by
  unfold bill
  split <;> positivity

omit [LinearOrder α] in
lemma source (_ht : 0 < t) {x : α} (h : Hit t (x::w) m j) :
    ∃ p, p/t = m+1 ∧ p < w.length ∧ w[0]? = w[p]? ∧ some x = w[p-1]? := by
  obtain ⟨p,_,e,l,H⟩ := h
  have hp : 0 < p := by
    by_contra! z
    simp [show p = 0 by omega] at e
  simp only [List.length_cons] at l
  refine ⟨p,e,by omega,?_,?_⟩
  · simpa using H 1 (mem_range.mpr (by omega))
  · have a := H 0 (mem_range.mpr (by omega))
    rw [Nat.add_zero, show p = (p-1)+1 by omega] at a
    simpa using a

omit [LinearOrder α] in
lemma unique_hit (ht : 0 < t) (s : Sep t w) (x y : α)
    (hx : Hit t (x::w) m j) (hy : Hit t (y::w) m j) : x = y := by
  obtain ⟨p,hp,lp,ep,ex⟩ := source ht hx
  obtain ⟨q,hq,lq,eq,ey⟩ := source ht hy
  have band (a : ℕ) (e : a/t = m+1) : (m+1)*t ≤ a ∧ a < (m+1)*t+t := by
    rw [← e, mul_comm]
    have := Nat.mod_add_div a t
    have := Nat.mod_lt a ht
    omega
  have := band p hp
  have := band q hq
  rcases lt_trichotomy p q with l|rfl|l
  · exact False.elim (s p q l lq (by omega) (ep.symm.trans eq))
  · exact Option.some.inj (ex.trans ey.symm)
  · exact False.elim (s q p l lp (by omega) (eq.symm.trans ep))

omit [LinearOrder α] in
lemma drop_hit (_ht : 0 < t) {x : α} (h : Hit t (x::w) m (j+1)) :
    Hit t w m j ∧ m < w.length := by
  obtain ⟨p,_,e,l,H⟩ := h
  simp only [List.length_cons] at l
  have := Nat.div_le_self p t
  refine ⟨⟨p,mem_range.mpr (by omega), e, by omega, ?_⟩, by omega⟩
  intro i hi
  have := mem_range.mp hi
  simpa only [← Nat.add_assoc, List.getElem?_cons_succ] using H (i+1) (mem_range.mpr (by omega))

lemma spent (ht : 0 < t) (s : Sep t w) (S : Finset α) (m j : ℕ) (b : ℚ)
    (hb : 0 ≤ b) (pay : ∀ x, Hit t (x::w) m j → 2^j / (2:ℚ)^m ≤ b) :
    ∑ x ∈ S, bill t (x::w) m j ≤ b := by
  apply one_bill _ _ _ hb
  · intro x
    unfold bill
    split
    · exact pay x ‹_›
    · exact hb
  · intro x y hx hy
    apply unique_hit (m := m) (j := j) ht s x y
    · by_contra h; simp [bill,h] at hx
    · by_contra h; simp [bill,h] at hy

lemma band_spent (ht : 0 < t) (s : Sep t w) (S : Finset α) (m : ℕ) :
    (∑ j ∈ range (w.length+1), ∑ x ∈ S, bill t (x::w) m j) ≤
    1 / 2^m + (if m < w.length then 2 * ∑ j ∈ range w.length, bill t w m j else 0) := by
  rw [sum_range_succ', add_comm]
  apply add_le_add
  · exact spent ht s S m 0 _ (by positivity) (by simp)
  · split
    · rw [mul_sum]
      refine sum_le_sum fun j _ => spent ht s S m (j+1) _ (mul_nonneg (by norm_num) (nonneg ..)) ?_
      intro x hx
      rw [bill, ite_eq_left (drop_hit ht hx).1, pow_succ]
      exact le_of_eq (by ring)
    · rename_i hm
      apply sum_nonpos
      intro j _
      exact spent ht s S m (j+1) 0 le_rfl (fun _ hx => (hm (drop_hit ht hx).2).elim)

lemma geometric (n : ℕ) : (∑ m ∈ range n, 1 / (2:ℚ)^m) ≤ 2 := by
  have h (k : ℕ) : (∑ m ∈ range k, 1 / (2:ℚ)^m) + 2 / 2^k = 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      apply Eq.trans _ ih
      ring
  have := h n
  have pos : (0:ℚ) ≤ 2 / 2^n := by positivity
  linarith

lemma total (ht : 0 < t) (s : Sep t w) (S : Finset α) :
    ∑ x ∈ S, V t (x::w) ≤ 2 + 2*V t w := by
  simp only [V,List.length_cons]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun m => 1 / (2:ℚ)^m + (if m < w.length then 2 * ∑ j ∈ range w.length, bill t w m j else 0)) (fun m _ => ?_)) ?_
  · rw [sum_comm]
    exact band_spent ht s S m
  · rw [sum_add_distrib]
    apply add_le_add (geometric _)
    rw [sum_range_succ]
    simp only [lt_self_iff_false, ite_false, add_zero,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [ite_eq_left (mem_range.mp hi)]

def Allowed (t : ℕ) (w : List α) (A : Finset α) := A \ (w.take (t-1)).toFinset

def viable (t : ℕ) (w : List α) (A : Finset α) :=
  (Allowed t w A).filter (fun x => V t (x::w) < 1)

/-- Pick the least viable offer in a fixed tie order. -/
def pick (t : ℕ) (w : List α) (A : Finset α) : Option α :=
  if h : (viable t w A).Nonempty then some ((viable t w A).min' h) else none

def Safe (t : ℕ) (w : List α) := Sep t w ∧ V t w < 1

lemma step (ht : 0 < t) (s : Safe t w) {A : Finset α} (h : t+3 ≤ A.card) :
    ∃ x ∈ A, pick t w A = some x ∧ Safe t (x::w) := by
  have many : 4 ≤ (Allowed t w A).card := by
    unfold Allowed
    rw [card_sdiff]
    have bound : ((w.take (t-1)).toFinset ∩ A).card ≤ (w.take (t-1)).toFinset.card := card_le_card inter_subset_left
    have b := List.toFinset_card_le (w.take (t-1))
    rw [List.length_take] at b
    omega
  obtain ⟨a,ha,va⟩ := budget _ many _ s.2 _ (total ht s.1 _)
  have ne : (viable t w A).Nonempty := ⟨a, mem_filter.mpr ⟨ha,va⟩⟩
  let x := (viable t w A).min' ne
  have hx : x ∈ viable t w A := min'_mem _ ne
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨inside,out⟩ := mem_sdiff.mp h1
  refine ⟨x,inside,by rw [pick,dite_eq_left ne],?_,h2⟩
  intro i j hij hj close eq
  simp only [List.length_cons] at hj
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ] at eq
      apply out
      apply List.mem_toFinset.mpr
      apply List.mem_of_getElem? (i := j)
      rw [List.getElem?_take_of_lt (by omega)]
      exact eq.symm
    | succ i =>
      apply s.1 i j (by omega) (by omega) (by omega)
      simpa using eq

lemma safe_nil (t : ℕ) : Safe t ([] : List α) := by
  constructor
  · intro i j _ h; simp at h
  · simp [V]

lemma reject (h : Hit t w m m) : 1 ≤ V t w := by
  have hmem : m ∈ range w.length := by
    obtain ⟨_,_,_,l,_⟩ := h
    exact mem_range.mpr (by omega)
  calc
    1 = bill t w m m := by simp [bill,h]
    _ ≤ ∑ j ∈ range w.length, bill t w m j :=
      single_le_sum (f := fun j => bill t w m j) (fun _ _ => nonneg ..) hmem
    _ ≤ V t w := single_le_sum (f := fun a => ∑ j ∈ range w.length, bill t w a j)
      (fun _ _ => sum_nonneg fun _ _ => nonneg ..) hmem

def hist (f : ℕ → α) (n : ℕ) := ((List.range n).map f).reverse

omit [LinearOrder α] in
lemma at_hist (f : ℕ → α) (n i : ℕ) (hi : i < n) :
    (hist f n)[i]? = some (f (n-1-i)) := by
  unfold hist
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_reverse]
  simp

lemma separated (ht : 0 < t) (f : ℕ → α) (s : ∀ n, Safe t (hist f n))
    (a b r : ℕ) (ab : a < b) (hr : 0 < r)
    (eq : ∀ i < r, f (a+i) = f (b+i)) : a + r*t ≤ b := by
  by_contra! bad
  let p := b-a
  have small : p/t < r := (Nat.div_lt_iff_lt_mul ht).mpr (by unfold p; omega)
  have len : (hist f (b+r)).length = b+r := by simp [hist]
  have matchAt (i : ℕ) (hi : i < r) :
      (hist f (b+r))[i]? = (hist f (b+r))[p+i]? := by
    unfold p
    rw [at_hist _ _ _ (by omega), at_hist _ _ _ (by omega),
      show b+r-1-i = b+(r-1-i) by omega, show b+r-1-(b-a+i) = a+(r-1-i) by omega,
      eq _ (by omega)]
  have pos : 0 < p := by unfold p; omega
  have lim : p ≤ b := Nat.sub_le _ _
  cases e : p/t with
  | zero =>
    have hlt := (Nat.div_lt_iff_lt_mul ht).mp (show p/t < 1 by omega)
    rw [one_mul] at hlt
    exact (s (b+r)).1 0 p pos (by omega) (by omega) (by simpa using matchAt 0 hr)
  | succ m =>
    apply not_le.mpr (s (b+r)).2
    apply reject (m := m)
    exact ⟨p,mem_range.mpr (by omega),e,by omega,fun i hi => matchAt i (by
      have := mem_range.mp hi; omega)⟩

/-- The opponent receives the chronological prefix. The implementation stores
the same history newest first. No queries to future offers are made. -/
def play (t : ℕ) (A : List α → Finset α) : ℕ → List α
  | 0 => []
  | n+1 =>
    let w := play t A n
    (pick t w (A w.reverse)).toList ++ w

theorem invariant (ht : 0 < t) (A : List α → Finset α) (size : ∀ u, t+3 ≤ (A u).card)
    (n : ℕ) : Safe t (play t A n) := by
  induction n with
  | zero => exact safe_nil t
  | succ n ih =>
    obtain ⟨x,_,e,s⟩ := step ht ih (size (play t A n).reverse)
    rw [play]
    dsimp only
    rw [e]
    exact s

/-- The output function is fixed before any offer tree is given. -/
def select (k : ℕ) (u : List α) (A : Finset α) := pick (k-1) u.reverse A

theorem causal (k : ℕ) (hk : 2 ≤ k) (A : List α → Finset α)
    (size : ∀ u, k+2 ≤ (A u).card) :
    ∃ f : ℕ → α, (∀ n, let u := (List.range n).map f;
                        f n ∈ A u ∧ select k u (A u) = some (f n)) ∧
      ∀ i j r : ℕ, i < j → 0 < r →
        (∀ a < r, f (i+a) = f (j+a)) → i + r + (k-2)*r ≤ j := by
  have ht : 0 < k-1 := by omega
  have hs (u : List α) : k-1+3 ≤ (A u).card := by have := size u; omega
  have inv := invariant ht A hs
  choose f mem out _safe using fun n => step ht (inv n) (hs (play (k-1) A n).reverse)
  have history (n : ℕ) : hist f n = play (k-1) A n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [play]
      dsimp only
      rw [out n, ← ih]
      simp [hist,List.range_succ]
  refine ⟨f, ?_, ?_⟩
  · intro n
    have h := congrArg List.reverse (history n)
    simp only [hist,List.reverse_reverse] at h
    dsimp only
    rw [h, select,List.reverse_reverse]
    exact ⟨mem n,out n⟩
  · intro i j r hij hr e
    have p := separated ht f (fun n => by rw [history]; exact inv n) i j r hij hr e
    rw [Nat.mul_comm r, show k-1 = k-2+1 by omega, Nat.add_mul, Nat.one_mul] at p
    omega

end Online

/-- One selector for all offer trees, on an arbitrary alphabet. The selector
determines exactly one infinite play, and that play has the required gaps. -/
theorem Online.uniform (α : Type) (k : ℕ) (hk : 2 ≤ k) :
    ∃ σ : List α → Finset α → Option α,
      ∀ A : List α → Finset α, (∀ u, k+2 ≤ (A u).card) →
        ∃ f : ℕ → α,
          (∀ n, let u := (List.range n).map f;
            f n ∈ A u ∧ σ u (A u) = some (f n)) ∧
          (∀ g : ℕ → α, (∀ n, let u := (List.range n).map g;
            σ u (A u) = some (g n)) → g = f) ∧
          ∀ i j r : ℕ, i < j → 0 < r →
            (∀ a < r, f (i+a) = f (j+a)) → i + r + (k-2)*r ≤ j := by
  obtain ⟨order,_⟩ := exists_wellFoundedLT α
  let : LinearOrder α := order
  refine ⟨Online.select k, fun A size => ?_⟩
  obtain ⟨f,hf,gap⟩ := Online.causal k hk A size
  refine ⟨f,hf,?_,gap⟩
  intro g hg
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have same : (List.range n).map g = (List.range n).map f :=
      List.map_congr_left (fun i hi => ih i (List.mem_range.mp hi))
    have e := hg n
    dsimp only at e
    rw [same] at e
    exact Option.some.inj (e.symm.trans (hf n).2)
