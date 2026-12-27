module

public import OneDeletion.Checker
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Std
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# From an accepted table to a rule

`Bad w h` says that `w`, or `w` with one letter deleted, has a square with halves of length `h`.
Halves of length at most seven are followed by the table. `SevenCharge` prices the longer ones.
`Integrated.online` and `Integrated.count` combine the two for every accepted table.
-/

namespace Steady
variable {α : Type _}

/-- Both positions exist and contain the same letter. -/
def PairAt (w : List α) (a b : Nat) : Prop :=
  ∃ x, w[a]? = some x ∧ w[b]? = some x

/-- Two consecutive equal blocks starting at s (we require h > 0 below). -/
def Square (w : List α) (s h : Nat) : Prop :=
  ∀ j, j < h → PairAt w (s+j) (s+h+j)

/-- Arrival at t matches a letter p positions back. -/
def Back (w : List α) (t p : Nat) : Prop :=
  p ≤ t ∧ PairAt w (t-p) t

/-- Cut c is the first arrival. Lags (h+1)^i h^(h-i). -/
def First (w : List α) (c h i : Nat) : Prop :=
  ∀ j, j < h → Back w (c+j) (if j < i then h+1 else h)

/-- Lags h^i * (h+1)^(h-i). Step i has no constraint. -/
def Second (w : List α) (c h i : Nat) : Prop :=
  ∀ j, j < h → Back w (c+j+(if j < i then 0 else 1)) (if j < i then h else h+1)

def liftIdx (d k : Nat) := if k < d then k else k+1

theorem survivor (w : List α) (d k : Nat) :
    (w.eraseIdx d)[k]? = w[liftIdx d k]? := by
  rw [List.getElem?_eraseIdx]
  unfold liftIdx
  split <;> rfl

private theorem align (w : List α) {a b t p : Nat} (hb : b = t) (ha : a+p = t) :
    PairAt w a b ↔ Back w t p := by
  unfold Back
  rw [hb, show t-p = a by omega, and_iff_right (show p ≤ t by omega)]

theorem plain (w : List α) (s h : Nat) :
    Square w s h ↔ First w (s+h) h 0 := by
  unfold Square First
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  apply align w rfl
  simp only [Nat.not_lt_zero, ite_false]
  omega

/-- Exact location, including external erasures and the central erasure. -/
theorem classify (w : List α) (s h d : Nat) :
    Square (w.eraseIdx d) s h ↔
      if d ≤ s then First w (s+1+h) h 0
      else if d ≤ s+h then First w (s+h+1) h (d-s)
      else if d < s+h+h then Second w (s+h) h (d-(s+h))
      else First w (s+h) h 0 := by
  have e : ∀ a b, PairAt (w.eraseIdx d) a b ↔ PairAt w (liftIdx d a) (liftIdx d b) := by
    intro a b
    simp only [PairAt, survivor]
  repeat' split
  all_goals
    simp only [Square, First, Second, e]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    apply align
    all_goals
      unfold liftIdx
      repeat' first | omega | split

def Templates (w : List α) (h : Nat) : Prop :=
  (∃ c i, i ≤ h ∧ First w c h i) ∨
  (∃ c i, 0 < i ∧ i < h ∧ Second w c h i)

def Bad (w : List α) (h : Nat) : Prop :=
  (∃ s, Square w s h) ∨ (∃ d, d < w.length ∧ ∃ s, Square (w.eraseIdx d) s h)

private theorem within {w : List α} {t p : Nat} (m : Back w t p) : t < w.length := by
  obtain ⟨x, _, e⟩ := m.2
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp e
  exact lt

theorem bridge (w : List α) {h : Nat} (pos : 0 < h) :
    Bad w h ↔ Templates w h := by
  constructor
  · rintro (⟨s, sq⟩ | ⟨d, _, s, sq⟩)
    · exact .inl ⟨_, 0, Nat.zero_le _, (plain w s h).mp sq⟩
    rw [classify] at sq
    split at sq
    · exact .inl ⟨_, 0, Nat.zero_le _, sq⟩
    split at sq
    · exact .inl ⟨_, d-s, by omega, sq⟩
    split at sq
    · exact .inr ⟨_, d-(s+h), by omega, by omega, sq⟩
    exact .inl ⟨_, 0, Nat.zero_le _, sq⟩
  · rintro (⟨c, i, hi, m⟩ | ⟨c, i, lo, hi, m⟩)
    · have start := (m 0 pos).1
      by_cases z : i = 0
      · subst i
        have eq : c-h+h = c := by simp at start; omega
        exact .inl ⟨c-h, (plain w _ _).mpr (by rw [eq]; exact m)⟩
      rw [ite_eq_left (show 0 < i by omega)] at start
      let s := c-(h+1)
      have cut : s+h+1 = c := by unfold s; omega
      -- The erasure precedes the first arrival, which exists.
      have bound := within (m 0 pos)
      refine .inr ⟨s+i, by omega, s, ?_⟩
      rw [classify, ite_eq_right (by omega : ¬ s+i ≤ s), ite_eq_left (by omega : s+i ≤ s+h),
          Nat.add_sub_cancel_left, cut]
      exact m
    · have start := (m 0 pos).1
      simp only [ite_eq_left lo] at start
      let s := c-h
      have cut : s+h = c := by unfold s; omega
      -- The first arrival after the wildcard forces the wildcard in bounds.
      have bound := within (m i hi)
      simp only [Nat.lt_irrefl, ite_false] at bound
      refine .inr ⟨s+h+i, by omega, s, ?_⟩
      rw [classify, ite_eq_right (by omega : ¬ s+h+i ≤ s), ite_eq_right (by omega : ¬ s+h+i ≤ s+h),
          ite_eq_left (by omega : s+h+i < s+h+h), Nat.add_sub_cancel_left, cut]
      exact m

end Steady






namespace Deletion
/-- m is a longest run. At saturation or for singleton runs use endpoints. -/
theorem threshold (d h m x y z p : ℕ) (hm : 1 ≤ m)
    (budget : x + y + z ≤ d) (runs : h ≤ m * (x+y+1)) (dist : p ≤ h+d) :
    p ≤ m*(1+3*d/2) ∨
    (m = 1 ∨ h = m*(d+1)) ∧ min (h+x+z) (h+y+z) ≤ m*(1+3*d/2) := by
  have B : 1+3*d/2 = d+1+d/2 := by omega
  rw [B, Nat.mul_add m (d+1)]
  by_cases one : m = 1
  · subst m
    simp only [one_mul] at *
    have small : min x y ≤ d/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      omega
    refine Or.inr ⟨Or.inl trivial, ?_⟩
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at small
      exact le_trans (min_le_left _ _) (by omega)
    · rw [min_eq_right hyx] at small
      exact le_trans (min_le_right _ _) (by omega)
  have hi := Nat.mul_le_mul_left m (show x+y+1 ≤ d+1 by omega)
  have lo := Nat.mul_le_mul_right (d/2) (show 2 ≤ m by omega)
  by_cases sat : h = m*(d+1)
  · have eq : x+y+1 = d+1 := by
      by_contra ne
      have := Nat.mul_lt_mul_of_pos_left (show x+y+1 < d+1 by omega) hm
      omega
    omega
  omega

/-- Per move, a positive residual survives and total positive mass doubles. -/
theorem move (w v a b c x y z : ℚ) (good : v < w)
    (localBound : 2*w+74 ≤ a+b+c) (tail : x+y+z ≤ 2*v+74) :
    (x < a ∨ y < b ∨ z < c) ∧
    2*(w-v) ≤ max (a-x) 0 + max (b-y) 0 + max (c-z) 0 := by
  constructor
  · by_contra! h
    linarith
  · linarith [le_max_left (a-x) 0, le_max_left (b-y) 0, le_max_left (c-z) 0]

/-- Telescoping cost of launching all half-lengths h from 9 onward. -/
theorem step (h : ℕ) :
    ((5*(h:ℚ)+4)*512)/2^h =
    256*((h:ℚ)+1+3*(h-1)/2)*2/2^h + ((5*((h:ℚ)+1)+4)*512)/2^(h+1) := by
  rw [pow_succ]
  field_simp
  ring
end Deletion

namespace Steady.Count
open Finset
variable {α : Type*}

def Ends (p : List α) (h : ℕ) : Prop :=
  (∃ c i, i ≤ h ∧ First p c h i ∧ c+h = p.length) ∨
  (∃ c i, 0 < i ∧ i < h ∧ Second p c h i ∧ c+h+1 = p.length)

def Safe (p : List α) := ∀ h, 0 < h → ¬ Templates p h

theorem sound {p : List α} (s : Safe p) (h : ℕ) (pos : 0 < h) : ¬ Bad p h :=
  fun b => s h pos ((bridge p pos).mp b)

private lemma earlier {p : List α} {a : α} {t d : ℕ}
    (m : Back (p ++ [a]) t d) (lt : t < p.length) : Back p t d := by
  obtain ⟨le,x,u,v⟩ := m
  rw [List.getElem?_append_left (by omega : t-d < p.length)] at u
  rw [List.getElem?_append_left lt] at v
  exact ⟨le,x,u,v⟩

lemma extend {p : List α} {a : α} (s : Safe p)
    (ok : ∀ h, 0 < h → ¬ Ends (p ++ [a]) h) : Safe (p ++ [a]) := by
  intro h pos bad
  have len : (p ++ [a]).length = p.length+1 := by simp
  rcases bad with ⟨c,i,hi,m⟩ | ⟨c,i,lo,hi,m⟩
  · have last := within (m (h-1) (by omega))
    by_cases e : c+h = (p ++ [a]).length
    · exact ok h pos (.inl ⟨c,i,hi,m,e⟩)
    exact s h pos (.inl ⟨c,i,hi,fun j hj => earlier (m j hj) (by omega)⟩)
  · have last := within (m (h-1) (by omega))
    rw [ite_eq_right (by omega : ¬ h-1 < i)] at last
    by_cases e : c+h+1 = (p ++ [a]).length
    · exact ok h pos (.inr ⟨c,i,lo,hi,m,e⟩)
    exact s h pos (.inr ⟨c,i,lo,hi,fun j hj => earlier (m j hj) (by split <;> omega)⟩)

def Allowed (p : List α) (x : Fin 3 → α) :=
  Function.Injective x ∧ ∀ i, x i ∉ p.reverse.take 2

end Steady.Count
namespace Steady.Count.Seven
variable {α : Type*} {p w : List α} {a b : α} {c h : ℕ}

def Kept (w : List α) (h : ℕ) : Prop :=
  (∃ c i, 2 ≤ i ∧ i ≤ h ∧ First w c h i ∧ c+h = w.length) ∨
  (∃ c i, 1 ≤ i ∧ i ≤ h-2 ∧ Second w c h i ∧ c+h+1 = w.length)

def Middle (w : List α) (c k : ℕ) : Prop :=
  First w c k k ∧ c+k = w.length

private theorem prefixGap (big : 8 ≤ h) (e : c+h = (p ++ [a]).length)
    (m : ∀ j, j < h-1 → Back (p ++ [a]) (c+j) h) :
    Middle p c (h-1) := by
  simp at e
  refine ⟨?_, by omega⟩
  intro j hj
  rw [ite_eq_left hj, show h-1+1 = h by omega]
  exact earlier (m j hj) (by omega)

-- Plain and B(1) share the final h-1 lag-h comparisons.
theorem same {i : ℕ} (big : 8 ≤ h) (small : i ≤ 1) (m : First w c h i)
    (e : c+h = w.length) : Middle w (c+1) (h-1) := by
  refine ⟨?_, by omega⟩
  intro j hj
  have t := m (j+1) (by omega)
  rw [ite_eq_right (by omega : ¬ j+1 < i)] at t
  rw [ite_eq_left hj, show h-1+1 = h by omega, show c+1+j = c+(j+1) by omega]
  exact t

theorem plainBoth (big : 8 ≤ h) (m : First (p ++ [a]) c h 0)
    (e : c+h = (p ++ [a]).length) :
    Middle p c (h-1) ∧ Middle (p ++ [a]) (c+1) (h-1) := by
  refine ⟨prefixGap big e ?_, same big (by decide) m e⟩
  intro j hj
  simpa using m j (by omega)

-- The common prefix of lag-h comparisons ends before the wildcard.
private theorem beforeStar (big : 8 ≤ h) (m : Second (p ++ [a]) c h (h-1))
    (e : c+h+1 = (p ++ [a]).length) : First p c (h-1) (h-1) := by
  intro j hj
  have t := m j (by omega)
  rw [ite_eq_left hj, ite_eq_left hj, Nat.add_zero] at t
  rw [ite_eq_left hj, show h-1+1 = h by omega]
  exact earlier t (by simp at e; omega)

-- A(h-1): the wildcard and the last comparison are BOTH after the gap.
theorem twoEarlier (big : 8 ≤ h) (m : Second ((p ++ [b]) ++ [a]) c h (h-1))
    (e : c+h+1 = ((p ++ [b]) ++ [a]).length) :
    Middle p c (h-1) := by
  have gap := beforeStar big m e
  refine ⟨?_, by simp at e; omega⟩
  intro j hj
  exact earlier (gap j hj) (by simp at e ⊢; omega)

theorem reduce (s : Safe p) (big : 8 ≤ h) (endAt : Ends (p ++ [a]) h) :
    Kept (p ++ [a]) h ∨ Middle (p ++ [a]) (p.length+1-h+1) (h-1) := by
  have len : (p ++ [a]).length = p.length+1 := by simp
  rcases endAt with ⟨c,i,hi,m,e⟩ | ⟨c,i,lo,hi,m,e⟩
  · by_cases keep : 2 ≤ i
    · exact .inl (.inl ⟨c,i,keep,hi,m,e⟩)
    by_cases zero : i = 0
    · subst i
      exact False.elim (s (h-1) (by omega) (.inl ⟨c,_,le_rfl,(plainBoth big m e).1.1⟩))
    right
    rw [show p.length+1-h+1 = c+1 by omega]
    exact same big (by omega) m e
  · by_cases keep : i ≤ h-2
    · exact .inl (.inr ⟨c,i,lo,keep,m,e⟩)
    have eq : i = h-1 := by omega
    subst i
    exact False.elim (s (h-1) (by omega) (.inl ⟨c,_,le_rfl,beforeStar big m e⟩))

theorem extendSeven (s : Safe p)
    (short : ∀ k, 0 < k → k ≤ 7 → ¬ Ends (p ++ [a]) k)
    (long : ∀ k, 8 ≤ k → ¬ Kept (p ++ [a]) k) : Safe (p ++ [a]) := by
  apply extend s
  intro h pos m
  by_cases sm : h ≤ 7
  · exact short h pos sm m
  rcases reduce s (by omega) m with kept | ⟨gap,e⟩
  · exact long h (by omega) kept
  by_cases seam : h = 8
  · exact short (h-1) (by omega) (by omega) (.inl ⟨_,_,le_rfl,gap,e⟩)
  exact long (h-1) (by omega) (.inl ⟨_,_,by omega,le_rfl,gap,e⟩)

-- A suffix-only replacement fails even at the seam.
theorem starExample :
    let w : List ℕ := [0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,8,7]
    Second w 8 8 7 ∧ 8+8+1 = w.length ∧ ¬ ∃ d, Middle w d 7 := by
  intro w
  refine ⟨?_, rfl, ?_⟩
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨by decide, _, rfl, rfl⟩
  · rintro ⟨d,m,e⟩
    change d+7 = 17 at e
    have : d = 10 := by omega
    subst d
    obtain ⟨_,x,l,r⟩ := m 6 (by decide)
    change some 0 = some x at l
    change some 7 = some x at r
    exact absurd (l.trans r.symm) (by decide)

end Steady.Count.Seven

namespace Steady.Count
open Finset
variable {α : Type*}
structure Laws (α : Type*) where
  W : List α → ℕ
  V : List α → ℚ
  start : W [] = 256
  zero : V [] = 0
  cap : ∀ p, W p ≤ 256
  nonneg : ∀ p, 0 ≤ V p
  short : ∀ p h, 0 < h → h ≤ 7 → Ends p h → W p = 0
  long : ∀ p h, 8 ≤ h → Seven.Kept p h → 256 ≤ V p
  row : ∀ p x, 0 < W p → Allowed p x →
    2 * W p + 74 ≤ ∑ i, W (p ++ [x i])
  cost : ∀ p x, Safe p → Allowed p x →
    ∑ i, V (p ++ [x i]) ≤ 2 * V p + 74

lemma triple (p : List α) (A : Finset α) (size : 5 ≤ A.card) :
    ∃ x, Allowed p x ∧ ∀ i, x i ∈ A := by
  classical
  let B := (p.reverse.take 2).toFinset
  have b : B.card ≤ 2 := (List.toFinset_card_le _).trans (by simp)
  have many : 3 ≤ (A \ B).card := by
    have := card_le_card_sdiff_add_card (s := A) (t := B)
    omega
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq many
  let e := (Fintype.equivFinOfCardEq (α := ↥T) (by simpa using eq : Fintype.card ↥T = 3)).symm
  have mem (i : Fin 3) := mem_sdiff.mp (sub (e i).property)
  exact ⟨fun i => (e i).val, ⟨fun _ _ h => e.injective (Subtype.ext h),
    fun i => by simpa [B] using (mem i).2⟩, fun i => (mem i).1⟩

namespace Laws
variable (L : Laws α)
def mass (p : List α) := max ((L.W p : ℚ) - L.V p) 0
def Live (p : List α) := Safe p ∧ L.V p < L.W p

lemma root : L.Live [] := by
  refine ⟨?_, by simp [L.start,L.zero]⟩
  intro h pos bad
  rcases bad with ⟨c,i,_,m⟩ | ⟨c,i,_,_,m⟩ <;>
    have := within (m 0 pos) <;> simp at this

lemma child {p : List α} {a : α} (s : Safe p)
    (g : L.V (p ++ [a]) < L.W (p ++ [a])) : L.Live (p ++ [a]) := by
  refine ⟨Seven.extendSeven s ?_ ?_, g⟩
  · intro h pos small m
    rw [L.short _ h pos small m, Nat.cast_zero] at g
    exact (L.nonneg _).not_gt g
  intro h big m
  have cap : (L.W (p ++ [a]) : ℚ) ≤ 256 := by exact_mod_cast L.cap _
  exact (L.long _ h big m).not_gt (g.trans_le cap)

lemma grow {p : List α} (s : L.Live p) {x : Fin 3 → α} (hx : Allowed p x) :
    (∃ i, L.Live (p ++ [x i])) ∧
    2 * L.mass p ≤ ∑ i, L.mass (p ++ [x i]) := by
  have g := s.2
  have w : 0 < L.W p := by exact_mod_cast (L.nonneg p).trans_lt g
  have r := L.row p x w hx
  have t := L.cost p x s.1 hx
  rw [Fin.sum_univ_three] at r t
  have R : 2 * (L.W p : ℚ) + 74 ≤ (L.W (p ++ [x 0]) : ℚ) +
      L.W (p ++ [x 1]) + L.W (p ++ [x 2]) := by exact_mod_cast r
  obtain ⟨one,m⟩ := Deletion.move _ _ _ _ _ _ _ _ g R t
  constructor
  · rcases one with a | b | c
    · exact ⟨0,L.child s.1 a⟩
    · exact ⟨1,L.child s.1 b⟩
    · exact ⟨2,L.child s.1 c⟩
  rw [Fin.sum_univ_three, mass, max_eq_left (sub_nonneg.mpr g.le)]
  exact m

/-- The suffix follows the fixed adaptive offers, retaining only live histories. -/
def Path (A : List α → Finset α) (p : List α) : List α → Prop
  | [] => L.Live p
  | a :: u => L.Live p ∧ a ∈ A p ∧ Path A (p ++ [a]) u

lemma endLive {A : List α → Finset α} {p u : List α} (hu : L.Path A p u) :
    L.Live (p ++ u) := by
  induction u generalizing p with
  | nil => simpa [Path] using hu
  | cons a u ih => simpa using ih hu.2.2

lemma branches (A : List α → Finset α) (size : ∀ p, 5 ≤ (A p).card)
    (n : ℕ) (p : List α) (live : L.Live p) :
    ∃ S : Finset (List α), (∀ u ∈ S, u.length = n ∧ L.Path A p u) ∧
      2^n * L.mass p ≤ 256 * (S.card : ℚ) := by
  classical
  induction n generalizing p with
  | zero =>
    refine ⟨{[]}, by simpa [Path] using live, ?_⟩
    have cap : (L.W p : ℚ) ≤ 256 := by exact_mod_cast L.cap _
    simp only [pow_zero, one_mul, card_singleton, Nat.cast_one, mul_one, mass]
    exact max_le (by linarith [L.nonneg p]) (by norm_num)
  | succ n ih =>
    obtain ⟨x,hx,mem⟩ := triple p (A p) (size p)
    have sub (i : Fin 3) : ∃ T : Finset (List α),
        (∀ u ∈ T, u.length = n ∧ L.Path A (p ++ [x i]) u) ∧
        2^n * L.mass (p ++ [x i]) ≤ 256 * (T.card : ℚ) := by
      by_cases good : L.V (p ++ [x i]) < L.W (p ++ [x i])
      · exact ih _ (L.child live.1 good)
      refine ⟨∅, by simp, ?_⟩
      simp [mass, max_eq_right (sub_nonpos.mpr (le_of_not_gt good))]
    choose T ht bound using sub
    let B (i : Fin 3) := (T i).image (List.cons (x i))
    have dis : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro u hi hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      obtain ⟨w,_,e⟩ := mem_image.mp hj
      exact ne (hx.1 (List.cons.inj e).1.symm)
    refine ⟨univ.biUnion B, ?_, ?_⟩
    · intro u hu
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact ⟨by simp [(ht i v hv).1], live, mem i, (ht i v hv).2⟩
    have card (i : Fin 3) : (B i).card = (T i).card :=
      card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
    rw [card_biUnion dis, Nat.cast_sum, mul_sum, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (L.grow live hx).2 (by positivity)) ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [card]; exact bound i

theorem count (A : List α → Finset α) (size : ∀ p, 5 ≤ (A p).card) (n : ℕ) :
    ∃ S : Finset (List α), 2^n ≤ S.card ∧
      ∀ u ∈ S, u.length = n ∧ L.Path A [] u ∧ ∀ h, 0 < h → ¬ Bad u h := by
  obtain ⟨S,paths,b⟩ := L.branches A size n [] L.root
  refine ⟨S, ?_, ?_⟩
  · have eq : L.mass [] = 256 := by norm_num [mass,L.start,L.zero]
    rw [eq,mul_comm] at b
    exact_mod_cast (le_of_mul_le_mul_left b (by norm_num : (0:ℚ) < 256))
  intro u hu
  obtain ⟨len,path⟩ := paths u hu
  have good : L.Live u := by simpa using L.endLive path
  exact ⟨len,path,sound good.1⟩

/-- Only the current offer and history enter this choice. -/
noncomputable def pick (p : List α) (A : Finset α) : Option α := by
  classical
  exact if e : ∃ a ∈ A, L.Live (p ++ [a]) then some e.choose else none

lemma respond {p : List α} (s : L.Live p) (A : Finset α) (size : 5 ≤ A.card) :
    ∃ a ∈ A, L.pick p A = some a ∧ L.Live (p ++ [a]) := by
  obtain ⟨x,hx,mem⟩ := triple p A size
  obtain ⟨i,hi⟩ := (L.grow s hx).1
  have e : ∃ a ∈ A, L.Live (p ++ [a]) := ⟨_,mem i,hi⟩
  exact ⟨_, e.choose_spec.1, by rw [pick,dite_eq_left e], e.choose_spec.2⟩

include L in
theorem online : ∃ f : List α → Finset α → Option α,
    ∀ A : List α → Finset α, (∀ p, 5 ≤ (A p).card) →
    ∃ p : ℕ → List α, p 0 = [] ∧ ∀ n,
      (∀ h, 0 < h → ¬ Bad (p n) h) ∧
      ∃ a ∈ A (p n), f (p n) (A (p n)) = some a ∧ p (n+1) = p n ++ [a] := by
  refine ⟨L.pick, ?_⟩
  intro A size
  let H := {p // L.Live p}
  have next (p : H) := L.respond p.property (A p.val) (size p.val)
  let step (p : H) : H := ⟨_, (next p).choose_spec.2.2⟩
  let play : ℕ → H := Nat.rec ⟨[],L.root⟩ (fun _ q => step q)
  exact ⟨fun n => (play n).val, rfl, fun n =>
    ⟨sound (play n).property.1, _, (next (play n)).choose_spec.1,
      (next (play n)).choose_spec.2.1, rfl⟩⟩

-- A sharp numerical move with two identical zero children.
-- Parent W=100, V=0. One child pays the entire doubled balance.
example : (2*(100:ℚ)+49 ≤ 249+0+0) ∧ (49+0+0 ≤ 2*(0:ℚ)+49) ∧
    max ((249:ℚ)-49) 0 = 2*(100-0) ∧ ¬ ((0:ℚ) < 0) := by norm_num

end Laws
end Steady.Count

namespace Steady.Long
open Finset Count
variable {α : Type*}
noncomputable section
open Classical

-- Absolute positions. g = e denotes no wildcard. e is exclusive.
def price (e g n : ℕ) : ℚ :=
  256 / 2^(e-n) * (if n ≤ g ∧ g < e then 3 else 1)

def ok (p : List α) (c e g : ℕ) (d : ℕ → ℕ) : Prop :=
  p.length ≤ e ∧ ∀ t, c ≤ t → t < p.length → t ≠ g → Back p t (d t)

def q (p : List α) (c e g : ℕ) (d : ℕ → ℕ) : ℚ :=
  if ok p c e g d then price e g p.length else 0

lemma nn (p : List α) (c e g : ℕ) (d : ℕ → ℕ) : 0 ≤ q p c e g d := by
  unfold q price
  split_ifs <;> positivity

lemma advance (p : List α) (x : Fin 3 → α) (inj : Function.Injective x)
    (c e g : ℕ) (d : ℕ → ℕ) (cut : c ≤ p.length) (pos : ∀ t, 0 < d t) :
    ∑ i, q (p ++ [x i]) c e g d ≤ 2 * q p c e g d := by
  let M := fun i => ok (p ++ [x i]) c e g d
  have up (i) (m : M i) : ok p c e g d := by
    have l := m.1
    simp at l
    exact ⟨by omega, fun t a b u => earlier (m.2 t a (by simp; omega) u) b⟩
  by_cases live : ok p c e g d ∧ p.length < e
  · rw [show q p c e g d = price e g p.length from ite_eq_left live.1]
    have lt := live.2
    have eq : e-p.length = e-(p.length+1)+1 := by omega
    by_cases gap : p.length = g
    · have b (i) : q (p ++ [x i]) c e g d ≤ price e g (p.length+1) := by
        unfold q
        split
        · simp
        · unfold price; split <;> positivity
      rw [Fin.sum_univ_three]
      refine (add_le_add (add_le_add (b 0) (b 1)) (b 2)).trans ?_
      unfold price
      rw [eq, pow_succ, ite_eq_left (by omega : p.length ≤ g ∧ g < e),
          ite_eq_right (by omega : ¬ (p.length+1 ≤ g ∧ g < e))]
      exact le_of_eq (by ring)
    · have same (i) (m : M i) : p[p.length-d p.length]? = some (x i) := by
        obtain ⟨_,a,u,v⟩ := m.2 p.length cut (by simp) gap
        have := pos p.length
        have le := (m.2 p.length cut (by simp) gap).1
        rw [List.getElem?_append_left (by omega : p.length-d p.length < p.length)] at u
        simp at v
        exact u.trans (by simp [v])
      by_cases existsM : ∃ i, M i
      · obtain ⟨i,m⟩ := existsM
        rw [sum_eq_single i]
        · rw [q, ite_eq_left m, List.length_append, List.length_singleton]
          unfold price
          rw [eq, pow_succ]
          simp only [show (p.length+1 ≤ g) ↔ (p.length ≤ g) by omega]
          exact le_of_eq (by ring)
        · intro j _ ne
          exact ite_eq_right (fun mj => ne (inj (Option.some.inj ((same j mj).symm.trans (same i m)))))
        · simp
      · rw [sum_eq_zero (f := fun i => q (p ++ [x i]) c e g d) (fun i _ => ite_eq_right (show ¬ M i from fun m => existsM ⟨i,m⟩))]
        unfold price; split <;> positivity
  · rw [sum_eq_zero]
    · exact mul_nonneg (by decide) (nn ..)
    intro i _
    apply ite_eq_right
    intro m
    have l := m.1
    simp at l
    exact live ⟨up i m, by omega⟩

def A (p : List α) (c h i : ℕ) :=
  q p c (c+h) (c+h) (fun t => if t < c+i then h+1 else h)
def B (p : List α) (c h i : ℕ) :=
  q p c (c+h+1) (c+i) (fun t => if t < c+i then h else h+1)
def block (p : List α) (c h : ℕ) :=
  (∑ i ∈ range (h+1), A p c h i) + ∑ j ∈ range (h-1), B p c h (j+1)
def row (p : List α) (c : ℕ) := ∑ k ∈ range (c-8), block p c (9+k)
def V (p : List α) := ∑ c ∈ range p.length, row p c

lemma blocks (p : List α) (c h : ℕ) : 0 ≤ block p c h :=
  add_nonneg (sum_nonneg fun _ _ => nn ..) (sum_nonneg fun _ _ => nn ..)
lemma rows (p : List α) (c : ℕ) : 0 ≤ row p c :=
  sum_nonneg fun _ _ => blocks ..
theorem nonneg (p : List α) : 0 ≤ V p := sum_nonneg fun _ _ => rows ..
theorem zero : V ([] : List α) = 0 := by simp [V]

lemma liftSum (n : ℕ) (f : Fin 3 → ℕ → ℚ) (a : ℕ → ℚ)
    (b : ∀ j ∈ range n, ∑ i, f i j ≤ 2 * a j) :
    ∑ i, ∑ j ∈ range n, f i j ≤ 2 * ∑ j ∈ range n, a j := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum b

lemma nextRow (p : List α) (x : Fin 3 → α) (inj : Function.Injective x)
    (c : ℕ) (cut : c ≤ p.length) :
    ∑ i, row (p ++ [x i]) c ≤ 2 * row p c := by
  unfold row
  apply liftSum
  intro k _
  unfold block
  rw [sum_add_distrib, mul_add]
  apply add_le_add
  · apply liftSum
    intro j _
    unfold A
    exact advance p x inj _ _ _ _ cut (by intro t; split <;> omega)
  · apply liftSum
    intro j _
    unfold B
    exact advance p x inj _ _ _ _ cut (by intro t; split <;> omega)

def F (h : ℕ) : ℚ := (5*(h:ℚ)+4)*512/2^h

lemma launch (p : List α) (h : ℕ) (large : 9 ≤ h) :
    2 * block p p.length h = F h - F (h+1) := by
  have init (e g : ℕ) (d : ℕ → ℕ) (l : p.length ≤ e) :
      q p p.length e g d = price e g p.length :=
    ite_eq_left ⟨l, fun _ a b => by omega⟩
  have a (i) : A p p.length h i = 256 / 2^h := by
    unfold A
    rw [init _ _ _ (by omega)]
    simp [price]
  have b (j) (m : j ∈ range (h-1)) :
      B p p.length h (j+1) = 256 / 2^(h+1) * 3 := by
    have := mem_range.mp m
    unfold B
    rw [init _ _ _ (by omega)]
    unfold price
    rw [ite_eq_left (by omega : p.length ≤ p.length+(j+1) ∧ p.length+(j+1) < p.length+h+1),
        show p.length+h+1-p.length = h+1 by omega]
  unfold block
  simp_rw [a]
  rw [sum_congr rfl b, sum_const, sum_const, card_range, card_range, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ h)]
  unfold F
  rw [Deletion.step h]
  push_cast
  rw [pow_succ]
  ring

theorem budget (p : List α) : 2 * row p p.length + F (9+(p.length-8)) = 49 := by
  suffices ∀ n : ℕ, 2 * (∑ k ∈ range n, block p p.length (9+k)) + F (9+n) = 49 from
    this _
  intro n
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [sum_range_succ, mul_add, launch p _ (by omega), ← Nat.add_assoc]
    linarith

theorem cost (p : List α) (x : Fin 3 → α) (inj : Function.Injective x) :
    ∑ i, V (p ++ [x i]) ≤ 2 * V p + 49 := by
  have all := liftSum (p.length+1) (fun i => row (p ++ [x i])) (row p)
    (fun c m => nextRow p x inj c (by have := mem_range.mp m; omega))
  unfold V
  simp only [List.length_append, List.length_singleton]
  refine all.trans ?_
  rw [sum_range_succ, mul_add]
  have pos : 0 ≤ F (9+(p.length-8)) := by unfold F; positivity
  linarith [budget p]

lemma paid (p : List α) (c e g : ℕ) (d : ℕ → ℕ)
    (endAt : e = p.length) (m : ok p c e g d) : q p c e g d = 256 := by
  rw [q, ite_eq_left m, endAt]
  unfold price
  rw [ite_eq_right (by omega : ¬ (p.length ≤ g ∧ g < p.length))]
  simp

theorem long (p : List α) (h : ℕ) (large : 9 ≤ h) (m : Ends p h) : 256 ≤ V p := by
  have includeBlock (c : ℕ) (lo : h ≤ c) (hi : c < p.length) :
      block p c h ≤ V p := by
    refine le_trans ?_ (single_le_sum (f := row p) (fun j _ => rows p j) (mem_range.mpr hi))
    have s := single_le_sum (f := fun k => block p c (9+k)) (fun k _ => blocks p c (9+k))
      (mem_range.mpr (by omega : h-9 < c-8))
    rw [show 9+(h-9) = h by omega] at s
    exact s
  rcases m with ⟨c,i,hi,f,l⟩ | ⟨c,i,lo,hi,f,l⟩
  · have u := (f 0 (by omega)).1
    refine le_trans ?_ (includeBlock c (by split at u <;> omega) (by omega))
    have eq : A p c h i = 256 := by
      apply paid _ _ _ _ _ l
      refine ⟨by omega, ?_⟩
      intro t a b _
      have s := f (t-c) (by omega)
      rw [show c+(t-c) = t by omega] at s
      simp only [show t-c < i ↔ t < c+i by omega] at s
      exact s
    rw [← eq]
    exact le_trans (single_le_sum (f := A p c h) (fun _ _ => nn ..)
      (mem_range.mpr (by omega : i < h+1))) (le_add_of_nonneg_right (sum_nonneg fun _ _ => nn ..))
  · have u := (f 0 (by omega)).1
    simp only [ite_eq_left lo] at u
    refine le_trans ?_ (includeBlock c (by omega) (by omega))
    have eq : B p c h (i-1+1) = 256 := by
      rw [show i-1+1 = i by omega]
      apply paid _ _ _ _ _ l
      refine ⟨by omega, ?_⟩
      intro t a b ne
      change Back p t (if t < c+i then h else h+1)
      split
      · have s := f (t-c) (by omega)
        simp only [ite_eq_left (by omega : t-c < i), show c+(t-c)+0 = t by omega] at s
        exact s
      · have s := f (t-c-1) (by omega)
        simp only [ite_eq_right (by omega : ¬ t-c-1 < i), show c+(t-c-1)+1 = t by omega] at s
        exact s
    rw [← eq]
    exact le_trans (single_le_sum (f := fun j => B p c h (j+1)) (fun _ _ => nn ..)
      (mem_range.mpr (by omega : i-1 < h-1))) (le_add_of_nonneg_left (sum_nonneg fun _ _ => nn ..))

end
end Steady.Long
-- The indices below are those of the namespace `Bridge`.
namespace Steady.SevenCharge
open Finset Count
open Long (A B q price nn advance liftSum paid)
variable {α : Type*}
noncomputable section
open Classical

def block (p : List α) (c h : ℕ) :=
  (∑ i ∈ range (h-1), A p c h (i+2)) + ∑ j ∈ range (h-2), B p c h (j+1)
def row (p : List α) (c : ℕ) := ∑ k ∈ range (c-7), block p c (8+k)
def V (p : List α) := ∑ c ∈ range p.length, row p c

lemma blocks (p : List α) (c h : ℕ) : 0 ≤ block p c h :=
  add_nonneg (sum_nonneg fun _ _ => nn ..) (sum_nonneg fun _ _ => nn ..)
lemma rows (p : List α) (c : ℕ) : 0 ≤ row p c :=
  sum_nonneg fun _ _ => blocks ..
theorem nonneg (p : List α) : 0 ≤ V p := sum_nonneg fun _ _ => rows ..
theorem zero : V ([] : List α) = 0 := by simp [V]

lemma nextRow (p : List α) (x : Fin 3 → α) (inj : Function.Injective x)
    (c : ℕ) (cut : c ≤ p.length) :
    ∑ i, row (p ++ [x i]) c ≤ 2 * row p c := by
  unfold row
  apply liftSum
  intro k _
  unfold block
  rw [sum_add_distrib, mul_add]
  apply add_le_add
  · apply liftSum
    intro j _
    unfold A
    exact advance p x inj _ _ _ _ cut (by intro t; split <;> omega)
  · apply liftSum
    intro j _
    unfold B
    exact advance p x inj _ _ _ _ cut (by intro t; split <;> omega)

def F (h : ℕ) : ℚ := (5*(h:ℚ)-3)*512/2^h

lemma launch (p : List α) (h : ℕ) (large : 8 ≤ h) :
    2 * block p p.length h = F h - F (h+1) := by
  have init (e g : ℕ) (d : ℕ → ℕ) (l : p.length ≤ e) :
      q p p.length e g d = price e g p.length :=
    ite_eq_left ⟨l, fun _ a b => by omega⟩
  have a (i) : A p p.length h i = 256 / 2^h := by
    unfold A
    rw [init _ _ _ (by omega)]
    simp [price]
  have b (j) (m : j ∈ range (h-2)) :
      B p p.length h (j+1) = 256 / 2^(h+1) * 3 := by
    have := mem_range.mp m
    unfold B
    rw [init _ _ _ (by omega)]
    unfold price
    rw [ite_eq_left (by omega : p.length ≤ p.length+(j+1) ∧ p.length+(j+1) < p.length+h+1),
        show p.length+h+1-p.length = h+1 by omega]
  unfold block
  simp_rw [a]
  rw [sum_congr rfl b, sum_const, sum_const, card_range, card_range, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub (by omega : 2 ≤ h)]
  unfold F
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem budget (p : List α) : 2 * row p p.length + F (8+(p.length-7)) = 74 := by
  suffices ∀ n : ℕ, 2 * (∑ k ∈ range n, block p p.length (8+k)) + F (8+n) = 74 from
    this _
  intro n
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [sum_range_succ, mul_add, launch p _ (by omega), ← Nat.add_assoc]
    linarith

theorem cost (p : List α) (x : Fin 3 → α) (inj : Function.Injective x) :
    ∑ i, V (p ++ [x i]) ≤ 2 * V p + 74 := by
  have all := liftSum (p.length+1) (fun i => row (p ++ [x i])) (row p)
    (fun c m => nextRow p x inj c (by have := mem_range.mp m; omega))
  unfold V
  simp only [List.length_append, List.length_singleton]
  refine all.trans ?_
  rw [sum_range_succ, mul_add]
  have pos : 0 ≤ F (8+(p.length-7)) := by
    unfold F
    have : 0 ≤ 5 * ((8+(p.length-7) : ℕ) : ℚ) - 3 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) (p.length-7)]
    positivity
  linarith [budget p]

theorem long (p : List α) (h : ℕ) (large : 8 ≤ h) (m : Seven.Kept p h) : 256 ≤ V p := by
  have includeBlock (c : ℕ) (lo : h ≤ c) (hi : c < p.length) :
      block p c h ≤ V p := by
    refine le_trans ?_ (single_le_sum (f := row p) (fun j _ => rows p j) (mem_range.mpr hi))
    have s := single_le_sum (f := fun k => block p c (8+k)) (fun k _ => blocks p c (8+k))
      (mem_range.mpr (by omega : h-8 < c-7))
    rw [show 8+(h-8) = h by omega] at s
    exact s
  rcases m with ⟨c,i,lo,hi,f,l⟩ | ⟨c,i,lo,hi,f,l⟩
  · have u := (f 0 (by omega)).1
    refine le_trans ?_ (includeBlock c (by split at u <;> omega) (by omega))
    have eq : A p c h (i-2+2) = 256 := by
      rw [show i-2+2 = i by omega]
      apply paid _ _ _ _ _ l
      refine ⟨by omega, ?_⟩
      intro t a b _
      have s := f (t-c) (by omega)
      rw [show c+(t-c) = t by omega] at s
      simp only [show t-c < i ↔ t < c+i by omega] at s
      exact s
    rw [← eq]
    exact le_trans (single_le_sum (f := fun j => A p c h (j+2)) (fun _ _ => nn ..)
      (mem_range.mpr (by omega : i-2 < h-1))) (le_add_of_nonneg_right (sum_nonneg fun _ _ => nn ..))
  · have u := (f 0 (by omega)).1
    simp only [ite_eq_left (by omega : 0 < i)] at u
    refine le_trans ?_ (includeBlock c (by omega) (by omega))
    have eq : B p c h (i-1+1) = 256 := by
      rw [show i-1+1 = i by omega]
      apply paid _ _ _ _ _ l
      refine ⟨by omega, ?_⟩
      intro t a b ne
      change Back p t (if t < c+i then h else h+1)
      split
      · have s := f (t-c) (by omega)
        simp only [ite_eq_left (by omega : t-c < i), show c+(t-c)+0 = t by omega] at s
        exact s
      · have s := f (t-c-1) (by omega)
        simp only [ite_eq_right (by omega : ¬ t-c-1 < i), show c+(t-c-1)+1 = t by omega] at s
        exact s
    rw [← eq]
    exact le_trans (single_le_sum (f := fun j => B p c h (j+1)) (fun _ _ => nn ..)
      (mem_range.mpr (by omega : i-1 < h-2))) (le_add_of_nonneg_left (sum_nonneg fun _ _ => nn ..))


theorem countCost (p : List α) (x : Fin 3 → α) (_ : Safe p) (a : Allowed p x) :
    ∑ i, V (p ++ [x i]) ≤ 2 * V p + 74 := cost p x a.1

-- Only a virtual allowance. At c=h the First patterns lack a source.
-- At the last retained Second index the match still pays at this cut.
def testWord : List ℕ := [0,1,2,3,4,5,6,7,0,1,2,3,4,5,8,6,7]

theorem edgePaid : 256 ≤ V testWord := by
  apply long _ 8 (by decide)
  refine Or.inr ⟨8,6,by decide,by decide,?_,rfl⟩
  intro j hj
  have check : ∀ i : Fin 8,
      (let t := 8+i.val+(if i.val < 6 then 0 else 1)
       let d := if i.val < 6 then 8 else 8+1
       d ≤ t ∧ testWord[t-d]? = testWord[t]? ∧ t < testWord.length) := by decide
  obtain ⟨le,u,b⟩ := check ⟨j,hj⟩
  exact ⟨le, _, u.trans (List.getElem?_eq_getElem b), List.getElem?_eq_getElem b⟩

theorem child (W : List α → ℕ) (cap : ∀ p, W p ≤ 256)
    (short : ∀ p h, 0 < h → h ≤ 7 → Ends p h → W p = 0)
    {p : List α} {a : α} (s : Safe p)
    (g : V (p ++ [a]) < W (p ++ [a])) :
    Safe (p ++ [a]) ∧ V (p ++ [a]) < W (p ++ [a]) := by
  refine ⟨Seven.extendSeven s ?_ ?_, g⟩
  · intro h pos small m
    rw [short _ h pos small m, Nat.cast_zero] at g
    exact (nonneg _).not_gt g
  · intro h big m
    have top : (W (p ++ [a]) : ℚ) ≤ 256 := by exact_mod_cast cap _
    exact (long _ h big m).not_gt (g.trans_le top)

-- The first nonempty virtual row has doubled price 32, leaving 42.
theorem boundary (p : List α) (len : p.length = 8) :
    2 * row p p.length = 32 := by
  have b := budget p
  rw [len] at b ⊢
  norm_num [F] at b
  linarith

def laws (W : List α → ℕ) (start : W [] = 256) (cap : ∀ p, W p ≤ 256)
    (short : ∀ p h, 0 < h → h ≤ 7 → Ends p h → W p = 0)
    (lower : ∀ p x, 0 < W p → Allowed p x → 2 * W p + 74 ≤ ∑ i, W (p ++ [x i])) :
    Laws α :=
  ⟨W, V, start, zero, cap, nonneg, short, long, lower, fun p x _ a => cost p x a.1⟩

end
end Steady.SevenCharge
namespace Steady.Window
variable {α β : Type*}

def raw (p : List α) : List (α ⊕ ℕ) :=
  ((p.reverse.map Sum.inl) ++ (List.range 9).map Sum.inr).take 9

theorem width (p : List α) : (raw p).length = 9 := by
  simp [raw]

theorem slide (p : List α) (a : α) :
    raw (p ++ [a]) = Sum.inl a :: (raw p).take 8 := by
  simp [raw, List.take_take]

theorem allowed (p : List α) (a : α) :
    Sum.inl a ∈ (raw p).take 2 ↔ a ∈ p.reverse.take 2 := by
  simp [raw, List.take_take, List.take_append, ← List.map_take, -List.map_reverse]

theorem padded (p : List α) (a : α) (k : Fin 9) :
    (raw p)[k.val]? = some (.inl a) ↔ Back (p ++ [a]) p.length (k.val+1) := by
  have hk := k.isLt
  simp only [raw, List.getElem?_take, hk, ↓reduceIte, Back]
  by_cases h : k.val < p.length
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map,
        List.getElem?_reverse h]
    simp [PairAt, List.getElem?_append_left (show p.length-(k.val+1) < p.length by omega),
      show k.val+1 ≤ p.length by omega,
      show p.length - 1 - k.val = p.length - (k.val+1) by omega]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.getElem?_map]
    simp [show ¬ k.val+1 ≤ p.length by omega]

section
variable [DecidableEq α] [DecidableEq β]

@[simp] theorem named (w : List α) (a : α) : a ∈ names w ↔ a ∈ w := by simp [names]

theorem separates {w : List α} {a b : α} (ha : a ∈ w) :
    code w a = code w b ↔ a = b :=
  List.idxOf_inj ((named w a).mpr ha)

def Faithful (w : List α) (f : α → β) :=
  ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b

private lemma dedup {w : List α} {f : α → β} (inj : Faithful w f) :
    (w.map f).dedup = w.dedup.map f := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have recT := ih (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
    rw [List.map_cons]
    by_cases h : a ∈ t
    · rw [List.dedup_cons_of_mem h, List.dedup_cons_of_mem (List.mem_map_of_mem h), recT]
    have hn : f a ∉ t.map f := by
      intro m
      obtain ⟨x,hx,e⟩ := List.mem_map.mp m
      exact h (inj x (by simp [hx]) a (by simp) e ▸ hx)
    rw [List.dedup_cons_of_notMem h, List.dedup_cons_of_notMem hn, recT, List.map_cons]

theorem rename {w : List α} {f : α → β} (inj : Faithful w f) :
    names (w.map f) = (names w).map f := by
  unfold names
  rw [← List.map_reverse, dedup (w := w.reverse) (f := f)
    (fun x hx y hy => inj x (by simpa using hx) y (by simpa using hy)), List.map_reverse]

private lemma index {w : List α} {f : α → β} {a : α}
    (inj : ∀ b ∈ w, f b = f a → b = a) : (w.map f).idxOf (f a) = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons]
    by_cases e : x = a
    · simp [e]
    rw [List.idxOf_cons_ne _ (mt (inj x (by simp)) e), List.idxOf_cons_ne _ e,
        ih (fun b hb => inj b (by simp [hb]))]

theorem invariant {w : List α} {f : α → β} (inj : Faithful w f) :
    canon (w.map f) = canon w := by
  unfold canon code
  rw [List.map_map, rename inj]
  apply List.map_congr_left
  intro a ha
  exact index (fun b hb => inj b (by simpa using hb) a ha)

theorem shift (w : List α) (a : α) :
    canon (code w a :: (canon w).take 8) = canon (a :: w.take 8) := by
  rw [show canon w = w.map (code w) from rfl, ← List.map_take, ← List.map_cons]
  apply invariant
  intro x hx y hy e
  rcases List.mem_cons.mp hx with rfl | m
  · rcases List.mem_cons.mp hy with rfl | n
    · rfl
    exact ((separates (List.mem_of_mem_take n)).mp e.symm).symm
  exact (separates (List.mem_of_mem_take m)).mp e


theorem initial : canon (raw ([] : List α)) = List.range 9 := by
  have e : raw ([] : List α) = (List.range 9).map Sum.inr := by simp [raw]
  rw [e, invariant (f := Sum.inr (α := α)) (fun _ _ _ _ h => Sum.inr.inj h)]
  decide

/-- Old slots are class numbers. The three fresh slots project to one code. -/
def slot (w : List α) (a : α) (i : Fin 3) : Slot :=
  if a ∈ w then .inl (code w a) else .inr i

theorem projects (w : List α) (a : α) (i : Fin 3) :
    label (canon w) (slot w a i) = code w a := by
  unfold slot
  split
  · rfl
  next h =>
    have inj : Faithful w (code w) := fun _ hx _ _ => (separates hx).mp
    unfold label canon
    rw [rename inj, List.length_map]
    exact (List.idxOf_of_notMem (by simpa using h : a ∉ names w)).symm

theorem covers {w : List α} {x : Fin 3 → α} (inj : Function.Injective x)
    (ok : ∀ i, x i ∉ w.take 2) :
    Function.Injective (fun i => slot w (x i) i) ∧
    ∀ i, Legal (canon w) (slot w (x i) i) := by
  constructor
  · intro i j e
    dsimp only [slot] at e
    split at e <;> split at e
    · exact inj ((separates (by assumption : x i ∈ w)).mp (Sum.inl.inj e))
    · contradiction
    · contradiction
    · exact Sum.inr.inj e
  intro i
  unfold slot
  split
  next m =>
    refine ⟨List.mem_map_of_mem m, ?_⟩
    rw [canon, ← List.map_take]
    intro bad
    obtain ⟨b,hb,e⟩ := List.mem_map.mp bad
    exact ok i ((separates (List.mem_of_mem_take hb)).mp e ▸ hb)
  trivial
end

open scoped Classical in
noncomputable def actual [DecidableEq α] (p : List α) (a : α) : View :=
  (canon (raw (p ++ [a])), fun k => decide (Back (p ++ [a]) p.length (k.val+1)))

theorem congruent [DecidableEq α] (p : List α) (a : α) (i : Fin 3) :
    move (canon (raw p)) (slot (raw p) (.inl a) i) = actual p a := by
  classical
  unfold move actual
  simp only [projects, slide, shift]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, ← padded, canon, List.getElem?_map]
  cases h : (raw p)[k.val]? with
  | none => simp
  | some b => simp [separates (List.mem_of_getElem? h)]

theorem transfer [DecidableEq α] (p : List α) (x : Fin 3 → α)
    (ok : Count.Allowed p x) (score : View → ℕ) (bound : ℕ)
    (row : ∀ u : Fin 3 → Slot, Function.Injective u →
      (∀ i, Legal (canon (raw p)) (u i)) →
      bound ≤ ∑ i, score (move (canon (raw p)) (u i))) :
    bound ≤ ∑ i, score (actual p (x i)) := by
  have c := covers (w := raw p) (x := fun i => Sum.inl (x i))
    (fun _ _ h => ok.1 (Sum.inl.inj h)) (fun i => (allowed p (x i)).not.mpr (ok.2 i))
  simpa only [congruent] using row _ c.1 c.2

theorem fresh [DecidableEq α] (p : List α) (a b : α)
    (ha : Sum.inl a ∉ raw p) (hb : Sum.inl b ∉ raw p) :
    actual p a = actual p b := by
  rw [← congruent p a 0, ← congruent p b 1, slot, slot, ite_eq_right ha, ite_eq_right hb]
  rfl

theorem five [DecidableEq α] (p : List α) (A : Finset α) (size : 5 ≤ A.card)
    (score : View → ℕ) (bound : ℕ)
    (row : ∀ u : Fin 3 → Slot, Function.Injective u →
      (∀ i, Legal (canon (raw p)) (u i)) →
      bound ≤ ∑ i, score (move (canon (raw p)) (u i))) :
    ∃ x, Count.Allowed p x ∧ (∀ i, x i ∈ A) ∧ bound ≤ ∑ i, score (actual p (x i)) := by
  obtain ⟨x,ok,mem⟩ := Count.triple p A size
  exact ⟨x,ok,mem,transfer p x ok score bound row⟩

-- Eviction before testing loses the ninth comparison.
example : (move (List.range 9) (.inl 8)).1 = (move (List.range 9) (.inr 0)).1 ∧
    (move (List.range 9) (.inl 8)).2 8 = true ∧
    (move (List.range 9) (.inr 0)).2 8 = false := by decide

-- One old slot can fire several comparisons.
example : let v := move [0,1,2,3,4,2,5,6,2] (.inl 2)
          v.2 2 = true ∧ v.2 5 = true ∧ v.2 8 = true := by decide

end Steady.Window

namespace Steady.Window
variable {α : Type*} [DecidableEq α]

theorem code_extend {xs : List α} {x : α} (hx : x ∈ xs) (ys : List α) :
    code (xs ++ ys) x = code xs x := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [show xs ++ y :: ys = (xs ++ [y]) ++ ys by simp, ih (by simp [hx])]
    have m := (named xs x).mpr hx
    by_cases h : y ∈ xs.reverse
    · simp only [code, names, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.dedup_cons_of_mem h]
    · unfold names at m
      simp only [code, names, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.dedup_cons_of_notMem h]
      rw [List.reverse_cons]
      exact List.idxOf_append_of_mem m

theorem canon_take (xs : List α) (n : Nat) :
    (canon xs).take n = canon (xs.take n) := by
  unfold canon
  rw [← List.map_take]
  apply List.map_congr_left
  intro x hx
  simpa only [List.take_append_drop] using code_extend hx (xs.drop n)

theorem shift_seven (xs : List α) (a : α) :
    (canon (code (xs.take 8) a :: (canon (xs.take 8)).take 8)).take 8 =
      canon ((a :: xs).take 8) := by
  rw [shift, canon_take]
  simp [List.take_take]

end Steady.Window

namespace Steady.Window
variable {α : Type*} [DecidableEq α]
theorem shiftRaw (w : List α) (a : α) :
    canon (code w a :: (canon w).take 7) = canon (a :: w.take 7) := by
  rw [show canon w = w.map (code w) from rfl, ← List.map_take, ← List.map_cons]
  apply invariant
  intro x hx y hy e
  rcases List.mem_cons.mp hx with rfl | m
  · rcases List.mem_cons.mp hy with rfl | n
    · rfl
    exact ((separates (List.mem_of_mem_take n)).mp e.symm).symm
  exact (separates (List.mem_of_mem_take m)).mp e


end Steady.Window
namespace Steady.Join
open Window Count
variable {α : Type*} [DecidableEq α] {t : Array Row}

def follow (t : Array Row) (r : Row) (u : Slot) : Option Row :=
  match dest r u with
  | some (j+1) => t[j]?
  | _ => none

def walk (t : Array Row) : List α → Option Row
  | [] => t[0]?
  | a :: q => if a ∈ q.take 2 then none else
      (walk t q).bind fun r => follow t r (slot (q.take 8) a 0)

def run (t : Array Row) (p : List α) := walk t p.reverse
def W (t : Array Row) (p : List α) := ((run t p).map Row.weight).getD 0

lemma step (p : List α) (a : α) (i : Fin 3) (ha : a ∉ p.reverse.take 2) :
    run t (p ++ [a]) = (run t p).bind fun r => follow t r (slot (p.reverse.take 8) a i) := by
  simp only [run, List.reverse_append, List.reverse_singleton, List.singleton_append,
    walk, ite_eq_right ha]
  unfold follow dest slot
  split <;> rfl

lemma member {j : ℕ} {r : Row} (e : t[j]? = some r) : r ∈ t.toList :=
  List.mem_of_getElem? (by simpa using e : t.toList[j]? = some r)

lemma edge {r s : Row} {u : Slot} (cl : closed 7 t r u = true)
    (e : follow t r u = some s) :
    s ∈ t.toList ∧ (move r.w u).1.take 8 = s.w ∧ [] ∉ (next 7 r u).2.1 := by
  unfold closed at cl
  unfold follow at e
  cases d : dest r u with
  | none => simp [d] at e
  | some j =>
    cases j with
    | zero => simp [d] at e
    | succ j =>
      simp only [d] at e
      change t[j]? = some s at e
      simp only [d,e,Bool.and_eq_true,beq_iff_eq] at cl
      exact ⟨member e, cl.1.1.2, by simpa using cl.1.1.1.2⟩

lemma legal {q : List α} {a : α} (ha : a ∉ q.take 2) :
    Legal (canon (q.take 8)) (slot (q.take 8) a 0) := by
  unfold slot
  split
  next m =>
    refine ⟨List.mem_map_of_mem m, ?_⟩
    rw [canon, ← List.map_take]
    intro bad
    obtain ⟨b,hb,e⟩ := List.mem_map.mp bad
    have eq := (separates (List.mem_of_mem_take hb)).mp e
    subst b
    exact ha (by simpa [List.take_take] using hb)
  trivial

lemma state (H : check 7 t = true) (q : List α) {r : Row} (e : walk t q = some r) :
    r ∈ t.toList ∧ r.w = canon (q.take 8) := by
  induction q generalizing r with
  | nil =>
    change t[0]? = some r at e
    simp [check,e] at H
    exact ⟨member e, by simpa [canon] using H.1.1.1⟩
  | cons a q ih =>
    rw [walk] at e
    split at e
    · contradiction
    next ha =>
      cases d : walk t q with
      | none => simp [d] at e
      | some b =>
        simp only [d,Option.bind_some] at e
        obtain ⟨m,w⟩ := ih d
        have cl := (_root_.sound H m).1 (slot (q.take 8) a 0) (by rw [w]; exact legal ha)
        obtain ⟨mem,eq,_⟩ := edge cl e
        refine ⟨mem,eq.symm.trans ?_⟩
        simp only [w,move,projects]
        exact shift_seven q a

lemma scored (p : List α) (a : α) (i : Fin 3) {r : Row} (e : run t p = some r)
    (ha : a ∉ p.reverse.take 2) :
    W t (p ++ [a]) = score t r (slot (p.reverse.take 8) a i) := by
  rw [W,step p a i ha,e,Option.bind_some]
  unfold follow score
  cases dest r (slot (p.reverse.take 8) a i) with
  | none => rfl
  | some j => cases j <;> rfl

theorem lower (H : check 7 t = true) (p : List α) (x : Fin 3 → α)
    (pos : 0 < W t p) (ok : Allowed p x) :
    2 * W t p + 74 ≤ ∑ i, W t (p ++ [x i]) := by
  cases e : run t p with
  | none => simp [W,e] at pos
  | some r =>
    obtain ⟨m,w⟩ := state H p.reverse e
    have eq : W t p = r.weight := by simp [W,e]
    rw [eq] at pos ⊢
    obtain ⟨inj,leg⟩ := covers (w := p.reverse.take 8) ok.1
      (fun i => by simpa [List.take_take] using ok.2 i)
    refine ((_root_.sound H m).2 pos _ inj (by rw [w]; exact leg)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => (scored p (x i) i e (ok.2 i)).symm

-- Only the final pending singleton is required, never a converse.
def Last (t : Array Row) (α : Type*) [DecidableEq α] : Prop :=
  ∀ (p : List α) (a : α) (r : Row) (h : ℕ), run t p = some r →
    a ∉ p.reverse.take 2 → 2 ≤ h → h ≤ 7 → Ends (p ++ [a]) h →
    [code (p.reverse.take 8) a + 1] ∈ r.pending

lemma fires {r : Row} {u : Slot} (m : [label r.w u + 1] ∈ r.pending) :
    [] ∈ (next 7 r u).2.1 := by
  unfold next
  apply List.mem_map.mpr
  refine ⟨[], List.mem_filterMap.mpr ?_, rfl⟩
  exact ⟨_,List.mem_append_left _ m, by simp⟩

omit [DecidableEq α] in
lemma unit {p : List α} {a : α} (ha : a ∉ p.reverse.take 2) :
    ¬ Ends (p ++ [a]) 1 := by
  rintro (⟨c,i,hi,f,len⟩ | ⟨c,i,lo,hi,_,_⟩)
  · simp at len
    subst c
    have b := f 0 (by decide)
    have hit (k : Fin 9) (hk : k.val < 2) (hb : Back (p ++ [a]) p.length (k.val+1)) :
        False := by
      apply ha
      apply (allowed p a).mp
      exact List.mem_of_getElem? (by rw [List.getElem?_take,ite_eq_left hk]; exact (padded p a k).mpr hb)
    split at b
    · exact hit 1 (by decide) b
    exact hit 0 (by decide) b
  · omega

theorem short (H : check 7 t = true) (last : Last t α)
    (p : List α) (h : ℕ) (pos : 0 < h) (small : h ≤ 7) (bad : Ends p h) : W t p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rcases bad with ⟨_,_,_,_,l⟩ | ⟨_,_,_,_,_,l⟩ <;> simp at l; omega
  | append_singleton p a _ =>
    by_cases ha : a ∈ p.reverse.take 2
    · simp [W,run,walk,ha]
    rw [W,step p a 0 ha]
    cases e : run t p with
    | none => rfl
    | some r =>
      have large : 2 ≤ h := by
        by_contra! hlt
        exact unit ha (show Ends (p ++ [a]) 1 by rwa [show 1 = h by omega])
      obtain ⟨m,w⟩ := state H p.reverse e
      let u := slot (p.reverse.take 8) a 0
      have cl := (_root_.sound H m).1 u (by rw [w]; exact legal ha)
      rw [Option.bind_some]
      cases d : follow t r u with
      | none => rfl
      | some s =>
        exfalso
        apply (edge cl d).2.2
        apply fires
        rw [w,show label (canon (p.reverse.take 8)) u = _ from projects _ a 0]
        exact last p a r h e ha large small bad

noncomputable def assemble (H : check 7 t = true) (last : Last t α) : Laws α :=
  SevenCharge.laws (W t) (by
    change ((t[0]?).map Row.weight).getD 0 = 256
    cases e : t[0]? with
    | none => simp [check,e] at H
    | some r => simp [check,e] at H; exact H.1.2)
    (by
      intro p
      cases e : run t p with
      | none => simp [W,e]
      | some r =>
        have m := (state H p.reverse e).1
        unfold check at H
        split at H
        · contradiction
        simp only [Bool.and_eq_true,List.all_eq_true] at H
        have v := H.2 r m
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
        simpa [W,e] using v.1.1.2)
    (short H last) (lower H)

theorem online (H : check 7 t = true) (last : Last t α) :
    ∃ f : List α → Finset α → Option α,
    ∀ A : List α → Finset α, (∀ p, 5 ≤ (A p).card) →
    ∃ p : ℕ → List α, p 0 = [] ∧ ∀ n,
      (∀ h, 0 < h → ¬ Bad (p n) h) ∧
      ∃ a ∈ A (p n), f (p n) (A (p n)) = some a ∧ p (n+1) = p n ++ [a] :=
  (assemble H last).online

theorem count (H : check 7 t = true) (last : Last t α)
    (A : List α → Finset α) (size : ∀ p, 5 ≤ (A p).card) (n : ℕ) :
    ∃ S : Finset (List α), 2^n ≤ S.card ∧
      ∀ u ∈ S, u.length = n ∧ (assemble H last).Path A [] u ∧ ∀ h, 0 < h → ¬ Bad u h :=
  (assemble H last).count A size n

end Steady.Join
namespace Steady.Start
open Window
variable {α : Type*} [DecidableEq α]

def enc (p : List α) (gap : ℕ) (xs : List α) : Tail :=
  xs.zipIdx.map fun z => if z.2 = gap then 0 else code (p.reverse.take 8) z.1 + 1

def block (p : List α) (n : ℕ) :=
  ((canon (p.reverse.take 8)).take n).reverse.map Nat.succ

variable {p xs : List α} {n k j d gap h i : ℕ}

lemma size (hn : n ≤ p.length) (sm : n ≤ 8) : (block p n).length = n := by
  simp [block, canon, List.take_take, Nat.min_eq_left sm, Nat.min_eq_left hn]

lemma matchAt (hn : n ≤ p.length) (sm : n ≤ 8) (hk : k < n)
    (hj : j < xs.length) (ng : j ≠ gap)
    (idx : p.length + j - d = p.length - n + k)
    (m : Back (p ++ xs) (p.length+j) d) :
    (enc p gap xs)[j]? = (block p n)[k]? := by
  obtain ⟨_,x,a,b⟩ := m
  rw [idx,List.getElem?_append_left (by omega : p.length-n+k < p.length)] at a
  rw [List.getElem?_append_right (by omega : p.length ≤ p.length+j), Nat.add_sub_cancel_left] at b
  have e : xs[j] = x := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans b)
  have l : ((canon (p.reverse.take 8)).take n).length = n := by
    simpa [block] using size hn sm
  rw [block,List.getElem?_map,List.getElem?_reverse (by omega),l, List.getElem?_take,
    ite_eq_left (by omega),canon,List.getElem?_map,List.getElem?_take,ite_eq_left (by omega),
    List.getElem?_reverse (by omega),show p.length-1-(n-1-k) = p.length-n+k by omega,a]
  rw [List.getElem?_eq_getElem (by simpa [enc] using hj : j < (enc p gap xs).length)]
  simp [enc,ng,e]

lemma same {t : Tail} (len : t.length = xs.length)
    (atPos : ∀ j, j < xs.length → (enc p gap xs)[j]? = t[j]?) :
    enc p gap xs = t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < xs.length
  · exact atPos j hj
  rw [List.getElem?_eq_none (by simp [enc]; omega), List.getElem?_eq_none (by omega)]

theorem first (lo : 2 ≤ h) (hi : h ≤ 7) (ii : i ≤ h)
    (m : First (p ++ xs) p.length h i) (len : xs.length = h) :
    enc p h xs ∈ starts (canon (p.reverse.take 8)) h := by
  have base := (m 0 (by omega)).1
  simp only [Nat.add_zero] at base
  unfold starts
  by_cases iz : i = 0
  · subst i
    simp only [Nat.not_lt_zero,ite_false] at base
    have eq : enc p h xs = block p h := by
      apply same ((size base (by omega)).trans len.symm)
      intro j hj
      exact matchAt (d := h) base (by omega) (k := j) (by omega) hj (by omega) (by omega)
        (by simpa using m j (by omega))
    rw [eq]
    apply List.mem_append_left
    rw [ite_eq_left (by simp [canon]; omega)]
    exact List.mem_cons_self
  have ip : 0 < i := by omega
  rw [ite_eq_left ip] at base
  have sz := size base (by omega)
  have eq : enc p h xs = (block p (h+1)).take i ++ (block p (h+1)).drop (i+1) := by
    apply same (by simp only [List.length_append,List.length_take,List.length_drop,sz]; omega)
    intro j hj
    have b := m j (by omega)
    rw [List.getElem?_append,List.length_take,sz,Nat.min_eq_left (by omega : i ≤ h+1)]
    by_cases lt : j < i
    · rw [ite_eq_left lt,List.getElem?_take,ite_eq_left lt]
      rw [ite_eq_left lt] at b
      exact matchAt base (by omega) (by omega) hj (by omega) (by omega) b
    rw [ite_eq_right lt,List.getElem?_drop]
    rw [ite_eq_right lt] at b
    exact matchAt base (by omega) (by omega) hj (by omega) (by omega) b
  rw [eq]
  apply List.mem_append_right
  rw [ite_eq_left (by simp [canon]; omega)]
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by
    rw [show i-1+2 = i+1 by omega,show i-1+1 = i by omega]; rfl⟩

theorem second (lo : 2 ≤ h) (hi : h ≤ 7) (ip : 0 < i) (ii : i < h)
    (m : Second (p ++ xs) p.length h i) (len : xs.length = h+1) :
    enc p i xs ∈ starts (canon (p.reverse.take 8)) h := by
  have base : h ≤ p.length := by simpa [ip] using (m 0 (by omega)).1
  have sz := size base (by omega)
  have eq : enc p i xs = (block p h).take i ++ 0 :: (block p h).drop i := by
    apply same (by simp only [List.length_append,List.length_take,List.length_cons,
      List.length_drop,sz]; omega)
    intro j hj
    rw [List.getElem?_append,List.length_take,sz,Nat.min_eq_left ii.le]
    by_cases lt : j < i
    · rw [ite_eq_left lt,List.getElem?_take,ite_eq_left lt]
      exact matchAt (d := h) base (by omega) (by omega) hj lt.ne (by omega)
        (by simpa [lt] using m j (by omega))
    rw [ite_eq_right lt]
    by_cases e : j = i
    · subst j
      rw [List.getElem?_eq_getElem (by simpa [enc] using hj : i < (enc p i xs).length)]
      simp [enc]
    rw [show j-i = j-i-1+1 by omega,List.getElem?_cons_succ,List.getElem?_drop]
    have b := m (j-1) (by omega)
    simp only [ite_eq_right (by omega : ¬ j-1 < i),show p.length+(j-1)+1 = p.length+j by omega] at b
    exact matchAt base (by omega) (by omega) hj e (by omega) b
  rw [eq]
  unfold starts
  apply List.mem_append_left
  rw [ite_eq_left (by simp [canon]; omega)]
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [show i-1+1 = i by omega]; rfl⟩

end Steady.Start
namespace Steady.Compose
open Join Window Start Count
variable {α : Type*} [DecidableEq α] {t : Array Row}

-- The distinguished position is absolute. After consumption the sentinel
-- is the length of the remaining word, never zero on a nonempty word.
def gap (g n k : ℕ) := if g < n then k else g - n

def Pattern (w : List α) (c h g : ℕ) : Prop :=
  (∃ i, i ≤ h ∧ First w c h i ∧ c+h = w.length ∧ g = c+h) ∨
  (∃ i, 0 < i ∧ i < h ∧ Second w c h i ∧ c+h+1 = w.length ∧ g = c+i)

def tailAt (p xs : List α) (g : ℕ) := enc p (gap g p.length xs.length) xs

-- The only transition obligation. Its input is one tail, either just
-- launched or already pending. It need not preserve any unrelated tail.
def Carry (t : Array Row) (α : Type*) [DecidableEq α] : Prop :=
  ∀ (p : List α) (a : α) (xs : List α) (r s : Row) (c h g : ℕ),
    run t p = some r → run t (p ++ [a]) = some s →
    2 ≤ h → h ≤ 7 → c ≤ p.length → xs ≠ [] →
    Pattern (p ++ (a :: xs)) c h g →
    (tailAt p (a :: xs) g ∈ r.pending ∨
      (c = p.length ∧ tailAt p (a :: xs) g ∈ starts r.w h)) →
    tailAt (p ++ [a]) xs g ∈ s.pending

theorem root (H : check 7 t = true) :
    ∃ r, run t ([] : List α) = some r ∧ r.w = [] ∧ r.pending = [] ∧ r.weight = 256 := by
  change ∃ r, t[0]? = some r ∧ _
  cases e : t[0]? with
  | none => simp [check,e] at H
  | some r =>
    simp [check,e] at H
    exact ⟨r,rfl,H.1.1.1,H.1.1.2,H.1.2⟩

theorem parent {p : List α} {a : α} {s : Row} (e : run t (p ++ [a]) = some s) :
    ∃ r, run t p = some r := by
  by_cases ha : a ∈ p.reverse.take 2
  · simp [run,walk,ha] at e
  rw [step p a 0 ha] at e
  cases b : run t p with
  | none => simp [b] at e
  | some r => exact ⟨r,rfl⟩

theorem prefixes (H : check 7 t = true) (C : Carry t α)
    (p xs : List α) (s : Row) (c h g : ℕ) (e : run t p = some s)
    (lo : 2 ≤ h) (hi : h ≤ 7) (cut : c < p.length) (ne : xs ≠ [])
    (pat : Pattern (p ++ xs) c h g) : tailAt p xs g ∈ s.pending := by
  induction p using List.reverseRecOn generalizing xs s with
  | nil => simp at cut
  | append_singleton p a ih =>
    obtain ⟨r,b⟩ := parent e
    simp only [List.length_append,List.length_singleton] at cut
    rw [List.append_assoc,List.singleton_append] at pat
    apply C p a xs r s c h g b e lo hi (by omega) ne pat
    by_cases eq : c = p.length
    · right
      refine ⟨eq,?_⟩
      rw [(state H p.reverse b).2]
      subst c
      rcases pat with ⟨i,ii,m,l,rfl⟩ | ⟨i,ip,ii,m,l,rfl⟩
      · simp only [List.length_append] at l
        simpa [tailAt,gap] using Start.first lo hi ii m (by omega)
      · simp only [List.length_append] at l
        simpa [tailAt,gap] using Start.second lo hi ip ii m (by omega)
    exact .inl (ih (a :: xs) r b (by omega) (by simp) pat)

theorem last (H : check 7 t = true) (C : Carry t α) : Last t α := by
  intro p a r h e _ lo hi bad
  have finish (c g : ℕ) (pat : Pattern (p ++ [a]) c h g)
      (cut : c < p.length) (ng : g ≠ p.length) (bound : g ≤ p.length+1) :
      [code (p.reverse.take 8) a + 1] ∈ r.pending := by
    have m := prefixes H C p [a] r c h g e lo hi cut (by simp) pat
    have one : gap g p.length 1 = 1 := by unfold gap; split <;> omega
    simpa [tailAt,one,enc] using m
  rcases bad with ⟨c,i,ii,m,l⟩ | ⟨c,i,ip,ii,m,l⟩
  · apply finish c (c+h) (.inl ⟨i,ii,m,l,rfl⟩) <;> simp at l <;> omega
  · apply finish c (c+i) (.inr ⟨i,ip,ii,m,l,rfl⟩) <;> simp at l <;> omega

noncomputable def laws (H : check 7 t = true) (C : Carry t α) : Laws α :=
  assemble H (last H C)

theorem weights (H : check 7 t = true) (C : Carry t α) :
    (laws H C).W = W t ∧ (laws H C).V = SevenCharge.V := ⟨rfl,rfl⟩

end Steady.Compose

namespace Steady.Compose
-- The wildcard is the last arrival before the singleton. Subtraction
-- truncated at zero would turn the final required letter into a wildcard.
theorem adversary :
    Second [0,1,2,0,1,3,2] 3 3 2 ∧
    (2 : ℕ) ∉ [0,1,2,0,1,3].reverse.take 2 ∧
    tailAt [0,1,2,0,1] [3,2] 5 = [0,3] ∧
    tailAt [0,1,2,0,1,3] [2] 5 = [4] ∧
    Start.enc [0,1,2,0,1,3] (5-6) [2] = [0] := by
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [Back, PairAt]
end Steady.Compose

namespace Steady.Simulation
open Window Join Compose Start
variable {α : Type*} [DecidableEq α] {t : Array Row}

lemma retained {p xs : List α} {a : α} {c h g j : ℕ}
    (pat : Pattern (p ++ (a :: xs)) c h g) (hi : h ≤ 7) (cut : c ≤ p.length)
    (hj : j < xs.length) (ng : p.length + 1 + j ≠ g) :
    xs[j] ∈ p.reverse.take 7 := by
  let n := p.length + 1 + j
  have back : ∃ d ≤ 8, n < c + d ∧ Back (p ++ (a :: xs)) n d := by
    rcases pat with ⟨i,ii,m,l,rfl⟩ | ⟨i,ip,ii,m,l,rfl⟩
    · simp only [List.length_append,List.length_cons] at l
      have b := m (n-c) (by unfold n; omega)
      rw [show c+(n-c) = n by unfold n; omega] at b
      exact ⟨_,by split <;> omega,by split <;> unfold n <;> omega,b⟩
    · simp only [List.length_append,List.length_cons] at l
      by_cases e : n < c+i
      · have b := m (n-c) (by unfold n at *; omega)
        rw [ite_eq_left (show n-c < i by omega),ite_eq_left (show n-c < i by omega),
          show c+(n-c)+0 = n by unfold n; omega] at b
        exact ⟨h,by omega,by omega,b⟩
      · have b := m (n-c-1) (by unfold n at *; omega)
        rw [ite_eq_right (show ¬ n-c-1 < i by unfold n at *; omega),
            ite_eq_right (show ¬ n-c-1 < i by unfold n at *; omega),
            show c+(n-c-1)+1 = n by unfold n at *; omega] at b
        exact ⟨h+1,by omega,by unfold n at *; omega,b⟩
  obtain ⟨d,hd,lt,le,x,b,e⟩ := back
  unfold n at *
  rw [List.getElem?_append_left (by omega : p.length+1+j-d < p.length)] at b
  rw [show p.length+1+j = p.length+(j+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,List.getElem?_eq_getElem hj] at e
  apply List.mem_of_getElem? (i := p.length-1-(p.length+1+j-d))
  rw [List.getElem?_take,ite_eq_left (by omega),List.getElem?_reverse (by omega),
    show p.length-1-(p.length-1-(p.length+1+j-d)) = p.length+1+j-d by omega,b,e]

lemma recode (w : List α) (a x : α) (hx : x ∈ w.take 7) :
    code (code w a :: (canon w).take 7) (code w x) = code (a :: w.take 7) x := by
  have e := shiftRaw w a
  unfold canon at e
  rw [← List.map_take, ← List.map_cons, List.map_map] at e
  simpa only [Function.comp_apply, List.map_cons, List.map_take, canon] using List.map_inj_left.mp e x (by simp [hx])

def changeName (v : List Nat) (b : Nat) := if b == 0 then 0 else code v (b-1)+1

lemma slideTail {p xs : List α} {a : α} {c h g : ℕ}
    (pat : Pattern (p ++ (a :: xs)) c h g) (hi : h ≤ 7) (cut : c ≤ p.length) :
    let w := p.reverse.take 8
    ((tailAt p (a :: xs) g).drop 1).map (changeName (code w a :: (canon w).take 7)) =
      tailAt (p ++ [a]) xs g := by
  dsimp only
  unfold tailAt
  symm
  apply Start.same (by simp [enc])
  intro j hj
  rw [List.getElem?_eq_getElem (by simp [enc,hj] : j < (enc _ _ xs).length)]
  rw [List.getElem?_eq_getElem (by simp [enc,hj])]
  have eq : j = gap g (p ++ [a]).length xs.length ↔ p.length+1+j = g := by
    simp only [gap,List.length_append,List.length_singleton]; split <;> omega
  have eq' : j+1 = gap g p.length (a :: xs).length ↔ p.length+1+j = g := by
    simp only [gap,List.length_cons]; split <;> omega
  simp only [enc,List.getElem_map,List.getElem_zipIdx,List.getElem_drop,
    List.getElem_cons_succ,Nat.zero_add, Nat.add_comm 1 j]
  by_cases ng : p.length+1+j = g
  · rw [ite_eq_left (eq.mpr ng),ite_eq_left (eq'.mpr ng)]; rfl
  have hx := retained pat hi cut hj ng
  have e := recode (p.reverse.take 8) a xs[j] (by simpa [List.take_take] using hx)
  simp [List.take_take] at e
  rw [ite_eq_right (mt eq.mp ng),ite_eq_right (mt eq'.mp ng)]
  simp [changeName,e]


lemma stored {r s : Row} {u : Slot} (cl : closed 7 t r u = true)
    (e : follow t r u = some s) {z : Tail} (m : z ∈ (next 7 r u).2.1) :
    z ∈ s.pending := by
  unfold closed at cl
  unfold follow at e
  cases d : dest r u with
  | none => simp [d] at e
  | some j =>
    cases j with
    | zero => simp [d] at e
    | succ j =>
      simp only [d] at e
      change t[j]? = some s at e
      simp only [d,e,Bool.and_eq_true,List.all_eq_true] at cl
      exact List.contains_iff_mem.mp (cl.1.2 z m)

theorem carry (H : check 7 t = true) : Carry t α := by
  intro p a xs r s c h g b e lo hi cut _ pat ready
  have ha : a ∉ p.reverse.take 2 := by
    intro bad
    simp [run,walk,bad] at e
  rw [step p a 0 ha,b,Option.bind_some] at e
  obtain ⟨mem,w⟩ := state H p.reverse b
  have cl := (_root_.sound H mem).1 (slot (p.reverse.take 8) a 0) (by rw [w]; exact legal ha)
  apply stored cl e
  unfold next
  apply List.mem_map.mpr
  refine ⟨(tailAt p (a :: xs) g).drop 1,List.mem_filterMap.mpr ?_,?_⟩
  · refine ⟨tailAt p (a :: xs) g,?_,?_⟩
    · rcases ready with m | ⟨_,m⟩
      · exact List.mem_append_left _ m
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨h-2,List.mem_range.mpr (by omega),by
        rw [show h-2+2=h by omega]; exact m⟩
    · rw [w,projects]
      simp only [tailAt,enc,List.zipIdx_cons,List.map_cons,List.drop_succ_cons,List.drop_zero]
      split <;> simp
  · rw [w,projects]
    exact slideTail pat hi cut

noncomputable def certified (α : Type*) [DecidableEq α] (H : check 7 t = true) :
    Count.Laws α := Compose.laws H (carry H)

-- Newest-first 1,0,2,1,0. A fresh wildcard consumes 3. Class 2 moves to 3.
theorem wildcard :
    let r : Row := ⟨[0,1,2,0,1],[[0,3]],0,[]⟩
    let z := (next 7 r (.inr 0)).2.1
    [4] ∈ z ∧ [3] ∉ z ∧ [0] ∉ z := by decide

end Steady.Simulation

namespace Steady.LastReplay
open Window Join Count
variable {α : Type*} [DecidableEq α] {t : Array Row}

theorem last (H : _root_.check 7 t = true) : Join.Last t α :=
  Compose.last H (Simulation.carry H)

-- The checker must actually name the death target. Missing entries and
-- live targets of weight zero would give the same score.
theorem death (H : _root_.check 7 t = true)
    (p : List α) (a : α) (r : Row) (h : ℕ) (e : run t p = some r)
    (ha : a ∉ p.reverse.take 2) (lo : 2 ≤ h) (hi : h ≤ 7)
    (bad : Ends (p ++ [a]) h) (i : Fin 3) :
    dest r (slot (p.reverse.take 8) a i) = some 0 := by
  obtain ⟨m,w⟩ := state H p.reverse e
  let u := slot (p.reverse.take 8) a 0
  have cl := (_root_.sound H m).1 u (by rw [w]; exact legal ha)
  have hit : [] ∈ (next 7 r u).2.1 := by
    apply fires
    rw [w,show label (canon (p.reverse.take 8)) u = _ from projects _ a 0]
    exact last H p a r h e ha lo hi bad
  have same : dest r (slot (p.reverse.take 8) a i) = dest r u := by
    unfold u dest slot
    split <;> rfl
  rw [same]
  unfold closed at cl
  cases d : dest r u with
  | none => simp [d] at cl
  | some j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases b : t[j]? <;> simp [d,b,hit] at cl

-- Isolate the empty-remainder guard. Even the exact successor window
-- and pending list cannot make an edge live after consuming [4].
theorem adversary :
    let row := fun targets => Row.mk [0,1,2,3,1,2] [[4]] 0 targets
    let u : Slot := .inl 3
    let z := next 7 (row [0,0,0,1]) u
    let t := #[Row.mk z.1 z.2.1 0 []]
    z.2.2 = true ∧ [] ∈ z.2.1 ∧
    closed 7 t (row [0,0,0,0]) u = true ∧
    closed 7 t (row [0,0,0,1]) u = false ∧
    closed 7 t (row [0,0,0]) u = false := by decide

end Steady.LastReplay

namespace Steady.Integrated
open Join
variable {α : Type*} [DecidableEq α] {t : Array Row}
theorem online (H : check 7 t = true) :
    ∃ f : List α → Finset α → Option α,
    ∀ A : List α → Finset α, (∀ p, 5 ≤ (A p).card) →
    ∃ p : ℕ → List α, p 0 = [] ∧ ∀ n,
      (∀ h, 0 < h → ¬ Bad (p n) h) ∧
      ∃ a ∈ A (p n), f (p n) (A (p n)) = some a ∧ p (n+1) = p n ++ [a] :=
  Join.online H (LastReplay.last H)

theorem count (H : check 7 t = true)
    (A : List α → Finset α) (size : ∀ p, 5 ≤ (A p).card) (n : ℕ) :
    ∃ S : Finset (List α), 2^n ≤ S.card ∧
      ∀ u ∈ S, u.length = n ∧ (assemble H (LastReplay.last H)).Path A [] u ∧ ∀ h, 0 < h → ¬ Bad u h :=
  Join.count H (LastReplay.last H) A size n

end Steady.Integrated

namespace Steady.Integrated
open Window Start
-- Deleting the middle 7 gives two copies of 0123456.
theorem boundary :
    let p : List ℕ := [0,1,2,3,4,5,6,7]
    let xs := [0,1,2,3,4,5,6]
    First (p ++ xs) p.length 7 7 ∧
    enc p 7 xs ∈ starts (canon (p.reverse.take 8)) 7 ∧
    enc p 7 xs ∉ starts (canon (p.reverse.take 7)) 7 ∧
    (move (canon p.reverse) (.inl 7)).1.length = 9 ∧
    (next 7 ⟨canon p.reverse,[],0,[]⟩ (.inl 7)).1.length = 8 := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Back, PairAt]
end Steady.Integrated
