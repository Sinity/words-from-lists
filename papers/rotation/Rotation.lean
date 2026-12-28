import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Equiv.Perm Finset
noncomputable section
open scoped Classical
namespace Rotation
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}
def reply (a : P (n+1)) : P (n+1) := (finRotate _).symm.trans a
@[simp] lemma front (a : P (n+1)) : reply a 0 = a (Fin.last n) := by
  change a ((finRotate _).symm 0) = _
  rw [← finRotate_last (n := n), Equiv.symm_apply_apply]
@[simp] lemma rest (a : P (n+1)) (i : Fin n) : reply a i.succ = a i.castSucc := by
  exact congrArg a ((finRotate _).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm)

/-- Relative order of the initial window, by inserting the unused final rank. -/
def Starts (w : P (n+2)) (u : P (n+1)) :=
  ∀ i : Fin (n+1), w i.castSucc = (w (Fin.last (n+1))).succAbove (u i)

def cross (u v : P (n+1)) (r : Fin (n+2)) := Starts (decomposeFin'Symm r v) u

lemma ends_eq {u v : P (n+1)} {r} (h : cross u v r) :
    r = (r.succAbove (v (Fin.last n))).succAbove (u 0) := by
  exact h 0

lemma unique {u v : P (n+1)} (hne : u 0 ≠ v (Fin.last n)) {r s}
    (h : cross u v r) (g : cross u v s) : r = s := by
  have pin (x) (hx : cross u v x) :
      x.val = if u 0 < v (Fin.last n) then (u 0).val else (u 0).val+1 := by
    have e := ends_eq hx
    simp only [Fin.succAbove] at e
    split_ifs at e ⊢ <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  exact Fin.ext ((pin r h).trans (pin s g).symm)

lemma shared {u v : P (n+1)} {r} (h : cross u v r) (i j : Fin n) :
    u i.succ < u j.succ ↔ v i.castSucc < v j.castSucc := by
  rw [← (Fin.strictMono_succAbove ((decomposeFin'Symm r v) (Fin.last (n+1)))).lt_iff_lt,
    ← h i.succ, ← h j.succ]
  exact (Fin.strictMono_succAbove r).lt_iff_lt

lemma incompatible (hn : 2 ≤ n) (a : P (n+1)) {r s}
    (h : cross a (reply a) r) (g : cross (reply a) (reply a) s) : False := by
  have shift (i j : Fin n) : a i.succ < a j.succ ↔ a i.castSucc < a j.castSucc := by
    simpa using (shared h i j).trans (shared g i j).symm
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have wrap := shared g z o
  rw [rest, rest, show z.castSucc = 0 from rfl, front,
    show o.castSucc = z.succ from rfl, rest] at wrap
  have aux (i : ℕ) (hi : i < n) :
      a 0 < a (Fin.succ (⟨i,hi⟩ : Fin n)) ↔ a 0 < a z.succ := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have t := shift z ⟨i+1,hi⟩
      change a z.succ < a (Fin.succ (⟨i+1,hi⟩ : Fin n)) ↔
        a 0 < a (Fin.succ (⟨i,by omega⟩ : Fin n)) at t
      have ne := a.injective.ne (Fin.succ_ne_zero z)
      have := t.trans (ih (by omega))
      omega
  have endp : a 0 < a (Fin.last n) ↔ a 0 < a z.succ := by
    rw [show Fin.last n = (⟨n-1,by omega⟩ : Fin n).succ by ext; simp; omega]
    exact aux _ _
  change a 0 < a z.succ ↔ a (Fin.last n) < a 0 at wrap
  have := a.injective.ne (show Fin.last n ≠ 0 by simp; omega)
  omega

lemma spoil (a : P (n+1)) (r : Fin (n+2))
    (hr : r = (a (Fin.last n)).castSucc ∨ r = (a (Fin.last n)).succ) :
    cross (reply a) a r := by
  intro i
  induction i using Fin.cases with
  | zero =>
    change r = (r.succAbove (a (Fin.last n))).succAbove (reply a 0)
    rw [front]
    rcases hr with rfl | rfl <;> simp
  | succ i =>
    change r.succAbove (a i.castSucc) = (r.succAbove (a (Fin.last n))).succAbove (reply a i.succ)
    rw [rest]
    have := a.injective.ne (Fin.castSucc_ne_last i)
    simp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

def bad (a v : P (n+1)) (r : Fin (n+2)) :=
  cross a v r ∨ cross (reply a) v r

lemma atMostOne (hn : 2 ≤ n) (a : P (n+1)) :
    #(univ.filter (bad a (reply a))) ≤ 1 := by
  let l : Fin n := ⟨n-1, by omega⟩
  have last : reply a (Fin.last n) = a l.castSucc := by
    rw [show Fin.last n = l.succ by ext; simp [l]; omega, rest]
  apply card_le_one.mpr
  intro r hr s hs
  rcases (mem_filter.mp hr).2 with h | h <;> rcases (mem_filter.mp hs).2 with g | g
  · exact unique (by rw [last]; apply a.injective.ne; simp [l]; omega) h g
  · exact (incompatible hn a h g).elim
  · exact (incompatible hn a g h).elim
  · exact unique (by rw [last, front]; exact a.injective.ne (Fin.castSucc_ne_last l).symm) h g

lemma atLeastTwo (a : P (n+1)) : 1 < #(univ.filter (bad a a)) := by
  let t := a (Fin.last n)
  exact one_lt_card.mpr ⟨t.castSucc, mem_filter.mpr ⟨mem_univ _, Or.inr (spoil a _ (.inl rfl))⟩,
    t.succ, mem_filter.mpr ⟨mem_univ _, Or.inr (spoil a _ (.inr rfl))⟩, (Fin.castSucc_lt_succ (i := t)).ne⟩

/-- On a permutation of k+m positions, test the first k positions by
deleting the last m ranks one by one. -/
def initial {k : ℕ} (a : P (k+1)) : (m : ℕ) → P (k+m+1) → Prop
  | 0, w => w = a
  | m+1, w => ∃ u : P (k+m+1), Starts w u ∧ initial a m u

/-- Delete the first observation after testing the first window. -/
def win (a v : P (n+1)) : (m : ℕ) → P (n+m+1) → Prop
  | 0, w => w = v
  | m+1, w => ¬(initial a (m+1) w ∨ initial (reply a) (m+1) w) ∧
      win a v m (decomposeFin' w).2

def count (a v : P (n+1)) (m : ℕ) :=
  #(univ.filter (win a v m))

theorem tie (a v : P (n+1)) : count a v 0 = 1 := by
  unfold count
  have he : univ.filter (win a v 0) = {v} := by
    ext w
    constructor
    · intro hw
      exact mem_singleton.mpr (show w = v from (mem_filter.mp hw).2)
    · intro hw
      exact mem_filter.mpr ⟨mem_univ _, show w = v from mem_singleton.mp hw⟩
  rw [he, card_singleton]

@[simp] lemma unpack (r : Fin (n+2)) (v : P (n+1)) :
    decomposeFin' (decomposeFin'Symm r v) = (r,v) :=
  decomposeFin'.apply_symm_apply (r,v)

theorem one_more (a v : P (n+1)) :
    count a v 1 = #(univ.filter fun r => ¬bad a v r) := by
  unfold count
  symm
  apply card_bij (fun r _ => decomposeFin'Symm r v)
  · intro r hr
    simpa [win, initial, bad, cross] using hr
  · intro r _ s _ h
    exact congrArg Prod.fst (decomposeFin'.symm.injective (show
      decomposeFin'.symm (r,v) = decomposeFin'.symm (s,v) from h))
  · intro w hw
    obtain ⟨⟨r,u⟩,rfl⟩ := decomposeFin'.symm.surjective w
    simp [win, initial, decomposeFin'_symm] at hw
    obtain ⟨hu,rfl⟩ := hw
    exact ⟨r, by simpa [bad, cross] using hu, rfl⟩

theorem strict_next (hn : 2 ≤ n) (a : P (n+1)) :
    count a a 1 < count a (reply a) 1 := by
  rw [one_more, one_more]
  have := atLeastTwo a
  have := atMostOne hn a
  have := card_filter_add_card_filter_not (s := univ) (bad a a)
  have := card_filter_add_card_filter_not (s := univ) (bad a (reply a))
  omega

/-- The order on the last k positions, without avoidance. -/
def ends (v : P (n+1)) : (m : ℕ) → P (n+m+1) → Prop
  | 0, w => w = v
  | m+1, w => ends v m (decomposeFin' w).2

lemma ends_of_win (a v : P (n+1)) (m : ℕ) (w : P (n+m+1)) :
    win a v m w → ends v m w := by
  induction m with
  | zero => simp [win, ends]
  | succ m ih =>
    rw [win, ends]
    exact fun h => ih _ h.2

/-- C_j(V) in the paper, extended to disjoint windows. -/
def overlap (a v : P (n+1)) (j : ℕ) :=
  #(univ.filter fun w => (initial a j w ∨ initial (reply a) j w) ∧ ends v j w)

def candidates (a v : P (n+1)) (m : ℕ) :=
  (univ : Finset (P (n+m+2))).filter fun w => win a v m (decomposeFin' w).2

lemma card_candidates (a v : P (n+1)) (m : ℕ) :
    #(candidates a v m) = (n+m+2) * count a v m := by
  unfold count
  suffices hh : #(candidates a v m) = #((univ : Finset (Fin (n+m+2))) ×ˢ (univ.filter (win a v m))) by
    rw [hh, card_product, card_univ, Fintype.card_fin]
  apply card_bij (fun w _ => decomposeFin' w)
  · intro w hw
    simpa [candidates] using hw
  · exact fun _ _ _ _ h => decomposeFin'.injective h
  · intro p hp
    exact ⟨decomposeFin'.symm p, by simpa [candidates] using hp, by simp⟩

lemma step_bounds (a v : P (n+1)) (m : ℕ) :
    count a v (m+1) ≤ (n+m+2) * count a v m ∧
    (n+m+2) * count a v m ≤ count a v (m+1) + overlap a v (m+1) := by
  rw [← card_candidates]
  constructor
  · apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2⟩
  · unfold count overlap
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro w hw
    have H := (mem_filter.mp hw).2
    by_cases h : initial a (m+1) w ∨ initial (reply a) (m+1) w
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, ends_of_win a v m _ H⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h, H⟩)

/-- Integer form of the sum of C_j(B)/(k+j)! for j=2,...,d+1,
scaled by (k+d+1)! . -/
def cost (a : P (n+1)) : ℕ → ℕ
  | 0 => 0
  | d+1 => (n+(d+1)+2) * cost a d + overlap a (reply a) (d+1+1)

def credit (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => (n+(d+1)+2) * credit n d

theorem finite_bound (hn : 2 ≤ n) (a : P (n+1)) (d : ℕ) :
    count a a (d+1) + credit n d ≤ count a (reply a) (d+1) + cost a d := by
  induction d with
  | zero => simpa [credit, cost] using Nat.succ_le_of_lt (strict_next hn a)
  | succ d ih =>
    rw [credit, cost]
    have h := Nat.mul_le_mul_left (n+(d+1)+2) ih
    rw [Nat.mul_add, Nat.mul_add] at h
    have ha := (step_bounds a a (d+1)).1
    have hb := (step_bounds a (reply a) (d+1)).2
    omega

theorem strict_of_overlaps (hn : 2 ≤ n) (a : P (n+1)) (d : ℕ)
    (h : cost a d < credit n d) :
    count a a (d+1) < count a (reply a) (d+1) := by
  have := finite_bound hn a d
  omega

/-- Uniform orders. The denominator is positive as soon as the counts differ. -/
theorem conditional_advantage (a : P (n+1)) (m : ℕ)
    (h : count a a m < count a (reply a) m) :
    (1:ℚ)/2 < (count a (reply a) m : ℚ) / (count a a m + (count a (reply a) m : ℚ)) := by
  have lt : (count a a m : ℚ) < count a (reply a) m := by exact_mod_cast h
  have nn : (0:ℚ) ≤ count a a m := Nat.cast_nonneg _
  rw [lt_div_iff₀ (by linarith : 0 < (count a a m : ℚ) + count a (reply a) m)]
  linarith

end Rotation

namespace Rotation
variable {n : ℕ}

/-- The two increases of rank under insertion are ordered. -/
lemma increments {k : ℕ} (p : Fin (k+1)) (x y : Fin k) (h : x < y) :
    x.val ≤ (p.succAbove x).val ∧
    (p.succAbove x).val + y.val ≤ (p.succAbove y).val + x.val ∧
    (p.succAbove y).val ≤ y.val+1 := by
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

def pairs : Finset (ℕ × ℕ) := ((range 3) ×ˢ (range 3)).filter fun p => p.1 ≤ p.2
lemma card_pairs : #pairs = 6 := by decide

lemma pair_bound (u v : P (n+1)) (i j : Fin (n+1)) (h : u i < u j)
    (hij : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) :
    #(univ.filter fun w => initial u 2 w ∧ ends v 2 w) ≤ 6 := by
  let code (w : P (n+3)) := ((w i.castSucc.castSucc).val - (u i).val,
    (w j.castSucc.castSucc).val - (u j).val)
  have aux (w : P (n+3)) (hw : initial u 2 w) :
      code w ∈ pairs ∧ (u i).val ≤ (w i.castSucc.castSucc).val ∧
      (u j).val ≤ (w j.castSucc.castSucc).val := by
    obtain ⟨b,hb,c,hc,he⟩ := hw
    change c = u at he
    subst c
    have t := increments (b (Fin.last _)) (u i) (u j) h
    rw [← hc i, ← hc j] at t
    have h' : b i.castSucc < b j.castSucc := by
      rw [hc i, hc j]
      exact Fin.strictMono_succAbove _ h
    have t' := increments (w (Fin.last _)) (b i.castSucc) (b j.castSucc) h'
    rw [← hb i.castSucc, ← hb j.castSucc] at t'
    simp only [code, pairs, mem_filter, mem_product, mem_range]
    omega
  rw [← card_pairs]
  apply card_le_card_of_injOn code
  · intro w hw
    exact (aux w (mem_filter.mp hw).2.1).1
  · intro w hw z hz e
    have hw' := (mem_filter.mp hw).2
    have hz' := (mem_filter.mp hz).2
    have a := (aux w hw'.1).2
    have b := (aux z hz'.1).2
    simp only [code, Prod.mk.injEq] at e
    have hi : w i.castSucc.castSucc = z i.castSucc.castSucc := by omega
    have hj : w j.castSucc.castSucc = z j.castSucc.castSucc := by omega
    have both (x : Fin (n+3)) (hx : x.val ≤ 1) : w x = z x := by
      have : x = i.castSucc.castSucc ∨ x = j.castSucc.castSucc := by
        simp only [Fin.ext_iff, Fin.val_castSucc]; omega
      rcases this with rfl | rfl <;> assumption
    have h0 := both 0 (by simp)
    have h1 := both (Fin.succ 0) (by simp)
    have ew := hw'.2
    have ez := hz'.2
    obtain ⟨⟨r,t⟩,rfl⟩ := decomposeFin'.symm.surjective w
    obtain ⟨⟨s,q⟩,rfl⟩ := decomposeFin'.symm.surjective z
    obtain ⟨⟨x,f⟩,rfl⟩ := decomposeFin'.symm.surjective t
    obtain ⟨⟨y,g⟩,rfl⟩ := decomposeFin'.symm.surjective q
    simp only [decomposeFin'_symm, ends, unpack, decomposeFin'Symm_zero,
      decomposeFin'Symm_succ] at ew ez h0 h1
    subst s
    have xy := (Fin.strictMono_succAbove r).injective h1
    subst y
    rw [ew, ez]

lemma two_overlap (hn : 2 ≤ n) (a v : P (n+1)) : overlap a v 2 ≤ 12 := by
  have bound (u : P (n+1)) :
      #(univ.filter fun w => initial u 2 w ∧ ends v 2 w) ≤ 6 := by
    let j : Fin (n+1) := ⟨1,by omega⟩
    rcases lt_or_gt_of_ne (u.injective.ne (show 0 ≠ j by simp [j])) with h | h
    · exact pair_bound u v 0 j h (.inl ⟨rfl,rfl⟩)
    · exact pair_bound u v j 0 h (.inr ⟨rfl,rfl⟩)
  refine le_trans (card_le_card ?_) (le_trans (card_union_le _ _) (Nat.add_le_add (bound a) (bound (reply a))))
  intro w hw
  simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
  exact or_and_right.mp hw

theorem strict_second (hn : 10 ≤ n) (a : P (n+1)) :
    count a a 2 < count a (reply a) 2 := by
  apply strict_of_overlaps (by omega) a 1
  simp only [cost, credit, mul_zero, zero_add, mul_one]
  exact lt_of_le_of_lt (two_overlap (by omega) a (reply a))
    (show 12 < n + (0+1) + 2 by omega)

end Rotation
