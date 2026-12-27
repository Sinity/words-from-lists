module

public import Deletions.Witness
public import Deletions.Exchange
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Order.Module.Rat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A rule that survives `k` deletions

`online13` is the main theorem: with offers of `k+t+13` letters one rule keeps `t` letters.
The proof prices unfinished pairs of rows. `row` has the eleven rational inequalities behind the
prices, `V_step` bounds the prices of all children of a word, `detected` shows that a word whose
prefixes all have price below 1 has no square after `k` deletions.
-/
namespace First
open Witness WordBasics Finset
open scoped Classical
noncomputable section
variable {α : Type} {w : List α} {k r i : ℕ} {a b : ℕ → ℕ}

lemma endpoint (h : Hit w k r a b) (mn : Least w k r)
    (ex : Exchange.minimal w k r a b) (hf : Filtered w k)
    (hi : i < r) {q u : ℕ} (lo : b i < q) (up : q < b (i+1))
    (eq : w[a i+1+u]? = w[q]?) :
    i+2 ≤ r ∧ a (i+2) < a i+1+u := by
  have br := h.right.dist (i:=i+1) (j:=r) hi le_rfl
  have stop := h.stop
  have ir : i+2 ≤ r := by
    by_contra! e
    have j : r = i+1 := by omega
    subst r
    have z := (h.trim mn (i:=1) (by omega) (by omega)).2
    simp at z
    have := h.span
    omega
  refine ⟨ir,?_⟩
  by_contra! le
  rcases le.eq_or_lt with same | lt
  · rw [same] at eq
    have d := h.right.dist (i:=i+2) (j:=r) ir le_rfl
    have e := h.right (i+1) (by omega)
    change b (i+1) < b (i+2) at e
    have f := h.right.dist (i:=0) (j:=i) (by omega) (by omega)
    have g := h.left.dist (i:=0) (j:=r) (by omega) le_rfl
    have := h.span
    have := h.seam
    exact hf q (b (i+2)) (by omega) (by omega) (by omega)
      (eq.symm.trans (h.same _ ir))
  · exact Exchange.exclude ex hi (by omega) (fun _ => lt) (by omega) lo up eq

-- Extract full growth directly from any nonnegative surcharge.
theorem extend_price {L m : ℕ} {B V T extra f : ℚ}
    (l : 0 < L) (ml : L ≤ m) (v : 0 ≤ V) (e : 0 ≤ extra)
    (fee : 0 ≤ f) (room : B+f ≤ L) (row : L*T+extra ≤ B*V) :
    T ≤ V ∧ m*T+extra ≤ (m-f)*V := by
  have lp : (0:ℚ) < L := by exact_mod_cast l
  have lm : (L:ℚ) ≤ m := by exact_mod_cast ml
  have tv : T ≤ V := by
    apply le_of_mul_le_mul_left _ lp
    exact (le_add_of_nonneg_right e).trans
      (row.trans (mul_le_mul_of_nonneg_right (by linarith) v))
  exact ⟨tv,by nlinarith [mul_le_mul_of_nonneg_right (show B ≤ L-f by linarith) v,
    mul_le_mul_of_nonneg_left tv (sub_nonneg.mpr lm)]⟩

inductive Mode
  | J | E | D | F1 | F2 | F3 | F4 | F5 | G1 | G2 | G3
  deriving DecidableEq
open Mode

def width : Mode → ℕ
  | J | F1 | G1 => 1
  | E | F2 | G2 => 2
  | D | F3 | G3 => 3
  | F4 => 4
  | F5 => 5

def nextM : Mode → ℕ → Mode
  | J, _ => E
  | E, 0 => D
  | E, _ => E
  | D, 0 => F4
  | D, 1 => D
  | D, _ => E
  | G1, _ => F1
  | G2, 0 => F2
  | G2, _ => F1
  | G3, 0 => F3
  | G3, 1 => F2
  | G3, _ => F1
  | _, _ => F5

def H : Mode → ℚ
  | J | G1 => 303/1000
  | E | F1 => 556/1000
  | D => 720/1000
  | F2 => 775/1000
  | F3 => 880/1000
  | F4 => 928/1000
  | F5 => 1
  | G2 => 541/1000
  | G3 => 705/1000

abbrev p : ℚ := 9/5
abbrev fee : ℚ := 303/800
def R (f : Mode → ℚ) : ℕ → ℚ
  | 2 => f G1
  | 3 => f G2
  | 4 => f G3
  | _ => 0

def factor (j : ℕ) := p^2 * (1/p)^j
def gain (h : Mode) (j : ℕ) :=
  max 0 (factor j * H (nextM h j) + (1/p)*R H j - (1/p)*H h)
def tail (h : Mode) := if h = F5 then factor 5 / (1-1/p) else 0

lemma row (h : Mode) :
    13*((1/p)*H h) + ((∑ j ∈ range (width h), gain h j) + tail h) ≤
      631/50 * H h := by
  cases h <;> norm_num [Finset.sum_range_succ,width,gain,H,factor,nextM,R,tail,p,max_def]

lemma Hpos (h : Mode) : 0 ≤ H h := by cases h <;> norm_num [H]
lemma terminal (h : Mode) (j : ℕ) : 1 ≤ p*H (nextM h j) := by
  cases h <;> rcases j with _|_|j <;> norm_num [p,H,nextM]


-- A positive combination of states, tested against an arbitrary payoff.
abbrev Pay := ℕ → Mode → ℚ
abbrev Mix := Pay →ₗ[ℚ] ℚ
def atom (a : ℕ) (h : Mode) : Mix := ⟨⟨fun f => f a h,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def reset (a : ℕ) : ℕ → Mix
  | 2 => atom a G1
  | 3 => atom a G2
  | 4 => atom a G3
  | _ => 0
@[simp] lemma atom_apply (f : Pay) (a : ℕ) (h : Mode) : atom a h f = f a h := rfl
lemma reset_apply (f : Pay) (a j : ℕ) : reset a j f = R (f a) j := by
  rcases j with _|_|_|_|_|j <;> rfl
def price : Pay := fun _ => H

def isMatch (w : List α) (x : α) (a j : ℕ) := w[a+1+j]? = some x
def pick (w : List α) (k : ℕ) (x : α) (a : ℕ) (h : Mode) : Option ℕ :=
  if e : ∃ j, j < width h ∧ j ≤ k ∧ isMatch w x a j then some (Nat.find e) else none

lemma picked {x : α} {c j : ℕ} {h : Mode} (e : pick w k x c h = some j) :
    j < width h ∧ j ≤ k ∧ isMatch w x c j := by
  unfold pick at e
  split at e
  · rename_i ex
    cases e
    exact Nat.find_spec ex
  · contradiction

lemma unique_pick {x : α} {c j : ℕ} {h : Mode} (hf : Filtered w k)
    (hj : j < width h) (jk : j ≤ k) (hm : isMatch w x c j) :
    pick w k x c h = some j := by
  have ex : ∃ u, u < width h ∧ u ≤ k ∧ isMatch w x c u := ⟨j,hj,jk,hm⟩
  rw [pick,dite_eq_left ex]
  congr 1
  have le := Nat.find_min' ex (show j < width h ∧ j ≤ k ∧ isMatch w x c j from ⟨hj,jk,hm⟩)
  by_contra ne
  have len : c+1+j < w.length := by
    by_contra! no
    simp [isMatch,List.getElem?_eq_none no] at hm
  exact hf (c+1+Nat.find ex) (c+1+j) (by omega) len (by omega)
    ((Nat.find_spec ex).2.2.trans hm.symm)

def near (w : List α) (k : ℕ) (x : α) (c : ℕ) (h : Mode) : Mix :=
  match pick w k x c h with
  | none => (1/p) • atom c h
  | some j => factor j • atom (c+1+j) (nextM h j) + (1/p) • reset c j

def far (w : List α) (k : ℕ) (x : α) (c : ℕ) (h : Mode) : Mix :=
  if h = F5 then ∑ d ∈ range (k+1),
    if isMatch w x c (5+d) then factor (5+d) • atom (c+1+(5+d)) F5 else 0
  else 0

def step (w : List α) (k : ℕ) (x : α) : Pay →ₗ[ℚ] Pay :=
  LinearMap.pi fun c => LinearMap.pi fun h => near w k x c h + far w k x c h

def launch (w : List α) (k : ℕ) (x : α) : Mix :=
  ∑ d ∈ range (w.length-(k+1)), if w[w.length-(k+2+d)]? = some x then
    (1/p)^(d+1) • atom (w.length-(k+2+d)) J else 0

def revRun (k : ℕ) : List α → Mix
  | [] => 0
  | x::l => (revRun k l).comp (step l.reverse k x) + launch l.reverse k x

def run (w : List α) (k : ℕ) := revRun k w.reverse
lemma snoc (w : List α) (k : ℕ) (x : α) (f : Pay) :
    run (w++[x]) k f = run w k (step w k x f) + launch w k x f := by
  simp [run,revRun]

lemma fp (j : ℕ) : 0 ≤ factor j := by unfold factor p; positivity
lemma rp (f : Pay) (hf : 0 ≤ f) (c j : ℕ) : 0 ≤ reset c j f := by
  rw [reset_apply]
  rcases j with _|_|_|_|_|j <;> first | exact le_rfl | exact hf c _
lemma near_nn (w : List α) (k : ℕ) (x : α) (c : ℕ) (h : Mode) (f : Pay) (hf : 0 ≤ f) :
    0 ≤ near w k x c h f := by
  unfold near
  split
  · exact mul_nonneg (by norm_num [p]) (hf c h)
  · exact add_nonneg (mul_nonneg (fp _) (hf _ _)) (mul_nonneg (by norm_num [p]) (rp f hf _ _))
lemma far_nn (w : List α) (k : ℕ) (x : α) (c : ℕ) (h : Mode) (f : Pay) (hf : 0 ≤ f) :
    0 ≤ far w k x c h f := by
  unfold far
  split
  · rw [LinearMap.sum_apply]
    apply sum_nonneg
    intro d _
    split
    · exact mul_nonneg (fp _) (hf _ _)
    · exact le_rfl
  · exact le_rfl
lemma step_nn (w : List α) (k : ℕ) (x : α) (f : Pay) (hf : 0 ≤ f) :
    0 ≤ step w k x f := fun c h => add_nonneg (near_nn w k x c h f hf) (far_nn w k x c h f hf)
lemma launch_nn (w : List α) (k : ℕ) (x : α) (f : Pay) (hf : 0 ≤ f) :
    0 ≤ launch w k x f := by
  rw [launch,LinearMap.sum_apply]
  apply sum_nonneg
  intro d _
  split
  · exact mul_nonneg (by unfold p; positivity) (hf _ _)
  · exact le_rfl
lemma run_nn (w : List α) (k : ℕ) (f : Pay) (hf : 0 ≤ f) : 0 ≤ run w k f := by
  induction w using List.reverseRecOn generalizing f with
  | nil => exact le_rfl
  | append_singleton w x ih =>
    rw [snoc]
    exact add_nonneg (ih _ (step_nn w k x f hf)) (launch_nn w k x f hf)

lemma one_letter (S : Finset α) (o : Option α) (z : ℚ) (hz : 0 ≤ z) :
    (∑ x ∈ S, if o = some x then z else 0) ≤ z := by
  cases o with
  | none => simpa using hz
  | some y =>
    by_cases h : y ∈ S <;> simp [h,hz]

lemma geo (n : ℕ) (z : ℚ) (hz : 0 ≤ z) :
    ∑ d ∈ range n, z * (1/p)^d ≤ z / (1-1/p) := by
  have t : (∑ d ∈ range n, z * (1/p)^d) + z / (1-1/p) * (1/p)^n =
      z / (1-1/p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      refine Eq.trans ?_ ih
      unfold p
      ring
  exact (le_add_of_nonneg_right (show 0 ≤ z / (1-1/p) * (1/p)^n by unfold p; positivity)).trans t.le
lemma ifmix (e : Prop) [Decidable e] (m : Mix) (f : Pay) :
    (if e then m else 0) f = if e then m f else 0 := by split <;> rfl

lemma launch_bound (w : List α) (k : ℕ) (S : Finset α) :
    ∑ x ∈ S, launch w k x price ≤ fee := by
  simp only [launch,LinearMap.sum_apply,ifmix,
    LinearMap.smul_apply,smul_eq_mul,atom_apply,price]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun d _ => one_letter S (w[w.length-(k+2+d)]?) ((1/p)^(d+1)*H J) (mul_nonneg
    (by unfold p; positivity) (Hpos J))) ?_
  convert geo (w.length-(k+1)) (H J * (1/p)) (by norm_num [H,p]) using 1
  · apply sum_congr rfl
    intro d _
    rw [pow_succ]
    ring
  · norm_num [H,p,fee]

lemma far_bound (w : List α) (k c : ℕ) (h : Mode) (S : Finset α) :
    ∑ x ∈ S, far w k x c h price ≤ tail h := by
  by_cases e : h = F5
  · subst h
    simp only [far,ite_true,LinearMap.sum_apply,ifmix,
      LinearMap.smul_apply,smul_eq_mul,atom_apply,price,H,mul_one,tail]
    unfold isMatch
    rw [sum_comm]
    refine le_trans (b := ∑ d ∈ range (k+1), factor (5+d)) ?_ ?_
    · apply sum_le_sum
      intro d _
      refine le_trans ?_ (one_letter S (w[c+1+(5+d)]?) (factor (5+d)) (fp (5+d)))
      apply sum_le_sum
      intro x _
      by_cases e : w[c+1+(5+d)]? = some x <;> simp [e]
    convert geo (k+1) (factor 5) (fp _) using 1
    apply sum_congr rfl
    intro d _
    simp [factor,pow_add,mul_assoc]
  · simp [far,tail,e]

lemma near_bound (w : List α) (k c : ℕ) (h : Mode) (S : Finset α) :
    ∑ x ∈ S, near w k x c h price ≤
    S.card*((1/p)*H h) + ∑ j ∈ range (width h), gain h j := by
  have lower (x : α) (j : ℕ) : 0 ≤
      if w[c+1+j]? = some x then gain h j else 0 := by
    split <;> first | exact le_max_left _ _ | exact le_rfl
  have pt (x : α) : near w k x c h price ≤ (1/p)*H h +
      ∑ j ∈ range (width h), if w[c+1+j]? = some x then gain h j else 0 := by
    unfold near
    cases e : pick w k x c h with
    | none => exact le_add_of_nonneg_right (sum_nonneg fun j _ => lower x j)
    | some j =>
      obtain ⟨hj,_,eq⟩ := picked e
      refine le_trans ?_ (add_le_add_right
        (single_le_sum (fun j _ => lower x j) (mem_range.mpr hj)) _)
      unfold isMatch at eq
      rw [ite_eq_left eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        smul_eq_mul,smul_eq_mul,atom_apply,reset_apply,price]
      exact sub_le_iff_le_add'.mp (le_max_right _ _)
  refine (sum_le_sum (fun x _ => pt x)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  exact add_le_add_right (sum_le_sum fun j _ => one_letter S _ _ (le_max_left _ _)) _

lemma step_bound (w : List α) (k : ℕ) (S : Finset α) (sz : 13 ≤ S.card) :
    ∑ x ∈ S, step w k x price ≤ ((S.card:ℚ)-fee) • price := by
  intro c h
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply]
  change ∑ x ∈ S, (near w k x c h price + far w k x c h price) ≤ (S.card-fee)*H h
  rw [sum_add_distrib]
  have z : 0 ≤ tail h := by unfold tail; split <;> norm_num [factor,p]
  refine (add_le_add (near_bound w k c h S) (far_bound w k c h S)).trans ?_
  rw [add_assoc]
  exact (extend_price (L:=13) (B:=631/50) (by decide) sz (Hpos h)
    (add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) z)
    (by norm_num [fee]) (by norm_num [fee]) (by simpa [gain] using row h)).2

def V (w : List α) (k : ℕ) := run w k price
lemma V_nn : 0 ≤ V w k := run_nn w k price (fun _ => Hpos)

lemma V_step (w : List α) (k : ℕ) (S : Finset α) (sz : 13 ≤ S.card) :
    ∑ x ∈ S, V (w++[x]) k ≤ (S.card-fee)*V w k + fee := by
  simp only [V,snoc,sum_add_distrib,← map_sum]
  refine add_le_add ?_ (launch_bound w k S)
  have nn := run_nn w k _ (sub_nonneg.mpr (step_bound w k S sz))
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at nn


-- Credit only occurs in the proof. A G state remembers a bound for two gaps.
def Fit (h : Mode) (x j l : ℕ) : Prop :=
  match h with
  | J => x = 0
  | E => x ≤ 1
  | D => x ≤ 2
  | F5 => True
  | G1 | G2 | G3 => j+l < width h
  | _ => j < width h

lemma permit {h : Mode} {x j l : ℕ} (ok : Fit h x j l) (pay : j ≤ x) :
    j < width h ∨ h = F5 := by
  cases h <;> simp [Fit,width] at * <;> omega

lemma after_force {h : Mode} {x j l n : ℕ} (ok : Fit h x j l) (pay : j ≤ x)
    (future : l ≤ x+1-j) : Fit (nextM h j) (x+1-j) l n := by
  cases h <;> rcases j with _|_|j <;> simp [Fit,width,nextM] at * <;> omega

def At (w : List α) (k q c : ℕ) (h : Mode) (z : ℤ) :=
  ∀ f : Pay, 0 ≤ f → p^z * f c h ≤ run (w.take q) k f

lemma take_step {q : ℕ} (hq : q < w.length) :
    w.take (q+1) = w.take q ++ [w[q]] := by
  exact List.take_succ_eq_append_getElem hq

lemma At.push {q c d : ℕ} {h g : Mode} {z y : ℤ}
    (atq : At w k q c h z) (hq : q < w.length)
    (low : ∀ f : Pay, 0 ≤ f → p^y * f d g ≤ step (w.take q) k w[q] f c h) :
    At w k (q+1) d g (z+y) := by
  intro f hf
  rw [take_step hq,snoc,zpow_add₀ (by norm_num [p] : p ≠ 0),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (low f hf) (by unfold p; positivity)).trans
    ((atq _ (step_nn _ _ _ _ hf)).trans (le_add_of_nonneg_right (launch_nn _ _ _ _ hf)))

lemma start {q c : ℕ} (hq : q < w.length) (hc : c+k+2 ≤ q)
    (same : w[c]? = w[q]?) : At w k (q+1) c J ((c:ℤ)+k+1-q) := by
  intro f hf
  rw [take_step hq,snoc]
  refine le_trans ?_ (le_add_of_nonneg_left (run_nn _ _ _ (step_nn _ _ _ _ hf)))
  rw [launch,LinearMap.sum_apply,List.length_take,min_eq_left hq.le]
  let d := q-(c+k+2)
  have dn : d < q-(k+1) := by unfold d; omega
  have e : q-(k+2+d) = c := by unfold d; omega
  have u : (w.take q)[c]? = some w[q] := by
    rw [List.getElem?_take_of_lt (by omega),same,List.getElem?_eq_getElem hq]
  refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr dn))
  · rw [e,ite_eq_left u,LinearMap.smul_apply,smul_eq_mul,atom_apply,
      show (c:ℤ)+k+1-q = -((d+1:ℕ):ℤ) by unfold d; omega,zpow_neg,zpow_natCast,
      one_div,inv_pow]
  · intro j _
    rw [ifmix]
    split
    · exact mul_nonneg (by unfold p; positivity) (hf _ _)
    · exact le_rfl

lemma factor_eq (j : ℕ) : p^(2-(j:ℤ)) = factor j := by
  rw [zpow_sub₀ (by norm_num [p] : p ≠ 0),zpow_natCast,factor,one_div,inv_pow,div_eq_mul_inv]
  rfl

lemma force {c q j : ℕ} {h : Mode} {z : ℤ} (atq : At w k q c h z)
    (hq : q < w.length) (hf : Filtered w k) (hc : c+1+j < q)
    (eq : w[c+1+j]? = w[q]?) (jk : j ≤ k) (perm : j < width h ∨ h = F5) :
    At w k (q+1) (c+1+j) (nextM h j) (z+(2-(j:ℤ))) := by
  have hm : isMatch (w.take q) w[q] c j := by
    rw [isMatch,List.getElem?_take_of_lt hc,eq,List.getElem?_eq_getElem hq]
  apply atq.push hq
  intro f nn
  rw [factor_eq]
  change _ ≤ near (w.take q) k w[q] c h f + far (w.take q) k w[q] c h f
  by_cases small : j < width h
  · have ft : Filtered (w.take q) k := by
      intro i l il len gap
      simp only [List.length_take] at len
      rw [List.getElem?_take_of_lt (by omega),List.getElem?_take_of_lt (by omega)]
      exact hf i l il (by omega) gap
    refine le_trans ?_ (le_add_of_nonneg_right (far_nn _ _ _ _ _ _ nn))
    rw [near,unique_pick ft small jk hm]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [p]) (rp f nn _ _))
  · obtain rfl := perm.resolve_left small
    change ¬j < 5 at small
    refine le_trans ?_ (le_add_of_nonneg_left (near_nn _ _ _ _ _ _ nn))
    rw [far,ite_eq_left rfl,LinearMap.sum_apply]
    refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr (show j-5 < k+1 by omega)))
    · rw [show 5+(j-5) = j by omega,ite_eq_left hm]
      exact le_rfl
    · intro d _
      split
      · exact mul_nonneg (fp _) (nn _ _)
      · exact le_rfl

lemma wild {c q x j l : ℕ} {h : Mode} {z : ℤ} (atq : At w k q c h z)
    (hq : q < w.length) (ok : Fit h x j l)
    (guard : ∀ u, isMatch (w.take q) w[q] c u → j+l+1 < u) :
    ∃ g, At w k (q+1) c g (z+(-1)) ∧ Fit g x j l := by
  cases e : pick (w.take q) k w[q] c h with
  | none =>
    refine ⟨h,atq.push hq ?_,ok⟩
    intro f nn
    change _ ≤ near (w.take q) k w[q] c h f + far (w.take q) k w[q] c h f
    refine le_trans ?_ (le_add_of_nonneg_right (far_nn _ _ _ _ _ _ nn))
    rw [near,e,zpow_neg_one]
    simp
  | some u =>
    obtain ⟨hu,_,hm⟩ := picked e
    have low := guard u hm
    have high : u < 5 := hu.trans_le (by cases h <;> decide)
    have lu : 2 ≤ u := by omega
    have ex : ∃ g, reset c u = atom c g ∧ Fit g x j l := by
      interval_cases u
      · exact ⟨G1,rfl,by simp [Fit,width]; omega⟩
      · exact ⟨G2,rfl,by simp [Fit,width]; omega⟩
      · exact ⟨G3,rfl,by simp [Fit,width]; omega⟩
    obtain ⟨g,eg,fit⟩ := ex
    refine ⟨g,atq.push hq ?_,fit⟩
    intro f nn
    change _ ≤ near (w.take q) k w[q] c h f + far (w.take q) k w[q] c h f
    refine le_trans ?_ (le_add_of_nonneg_right (far_nn _ _ _ _ _ _ nn))
    rw [near,e,zpow_neg_one]
    simp only [LinearMap.add_apply,eg,LinearMap.smul_apply,smul_eq_mul,atom_apply,one_div]
    exact le_add_of_nonneg_left (mul_nonneg (fp _) (nn _ _))

def gap (a : ℕ → ℕ) (r i : ℕ) := if i < r then a (i+1)-a i-1 else 0
def credit (a : ℕ → ℕ) (i : ℕ) := a 0+2*i-a i
def expAt (a : ℕ → ℕ) (k i q : ℕ) : ℤ :=
  2*(a 0:ℤ)+k+1+4*i-a i-q

-- At target i the exponent is credit minus remaining counter. Between
-- targets each intervening letter increments the counter. No stopping
-- convention or intended final length is needed in the linear operator.
def counter (a b : ℕ → ℕ) (k i : ℕ) : ℤ :=
  (b i:ℤ)-a 0-k-1-2*i

theorem first_passage (h : Hit w k r a b) (mn : Least w k r) (hf : Filtered w k) :
    counter a b k r = 0 ∧ (∀ j < r, 0 < counter a b k j) ∧
    ∀ j ≤ r, expAt a k j (b j) = (credit a j:ℤ) - counter a b k j := by
  have tight := (h.shape mn (h.pos hf)).1
  refine ⟨by unfold counter; omega,?_,?_⟩
  · intro j jr
    have low := (h.trim mn (i:=r-j) (by omega) (by omega)).2
    rw [show r-(r-j) = j by omega] at low
    unfold counter
    omega
  · intro j jr
    have le : a j ≤ a 0+2*j := by
      by_cases e : j = 0
      · simp [e]
      have := (h.trim mn (by omega : 0 < j) jr).1
      omega
    unfold expAt credit counter
    omega


lemma balance (h : Hit w k r a b) (mn : Least w k r) (_hi : i ≤ r) :
    gap a r i ≤ credit a i := by
  unfold gap credit
  split
  · rename_i ir
    have := (h.trim mn (i:=i+1) (by omega) ir).1
    have := h.span
    omega
  · omega

lemma skip (h : Hit w k r a b) (mn : Least w k r) (ex : Exchange.minimal w k r a b)
    (hf : Filtered w k) (hi : i < r)
    (init : ∃ g, At w k (b i+1) (a i) g (expAt a k i (b i)) ∧
      Fit g (credit a i) (gap a r i) (gap a r (i+1))) :
    ∀ q, b i < q → q ≤ b (i+1) →
    ∃ g, At w k q (a i) g (expAt a k i (q-1)) ∧
      Fit g (credit a i) (gap a r i) (gap a r (i+1)) := by
  intro q lo up
  induction q,lo using Nat.le_induction with
  | base => simpa using init
  | succ q lo ih =>
    obtain ⟨g,atq,fit⟩ := ih (by omega)
    have br := h.right.dist (i:=i+1) (j:=r) hi le_rfl
    have stop := h.stop
    have hq : q < w.length := by omega
    obtain ⟨g',at',fit'⟩ := wild atq hq fit (by
      intro u hm
      unfold isMatch at hm
      have valid : a i+1+u < q := by
        by_contra! no
        rw [List.getElem?_eq_none (by simp; omega)] at hm
        contradiction
      rw [List.getElem?_take_of_lt valid,← List.getElem?_eq_getElem hq] at hm
      obtain ⟨ir,e⟩ := endpoint h mn ex hf hi lo up hm
      have aa := h.left i hi
      have ab := h.left (i+1) (by omega)
      change a (i+1) < a (i+2) at ab
      rw [gap,ite_eq_left hi,gap,ite_eq_left (show i+1 < r by omega)]
      change a (i+1) - a i - 1 + (a (i+2) - a (i+1) - 1) + 1 < u
      omega)
    refine ⟨g',?_,fit'⟩
    convert at' using 1
    unfold expAt
    omega

lemma trace (h : Hit w k r a b) (mn : Least w k r) (ex : Exchange.minimal w k r a b)
    (hf : Filtered w k) (hi : i ≤ r) :
    ∃ g, At w k (b i+1) (a i) g (expAt a k i (b i)) ∧
      Fit g (credit a i) (gap a r i) (gap a r (i+1)) ∧
      (0 < i → 1 ≤ p*H g) := by
  have stop := h.stop
  have seam := h.seam
  have span := h.span
  induction i with
  | zero =>
    have br := h.right.dist (i:=0) (j:=r) (by omega) le_rfl
    have ar := h.left.dist (i:=0) (j:=r) (by omega) le_rfl
    have hc : a 0+k+2 ≤ b 0 := by
      by_contra! no
      exact hf _ _ (by omega : a 0 < b 0) (by omega) (by omega) (h.same _ hi)
    refine ⟨J,?_,by simp [Fit,credit],by omega⟩
    convert start (by omega : b 0 < w.length) hc (h.same _ hi) using 1
    unfold expAt
    omega
  | succ i ih =>
    obtain ⟨g,t,ok,_⟩ := ih (by omega)
    obtain ⟨g',atq,fit⟩ := skip h mn ex hf hi ⟨g,t,ok⟩ _ (h.right i hi) le_rfl
    have br := h.right.dist (i:=0) (j:=r) (by omega) le_rfl
    have ar := h.left.dist (i:=0) (j:=i) (by omega) (by omega)
    have ar' := h.left.dist (i:=i+1) (j:=r) hi le_rfl
    have br' := h.right.dist (i:=i+1) (j:=r) hi le_rfl
    have bs := h.right.dist (i:=0) (j:=i+1) (by omega) hi
    have al := h.left i hi
    have eq : a i+1+gap a r i = a (i+1) := by rw [gap,ite_eq_left (show i < r from hi)]; omega
    have jk : gap a r i ≤ k := by omega
    have pay := balance h mn (show i ≤ r by omega)
    have bal : credit a (i+1) = credit a i + 1 - gap a r i := by
      have front := (h.trim mn (i:=i+1) (by omega) hi).1
      unfold credit at *
      omega
    have nxt := balance h mn hi
    rw [bal] at nxt
    refine ⟨nextM g' (gap a r i),?_,by rw [bal]; exact after_force fit pay nxt,
      fun _ => terminal _ _⟩
    have u := force atq (by omega) hf (by omega : a i+1+gap a r i < b (i+1))
      (by rw [eq]; exact h.same _ hi) jk (permit fit pay)
    rw [eq] at u
    convert u using 1
    unfold expAt
    omega

theorem detected (bad : Bad w k) (hf : Filtered w k) :
    ∃ q ≤ w.length, 1 ≤ V (w.take q) k := by
  obtain ⟨r,c,d,h,mn⟩ := minimum bad
  obtain ⟨a,b,ex⟩ := Exchange.select (w:=w) (k:=k) (r:=r) (a:=c) (b:=d)
    ⟨h.left,h.right,h.seam,h.stop,h.same,h.span⟩
  obtain ⟨ha,hb,seam,stop,same,span⟩ := ex.1
  have t : Hit w k r a b := ⟨ha,hb,seam,stop,same,span⟩
  have hr := t.pos hf
  obtain ⟨g,atq,_,paid⟩ := trace t mn ex hf le_rfl
  have tight := (t.shape mn hr).1
  have frontlt := (t.trim mn hr le_rfl).1
  have ge : (1:ℤ) ≤ expAt a k r (b r) := by unfold expAt; omega
  refine ⟨b r+1,stop,(paid hr).trans (le_trans ?_ (atq price (fun _ => Hpos)))⟩
  exact mul_le_mul_of_nonneg_right
    (by simpa using zpow_le_zpow_right₀ (by norm_num [p] : 1 ≤ p) ge) (Hpos g)

open List
def Safe (w : List α) (k : ℕ) := Filtered w k ∧ ∀ t ≤ w.length, V (w.take t) k < 1

lemma Safe.good (h : Safe w k) : ¬Bad w k := by
  intro bad
  obtain ⟨t,ht,u⟩ := detected bad h.1
  exact not_lt.mpr u (h.2 t ht)

lemma Safe.small (h : Safe w k) : V w k < 1 := by simpa using h.2 w.length le_rfl

lemma initial : Safe ([] : List α) k := by
  simp [Safe,Filtered,V,run,revRun]

def banned (w : List α) (k : ℕ) := (w.drop (w.length-(k+1))).toFinset

lemma advance (h : Safe w k) {x : α} (fresh : x ∉ banned w k)
    (small : V (w ++ [x]) k < 1) : Safe (w ++ [x]) k := by
  constructor
  · intro i j ij jl gap
    simp at jl
    rw [getElem?_append_left (by omega)]
    by_cases hj : j < w.length
    · rw [getElem?_append_left hj]
      exact h.1 i j ij hj gap
    obtain rfl : j = w.length := by omega
    rw [getElem?_append_right le_rfl,getElem?_eq_getElem (by omega)]
    simp
    intro eq
    apply fresh
    rw [banned,List.mem_toFinset,← eq]
    let m := w.length - (k+1)
    have hi : m ≤ i := by unfold m;omega
    have z := List.getElem_mem (l:=w.drop m) (n:=i-m) (by simp;omega)
    simpa only [List.getElem_drop,Nat.add_sub_of_le hi] using z
  · intro t ht
    by_cases e : t ≤ w.length
    · rw [take_append_of_le_length e]
      exact h.2 t e
    · rw [take_of_length_le (by simp at ht ⊢;omega)]
      exact small

def mark (w : List α) (k : ℕ) (S : Finset α) :=
  (S \ banned w k).filter (fun x => V (w ++ [x]) k < 1)

lemma marked {S : Finset α} {x : α} (h : Safe w k) (hx : x ∈ mark w k S) :
    x ∈ S ∧ Safe (w ++ [x]) k := by
  obtain ⟨m,l⟩ := Finset.mem_filter.mp hx
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
  exact ⟨a,advance h b l⟩
def mass (w : List α) (k : ℕ) := max (1 - V w k) 0

lemma Safe.take (h : Safe w k) (t : ℕ) : Safe (w.take t) k := by
  constructor
  · intro i j ij jl gap
    rw [length_take] at jl
    rw [getElem?_take_of_lt (by omega),getElem?_take_of_lt (by omega)]
    exact h.1 i j ij (by omega) gap
  · intro q hq
    rw [length_take] at hq
    rw [take_take,min_eq_left (by omega)]
    exact h.2 q (by omega)

theorem surplus {L m : ℕ} (S : Finset α) (W : α → ℚ) (v f : ℚ)
    (small : v < 1) (lf : f < L) (ml : L ≤ m) (ms : m ≤ S.card)
    (bound : ∀ T ⊆ S, L ≤ T.card → ∑ x ∈ T, W x ≤ (T.card-f)*v+f) :
    S.card+1 ≤ (S.filter (fun x => W x < 1)).card + L ∧
    (m-f)*(1-v) ≤ ∑ x ∈ S.filter (fun x => W x < 1), max (1-W x) 0 := by
  let T := S \ S.filter (fun x => W x < 1)
  have st : T ⊆ S := sdiff_subset
  constructor
  · have lt : T.card < L := by
      by_contra! big
      have cost := bound T st big
      have low : (T.card:ℚ) ≤ ∑ x ∈ T, W x := by
        have all : ∀ x ∈ T, (1:ℚ) ≤ W x := by
          intro x hx
          obtain ⟨xs,no⟩ := mem_sdiff.mp hx
          exact le_of_not_gt fun h => no (mem_filter.mpr ⟨xs,h⟩)
        simpa using sum_le_sum all
      have tf : f < T.card := lf.trans_le (by exact_mod_cast big)
      nlinarith
    unfold T at lt
    rw [Finset.card_sdiff_of_subset (filter_subset _ _)] at lt
    omega
  · have cost := bound S (Subset.refl _) (ml.trans ms)
    have low := sum_le_sum (s:=S) (fun x _ => le_max_left (1-W x) 0)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at low
    have e : ∑ x ∈ S.filter (fun x => W x < 1), max (1-W x) 0 =
        ∑ x ∈ S, max (1-W x) 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      split
      · rfl
      · rename_i no
        exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt no))).symm
    rw [e]
    have ms' : (m:ℚ) ≤ S.card := by exact_mod_cast ms
    nlinarith

theorem policy (h : Safe w k) (S : Finset α) {m : ℕ}
    (ml : 13 ≤ m) (ms : m ≤ (S \ banned w k).card) :
    (S \ banned w k).card + 1 ≤ (mark w k S).card + 13 ∧
    (m-fee)*mass w k ≤ ∑ x ∈ mark w k S, mass (w++[x]) k := by
  rw [show mass w k = 1 - V w k from max_eq_left (sub_nonneg.mpr h.small.le)]
  exact surplus _ (fun x => V (w++[x]) k) _ fee h.small
    (by norm_num [fee]) ml ms (fun T _ sz => V_step w k T sz)

lemma available (w : List α) (k : ℕ) (S : Finset α) {m : ℕ}
    (size : k+1+m ≤ S.card) : m ≤ (S \ banned w k).card := by
  have low := Finset.card_le_card (show banned w k ∩ S ⊆ banned w k from Finset.inter_subset_left)
  have cap : (banned w k).card ≤ k+1 := by
    unfold banned
    refine le_trans (List.toFinset_card_le _) ?_
    rw [length_drop]
    omega
  rw [Finset.card_sdiff]
  omega

variable {n : ℕ}
abbrev tails (k : ℕ) (offer : List α → Finset α) :=
  WordBasics.continuations (fun u => mark u k (offer u))

variable {offer : List α → Finset α}

lemma tails_card (k : ℕ) (offer : List α → Finset α) (w : List α) (n : ℕ) :
    (tails k offer w (n+1)).card =
    ∑ x ∈ mark w k (offer w), (tails k offer (w ++ [x]) n).card := by
  rw [tails,continuations,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (fun u v h => (List.cons.inj h).2)
  · intro x _ y _ ne
    apply Finset.disjoint_left.mpr
    intro l hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hy
    exact ne (List.cons.inj eq).1.symm

lemma tails_safe (h : Safe w k) {l : List α} (hl : l ∈ tails k offer w n) :
    l.length = n ∧ Safe (w ++ l) k := by
  induction n generalizing w l with
  | zero =>
    simp [tails,continuations] at hl
    simpa [hl] using h
  | succ n ih =>
    rw [tails,continuations,Finset.mem_biUnion] at hl
    obtain ⟨x,hx,hl⟩ := hl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨len,play⟩ := ih (marked h hx).2 hv
    exact ⟨by simp [len],by simpa using play⟩

theorem product_growth (m : ℕ → ℕ) (ml : ∀ i, 13 ≤ m i)
    (size : ∀ u, m (length u) ≤ (offer u \ banned u k).card)
    (h : Safe w k) (n : ℕ) :
    (∏ i ∈ range n, ((m (w.length+i):ℚ)-fee)) * mass w k ≤
      ((tails k offer w n).card : ℚ) := by
  induction n generalizing w with
  | zero =>
    simp only [Finset.range_zero,prod_empty,one_mul,tails,continuations,Finset.card_singleton,Nat.cast_one,mass]
    exact max_le (sub_le_self _ V_nn) zero_le_one
  | succ n ih =>
    rw [Finset.prod_range_succ',Nat.add_zero,mul_assoc,tails_card,Nat.cast_sum]
    have pos : 0 ≤ ∏ i ∈ range n, ((m (w.length+(i+1)):ℚ)-fee) := by
      apply Finset.prod_nonneg
      intro i _
      have l : (13:ℚ) ≤ m (w.length+(i+1)) := by exact_mod_cast ml _
      unfold fee
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (policy h (offer w) (ml _) (size w)).2 pos) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    simpa [Nat.add_assoc,Nat.add_comm 1] using ih (marked h hx).2

theorem online13 (α : Type) (k : ℕ) :
    ∃ rule : List α → Finset α → Finset α,
      ∀ t : ℕ, 1 ≤ t → ∀ offer : List α → Finset α,
        (∀ u, k+t+13 ≤ (offer u).card) → ∀ n,
        let words := continuations (fun u => rule u (offer u)) [] n
        ((t:ℚ)+12-303/800)^n ≤ (words.card : ℚ) ∧
        ∀ w ∈ words, w.length = n ∧
          (∀ q (v : List α), v <+ w.take q → (w.take q).length ≤ v.length+k → Good v) ∧
          ∀ j : ℕ, 1 ≤ j → ∀ S : Finset α, k+j+13 ≤ S.card →
            rule w S ⊆ S ∧ j ≤ (rule w S).card := by
  refine ⟨fun u => mark u k,?_⟩
  intro t ht offer size n
  have count := product_growth (k:=k) (offer:=offer) (fun _ => t+12)
    (fun _ => by omega) (fun u => available u k (offer u) (by have := size u; omega)) initial n
  constructor
  · simpa [mass,V,run,revRun,fee] using count
  intro l hl
  obtain ⟨len,ok⟩ := tails_safe (k:=k) (offer:=offer) initial hl
  simp only [nil_append] at ok
  refine ⟨len,?_,?_⟩
  · intro q v sub short
    by_contra ng
    exact (ok.take q).good ⟨v,sub,short,ng⟩
  · intro j hj S hs
    have ms := available l k S (m:=j+12) (by omega)
    have pay := (policy ok S (by omega : 13 ≤ j+12) ms).1
    exact ⟨fun _ hx => (marked ok hx).1,by change j ≤ (mark l k S).card; omega⟩

end
end First

namespace First
open WordBasics Finset
open scoped Classical
noncomputable section
variable {α : Type} {k : ℕ} {offer : List α → Finset α} {w : List α}

def availableCount (k : ℕ) (offer : List α → Finset α) (w : List α) :=
  (offer w \ banned w k).card

def pathFactor (k : ℕ) (offer : List α → Finset α) (w : List α) : List α → ℚ
  | [] => 1
  | x :: l => (availableCount k offer w - fee) * pathFactor k offer (w++[x]) l

-- Only marked paths matter. Budgets may vary even between nodes of equal depth.
theorem path_growth (size : ∀ u, Safe u k → 13 ≤ availableCount k offer u)
    (h : Safe w k) (n : ℕ) (C : ℚ) (nn : 0 ≤ C)
    (bound : ∀ l ∈ tails k offer w n, C ≤ pathFactor k offer w l) :
    C * mass w k ≤ ((tails k offer w n).card : ℚ) := by
  induction n generalizing w C with
  | zero =>
    have c : C ≤ 1 := bound [] (by simp [tails,continuations])
    simp only [tails,continuations,card_singleton,Nat.cast_one]
    exact (mul_le_of_le_one_left (show 0 ≤ mass w k from le_max_right _ _) c).trans
      (max_le (sub_le_self _ V_nn) zero_le_one)
  | succ n ih =>
    let d : ℚ := availableCount k offer w - fee
    have big : (13:ℚ) ≤ availableCount k offer w := by exact_mod_cast size w h
    have pos : 0 < d := by unfold d fee; linarith
    have pay : d * mass w k ≤ ∑ x ∈ mark w k (offer w), mass (w++[x]) k :=
      (policy h (offer w) (size w h) le_rfl).2
    rw [tails_card,Nat.cast_sum]
    calc
      _ = C/d * (d * mass w k) := by rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
      _ ≤ C/d * ∑ x ∈ mark w k (offer w), mass (w++[x]) k :=
        mul_le_mul_of_nonneg_left pay (div_nonneg nn pos.le)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro x hx
        refine ih (marked h hx).2 (C/d) (div_nonneg nn pos.le) ?_
        intro l hl
        have mem : x::l ∈ tails k offer w (n+1) := by
          rw [tails,continuations,mem_biUnion]
          exact ⟨x,hx,mem_image.mpr ⟨l,hl,rfl⟩⟩
        rw [div_le_iff₀ pos,mul_comm]
        exact bound _ mem

end
end First
