module

public import Check.PowerFreeLimits
public import PowerFree.ListThreshold
public import PowerFree.SingleCause
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# The threshold of lists, and two smaller statements

The definitions of good words are those of `Check/PowerFree.lean`.

* `listThreshold_bounds`: both bounds of Theorem 5, for all `q ≥ 2`; `listThreshold_near`: the
  threshold is `1 + 1/q + O(q ^ (-3/2))`;
* `threshold_six`, `threshold_twenty`: the entries `10/7` and `27/25` of Table 7;
* `single_cause`: Lemma 19;
* `circular_le`: a circular word is counted among the words on the line.
-/

namespace Check

/-- The infimum of the `β` such that from any lists of `q` letters, one for each position, one can
write an infinite `β`-free word. -/
noncomputable def listThreshold (q : ℕ) : ℝ :=
  sInf {β | ∀ L : ℕ → Finset ℕ, (∀ i, (L i).card = q) →
    ∃ w : ℕ → ℕ, (∀ i, w i ∈ L i) ∧ ∀ n, ExponentFree β ((List.range n).map w)}

/-- **Theorem 5.** -/
theorem listThreshold_bounds (q : ℕ) (hq : 2 ≤ q) :
    1 + 1/((q:ℝ) - 1) ≤ listThreshold q ∧ listThreshold q ≤ 1 + 1/(√q - 1)^2 := by
  have lower : ∀ β ∈ {β : ℝ | ∀ L : ℕ → Finset ℕ, (∀ i, (L i).card = q) →
      ∃ w : ℕ → ℕ, (∀ i, w i ∈ L i) ∧ ∀ n, ExponentFree β ((List.range n).map w)},
      1 + 1/((q:ℝ) - 1) ≤ β := by
    intro β hβ
    obtain ⟨w, h1, h2⟩ := hβ (fun _ => Finset.range q) fun _ => Finset.card_range q
    by_contra hlt
    exact PowerFree.no_word hq (not_le.mp hlt).le (Finset.card_range q) h1 h2
  have upper : 1 + 1/(√(q:ℝ) - 1)^2 ∈ {β : ℝ | ∀ L : ℕ → Finset ℕ, (∀ i, (L i).card = q) →
      ∃ w : ℕ → ℕ, (∀ i, w i ∈ L i) ∧ ∀ n, ExponentFree β ((List.range n).map w)} := by
    intro L hL
    obtain ⟨w, hw⟩ := threshold q hq ℕ (fun u => L u.length) fun u => hL _
    refine ⟨w, fun i => ?_, fun n => (hw n).2⟩
    have h := (hw (i+1)).1.2 ((List.range i).map w) (w i) [] (by simp [List.range_succ])
    simpa using h
  exact ⟨le_csInf ⟨_, upper⟩ lower, csInf_le ⟨_, lower⟩ upper⟩

/-- The threshold of lists is `1 + 1/q + O(q ^ (-3/2))`. -/
theorem listThreshold_near (q : ℕ) (hq : 4 ≤ q) : |listThreshold q - (1 + 1/q)| ≤ 8/(q * √q) := by
  obtain ⟨h1, h2⟩ := listThreshold_bounds q (by omega)
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hs : 2 ≤ √(q:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have e : (q:ℝ) = √q * √q := (Real.mul_self_sqrt (by linarith)).symm
  have h3 : 1/(q:ℝ) ≤ 1/(q-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : 0 ≤ 8/((q:ℝ) * √q) := by positivity
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  suffices h : 1/(√(q:ℝ)-1)^2 ≤ 1/q + 8/(q * √q) by linarith
  have h5 : 0 < √(q:ℝ) - 1 := by linarith
  have h6 : 1/(q:ℝ) + 8/(q * √q) = (√q + 8)/(√q * √q * √q) := by
    rw [← e]
    field_simp
  rw [h6, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ √(q:ℝ) - 2) h5.le]

private theorem infinite_of_sum {q a t : ℕ} {b : ℝ} (hb : 1 < b) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hs : b + ((∑ r ∈ Finset.range t, (1/b)^(a*r/t)) * (1/(1 - (1/b)^a)) - 1) ≤ q) {α : Type}
    {choices : List α → Finset α} (h : ∀ u, (choices u).card = q) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (1 + a/t) ((List.range n).map w) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hc : (fun p : ℕ => ⌊((1:ℝ) + a/t - 1) * p⌋₊ + 1) = fun p => a * p / t + 1 := by
    ext p
    rw [add_sub_cancel_left, div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]
  have hg (u : List α) : ExponentPlusFree (1 + a/t) u ↔ Good (fun p => a * p / t + 1) u := by
    unfold ExponentPlusFree HasPeriod
    rw [good_iff, ← hc, PowerFree.good_floor_iff (by linarith [show (0:ℝ) ≤ a/t by positivity])]
  have hx : 1/b < 1 := (div_lt_one (by linarith)).mpr hb
  obtain ⟨w, hw⟩ := PowerFree.exists_infinite (S := choices)
    (Q := fun w => (∀ u a v, w = u ++ a :: v → a ∈ choices u) ∧ Good (fun p => a * p / t + 1) w)
    (fun u v h => ⟨fun x a y hu => h.1 x a (y ++ v) (by simp [hu]),
      fun x hx => h.2 x (hx.trans (List.prefix_append u v).isInfix)⟩)
    (fun u a h => h.1 u a [] rfl)
    (fun n => by
      have h1 : Set.ncard {w ∈ paths choices n | Good (fun p => a * p / t + 1) w} ≠ 0 := by
        rw [ncard_paths]
        refine (PowerFree.countFrom_pos_nil hb.le (fun s h2 => ?_) (fun p _ => Nat.le_add_left _ _)
          n fun u _ => h u).ne'
        simp only [Nat.add_sub_cancel]
        exact (add_le_add_right (PowerFree.sum_floor_le ht (by positivity)
          (pow_lt_one₀ (by positivity) hx (by omega)) s h2) b).trans hs
      obtain ⟨w, h2, h3⟩ := Set.nonempty_of_ncard_ne_zero h1
      exact ⟨w, h2.1, h2.2, h3⟩)
  exact ⟨w, fun n => ⟨⟨by simp, (hw n).1⟩, (hg _).mpr (hw n).2⟩⟩

/-- Lists of 6 letters allow an infinite word without exponents above `10/7`. -/
theorem threshold_six (α : Type) (choices : List α → Finset α) (h : ∀ u, (choices u).card = 6) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (10/7) ((List.range n).map w) := by
  have h2 := infinite_of_sum (q := 6) (a := 3) (t := 7) (b := 5/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) h
  norm_num at h2
  exact h2

/-- Lists of 20 letters allow an infinite word without exponents above `27/25`. -/
theorem threshold_twenty (α : Type) (choices : List α → Finset α)
    (h : ∀ u, (choices u).card = 20) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (27/25) ((List.range n).map w) := by
  have h2 := infinite_of_sum (q := 20) (a := 2) (t := 25) (b := 9/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ]) h
  norm_num at h2
  exact h2

/-- **Lemma 19.** Let `c` be positive and strictly increasing and `u` good. If the word `u y` ends
in a word of period `p` and length `p + c p` and in one of period `p'` and length `p' + c p'`, then
`p = p'`. -/
theorem single_cause (c : ℕ → ℕ) (h1 : 1 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p < c (p+1)) (α : Type)
    (u : List α) (hu : Good c u) (y : α) (p p' : ℕ) (hp : 0 < p) (hp' : 0 < p') (v v' : List α)
    (hv : v <:+ u ++ [y]) (hv' : v' <:+ u ++ [y]) (hl : v.length = p + c p)
    (hl' : v'.length = p' + c p') (h : HasPeriod v p) (h' : HasPeriod v' p') : p = p' := by
  have power : ∀ {p v}, 0 < p → v <:+ u ++ [y] → v.length = p + c p → HasPeriod v p →
      ∃ s, PowerFree.Power c (u ++ [y]) s p ∧ s + p + c p = u.length + 1 := by
    rintro p v hp ⟨x, hx⟩ hl h
    have hlen := congrArg List.length hx
    rw [List.length_append, List.length_append, List.length_singleton] at hlen
    refine ⟨x.length, ⟨hp, by rw [List.length_append, List.length_singleton]; omega,
      fun i hi => ?_⟩, by omega⟩
    rw [← hx, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have := h i (by omega)
    rwa [show x.length + i - x.length = i by omega,
      show x.length + p + i - x.length = i + p by omega]
  obtain ⟨s, a1, a2⟩ := power hp hv hl h
  obtain ⟨s', b1, b2⟩ := power hp' hv' hl' h'
  have hu := good_iff.mp hu
  exact le_antisymm (not_lt.mp (PowerFree.not_two_powers h1 hc hu b1 a1 b2 a2))
    (not_lt.mp (PowerFree.not_two_powers h1 hc hu a1 b1 a2 b2))

/-- Equal lists: there are at most as many circular words with the property `G` as words. -/
theorem circular_le (q n : ℕ) (G : List (Fin q) → Prop) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Circular G w} ≤
      Set.ncard {w : List (Fin q) | w.length = n ∧ G w} :=
  Set.ncard_le_ncard (fun w hw => ⟨hw.1, hw.2 w (List.prefix_append w w).isInfix le_rfl⟩)
    ((List.finite_length_eq (Fin q) n).subset fun _ hw => hw.1)

end Check

#print axioms Check.listThreshold_bounds
#print axioms Check.listThreshold_near
#print axioms Check.threshold_six
#print axioms Check.threshold_twenty
#print axioms Check.single_cause
#print axioms Check.circular_le
