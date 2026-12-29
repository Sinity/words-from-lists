import Mathlib

/-! # Brègman's theorem

`bregman`: the number of bijections `e : ι ≃ κ` with `e i ∈ s i` for all `i` is at most
`exp (∑ i, log (r i)! / r i)`, `r i = #(s i)`. Schrijver's proof, by induction over the minors. -/

namespace CubeCount
open Finset Nat

/-- The bijections that choose from the given lists. -/
def choices {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : ι → Finset κ) : Finset (ι ≃ κ) := univ.filter fun e => ∀ i, e i ∈ s i

theorem mem_choices {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {s : ι → Finset κ} {e : ι ≃ κ} : e ∈ choices s ↔ ∀ i, e i ∈ s i := by simp [choices]

/-- `log (r!) / r`. -/
noncomputable def G (r : ℕ) : ℝ := Real.log r ! / r

theorem mul_G (r : ℕ) : r * G r = Real.log r ! := by
  rcases r.eq_zero_or_pos with rfl | h
  · simp
  · rw [G, mul_div_cancel₀]
    exact_mod_cast h.ne'

theorem G_nonneg (r : ℕ) : 0 ≤ G r :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast r.factorial_pos)) r.cast_nonneg

/-- The log-sum inequality with equal weights. -/
theorem log_sum {κ : Type*} (s : Finset κ) (t : κ → ℝ) (h : ∀ k ∈ s, 0 ≤ t k) :
    (∑ k ∈ s, t k) * Real.log (∑ k ∈ s, t k) ≤
      (∑ k ∈ s, t k) * Real.log s.card + ∑ k ∈ s, t k * Real.log (t k) := by
  set T := ∑ k ∈ s, t k with hT
  rcases (sum_nonneg h).eq_or_lt with h0 | hpos
  · have : ∀ k ∈ s, t k = 0 := (sum_eq_zero_iff_of_nonneg h).mp h0.symm
    rw [← hT] at h0
    rw [← h0, sum_congr rfl fun k hk => by rw [this k hk, zero_mul]]
    simp
  · rw [← hT] at hpos
    have hs : 0 < s.card := by
      rw [card_pos]
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      simp [hT, hn] at hpos
    have hs' : (0 : ℝ) < s.card := by exact_mod_cast hs
    set a := T / s.card with ha
    have hapos : 0 < a := div_pos hpos hs'
    have key : ∀ k ∈ s, t k * Real.log a + t k - a ≤ t k * Real.log (t k) := by
      intro k hk
      rcases (h k hk).eq_or_lt with h1 | h1
      · rw [← h1]; simp [hapos.le]
      · have h2 := Real.log_le_sub_one_of_pos (div_pos hapos h1)
        rw [Real.log_div hapos.ne' h1.ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 h1.le
        have h4 : t k * (a / t k - 1) = a - t k := by field_simp
        rw [h4] at h3
        linarith
    have h5 := sum_le_sum key
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← hT, sum_const, nsmul_eq_mul] at h5
    have h6 : (s.card : ℝ) * a = T := by rw [ha]; field_simp
    have h7 : Real.log a = Real.log T - Real.log s.card := Real.log_div hpos.ne' hs'.ne'
    rw [h6, h7] at h5
    linarith

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Deleting a row and a column. -/
theorem card_minor (s : ι → Finset κ) (i : ι) (k : κ) :
    #{e ∈ choices s | e i = k} ≤
      (choices fun i' : {i' // i' ≠ i} => (s i').subtype (· ≠ k)).card := by
  classical
  let F : (ι ≃ κ) → ({i' // i' ≠ i} ≃ {k' // k' ≠ k}) := fun e =>
    if h : e i = k then e.subtypeEquiv fun a => by rw [← h, e.injective.ne_iff]
    else if h : Nonempty ({i' // i' ≠ i} ≃ {k' // k' ≠ k}) then h.some
    else absurd ⟨(e.trans (Equiv.swap (e i) k)).subtypeEquiv fun a => by
      rw [Ne, Ne, not_iff_not, Equiv.trans_apply, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right, e.injective.eq_iff]⟩ h
  have hF : ∀ e : ι ≃ κ, e i = k → ∀ a, ((F e a : {k' // k' ≠ k}) : κ) = e a := by
    intro e h a
    simp only [F, h, dite_true]
    rfl
  refine card_le_card_of_injOn F ?_ ?_
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    refine mem_choices.mpr fun a => ?_
    rw [mem_subtype, hF e h2]
    exact mem_choices.mp h1 a
  · intro e he e' he' h
    have h2 := (mem_filter.mp he).2
    have h2' := (mem_filter.mp he').2
    ext a
    by_cases ha : a = i
    · rw [ha, h2, h2']
    · rw [← hF e h2 ⟨a, ha⟩, ← hF e' h2' ⟨a, ha⟩, h]

end

/-- **Brègman's theorem**, in logarithmic form. -/
theorem bregman_log (n : ℕ) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (s : ι → Finset κ), Fintype.card ι = n → (choices s).Nonempty →
    Real.log (choices s).card ≤ ∑ i, G (s i).card := by
  induction n with
  | zero =>
    intro ι κ _ _ _ _ s h0 _
    have := Fintype.card_eq_zero_iff.mp h0
    have : (choices s).card ≤ 1 := by
      refine card_le_one.mpr fun e _ e' _ => Equiv.ext fun a => isEmptyElim a
    simp only [univ_eq_empty, sum_empty]
    exact Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast this)
  | succ n ih =>
    intro ι κ _ _ _ _ s hn hne
    set E := choices s with hE
    have hκ : Fintype.card κ = n + 1 := by
      obtain ⟨e, _⟩ := hne
      rw [← hn, Fintype.card_congr e]
    set c : ι → κ → ℕ := fun i k => #{e ∈ E | e i = k} with hc
    have hsum : ∀ i, ∀ f : κ → ℝ, ∑ k ∈ s i, (c i k : ℝ) * f k = ∑ e ∈ E, f (e i) := by
      intro i f
      rw [← sum_fiberwise_of_maps_to (s := E) (t := s i) (g := fun e => e i)
        (fun e he => mem_choices.mp he i)]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
    have hN : ∀ i, ∑ k ∈ s i, (c i k : ℝ) = E.card := by
      intro i
      have := hsum i fun _ => 1
      simpa using this
    -- the minors
    have minor : ∀ i, ∀ k ∈ s i, (c i k : ℝ) * Real.log (c i k) ≤
        c i k * ∑ i' ∈ univ.erase i, G ((s i').erase k).card := by
      intro i k _
      rcases (c i k).eq_zero_or_pos with h0 | hpos
      · simp [h0]
      · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := card_minor s i k
        have h2 : (choices fun i' : {i' // i' ≠ i} => (s i').subtype (· ≠ k)).Nonempty :=
          card_pos.mp (lt_of_lt_of_le hpos h1)
        have h3 := ih (fun i' : {i' // i' ≠ i} => (s i').subtype (· ≠ k))
          (by rw [Fintype.card_subtype_compl, hn, Fintype.card_subtype_eq]; simp) h2
        refine (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h1)).trans
          (h3.trans_eq ?_)
        rw [sum_subtype (univ.erase i) (p := fun i' => i' ≠ i) (by simp)
          fun i' => G ((s i').erase k).card]
        refine sum_congr rfl fun i' _ => ?_
        congr 1
        rw [card_subtype, filter_ne']
    have hNpos : (0 : ℝ) < E.card := by exact_mod_cast card_pos.mpr hne
    have row : ∀ i, (E.card : ℝ) * Real.log E.card ≤ E.card * Real.log (s i).card +
        ∑ e ∈ E, ∑ i' ∈ univ.erase i, G ((s i').erase (e i)).card := by
      intro i
      have h1 := log_sum (s i) (fun k => (c i k : ℝ)) fun k _ => Nat.cast_nonneg _
      rw [hN i] at h1
      refine h1.trans (add_le_add le_rfl ((sum_le_sum (minor i)).trans_eq ?_))
      exact hsum i fun k => ∑ i' ∈ univ.erase i, G ((s i').erase k).card
    -- one bijection
    have one : ∀ e ∈ E, ∑ i, Real.log (s i).card +
        ∑ i, ∑ i' ∈ univ.erase i, G ((s i').erase (e i)).card = (n + 1) * ∑ i, G (s i).card := by
      intro e he
      rw [sum_comm' (s := univ) (t := fun i => univ.erase i) (t' := univ)
        (s' := fun i => univ.erase i) (by simp [eq_comm]), ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hei : e i ∈ s i := mem_choices.mp he i
      have h1 : ∑ i' ∈ univ.erase i, G ((s i).erase (e i')).card =
          ∑ k ∈ univ.erase (e i), G ((s i).erase k).card :=
        sum_equiv e (by simp) fun _ _ => rfl
      have h2 : (univ : Finset κ).erase (e i) = (s i).erase (e i) ∪ (univ \ s i) := by
        ext k
        by_cases h : k = e i
        · simp [h, hei]
        · by_cases h' : k ∈ s i <;> simp [h, h']
      have h3 : Disjoint ((s i).erase (e i)) (univ \ s i) :=
        disjoint_left.mpr fun k hk hk' => (mem_sdiff.mp hk').2 (mem_of_mem_erase hk)
      have h4 : ∑ k ∈ (s i).erase (e i), G ((s i).erase k).card =
          ((s i).card - 1 : ℕ) * G ((s i).card - 1) := by
        rw [sum_congr rfl fun k hk => by rw [card_erase_of_mem (mem_of_mem_erase hk)], sum_const,
          card_erase_of_mem hei, nsmul_eq_mul]
      have h5 : ∑ k ∈ univ \ s i, G ((s i).erase k).card =
          ((n : ℝ) + 1 - (s i).card) * G (s i).card := by
        rw [sum_congr rfl fun k hk => by rw [erase_eq_of_notMem (mem_sdiff.mp hk).2], sum_const,
          card_sdiff_of_subset (subset_univ _), Finset.card_univ, hκ, nsmul_eq_mul,
          Nat.cast_sub (by rw [← hκ]; exact card_le_univ _)]
        push_cast
        ring
      rw [h1, h2, sum_union h3, h4, h5, mul_G]
      have hr : 0 < (s i).card := card_pos.mpr ⟨_, hei⟩
      obtain ⟨r, hr'⟩ : ∃ r, (s i).card = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
      have h6 := mul_G (r + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
        (by exact_mod_cast r.factorial_ne_zero)] at h6
      rw [hr', Nat.add_sub_cancel]
      push_cast at h6 ⊢
      linarith
    have total := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => row i
    rw [sum_const, Finset.card_univ, hn, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_comm] at total
    have h7 : ∑ e ∈ E, ∑ i, ∑ i' ∈ univ.erase i, G ((s i').erase (e i)).card =
        E.card * ((n + 1) * ∑ i, G (s i).card - ∑ i, Real.log (s i).card) := by
      rw [sum_congr rfl fun e he => eq_sub_of_add_eq' (one e he), sum_const, nsmul_eq_mul]
    rw [h7] at total
    push_cast at total
    have h8 : (E.card : ℝ) * ((n + 1) * Real.log E.card) ≤
        E.card * ((n + 1) * ∑ i, G (s i).card) := by linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h8 hNpos) (by positivity)

/-- **Brègman's theorem.** -/
theorem bregman {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : ι → Finset κ) : ((choices s).card : ℝ) ≤ Real.exp (∑ i, G (s i).card) := by
  rcases (choices s).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp (by exact_mod_cast card_pos.mpr h)]
    exact bregman_log _ s rfl h

/-- `log (r!) / r` increases. -/
theorem G_mono : Monotone G := by
  refine monotone_nat_of_le_succ fun r => ?_
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [G]
  · have h1 : Real.log r ! ≤ r * Real.log (r + 1) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by exact_mod_cast r.factorial_pos) ?_
      have := Nat.factorial_le_pow r
      calc (r ! : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast this
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [G, G, div_le_div_iff₀ hr' (by positivity), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast r.factorial_ne_zero)]
    push_cast
    nlinarith

end CubeCount

