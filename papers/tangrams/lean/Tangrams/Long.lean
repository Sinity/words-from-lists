import Tangrams.Chunks

/-! # Arbitrarily long words from chunks (Lemma 6) -/

namespace Tangrams
open List Real
variable {α β : Type*}

/-- All words of length `i`. -/
def wordsOf (γ : Type*) [Fintype γ] [DecidableEq γ] (i : ℕ) : Finset (List γ) :=
  (Finset.univ : Finset (Fin i → γ)).image ofFn

theorem mem_wordsOf {γ : Type*} [Fintype γ] [DecidableEq γ] (w : List γ) : w ∈ wordsOf γ w.length :=
  Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, ofFn_get w⟩

theorem card_wordsOf {γ : Type*} [Fintype γ] [DecidableEq γ] (i : ℕ) :
    (wordsOf γ i).card ≤ Fintype.card γ ^ i := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp

section
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem card_bad (g : ℕ → β) {P : Finset (List α)} {B k r s : ℕ} (hP : ∀ x ∈ P, x.length + 1 = B)
    (hr : 2 ≤ r) (hB : 1 ≤ B) (hq : 1 ≤ Fintype.card (α ⊕ β)) :
    ((bad g P B k r s).card : ℝ) ≤ ((r * B : ℕ) : ℝ) ^ (k + 4) *
      exp ((((r * B : ℕ) : ℝ) / 2 + B) * log (Fintype.card (α ⊕ β))) := by
  classical
  set n := r * B with hn
  set q := Fintype.card (α ⊕ β) with hq'
  have hBn : 2 * B ≤ n := Nat.mul_le_mul_right _ hr
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  set 𝒲 : Finset (List (α ⊕ β)) := (Finset.range B ×ˢ Finset.range B).biUnion fun p =>
    (wordsOf (α ⊕ β) p.1 ×ˢ tang (α ⊕ β) (n - p.1 - p.2) k ×ˢ wordsOf (α ⊕ β) p.2).image
      fun x => x.1 ++ x.2.1 ++ x.2.2 with hW
  have h1 : (bad g P B k r s).card ≤ 𝒲.card := by
    refine Finset.card_le_card_of_injOn (wd g s) ?_ ?_
    · intro c hc
      obtain ⟨hc1, a, f, e, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hc
      obtain ⟨l1, l2⟩ := mem_seqs.mp hc1
      have hl := length_wd (g := g) (fun x hx => hP x (l2 x hx)) s
      rw [l1, h1, length_append, length_append] at hl
      refine Finset.mem_biUnion.mpr ⟨(a.length, e.length), by simp [h2, h3], ?_⟩
      refine Finset.mem_image.mpr ⟨(a, f, e), ?_, h1.symm⟩
      refine Finset.mem_product.mpr ⟨mem_wordsOf a, Finset.mem_product.mpr ⟨?_, mem_wordsOf e⟩⟩
      have : n - a.length - e.length = f.length := by omega
      simp only [this]
      exact mem_tang h4
    · intro c hc d hd h
      have hc := (mem_seqs.mp (Finset.mem_filter.mp hc).1).2
      have hd := (mem_seqs.mp (Finset.mem_filter.mp hd).1).2
      exact wd_inj (fun x hx => hP x (hc x hx)) (fun x hx => hP x (hd x hx)) h
  have h2 : ((bad g P B k r s).card : ℝ) ≤ 𝒲.card := by exact_mod_cast h1
  refine h2.trans ?_
  set X := exp (((n : ℝ) / 2 + B) * log q) with hX
  have h3 : ∀ p ∈ Finset.range B ×ˢ Finset.range B,
      (((wordsOf (α ⊕ β) p.1 ×ˢ tang (α ⊕ β) (n - p.1 - p.2) k ×ˢ wordsOf (α ⊕ β) p.2).image
        fun x => x.1 ++ x.2.1 ++ x.2.2).card : ℝ) ≤ (n : ℝ) ^ (k + 2) * X := by
    intro p hp
    obtain ⟨p1, p2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at p1 p2
    have h4 : ((wordsOf (α ⊕ β) p.1 ×ˢ tang (α ⊕ β) (n - p.1 - p.2) k ×ˢ wordsOf (α ⊕ β) p.2).image
        fun x => x.1 ++ x.2.1 ++ x.2.2).card ≤ q ^ p.1 * (n ^ (k + 2) * q ^ ((n - p.1 - p.2) / 2) * q ^ p.2) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_product]
      exact Nat.mul_le_mul (card_wordsOf _)
        (Nat.mul_le_mul (card_tang k (by omega) (by omega)) (card_wordsOf _))
    have h5 : q ^ p.1 * (n ^ (k + 2) * q ^ ((n - p.1 - p.2) / 2) * q ^ p.2) =
        n ^ (k + 2) * q ^ (p.1 + p.2 + (n - p.1 - p.2) / 2) := by ring
    rw [h5] at h4
    have h6 : ((q : ℝ) ^ (p.1 + p.2 + (n - p.1 - p.2) / 2)) ≤ X := by
      rw [hX]
      conv_lhs => rw [← exp_log hq0]
      rw [← exp_natCast_mul]
      refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hlog)
      have : 2 * (p.1 + p.2 + (n - p.1 - p.2) / 2) ≤ n + 2 * B := by omega
      have : (2 * ((p.1 + p.2 + (n - p.1 - p.2) / 2 : ℕ) : ℝ)) ≤ n + 2 * B := by exact_mod_cast this
      linarith
    calc _ ≤ ((n ^ (k + 2) * q ^ (p.1 + p.2 + (n - p.1 - p.2) / 2) : ℕ) : ℝ) := by exact_mod_cast h4
      _ ≤ _ := by push_cast; gcongr
  have hX0 : 0 < X := exp_pos _
  calc (𝒲.card : ℝ) ≤ ∑ p ∈ Finset.range B ×ˢ Finset.range B, (n : ℝ) ^ (k + 2) * X := by
        refine le_trans ?_ (Finset.sum_le_sum h3)
        exact_mod_cast Finset.card_biUnion_le
    _ = (B : ℝ) ^ 2 * ((n : ℝ) ^ (k + 2) * X) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ (k + 2) * X) := by
        have : (B : ℝ) ≤ n := by exact_mod_cast (by omega : B ≤ n)
        gcongr
    _ = _ := by ring

/-- **Lemma 6.** Natural logarithms. -/
theorem long_words {P : Finset (List α)} {B k T : ℕ} (hB : 2 ≤ B) (hT : 2 ≤ T) (hne : P.Nonempty)
    (hP : ∀ x ∈ P, x.length + 1 = B) (hfree : ∀ x ∈ P, Free x)
    (g : ℕ → β) (hg : ∀ i n, 0 < n → EvenWord (mk g i n) → T ≤ n)
    (hq : 1 ≤ Fintype.card (α ⊕ β))
    (hcond : (k + 4) * (log (T * B) / (T * B)) + (1 / 2 + 1 / T) * log (Fintype.card (α ⊕ β)) +
      log 8 / B ≤ log P.card / B) (n : ℕ) :
    ∃ w : List (α ⊕ β), n ≤ w.length ∧ Avoids w k := by
  classical
  have hA : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlog : 0 ≤ log (Fintype.card (α ⊕ β)) := log_nonneg (by exact_mod_cast hq)
  have hbad : ∀ r s, ((bad g P B k r s).card : ℝ) ≤ ((P.card : ℝ) / 8) ^ r := by
    intro r s
    by_cases hr : r < T
    · have : bad g P B k r s = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
        obtain ⟨hc1, a, f, e, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hc
        obtain ⟨l1, l2⟩ := mem_seqs.mp hc1
        have := many_chunks hg (fun x hx => hfree x (l2 x hx)) h1 h4.ne_nil h4.even
        omega
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    push Not at hr
    refine (card_bad g hP (by omega) (by omega) hq).trans ?_
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hTr : (T : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    set x : ℝ := r * B with hx
    have hx0 : 0 < x := by positivity
    have hTB : exp 1 ≤ (T : ℝ) * B := by
      have : (4 : ℝ) ≤ T * B := by exact_mod_cast (Nat.mul_le_mul hT hB : 2 * 2 ≤ T * B)
      linarith [exp_one_lt_d9]
    have hTx : (T : ℝ) * B ≤ x := by rw [hx]; gcongr
    have h1 : log x / x ≤ log (T * B) / (T * B) :=
      log_div_self_antitoneOn (Set.mem_ofPred_eq ▸ hTB) (Set.mem_ofPred_eq ▸ hTB.trans hTx) hTx
    have h2 : (1 : ℝ) / r ≤ 1 / T := one_div_le_one_div_of_le hT0 hTr
    have e1 : x ^ (k + 4) = exp (((k + 4 : ℕ) : ℝ) * log x) := by
      rw [exp_natCast_mul, exp_log hx0]
    have e2 : ((P.card : ℝ) / 8) ^ r = exp ((r : ℝ) * (log P.card - log 8)) := by
      rw [exp_natCast_mul, exp_sub, exp_log hA, exp_log (by norm_num)]
    rw [e1, e2, ← exp_add]
    refine exp_le_exp.mpr ?_
    push_cast
    calc ((k : ℝ) + 4) * log x + (x / 2 + B) * log (Fintype.card (α ⊕ β))
        = x * ((k + 4) * (log x / x) + (1 / 2 + 1 / r) * log (Fintype.card (α ⊕ β))) := by
          rw [hx]; field_simp
      _ ≤ x * ((k + 4) * (log (T * B) / (T * B)) + (1 / 2 + 1 / T) * log (Fintype.card (α ⊕ β))) := by
          gcongr
      _ ≤ x * (log P.card / B - log 8 / B) := by
          refine mul_le_mul_of_nonneg_left ?_ hx0.le
          linarith
      _ = _ := by rw [hx]; field_simp
  -- growth
  let F : ℕ → ℕ := fun r => ⌊((P.card : ℝ) / 8) ^ r⌋₊
  have hstep := step g hP F (k := k) fun r s => Nat.le_floor (hbad r s)
  have hgrow := growth hA (fun j => ((good g P k j).card : ℝ)) (fun r => (F r : ℝ))
    (fun j => Nat.cast_nonneg _) (fun r _ => Nat.floor_le (by positivity))
    (fun j => by exact_mod_cast hstep j)
  have hpos : ∀ j, (0 : ℝ) < (good g P k j).card := by
    intro j
    induction j with
    | zero =>
      have : [] ∈ good g P k 0 := by
        refine Finset.mem_filter.mpr ⟨by simp [seqs], ?_⟩
        intro a f z h hc
        have h := h.symm
        rw [wd, append_eq_nil_iff, append_eq_nil_iff] at h
        exact hc.ne_nil h.1.2
      exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
    | succ j ih => exact lt_of_lt_of_le (by positivity) (hgrow j)
  have hn : (good g P k n).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos n)
  obtain ⟨c, hc⟩ := hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
  obtain ⟨l1, l2⟩ := mem_seqs.mp h1
  refine ⟨wd g 0 c, ?_, h2⟩
  rw [length_wd (fun x hx => hP x (l2 x hx)), l1]
  exact Nat.le_mul_of_pos_right _ (by omega)

end

end Tangrams
