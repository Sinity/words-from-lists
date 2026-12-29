import Tangrams.Trails

/-! # Cheap cuts of even words (Lemma 3, exact form) -/

namespace Tangrams
open List
variable {α β : Type*}

/-- Read a word as blocks of `b` letters and a rest. -/
theorem blocks {b : ℕ} (hb : 0 < b) (w : List α) :
    ∃ (l : List (Fin b → α)) (t : List α),
      (l.map ofFn).flatten ++ t = w ∧ l.length = w.length / b ∧ t.length < b := by
  by_cases h : w.length < b
  · exact ⟨[], w, rfl, (Nat.div_eq_of_lt h).symm, h⟩
  have he : (w.take b).length = b := by simp [Nat.min_eq_left (Nat.le_of_not_gt h)]
  have hex : ∃ f : Fin b → α, ofFn f = w.take b := by
    generalize w.take b = z at *
    subst b
    exact ⟨z.get, ofFn_get z⟩
  obtain ⟨f,hf⟩ := hex
  obtain ⟨l,t,hw,hl,ht⟩ := blocks hb (w.drop b)
  refine ⟨f :: l,t,?_,?_,ht⟩
  · simp only [map_cons, flatten_cons, append_assoc, hw, hf, take_append_drop]
  · rw [length_cons, hl, length_drop, Nat.div_eq_sub_div hb (by omega : b ≤ w.length)]
termination_by w.length
decreasing_by simp only [length_drop]; omega

/-- Divide a sequence into runs of at most `m` members. -/
theorem runs {m : ℕ} (hm : 0 < m) (l : List β) :
    ∃ rs : List (List β), rs.flatten = l ∧ (∀ r ∈ rs, r.length ≤ m) ∧ rs.length ≤ l.length / m + 1 := by
  by_cases h : l.length < m
  · exact ⟨[l], by simp, by simpa using h.le, by simp⟩
  obtain ⟨rs, h1, h2, h3⟩ := runs hm (l.drop m)
  refine ⟨l.take m :: rs, ?_, ?_, ?_⟩
  · rw [flatten_cons, h1, take_append_drop]
  · intro r hr
    rcases mem_cons.mp hr with rfl | hr
    · rw [length_take]; exact min_le_left _ _
    · exact h2 r hr
  · rw [length_drop] at h3
    rw [length_cons, Nat.div_eq_sub_div hm (by omega : m ≤ l.length)]
    omega
termination_by l.length
decreasing_by simp only [length_drop]; omega

theorem flatten_map_singles (l : List (List α)) :
    (l.map singles).flatten = singles l.flatten := by
  induction l <;> simp_all [singles]

/-- **Lemma 3**, with explicit numbers: `b` is the length of the blocks, `m` that of the runs, `J` bounds
the number of runs. -/
theorem cut_pairs [Fintype α] [DecidableEq α] {b m k : ℕ} (w : List α) (hw : w ≠ [])
    (he : EvenWord w) (hb : 0 < b) (hm : 0 < m) (J : ℝ) (hJ : ((w.length / b / m + 1 : ℕ) : ℝ) ≤ J)
    (hk : (w.length : ℝ) / (2 * b) + b * (2 * (Fintype.card α : ℝ) ^ b +
      2 * (m * √((Fintype.card α : ℝ) ^ b * J) + J) + 2 * J + 1) ≤ k + 1) : Cut w k := by
  obtain ⟨l, t, hl, hln, ht⟩ := blocks hb w
  obtain ⟨rs, r1, r2, r3⟩ := runs hm l
  obtain ⟨ps, ar, si, D, S, b1, b2, b3, b4, b5, b6, b7⟩ := balance (ofFn : (Fin b → α) → List α) m rs r2
  obtain ⟨T, t1, t2, t3⟩ := trails ar
  obtain ⟨G, A, B, s, s1, s2, s3, s4, s5, s6, s7⟩ :=
    sides_all (ofFn : (Fin b → α) → List α) hb (fun v => length_ofFn) T t1
  rw [r1] at b1 b3
  set g : List (List (List α)) := G ++ (si.map ofFn).map singles ++ [singles t] with hg
  have p1 : (ps ++ [t]).Perm (g.map flatten) := by
    have e : ∀ x : List (List α), (x.map singles).map flatten = x := by
      intro x; rw [map_map]; conv_rhs => rw [← map_id x]
      exact map_congr_left fun a _ => flatten_singles a
    rw [hg, map_append, map_append, ← s1, e, map_singleton, flatten_singles]
    exact (b2.trans ((t2.symm.map _).append_right _)).append_right _
  obtain ⟨qs, q1, q2⟩ := restore _ g p1
  have hqw : qs.flatten = w := by rw [q1, flatten_append, b1, ← hl]; simp
  set s' := s ++ (si.map ofFn).flatten ++ t with hs'
  have p2 : qs.Perm (A ++ B ++ singles s') := by
    refine q2.trans ?_
    rw [hg, flatten_append, flatten_append, flatten_map_singles, hs', singles_append, singles_append]
    simp only [flatten_cons, flatten_nil, append_nil, ← append_assoc]
    exact (s2.append_right _).append_right _
  have ev : EvenWord s' := by
    intro a
    have h1 := he a
    rw [← hqw, p2.flatten.count_eq, flatten_append, flatten_append, count_append, count_append,
      flatten_singles, s3] at h1
    omega
  obtain ⟨x, hx⟩ := pairLetters _ ev
  have p3 : qs.Perm ((A ++ singles x) ++ (B ++ singles x)) := by
    refine p2.trans ?_
    have h1 : (singles s').Perm (singles x ++ singles x) := by
      rw [← singles_append]; exact hx.map _
    refine (h1.append_left _).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  refine ⟨qs, A ++ singles x, B ++ singles x, hqw, ?_, ?_, p3, ?_, ?_⟩
  · rw [p3.mem_iff]
    simp only [mem_append, not_or]
    exact ⟨⟨s4, nil_notMem_singles x⟩, s5, nil_notMem_singles x⟩
  · -- the number of pieces
    have l1 : qs.length = A.length + B.length + s'.length := by
      rw [p2.length_eq]; simp [add_assoc]
    have l2 : s'.length = 2 * b * T.length + b * si.length + t.length := by
      have : ((si.map ofFn).flatten : List α).length = b * si.length := by
        clear b2 b4 hg p1 q2 hs' g s' q1 hqw p2 ev hx p3 l1
        induction si with
        | nil => simp
        | cons a si ih => rw [map_cons, flatten_cons, length_append, ih, length_ofFn, length_cons]; ring
      rw [hs', length_append, length_append, s7, this]
    have l3 : 2 * (A.length + B.length) ≤ w.length / b := by
      rw [t2.length_eq] at s6; omega
    have l3' : (A.length + B.length : ℝ) ≤ w.length / (2 * b) := by
      have h1 : (2 * (A.length + B.length) : ℝ) ≤ (w.length / b : ℕ) := by exact_mod_cast l3
      have h2 : ((w.length / b : ℕ) : ℝ) ≤ w.length / b := Nat.cast_div_le
      have h3 : (w.length : ℝ) / (2 * b) = w.length / b / 2 := by rw [div_div, mul_comm]
      rw [h3]; linarith
    have hJ' : (rs.length : ℝ) ≤ J := by
      refine le_trans ?_ hJ
      rw [hln] at r3
      exact_mod_cast r3
    have cV : Fintype.card (Fin b → α) = Fintype.card α ^ b := by simp
    set V : ℝ := (Fintype.card α : ℝ) ^ b with hV
    have hV0 : 0 ≤ V := by positivity
    have hJ0 : 0 ≤ J := (Nat.cast_nonneg _).trans hJ
    set E : ℤ := ∑ v, |exc ar v| with hE
    have e1 : 2 * E ≤ ∑ v, |D v| + 2 * rs.length := by
      calc 2 * E = ∑ v, |D v + S v| := by
            rw [hE, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← b5, abs_mul]; norm_num
        _ ≤ ∑ v, (|D v| + |S v|) := Finset.sum_le_sum fun v _ => abs_add_le _ _
        _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
    have e2 : ((∑ v, |D v| : ℤ) : ℝ) ≤ 2 * m * √(V * J) := by
      have h1 : (∑ v, |D v|) ^ 2 ≤ (Fintype.card α ^ b : ℕ) * (rs.length * (2 * m) ^ 2) := by
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => |D v|)).trans ?_
        simp only [sq_abs, Finset.card_univ, cV]
        exact mul_le_mul_of_nonneg_left b7 (by positivity)
      have h2 : ((∑ v, |D v| : ℤ) : ℝ) ^ 2 ≤ V * (rs.length * (2 * m) ^ 2) := by
        rw [hV]; exact_mod_cast h1
      refine le_trans (Real.le_sqrt_of_sq_le (h2.trans (?_ : _ ≤ (2 * m) ^ 2 * (V * J)))) (le_of_eq ?_)
      · calc V * (rs.length * (2 * m) ^ 2) ≤ V * (J * (2 * m) ^ 2) := by gcongr
          _ = _ := by ring
      · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have e3 : (E : ℝ) ≤ m * √(V * J) + J := by
      have : (2 * E : ℝ) ≤ ((∑ v, |D v| : ℤ) : ℝ) + 2 * rs.length := by exact_mod_cast e1
      linarith
    have e4 : (T.length : ℝ) ≤ V + (m * √(V * J) + J) := by
      have : (T.length : ℝ) ≤ (Fintype.card α ^ b : ℕ) + E := by rw [← cV]; exact_mod_cast t3
      push_cast at this
      linarith
    have e5 : (si.length : ℝ) ≤ 2 * J := by
      have : (si.length : ℝ) ≤ 2 * rs.length := by exact_mod_cast b4
      linarith
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have e6 : (t.length : ℝ) ≤ b := by exact_mod_cast ht.le
    have : (qs.length : ℝ) ≤ k + 1 := by
      rw [l1, l2]
      push_cast
      refine le_trans ?_ hk
      have f1 := mul_le_mul_of_nonneg_left e4 hb0.le
      have f2 := mul_le_mul_of_nonneg_left e5 hb0.le
      linarith
    exact_mod_cast this
  · rw [flatten_append, flatten_append, s3]
  · intro h
    have h1 : (B ++ singles x).flatten = [] := by rw [flatten_append, ← s3, ← flatten_append, h]
    have := p3.flatten
    rw [hqw, flatten_append, h, h1] at this
    exact hw (by simpa using this)

end Tangrams
