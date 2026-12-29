import Tangrams.Basic

/-! # Arrows and trails

A pair of neighbouring blocks is an arrow between two vertices. `trails` divides arrows into few trails,
`sides` puts the pieces of trails on two sides, `balance` joins the blocks of each run into pairs in one of
two ways so that the excesses stay small. -/

namespace Tangrams
open List
variable {α β : Type*}

/-! ## Trails -/

/-- The arrows of the trail from `a` through the vertices `t`. -/
def ed : β → List β → List (β × β)
  | _, [] => []
  | a, c :: t => (a, c) :: ed c t

/-- The last vertex of the trail from `a` through the vertices `t`. -/
def last : β → List β → β
  | a, [] => a
  | _, c :: t => last c t

theorem ed_append (a : β) (t s : List β) : ed a (t ++ s) = ed a t ++ ed (last a t) s := by
  induction t generalizing a with
  | nil => rfl
  | cons c t ih => simp [ed, last, ih]

theorem last_append (a : β) (t s : List β) : last a (t ++ s) = last (last a t) s := by
  induction t generalizing a with
  | nil => rfl
  | cons c t ih => simp [last, ih]

@[simp] theorem length_ed (a : β) (t : List β) : (ed a t).length = t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons c t ih => simp [ed, ih]

section
variable [DecidableEq β]

/-- The excess of a vertex: arrows that begin there minus arrows that end there. -/
def exc (ar : List (β × β)) (v : β) : ℤ := (ar.map Prod.fst).count v - (ar.map Prod.snd).count v

@[simp] theorem exc_nil (v : β) : exc [] v = 0 := by simp [exc]

theorem exc_append (x y : List (β × β)) (v : β) : exc (x ++ y) v = exc x v + exc y v := by
  simp only [exc, map_append, count_append]; push_cast; ring

theorem exc_cons (e : β × β) (y : List (β × β)) (v : β) :
    exc (e :: y) v = (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0) + exc y v := by
  simp only [exc, map_cons, count_cons, beq_iff_eq]; push_cast; ring

theorem exc_perm {x y : List (β × β)} (h : x.Perm y) (v : β) : exc x v = exc y v := by
  simp only [exc, (h.map _).count_eq]

theorem exc_ed (a : β) (t : List β) (v : β) :
    exc (ed a t) v = (if a = v then 1 else 0) - (if last a t = v then 1 else 0) := by
  induction t generalizing a with
  | nil => rw [ed, exc_nil]; exact (sub_self _).symm
  | cons c t ih => rw [ed, last, exc_cons, ih]; ring

theorem exc_trails (T : List (β × List β)) (v : β) :
    exc (T.map fun c => ed c.1 c.2).flatten v =
      ((T.map Prod.fst).count v : ℤ) - (T.map fun c => last c.1 c.2).count v := by
  induction T with
  | nil => simp
  | cons c T ih =>
    rw [map_cons, flatten_cons, exc_append, ih, exc_ed]
    simp only [map_cons, count_cons, beq_iff_eq]; push_cast; ring

/-- **Trails.** Arrows can be divided into at most `V + ∑ |excess|` trails. -/
theorem trails [Fintype β] (ar : List (β × β)) :
    ∃ T : List (β × List β), (∀ c ∈ T, c.2 ≠ []) ∧ (T.map fun c => ed c.1 c.2).flatten.Perm ar ∧
      (T.length : ℤ) ≤ Fintype.card β + ∑ v, |exc ar v| := by
  classical
  let P : ℕ → Prop := fun n => ∃ T : List (β × List β), (∀ c ∈ T, c.2 ≠ []) ∧
    (T.map fun c => ed c.1 c.2).flatten.Perm ar ∧ T.length = n
  have h0 : ∃ n, P n := by
    refine ⟨ar.length, ar.map (fun e => (e.1, [e.2])), by simp, ?_, by simp⟩
    refine Perm.of_eq ?_
    induction ar with
    | nil => rfl
    | cons e ar ih => simp_all [ed]
  obtain ⟨T, h1, h2, h3⟩ := Nat.find_spec h0
  refine ⟨T, h1, h2, ?_⟩
  have hv : ∀ v, exc ar v = ((T.map Prod.fst).count v : ℤ) - (T.map fun c => last c.1 c.2).count v :=
    fun v => by rw [← exc_perm h2, exc_trails]
  have hs : ∀ v, ((T.map Prod.fst).count v : ℤ) ≤ 1 + |exc ar v| := by
    intro v
    by_cases he : (T.map fun c => last c.1 c.2).count v = 0
    · have := le_abs_self (exc ar v)
      have h4 := hv v
      rw [he] at h4
      push_cast at h4
      linarith
    by_contra hlt
    have h4 : 2 ≤ (T.map Prod.fst).count v := by
      have := abs_nonneg (exc ar v)
      omega
    obtain ⟨c', hc', e'⟩ := mem_map.mp (count_pos_iff.mp (Nat.pos_of_ne_zero he))
    obtain ⟨T1, T2, rfl⟩ := append_of_mem hc'
    have h5 : v ∈ (T1 ++ T2).map Prod.fst := by
      rw [← count_pos_iff]
      have : ((T1 ++ c' :: T2).map Prod.fst).count v ≤ ((T1 ++ T2).map Prod.fst).count v + 1 := by
        simp only [map_append, map_cons, count_append, count_cons]
        split_ifs <;> omega
      omega
    obtain ⟨c, hc, e⟩ := mem_map.mp h5
    obtain ⟨S1, S2, e2⟩ := append_of_mem hc
    refine Nat.find_min h0 (m := (S1 ++ S2).length + 1) ?_
      ⟨(c'.1, c'.2 ++ c.2) :: (S1 ++ S2), ?_, ?_, rfl⟩
    · rw [← h3]
      have := congrArg length e2
      simp only [length_append, length_cons] at this ⊢
      omega
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · simp [h1 c' hc']
      · refine h1 x ?_
        have : x ∈ T1 ++ T2 := by
          rw [e2]
          rcases mem_append.mp hx with h | h <;> simp [h]
        rcases mem_append.mp this with h | h <;> simp [h]
    · refine Perm.trans ?_ h2
      have p1 : (T1 ++ c' :: T2).Perm (c' :: c :: (S1 ++ S2)) :=
        perm_middle.trans (Perm.cons _ (e2 ▸ perm_middle))
      refine Perm.trans ?_ (p1.map _).flatten.symm
      refine Perm.of_eq ?_
      simp only [map_cons, flatten_cons, ed_append, e', e, append_assoc]
  have hc : (T.length : ℤ) = ∑ v, ((T.map Prod.fst).count v : ℤ) := by
    have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (T.map Prod.fst : Multiset β))
      (fun _ _ => Finset.mem_univ _)
    simp only [Multiset.coe_count, Multiset.coe_card, length_map] at this
    rw [← this]; push_cast; rfl
  rw [hc]
  refine (Finset.sum_le_sum fun v _ => hs v).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp

end

/-! ## The two sides -/

/-- The piece of an arrow. -/
def pw (f : β → List α) (e : β × β) : List α := f e.1 ++ f e.2

private theorem sides_aux (f : β → List α) {b : ℕ} (hb : 0 < b) (hf : ∀ v, (f v).length = b) :
    ∀ (t : List β) (a : β), t ≠ [] →
    ∃ (z : List α) (r : List (List α)) (G : List (List (List α))) (A B : List (List α)) (s : List α),
      (ed a t).map (pw f) = (f a ++ z ++ r.flatten) :: G.map flatten ∧
      (r ++ G.flatten).Perm (A ++ B ++ singles s) ∧ z ++ A.flatten = B.flatten ∧ [] ∉ A ∧ [] ∉ B ∧
      A.length + B.length + 1 ≤ t.length ∧ s.length = b := by
  intro t
  induction t with
  | nil => intro a h; exact absurd rfl h
  | cons c t ih =>
    intro a _
    by_cases ht : t = []
    · subst ht
      exact ⟨[], singles (f c), [], [], [], f c, by simp [ed, pw], by simp, by simp, by simp, by simp,
        by simp, hf c⟩
    · obtain ⟨z, r, G, A, B, s, h1, h2, h3, h4, h5, h6, h7⟩ := ih c ht
      have hc : f c ++ z ≠ [] := by
        intro h
        have := congrArg length h
        rw [length_append, hf] at this
        simp at this
        omega
      refine ⟨f c, [], ((f c ++ z) :: r) :: G, B, (f c ++ z) :: A, s, ?_, ?_, ?_, h5, ?_, ?_, h7⟩
      · rw [ed, map_cons, h1]
        simp [pw]
      · simp only [nil_append, flatten_cons, cons_append]
        refine (h2.cons _).trans ?_
        rw [← Multiset.coe_eq_coe]
        simp only [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
        abel
      · rw [flatten_cons, append_assoc, h3]
      · rw [mem_cons, not_or]
        exact ⟨hc.symm, h4⟩
      · simp only [length_cons]; omega

/-- **The pieces of a trail** can be divided further so that, apart from `2 b` single letters, they form
two equal sides. -/
theorem sides (f : β → List α) {b : ℕ} (hb : 0 < b) (hf : ∀ v, (f v).length = b)
    (a : β) (t : List β) (ht : t ≠ []) :
    ∃ (G : List (List (List α))) (A B : List (List α)) (s : List α),
      (ed a t).map (pw f) = G.map flatten ∧ G.flatten.Perm (A ++ B ++ singles s) ∧
      A.flatten = B.flatten ∧ [] ∉ A ∧ [] ∉ B ∧ A.length + B.length ≤ (ed a t).length ∧
      s.length = 2 * b := by
  obtain ⟨z, r, G, A, B, s, h1, h2, h3, h4, h5, h6, h7⟩ := sides_aux f hb hf t a ht
  have key : ∀ y : List (List α), y.flatten = z → [] ∉ y → y.length ≤ 1 → ∃ (G : List (List (List α)))
      (A B : List (List α)) (s : List α),
      (ed a t).map (pw f) = G.map flatten ∧ G.flatten.Perm (A ++ B ++ singles s) ∧
      A.flatten = B.flatten ∧ [] ∉ A ∧ [] ∉ B ∧ A.length + B.length ≤ (ed a t).length ∧
      s.length = 2 * b := by
    intro y hy1 hy2 hy3
    refine ⟨(singles (f a) ++ y ++ r) :: G, y ++ A, B, f a ++ s, ?_, ?_, ?_, ?_, h5, ?_, ?_⟩
    · rw [h1]
      simp [hy1]
    · rw [flatten_cons, append_assoc]
      refine (h2.append_left _).trans ?_
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, singles_append]
      abel
    · rw [flatten_append, hy1, h3]
    · rw [mem_append, not_or]; exact ⟨hy2, h4⟩
    · rw [length_append, length_ed]; omega
    · rw [length_append, hf, h7]; omega
  by_cases hz : z = []
  · exact key [] (by simp [hz]) (by simp) (by simp)
  · exact key [z] (by simp) (by simpa using Ne.symm hz) (by simp)

theorem sides_all (f : β → List α) {b : ℕ} (hb : 0 < b) (hf : ∀ v, (f v).length = b)
    (T : List (β × List β)) (hT : ∀ c ∈ T, c.2 ≠ []) :
    ∃ (G : List (List (List α))) (A B : List (List α)) (s : List α),
      (T.map fun c => ed c.1 c.2).flatten.map (pw f) = G.map flatten ∧
      G.flatten.Perm (A ++ B ++ singles s) ∧ A.flatten = B.flatten ∧ [] ∉ A ∧ [] ∉ B ∧
      A.length + B.length ≤ (T.map fun c => ed c.1 c.2).flatten.length ∧
      s.length = 2 * b * T.length := by
  induction T with
  | nil => exact ⟨[], [], [], [], by simp⟩
  | cons c T ih =>
    obtain ⟨G, A, B, s, h1, h2, h3, h4, h5, h6, h7⟩ := ih fun c hc => hT c (mem_cons_of_mem _ hc)
    obtain ⟨G', A', B', s', h1', h2', h3', h4', h5', h6', h7'⟩ := sides f hb hf c.1 c.2 (hT c (by simp))
    refine ⟨G' ++ G, A' ++ A, B' ++ B, s' ++ s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_cons, flatten_cons, map_append, h1, h1', map_append]
    · rw [flatten_append]
      refine (h2'.append h2).trans ?_
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, singles_append]
      abel
    · rw [flatten_append, flatten_append, h3, h3']
    · rw [mem_append, not_or]; exact ⟨h4', h4⟩
    · rw [mem_append, not_or]; exact ⟨h5', h5⟩
    · simp only [map_cons, flatten_cons, length_append] at h6 ⊢; omega
    · rw [length_append, h7, h7', length_cons]; ring

/-! ## Two ways to join the blocks of a run -/

/-- Join first with second, third with fourth and so on. -/
def arr : List β → List (β × β)
  | a :: c :: t => (a, c) :: arr t
  | _ => []

/-- The block that remains single. -/
def one : List β → List β
  | _ :: _ :: t => one t
  | l => l

theorem arr_way (f : β → List α) : ∀ r : List β, ∃ ps : List (List α),
    ps.flatten = (r.map f).flatten ∧ ps.Perm ((arr r).map (pw f) ++ (one r).map f)
  | [] => ⟨[], by simp [arr, one]⟩
  | [a] => ⟨[f a], by simp [arr, one]⟩
  | a :: c :: t => by
    obtain ⟨ps, h1, h2⟩ := arr_way f t
    exact ⟨pw f (a, c) :: ps, by simp [h1, pw], by simpa [arr, one] using h2⟩

theorem length_one_le : ∀ r : List β, (one r).length ≤ 1
  | [] => by simp [one]
  | [a] => by simp [one]
  | a :: c :: t => by simpa [one] using length_one_le t

theorem length_arr : ∀ r : List β, 2 * (arr r).length ≤ r.length
  | [] => by simp [arr]
  | [a] => by simp [arr]
  | a :: c :: t => by
    have := length_arr t
    simp only [arr, length_cons]; omega

section
variable [DecidableEq β]

/-- The excesses of the two ways telescope. -/
theorem exc_sum (t : List β) (a v : β) :
    exc (arr (a :: t)) v + exc (arr t) v =
      (if a = v then 1 else 0) - (if last a t = v then 1 else 0) := by
  induction t generalizing a with
  | nil => rw [arr, arr, exc_nil, add_zero]; exact (sub_self _).symm; all_goals simp
  | cons c t ih =>
    have := ih c
    rw [arr, exc_cons, last]
    linarith

variable [Fintype β]

theorem sum_ite (a : β) : ∑ v, |(if a = v then (1 : ℤ) else 0)| = 1 := by
  have : ∀ v, |(if a = v then (1 : ℤ) else 0)| = if a = v then 1 else 0 := by
    intro v; split_ifs <;> simp
  simp [this]

theorem sum_exc_le (ar : List (β × β)) : ∑ v, |exc ar v| ≤ 2 * ar.length := by
  induction ar with
  | nil => simp
  | cons e ar ih =>
    calc ∑ v, |exc (e :: ar) v|
        ≤ ∑ v, (|(if e.1 = v then (1 : ℤ) else 0)| + |(if e.2 = v then (1 : ℤ) else 0)| + |exc ar v|) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [exc_cons]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite, sum_ite, length_cons]
          push_cast
          linarith

omit [DecidableEq β] in
theorem sum_sq_le (x : β → ℤ) : ∑ v, x v ^ 2 ≤ (∑ v, |x v|) ^ 2 := by
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun v => |x v|) (fun v _ => abs_nonneg _)
  simpa only [sq_abs] using this

/-- **Balance.** The way to join the blocks can be chosen in each run so that the excesses are
`(D + S) / 2` with `∑ |S| ≤ 2 J` and `∑ D² ≤ J (2 m)²`, where `J` is the number of runs. -/
theorem balance (f : β → List α) (m : ℕ) (rs : List (List β)) (h : ∀ r ∈ rs, r.length ≤ m) :
    ∃ (ps : List (List α)) (ar : List (β × β)) (si : List β) (D S : β → ℤ),
      ps.flatten = (rs.flatten.map f).flatten ∧ ps.Perm (ar.map (pw f) ++ si.map f) ∧
      2 * ar.length ≤ rs.flatten.length ∧ si.length ≤ 2 * rs.length ∧
      (∀ v, 2 * exc ar v = D v + S v) ∧ ∑ v, |S v| ≤ 2 * rs.length ∧
      ∑ v, D v ^ 2 ≤ rs.length * (2 * m) ^ 2 := by
  induction rs with
  | nil => exact ⟨[], [], [], 0, 0, by simp⟩
  | cons r rs ih =>
    obtain ⟨ps, ar, si, D, S, h1, h2, h3, h4, h5, h6, h7⟩ := ih fun r hr => h r (mem_cons_of_mem _ hr)
    have hr := h r (by simp)
    -- the two ways
    have w1 : ∃ (p : List (List α)) (s : List β), p.flatten = (r.map f).flatten ∧
        p.Perm ((arr r).map (pw f) ++ s.map f) ∧ s.length ≤ 2 :=
      let ⟨p, e1, e2⟩ := arr_way f r
      ⟨p, one r, e1, e2, (length_one_le r).trans (by norm_num)⟩
    have w2 : ∃ (p : List (List α)) (s : List β), p.flatten = (r.map f).flatten ∧
        p.Perm ((arr r.tail).map (pw f) ++ s.map f) ∧ s.length ≤ 2 := by
      cases r with
      | nil => exact w1
      | cons a t =>
        obtain ⟨p, e1, e2⟩ := arr_way f t
        refine ⟨f a :: p, a :: one t, by simp [e1], ?_, ?_⟩
        · refine (e2.cons (f a)).trans ?_
          rw [map_cons]
          exact perm_middle.symm
        · have := length_one_le t
          rw [length_cons]; omega
    have l1 := length_arr r
    have l2 := length_arr r.tail
    have l3 : r.tail.length ≤ r.length := by simp
    set x : β → ℤ := fun v => exc (arr r) v - exc (arr r.tail) v with hx
    set τ : β → ℤ := fun v => exc (arr r) v + exc (arr r.tail) v with hτ
    have hτ1 : ∑ v, |τ v| ≤ 2 := by
      cases r with
      | nil => simp [hτ, arr]
      | cons a t =>
        calc ∑ v, |τ v| ≤ ∑ v, (|(if a = v then (1 : ℤ) else 0)| + |(if last a t = v then (1 : ℤ) else 0)|) := by
              refine Finset.sum_le_sum fun v _ => ?_
              simp only [hτ, tail_cons]
              rw [exc_sum]
              exact abs_sub _ _
          _ = 2 := by rw [Finset.sum_add_distrib, sum_ite, sum_ite]; norm_num
    have hx1 : ∑ v, x v ^ 2 ≤ (2 * m) ^ 2 := by
      refine (sum_sq_le x).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => abs_nonneg _) ?_ 2)
      calc ∑ v, |x v| ≤ ∑ v, (|exc (arr r) v| + |exc (arr r.tail) v|) :=
            Finset.sum_le_sum fun v _ => abs_sub _ _
        _ ≤ 2 * (arr r).length + 2 * (arr r.tail).length := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (sum_exc_le _) (sum_exc_le _)
        _ ≤ _ := by
            have : 2 * (arr r).length + 2 * (arr r.tail).length ≤ 2 * m := by omega
            exact_mod_cast this
    have hS : ∑ v, |S v + τ v| ≤ 2 * (r :: rs).length := by
      calc _ ≤ ∑ v, (|S v| + |τ v|) := Finset.sum_le_sum fun v _ => abs_add_le _ _
        _ ≤ _ := by rw [Finset.sum_add_distrib, length_cons]; push_cast; linarith
    by_cases hs : ∑ v, D v * x v ≤ 0
    · obtain ⟨p, s, e1, e2, e3⟩ := w1
      refine ⟨p ++ ps, arr r ++ ar, s ++ si, fun v => D v + x v, fun v => S v + τ v, ?_, ?_, ?_, ?_, ?_,
        hS, ?_⟩
      · simp [e1, h1]
      · refine (e2.append h2).trans ?_
        rw [← Multiset.coe_eq_coe]
        simp only [← Multiset.coe_add, map_append]
        abel
      · simp only [length_append, flatten_cons]; omega
      · simp only [length_append, length_cons]; omega
      · intro v
        rw [exc_append, mul_add, h5]
        simp only [hx, hτ]; ring
      · have : ∑ v, (D v + x v) ^ 2 = ∑ v, D v ^ 2 + 2 * ∑ v, D v * x v + ∑ v, x v ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [this, length_cons]
        push_cast
        linarith
    · obtain ⟨p, s, e1, e2, e3⟩ := w2
      refine ⟨p ++ ps, arr r.tail ++ ar, s ++ si, fun v => D v - x v, fun v => S v + τ v, ?_, ?_, ?_, ?_, ?_,
        hS, ?_⟩
      · simp [e1, h1]
      · refine (e2.append h2).trans ?_
        rw [← Multiset.coe_eq_coe]
        simp only [← Multiset.coe_add, map_append]
        abel
      · simp only [length_append, flatten_cons]; omega
      · simp only [length_append, length_cons]; omega
      · intro v
        rw [exc_append, mul_add, h5]
        simp only [hx, hτ]; ring
      · have : ∑ v, (D v - x v) ^ 2 = ∑ v, D v ^ 2 - 2 * ∑ v, D v * x v + ∑ v, x v ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [this, length_cons]
        push_cast
        linarith

end

end Tangrams
