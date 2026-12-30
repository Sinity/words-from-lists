import Races30.OpenM

/-! Overlap counts for the opening `Z`. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap)

variable {k s : ℕ} {C : ℕ → ℤ} {b : ℤ}

/-- The best reply `C(m+2)` to `Z`. -/
def zB (k : ℕ) : ℕ → ℤ := fun i =>
  if i = 0 then ((k / 2 + 1 : ℕ) : ℤ) else if i % 2 = 1 then ((i / 2 : ℕ) : ℤ)
  else if i = 2 then ((k / 2 : ℕ) : ℤ) else ((k / 2 + i / 2 : ℕ) : ℤ)

lemma zB_eq (hk : k % 2 = 1) : ∀ i < k, ins k (zW k) ((k / 2 + 1 : ℕ) : ℤ) i = zB k i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [ins_zW hk hi]
    simp only [zB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    split_ifs <;> omega

lemma ranks_zB (hk : k % 2 = 1) (h5 : 5 ≤ k) : Ranks k (zB k) := by
  have h := ranks_ins (ranks_zW hk) (b := ((k / 2 + 1 : ℕ) : ℤ)) (by omega) (by omega)
  have e := zB_eq hk
  exact ⟨fun i hi => e i hi ▸ h.nonneg i hi, fun i hi => e i hi ▸ h.lt i hi,
    fun i hi j hj q => h.inj i hi j hj (by rw [e i hi, e j hj, q])⟩

lemma z_loss1 (hk : k % 2 = 1) (h7 : 7 ≤ k) : ∀ j, 0 < j → j + 2 < k → ¬ overlap (zW k) (zB k) k j := by
  intro j j0 jk o
  have h1 := o 0 1 (by omega) (by omega)
  have h2 := o 0 2 (by omega) (by omega)
  simp only [zW, zB] at h1 h2
  split_ifs at h1 h2 <;> omega

lemma z_loss2 (hk : k % 2 = 1) (h7 : 7 ≤ k) : ∀ j, 0 < j → j + 1 < k → ¬ overlap (zB k) (zB k) k j := by
  intro j j0 jk o
  have h1 := o 0 1 (by omega) (by omega)
  by_cases e : j % 2 = 1
  · simp only [zB] at h1; split_ifs at h1 <;> omega
  · have h2 := o 0 2 (by omega) (by omega)
    simp only [zB] at h2; split_ifs at h2 <;> omega

lemma z_self_odd (hk : k % 2 = 1) {j : ℕ} (h : j % 2 = 1) (jk : j + 1 < k) : ¬ overlap (zW k) (zW k) k j := by
  intro o
  have h1 := o 0 1 (by omega) (by omega)
  simp only [zW] at h1; split_ifs at h1 <;> omega

lemma z_pred_even (hk : k % 2 = 1) (pre : overlap C (zW k) k 1) {j : ℕ} (h : j % 2 = 0) (j0 : 0 < j)
    (jk : j + 1 < k) : ¬ overlap C (zW k) k j := by
  intro o
  have h1 := o 0 1 (by omega) (by omega)
  have h2 := pre (j - 1) j (by omega) (by omega)
  rw [show j - 1 + 1 = 0 + j by omega, show j + 1 = 1 + j by omega, h1] at h2
  simp only [zW] at h2; split_ifs at h2 <;> omega

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

lemma card_prog (n a : ℕ) : ((Finset.range n).image fun t => a + 2 * t).card = n := by
  rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]

lemma mem_prog {n a p : ℕ} : p ∈ (Finset.range n).image (fun t => a + 2 * t) ↔ ∃ t < n, a + 2 * t = p := by simp

/-- `Z → Z` at an even shift. -/
lemma z_self (hk : k % 2 = 1) {i : ℕ} (i0 : 0 < i) (h : 2 * i + 2 < k) :
    ov μ k (2 * i) (zW k) (zW k) ≤ ((2 * i).choose i : ℕ) * wt k (2 * i) := by
  have := sub_choose μ (k := k) (s := 2 * i) (by omega) (E := lap k (2 * i) (up (zW k)) (up (zW k))) Subset.rfl
    ((Finset.range i).image fun t => 1 + 2 * t) ((Finset.range i).image fun t => (k + 1) + 2 * t)
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hp; omega)
    (fun q hq => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hq; omega)
    (fun p hp q h1 h2 => by
      by_cases pe : p % 2 = 0
      · refine .inr (.inl (lap_below (by omega) hp h1 h2 (c := 2 * i) le_rfl (by omega) ?_ ?_))
        · simp only [zW]; split_ifs <;> omega
        · simp only [zW]; split_ifs <;> omega
      by_cases qe : q % 2 = 0
      · exact .inl ⟨mem_prog.mpr ⟨p / 2, by omega, by omega⟩, mem_prog.mpr ⟨(q - (k + 1)) / 2, by omega, by omega⟩⟩
      · refine .inr (.inl (lap_below (by omega) hp h1 h2 (c := 2 * i + 1) (by omega) (by omega) ?_ ?_))
        · simp only [zW]; split_ifs <;> omega
        · simp only [zW]; split_ifs <;> omega)
  rw [card_prog, card_prog, ← two_mul] at this
  exact this

/-- `C(b) → Z` at an odd shift. -/
lemma z_pred (hk : k % 2 = 1) (pre : overlap C (zW k) k 1) {i : ℕ} (h : 2 * i + 2 < k) :
    ov μ k (2 * i + 1) C (zW k) ≤ ((2 * i + 1).choose i * (2 * i + 2) : ℕ) * wt k (2 * i + 1) := by
  have := sub_choose2 μ (k := k) (s := 2 * i + 1) (by omega) (E := lap k (2 * i + 1) (up C) (up (zW k))) Subset.rfl
    ((Finset.range i).image fun t => 2 + 2 * t) ((Finset.range (i + 1)).image fun t => k + 2 * t)
    {0} (Finset.Ico k (k + (2 * i + 1)))
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hp; omega)
    (fun q hq => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hq; omega) (by simp) (by simp)
    (fun p hp q h1 h2 => by
      by_cases p0 : p = 0
      · exact .inr (.inl ⟨by simp [p0], Finset.mem_Ico.mpr ⟨h1, h2⟩⟩)
      by_cases pe : p % 2 = 1
      · refine .inr (.inr (.inl (lap_below (by omega) hp h1 h2 (c := 2 * i + 1) le_rfl (by omega) ?_ ?_)))
        · have := (pre (p - 1) (2 * i) (by omega) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
          rwa [show p - 1 + 1 = p by omega] at this
        · simp only [zW]; split_ifs <;> omega
      by_cases qe : q % 2 = 1
      · exact .inl ⟨mem_prog.mpr ⟨p / 2 - 1, by omega, by omega⟩, mem_prog.mpr ⟨(q - k) / 2, by omega, by omega⟩⟩
      · refine .inr (.inr (.inl (lap_below (by omega) hp h1 h2 (c := 2 * i + 1 + 1) (by omega) (by omega) ?_ ?_)))
        · have := (pre (p - 1) (2 * i + 1) (by omega) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
          rwa [show p - 1 + 1 = p by omega] at this
        · simp only [zW]; split_ifs <;> omega)
  rw [card_prog, card_prog, Finset.card_singleton, Nat.card_Ico, show i + (i + 1) = 2 * i + 1 by omega,
    Nat.choose_one_right, show 1 + (k + (2 * i + 1) - k) = 2 * i + 2 by omega] at this
  exact this

/-- Rotation `→ Z` at shift three. -/
lemma z_rot3 (hk : k % 2 = 1) (h9 : 9 ≤ k) (pre : overlap C (zW k) k 1) (hC : ∀ i < k, C i = rot k (zW k) i) :
    ov μ k 3 C (zW k) ≤ 6 * wt k 3 := by
  have := sub_choose μ (k := k) (s := 3) (by omega) (E := lap k 3 (up C) (up (zW k))) Subset.rfl
    ((Finset.range 2).image fun t => 0 + 2 * t) ((Finset.range 2).image fun t => k + 2 * t)
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hp; omega)
    (fun q hq => by obtain ⟨t, ht, rfl⟩ := mem_prog.mp hq; omega)
    (fun p hp q h1 h2 => by
      by_cases pe : p % 2 = 1
      · have : p = 1 := by omega
        subst this
        refine .inr (.inl (lap_below (by omega) hp h1 h2 (c := 3) le_rfl (by omega) ?_ ?_))
        · exact (pre 0 2 (by omega) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
        · simp only [zW]; split_ifs <;> omega
      by_cases qe : q % 2 = 1
      · exact .inl ⟨mem_prog.mpr ⟨p / 2, by omega, by omega⟩, mem_prog.mpr ⟨(q - k) / 2, by omega, by omega⟩⟩
      · refine .inr (.inl (lap_below (by omega) hp h1 h2 (c := 4) (by omega) (by omega) ?_ ?_))
        · rw [hC p (by omega), hC 4 (by omega), show rot k (zW k) 4 = zW k 3 from rfl]
          rcases (show p = 0 ∨ p = 2 by omega) with rfl | rfl
          · rw [rot_zero]; simp only [zW]; split_ifs <;> first | omega | contradiction
          · rw [show rot k (zW k) 2 = zW k 1 from rfl]; simp only [zW]; split_ifs <;> first | omega | contradiction
        · simp only [zW]; split_ifs <;> omega)
  have c6 : (2 + 2).choose 2 = 6 := by decide
  rw [card_prog, card_prog, c6] at this
  exact_mod_cast this

/-- Ties do not matter. -/
lemma real_inj (E : Set (ℕ → ℝ)) : (law μ).real E ≤ (law μ).real (E ∩ {x | Function.Injective x}) := by
  have z : law μ {x | ¬ Function.Injective x} = 0 := no_ties μ
  have : law μ E ≤ law μ (E ∩ {x | Function.Injective x}) := by
    calc law μ E ≤ law μ ((E ∩ {x | Function.Injective x}) ∪ {x | ¬ Function.Injective x}) :=
          measure_mono fun x hx => by by_cases i : Function.Injective x; exacts [.inl ⟨hx, i⟩, .inr i]
      _ ≤ _ + 0 := by rw [← z]; exact measure_union_le _ _
      _ = _ := add_zero _
  exact ENNReal.toReal_mono (measure_ne_top _ _) this

/-- The decisive third coefficient: at most two direct overlaps for every `C(b)` other than the two candidates. -/
lemma z_three (hk : k % 2 = 1) (h9 : 9 ≤ k) (hC : Ranks k C) (pre : overlap C (zW k) k 1)
    (c1 : C 0 ≠ ((k / 2 : ℕ) : ℤ)) (c2 : C 0 ≠ ((k / 2 + 1 : ℕ) : ℤ)) :
    k ! * (law μ).real (near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3) ≤ 2 * wt k 3 := by
  have e := eq_ins (ranks_zW hk) hC (by omega) pre
  have f2 := e 2 (by omega)
  have f4 := e 4 (by omega)
  rw [show 2 = 1 + 1 from rfl, ins_zW hk (by omega)] at f2
  rw [show 4 = 3 + 1 from rfl, ins_zW hk (by omega)] at f4
  norm_num at f2 f4
  have sub : near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3 ⊆ lap k 3 (up C) (up (zW k)) := by
    rintro x ⟨h, -, hv⟩
    refine ⟨h.resolve_left fun h => ?_, hv⟩
    exact z_self_odd hk (j := 3) rfl (by omega) (overlap_of_nonempty ⟨x, h, hv⟩)
  -- a direct overlap has the first high entry below the new entries of middle rank
  have mid : ∀ x ∈ near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3 ∩ {x | Function.Injective x},
      x 2 < x k := by
    rintro x ⟨hx, inj⟩
    have hl := sub hx
    have r : ∀ i, i < k → ∀ j, j < k → (x (3 + i) < x (3 + j) ↔ zW k i < zW k j) := by
      intro i hi j hj
      rw [lap_right hl (by omega) (by omega) (by omega) (by omega)]; simp [up]
    have l : ∀ i, i + 1 < k → ∀ j, j + 1 < k → (x (1 + i) < x (1 + j) ↔ zW k i < zW k j) := by
      intro i hi j hj
      have := hl.1 (1 + i) (by omega) (1 + j) (by omega)
      rw [this]
      simpa [up, add_comm] using pre i j hi hj
    by_contra c
    have xne : x k ≠ x 2 := fun h => by have := inj h; omega
    have c' : x k < x 2 := lt_of_le_of_ne (not_lt.mp c) xne
    refine hx.2.1 1 one_pos (by omega) (.inl ?_)
    have x13 := (l 0 (by omega) 2 (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
    have x3k := (r 0 (by omega) (k - 3) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
    rw [show 3 + (k - 3) = k by omega] at x3k
    simp only [Nat.reduceAdd] at x13 x3k
    -- the entry at `k` lies above the low entries and below the high ones
    have last : ∀ p, p + 1 < k → (p % 2 = 0 → x (1 + p) < x k) ∧ (p % 2 = 1 → x k < x (1 + p)) := by
      intro p hp
      constructor
      · intro pe
        by_cases p0 : p = 0
        · subst p0; exact x13.trans x3k
        · have := (r (p - 2) (by omega) (k - 3) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
          rwa [show 3 + (p - 2) = 1 + p by omega, show 3 + (k - 3) = k by omega] at this
      · intro po
        by_cases p1 : p = 1
        · subst p1; exact c'
        · have := (r (k - 3) (by omega) (p - 2) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
          rwa [show 3 + (p - 2) = 1 + p by omega, show 3 + (k - 3) = k by omega] at this
    intro p hp q hq
    simp only [shift, up, Int.cast_lt]
    by_cases p1 : p + 1 < k
    · by_cases q1 : q + 1 < k
      · exact l p p1 q q1
      · have qe : q = k - 1 := by omega
        subst qe
        rw [show 1 + (k - 1) = k by omega]
        by_cases pe : p % 2 = 0
        · exact iff_of_true ((last p p1).1 pe) (by simp only [zW]; split_ifs <;> omega)
        · exact iff_of_false ((last p p1).2 (by omega)).le.not_gt (by simp only [zW]; split_ifs <;> omega)
    · have pe : p = k - 1 := by omega
      subst pe
      by_cases q1 : q + 1 < k
      · rw [show 1 + (k - 1) = k by omega]
        by_cases qe : q % 2 = 0
        · exact iff_of_false ((last q q1).1 qe).le.not_gt (by simp only [zW]; split_ifs <;> omega)
        · exact iff_of_true ((last q q1).2 (by omega)) (by simp only [zW]; split_ifs <;> omega)
      · have qe : q = k - 1 := by omega
        subst qe
        simp
  have top : ∀ x ∈ near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3 ∩ {x | Function.Injective x},
      x k < x (k + 2) := fun x hx =>
    (lap_right (sub hx.1) (by omega) (by omega) (by omega) (by omega)).mpr (by
      simp only [up, Int.cast_lt, zW]; split_ifs <;> omega)
  have := sub_choose μ (k := k) (s := 3) (by omega)
    (E := near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3 ∩ {x | Function.Injective x})
    (fun x hx => sub hx.1) {0} {k + 1} (by simp) (by simp)
    (fun p hp q h1 h2 => by
      have via (c : ℕ) (c3 : 3 ≤ c) (ck : c < k) (h1' : C p < C c) (h2' : zW k (c - 3) < zW k (q - 3)) :
          ∀ x ∈ near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 3 ∩ {x | Function.Injective x}, x p < x q :=
        fun x hx => lap_below (by omega) hp h1 h2 c3 ck h1' h2' x (sub hx.1)
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
      · by_cases qe : q = k + 1
        · exact .inl (by simp [qe])
        right
        by_cases low : C 0 < ((k / 2 : ℕ) : ℤ)
        · left
          intro x hx
          have a : x 0 < x 2 := ((sub hx.1).1 0 (by omega) 2 (by omega)).mpr (by
            simp only [up, Int.cast_lt]; rw [f2]; split_ifs <;> omega)
          have b := mid x hx
          rcases (show q = k ∨ q = k + 2 by omega) with rfl | rfl
          · exact a.trans b
          · exact (a.trans b).trans (top x hx)
        · right
          intro x hx
          refine lap_above (by omega) hp h1 h2 (c := 4) (by omega) (by omega) ?_ ?_ x (sub hx.1)
          · rw [f4]; split_ifs <;> omega
          · rcases (show q = k ∨ q = k + 2 by omega) with rfl | rfl <;>
              simp only [zW] <;> split_ifs <;> first | omega | contradiction
      · refine .inr (.inl (via 3 le_rfl (by omega) ((pre 0 2 (by omega) (by omega)).mpr ?_) ?_))
        · simp only [zW]; split_ifs <;> omega
        · simp only [zW]; split_ifs <;> omega
      · right; left
        by_cases qe : q = k + 1
        · refine via 4 (by omega) (by omega) ((pre 1 3 (by omega) (by omega)).mpr ?_) ?_
          · simp only [zW]; split_ifs <;> omega
          · simp only [zW]; split_ifs <;> omega
        · intro x hx
          rcases (show q = k ∨ q = k + 2 by omega) with rfl | rfl
          · exact mid x hx
          · exact (mid x hx).trans (top x hx))
  refine (mul_le_mul_of_nonneg_left (real_inj μ _) (by positivity)).trans ?_
  simpa using this

/-- In the race against the rotation no overlap `→ Z` at shift two is direct. -/
lemma z_two_rot (hk : k % 2 = 1) (h9 : 9 ≤ k) (pre : overlap C (zW k) k 1) (hC : ∀ i < k, C i = rot k (zW k) i) :
    near (hit k (up (zW k)) (up C)) (typ k (up (zW k))) 2 = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨x, h, no, hv⟩
  rcases h with h | h
  swap
  · exact z_pred_even hk pre (j := 2) rfl two_pos (by omega) (overlap_of_nonempty ⟨x, h, hv⟩)
  refine no 1 one_pos (by omega) (.inr ?_)
  have hl : x ∈ lap k 2 (up (zW k)) (up (zW k)) := ⟨h, hv⟩
  have r : ∀ i, i < k → ∀ j, j < k → (x (2 + i) < x (2 + j) ↔ zW k i < zW k j) := by
    intro i hi j hj
    rw [lap_right hl (by omega) (by omega) (by omega) (by omega)]; simp [up]
  have l : ∀ i, i < k → ∀ j, j < k → (x i < x j ↔ zW k i < zW k j) := by
    intro i hi j hj; simpa [up] using h i hi j hj
  have x13 := (l 1 (by omega) 3 (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
  have x3k := (r 1 (by omega) (k - 2) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
  rw [show 2 + (k - 2) = k by omega] at x3k
  simp only [Nat.reduceAdd] at x3k
  have last : ∀ p, 0 < p → p < k → x p < x k := by
    intro p p0 hp
    by_cases p1 : p = 1
    · subst p1; exact x13.trans x3k
    · have := (r (p - 2) (by omega) (k - 2) (by omega)).mpr (by simp only [zW]; split_ifs <;> omega)
      rwa [show 2 + (p - 2) = p by omega, show 2 + (k - 2) = k by omega] at this
  intro p hp q hq
  simp only [shift, up, Int.cast_lt]
  rw [hC p hp, hC q hq]
  have val : ∀ p, p + 1 < k → rot k (zW k) p = if p % 2 = 0 then ((k / 2 + p / 2 : ℕ) : ℤ) else ((p / 2 : ℕ) : ℤ) := by
    intro p hp
    simp only [rot, zW]; split_ifs <;> omega
  have valk : rot k (zW k) (k - 1) = ((k - 1 : ℕ) : ℤ) := by simp only [rot, zW]; split_ifs <;> omega
  by_cases p1 : p + 1 < k
  · by_cases q1 : q + 1 < k
    · rw [l _ (by omega) _ (by omega), val p p1, val q q1]
      simp only [zW]; split_ifs <;> omega
    · have qe : q = k - 1 := by omega
      subst qe
      rw [show 1 + (k - 1) = k by omega, valk, val p p1]
      exact iff_of_true (last _ (by omega) (by omega)) (by split_ifs <;> omega)
  · have pe : p = k - 1 := by omega
    subst pe
    by_cases q1 : q + 1 < k
    · rw [show 1 + (k - 1) = k by omega, valk, val q q1]
      exact iff_of_false (last _ (by omega) (by omega)).le.not_gt (by split_ifs <;> omega)
    · have qe : q = k - 1 := by omega
      subst qe; simp

/-! ### Explicit orders -/

lemma z_near1 (hk : k % 2 = 1) (h9 : 7 ≤ k) :
    1 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up (zW k)) (up (zB k))) (typ k (up (zW k))) 1) := by
  let f : Fin 1 → ℕ → ℤ := fun _ i => if i = 0 then 2 * ((k / 2 + 1 : ℕ) : ℤ) + 1 else
    if i % 2 = 1 then 2 * ((i / 2 : ℕ) : ℤ) else 2 * ((k / 2 + i / 2 : ℕ) : ℤ)
  have := le_near μ (k := k) (s := 1) (a := zW k) (b := zB k) (v := zW k) f ?_ ?_ ?_ ?_ ?_
  · simpa using this
  · intro _ p hp q hq e
    simp only [f] at e
    split_ifs at e <;> omega
  · intro _; right
    intro p hp q hq
    simp only [f, zB]; split_ifs <;> omega
  · intro _ t; omega
  · intro _ p hp q hq
    simp only [f, zW]; split_ifs <;> omega
  · intro i j ij; omega

lemma z_near2 (hk : k % 2 = 1) (h9 : 7 ≤ k) :
    2 * wt k 2 ≤ k ! * (law μ).real (near (hit k (up (zW k)) (up (zB k))) (typ k (up (zW k))) 2) := by
  let f : Fin 2 → ℕ → ℤ := fun c i => if i = k + 1 then 10 * k + 1 + 2 * (c : ℕ) else
    if i % 2 = 0 then i else 10 * k + 2 * i
  refine le_near μ (k := k) (s := 2) (c := 2) f ?_ ?_ ?_ ?_ ?_
  · intro c p hp q hq e
    have := c.2
    simp only [f] at e
    split_ifs at e <;> omega
  · intro c; left
    have := c.2
    intro p hp q hq
    simp only [f, zW]; split_ifs <;> omega
  · intro c t t0 t2
    have t1 : t = 1 := by omega
    subst t1
    have := c.2
    constructor
    · intro h
      have := h 0 (by omega) 1 (by omega)
      simp only [f, zW] at this
      split_ifs at this <;> omega
    · intro h
      have := h 0 (by omega) 2 (by omega)
      simp only [f, zB] at this
      split_ifs at this <;> omega
  · intro c p hp q hq
    have := c.2
    simp only [f, zW]; split_ifs <;> omega
  · intro i j ij
    have : (i : ℕ) = 0 ∧ (j : ℕ) = 1 := by omega
    refine ⟨k + 1, by omega, 1, by omega, ?_⟩
    simp only [f, this.1, this.2, show 1 ≠ k + 1 by omega, ite_true, ite_false]
    omega

/-- The three orders of `C(m+2) → Z` at shift three. -/
def zf (k c : ℕ) : ℕ → ℤ := fun i => if i = 0 then 10 * k + 5 + 10 * c else if i = 2 then 10 * k else
    if i = k then 10 * k + 10 else if i = k + 2 then 10 * k + 20 else if i % 2 = 1 then i else 20 * k + i

lemma zf_first (hk : k % 2 = 1) {c p : ℕ} (hp : p < k) :
    (zf k c p = 10 * k + 5 + 10 * c ∧ zB k p = k / 2 + 1) ∨ (zf k c p = 10 * k ∧ zB k p = k / 2) ∨
    (∃ t : ℤ, zf k c p = 2 * t + 1 ∧ zB k p = t ∧ 0 ≤ t ∧ t < k / 2) ∨
    (∃ t : ℤ, zf k c p = 20 * k + 2 * t ∧ zB k p = k / 2 + t ∧ 2 ≤ t ∧ 2 * t < k) := by
  by_cases h0 : p = 0
  · left; subst h0; simp [zf, zB]
  by_cases h2 : p = 2
  · right; left; subst h2; simp [zf, zB]
  by_cases po : p % 2 = 1
  · right; right; left
    refine ⟨((p / 2 : ℕ) : ℤ), ?_, ?_, by omega, by omega⟩
    · simp only [zf, h0, h2, hp.ne, show p ≠ k + 2 by omega, po, ite_true, ite_false]; omega
    · simp only [zB, h0, po, ite_true, ite_false]
  · right; right; right
    refine ⟨((p / 2 : ℕ) : ℤ), ?_, ?_, by omega, by omega⟩
    · simp only [zf, h0, h2, hp.ne, show p ≠ k + 2 by omega, po, ite_false]; omega
    · simp only [zB, h0, h2, po, ite_false]; omega

lemma zf_second (hk : k % 2 = 1) (h9 : 7 ≤ k) {c p : ℕ} (hp : p < k) :
    (zf k c (3 + p) = 10 * k + 10 ∧ zW k p = k / 2 - 1) ∨ (zf k c (3 + p) = 10 * k + 20 ∧ zW k p = k / 2) ∨
    (∃ t : ℤ, zf k c (3 + p) = 2 * t + 3 ∧ zW k p = t ∧ 0 ≤ t ∧ t < k / 2 - 1) ∨
    (∃ t : ℤ, zf k c (3 + p) = 20 * k + 2 * t + 4 ∧ zW k p = k / 2 + 1 + t ∧ 0 ≤ t ∧ 2 * t < k) := by
  by_cases h0 : p = k - 3
  · left; subst h0
    rw [show 3 + (k - 3) = k by omega]
    refine ⟨?_, ?_⟩
    · simp only [zf, show k ≠ 0 by omega, show k ≠ 2 by omega, ite_true, ite_false]
    · simp only [zW, show (k - 3) % 2 = 0 by omega, ite_true]; omega
  by_cases h2 : p = k - 1
  · right; left; subst h2
    rw [show 3 + (k - 1) = k + 2 by omega]
    refine ⟨?_, ?_⟩
    · simp only [zf, show k + 2 ≠ 0 by omega, show k + 2 ≠ 2 by omega, show k + 2 ≠ k by omega, ite_true, ite_false]
    · simp only [zW, show (k - 1) % 2 = 0 by omega, ite_true]; omega
  by_cases po : p % 2 = 0
  · right; right; left
    refine ⟨((p / 2 : ℕ) : ℤ), ?_, ?_, by omega, by omega⟩
    · simp only [zf, show 3 + p ≠ 0 by omega, show 3 + p ≠ 2 by omega, show 3 + p ≠ k by omega,
        show 3 + p ≠ k + 2 by omega, show (3 + p) % 2 = 1 by omega, ite_true, ite_false]; omega
    · simp only [zW, po, ite_true]
  · right; right; right
    refine ⟨((p / 2 : ℕ) : ℤ), ?_, ?_, by omega, by omega⟩
    · simp only [zf, show 3 + p ≠ 0 by omega, show 3 + p ≠ 2 by omega, show 3 + p ≠ k by omega,
        show 3 + p ≠ k + 2 by omega, show (3 + p) % 2 ≠ 1 by omega, ite_false]; omega
    · simp only [zW, po, ite_false]; omega

lemma zf_inj (hk : k % 2 = 1) (h9 : 7 ≤ k) {c : ℕ} (hc : c < 3) {p q : ℕ} (hp : p < k + 3) (hq : q < k + 3)
    (e : zf k c p = zf k c q) : p = q := by
  have cl : ∀ p < k + 3, (p = 0 ∧ zf k c p = 10 * k + 5 + 10 * c) ∨ (p = 2 ∧ zf k c p = 10 * k) ∨
      (p = k ∧ zf k c p = 10 * k + 10) ∨ (p = k + 2 ∧ zf k c p = 10 * k + 20) ∨
      (p % 2 = 1 ∧ p < k ∧ zf k c p = p) ∨ (p % 2 = 0 ∧ 4 ≤ p ∧ zf k c p = 20 * k + p) := by
    intro p hp
    by_cases h0 : p = 0
    · left; subst h0; simp [zf]
    by_cases h2 : p = 2
    · right; left; subst h2; simp [zf]
    by_cases hk : p = k
    · right; right; left; subst hk; simp [zf, h0, h2]
    by_cases hk' : p = k + 2
    · right; right; right; left; subst hk'; simp [zf]; omega
    by_cases po : p % 2 = 1
    · right; right; right; right; left; exact ⟨po, by omega, by simp only [zf, h0, h2, hk, hk', po, ite_true, ite_false]⟩
    · right; right; right; right; right
      exact ⟨by omega, by omega, by simp only [zf, h0, h2, hk, hk', po, ite_false]⟩
  have a := cl p hp; have b := cl q hq
  rcases a with a | a | a | a | a | a <;> rcases b with b | b | b | b | b | b <;> omega

lemma z_near3 (hk : k % 2 = 1) (h9 : 7 ≤ k) :
    3 * wt k 3 ≤ k ! * (law μ).real (near (hit k (up (zW k)) (up (zB k))) (typ k (up (zW k))) 3) := by
  have first : ∀ c < 3, At k (zf k c) (zB k) 0 := by
    intro c hc p hp q hq
    rw [Nat.zero_add, Nat.zero_add]
    rcases zf_first hk (c := c) hp with a | a | ⟨t, a⟩ | ⟨t, a⟩ <;>
      rcases zf_first hk (c := c) hq with b | b | ⟨u, b⟩ | ⟨u, b⟩ <;> omega
  refine le_near μ (k := k) (s := 3) (c := 3) (fun c => zf k c) ?_ ?_ ?_ ?_ ?_
  · exact fun c p hp q hq e => zf_inj hk h9 c.2 hp hq e
  · exact fun c => .inr (first c c.2)
  · intro c t t0 t2
    have f12 := first c c.2 1 (by omega) 2 (by omega)
    have f1 : zf k c 1 = 1 := by simp [zf]; omega
    have f2 : zf k c 2 = 10 * k := by simp [zf]
    have f3 : zf k c 3 = 3 := by simp [zf]; omega
    have f4 : zf k c 4 = 20 * k + 4 := by simp [zf]; omega
    have fk : zf k c k = 10 * k + 10 := by simp [zf]; omega
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · constructor
      · intro h
        have := h (k - 1) (by omega) 1 (by omega)
        rw [show 1 + (k - 1) = k by omega, fk, f2] at this
        simp only [zW] at this
        split_ifs at this <;> omega
      · intro h
        have := h 0 (by omega) 1 (by omega)
        simp only [Nat.reduceAdd] at this
        rw [f1, f2] at this
        simp only [zB] at this
        split_ifs at this <;> omega
    · constructor
      · intro h
        have := h 0 (by omega) 1 (by omega)
        simp only [Nat.reduceAdd] at this
        rw [f2, f3] at this
        simp only [zW] at this
        split_ifs at this <;> omega
      · intro h
        have := h 0 (by omega) 2 (by omega)
        simp only [Nat.reduceAdd] at this
        rw [f2, f4] at this
        simp only [zB] at this
        split_ifs at this <;> omega
  · intro c p hp q hq
    rcases zf_second hk h9 (c := c) hp with a | a | ⟨t, a⟩ | ⟨t, a⟩ <;>
      rcases zf_second hk h9 (c := c) hq with b | b | ⟨u, b⟩ | ⟨u, b⟩ <;> omega
  · intro i j ij
    have := j.2
    have ij' : (i : ℕ) < j := ij
    have z : ∀ c, zf k c 0 = 10 * k + 5 + 10 * c := fun c => by simp [zf]
    have fk : ∀ c, zf k c k = 10 * k + 10 := fun c => by simp [zf]; omega
    have fk2 : ∀ c, zf k c (k + 2) = 10 * k + 20 := fun c => by simp [zf]; omega
    by_cases h : (i : ℕ) = 0
    · refine ⟨0, by omega, k, by omega, ?_⟩
      rw [z, z, fk, fk]; omega
    · refine ⟨0, by omega, k + 2, by omega, ?_⟩
      rw [z, z, fk2, fk2]; omega

lemma z_near_rot (hk : k % 2 = 1) (h9 : 7 ≤ k) (hC : ∀ i < k, C i = rot k (zW k) i) :
    1 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up (zW k)) (up C)) (typ k (up C)) 1) := by
  let f : Fin 1 → ℕ → ℤ := fun _ i => if i % 2 = 0 then i else 10 * k + i
  have val : ∀ p < k, C p = if p = 0 then ((k / 2 : ℕ) : ℤ) else if p % 2 = 0 then ((k / 2 + p / 2 : ℕ) : ℤ)
      else ((p / 2 : ℕ) : ℤ) := by
    intro p hp
    rw [hC p hp]; simp only [rot, zW]; split_ifs <;> omega
  have := le_near μ (k := k) (s := 1) (a := zW k) (b := C) (v := C) f ?_ ?_ ?_ ?_ ?_
  · simpa using this
  · intro _ p hp q hq e
    simp only [f] at e
    split_ifs at e <;> omega
  · intro _; left
    intro p hp q hq
    simp only [f, zW]; split_ifs <;> omega
  · intro _ t; omega
  · intro _ p hp q hq
    rw [val p hp, val q hq]
    simp only [f]; split_ifs <;> omega
  · intro i j ij; omega

end Races
