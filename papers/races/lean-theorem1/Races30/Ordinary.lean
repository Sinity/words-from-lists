import Races30.Lower

/-! Ordinary openings of length at least seven (Section 5). -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap opener neg Simple)

variable {k s : ℕ} {A C u v : ℕ → ℤ}

/-- The rotation as a word. With one more letter at the end it is the list `X` of Lemma 2. -/
def rot (k : ℕ) (A : ℕ → ℤ) : ℕ → ℤ := fun i => if i = 0 then A (k - 1) else A (i - 1)

@[simp] lemma rot_zero : rot k A 0 = A (k - 1) := rfl
@[simp] lemma rot_succ (i : ℕ) : rot k A (i + 1) = A i := by simp [rot]
lemma opener_rot : opener (rot k A) = A := by funext i; simp [opener]
lemma rot_last (hk : 0 < k) : rot k A k = rot k A 0 := by simp [rot, hk.ne']

lemma Ranks.rot (h : Ranks k A) (hk : 0 < k) : Ranks k (rot k A) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · unfold Races.rot; split <;> exact h.nonneg _ (by omega)
  · unfold Races.rot; split <;> exact h.lt _ (by omega)
  · unfold Races.rot at e
    split at e <;> split at e
    · omega
    · have := h.inj _ (by omega) _ (by omega) e; omega
    · have := h.inj _ (by omega) _ (by omega) e; omega
    · have := h.inj _ (by omega) _ (by omega) e; omega

lemma simple_rot (h : Ranks k A) : Simple (rot k A) k := by
  intro i j ij jk ne e
  unfold rot at e
  split at e <;> split at e
  · omega
  · have := h.inj _ (by omega) _ (by omega) e; omega
  · omega
  · have := h.inj _ (by omega) _ (by omega) e; omega

/-- `A` or its complement is `M` or `Z`, in terms of the list `X`. -/
def Exc (k : ℕ) (A : ℕ → ℤ) : Prop :=
  (Penney.M (rot k A) k ∨ Penney.M (neg (rot k A)) k) ∨ (Penney.Z (rot k A) k ∨ Penney.Z (neg (rot k A)) k)

/-- `A` is monotone. -/
def Mono (k : ℕ) (A : ℕ → ℤ) : Prop := Penney.M A k ∨ Penney.M (neg A) k

lemma mono_of_constant (h : Ranks k A) (c : Penney.constant A (k - 1)) : Mono k A := by
  by_cases up : Penney.edge A 0
  · exact .inl fun i a => (c i (by omega)).mp up
  right
  intro i a
  have ne : A i ≠ A (i + 1) := fun e => by have := h.inj i (by omega) (i + 1) a e; omega
  have no : ¬ Penney.edge A i := fun hi => up ((c i (by omega)).mpr hi)
  simp only [Penney.edge, neg] at *
  omega

lemma mono_of_self (h : Ranks k A) (o : overlap A A k 1) : Mono k A := by
  refine mono_of_constant h fun i => ?_
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro hi; exact (ih (by omega)).trans (Penney.selfSigns o i hi)

lemma factorial_seven {k : ℕ} (hk : 7 ≤ k) : 5040 * (k + 1) ≤ 8 * k ! := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h : 2 * n ! ≤ (n + 1) * n ! := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_left 8 h
    omega

/-- A word of ranks is determined by its first entry and by the order of the others. -/
lemma pred_unique (hu : Ranks k u) (hv : Ranks k v) (h0 : u 0 = v 0)
    (h : ∀ p q, p + 1 < k → q + 1 < k → (u (p + 1) < u (q + 1) ↔ v (p + 1) < v (q + 1))) :
    ∀ i < k, u i = v i := by
  classical
  have count : ∀ w : ℕ → ℤ, Ranks k w → ∀ p, p + 1 < k →
      (((Finset.range (k - 1)).filter fun q => w (q + 1) < w (p + 1)).card : ℤ) +
        (if w 0 < w (p + 1) then 1 else 0) = w (p + 1) := by
    intro w hw p hp
    refine Eq.trans ?_ (hw.rk hp)
    unfold rk
    have : (Finset.range k).filter (fun q => up w q < up w (p + 1)) =
        (if w 0 < w (p + 1) then {0} else ∅) ∪
          ((Finset.range (k - 1)).filter fun q => w (q + 1) < w (p + 1)).image (· + 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, up, Int.cast_lt, Finset.mem_union, Finset.mem_image]
      cases q with
      | zero => split <;> simp_all <;> omega
      | succ q =>
        constructor
        · rintro ⟨h1, h2⟩; exact .inr ⟨q, ⟨by omega, h2⟩, rfl⟩
        · rintro (h | ⟨q', ⟨h1, h2⟩, h3⟩)
          · split at h <;> simp at h
          · have : q' = q := by omega
            subst this
            exact ⟨by omega, h2⟩
    rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective 1)]
    · split <;> simp <;> ring
    · refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      obtain ⟨q', _, h⟩ := Finset.mem_image.mp h2
      split at h1 <;> simp at h1
      omega
  intro i hi
  cases i with
  | zero => exact h0
  | succ p =>
    have a := count u hu p hi
    have b := count v hv p hi
    rw [Finset.filter_congr fun q hq => h q p (by have := Finset.mem_range.mp hq; omega) hi] at a
    have n1 : u (p + 1) ≠ u 0 := fun h => by have := hu.inj _ hi 0 (by omega) h; omega
    have n2 : v (p + 1) ≠ v 0 := fun h => by have := hv.inj _ hi 0 (by omega) h; omega
    split at a <;> split at b <;> omega

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- In a monotone opening every overlap with itself at a shift larger than one contains a hit in between. -/
lemma near_mono (hA : Mono k A) {B : ℕ → ℤ} (hs : 2 ≤ s) (sk : s < k) :
    k ! * (law μ).real (near (hit k (up A) (up B)) (typ k (up A)) s) ≤ ov μ k s B A := by
  unfold ov
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (by positivity)
  rintro x ⟨h, no, hv⟩
  refine ⟨h.resolve_left fun h => no 1 one_pos (by omega) (.inl ?_), hv⟩
  have r : ∀ i, s ≤ i → i < k + s → ∀ j, s ≤ j → j < k + s → (x i < x j ↔ up A (i - s) < up A (j - s)) :=
    fun i a b j c d => lap_right (u := up A) ⟨h, hv⟩ a b c d
  rcases hA with m | m
  · have g : ∀ i j, i < k → j < k → (A i < A j ↔ i < j) := fun i j => Penney.mOrder m i j
    have inc : ∀ d i, i + d + 1 < k + s → x i < x (i + d + 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        by_cases c : i + 1 < k
        · exact (h i (by omega) (i + 1) c).mpr (by simp [up, g i (i + 1) (by omega) c])
        · refine (r i (by omega) (by omega) (i + 1) (by omega) (by omega)).mpr ?_
          simp only [up, Int.cast_lt]; rw [g _ _ (by omega) (by omega)]; omega
      | succ d ih =>
        intro i hi
        refine (ih i (by omega)).trans ?_
        by_cases c : i + d + 1 + 1 < k
        · exact (h _ (by omega) _ c).mpr (by simp [up, g (i + d + 1) (i + d + 1 + 1) (by omega) c])
        · refine (r (i + d + 1) (by omega) (by omega) (i + d + 1 + 1) (by omega) (by omega)).mpr ?_
          simp only [up, Int.cast_lt]; rw [g _ _ (by omega) (by omega)]; omega
    have lt : ∀ i j, i < k + s → j < k + s → (x i < x j ↔ i < j) := by
      intro i j hi hj
      rcases lt_trichotomy i j with l | l | l
      · have := inc (j - i - 1) i (by omega)
        rw [show i + (j - i - 1) + 1 = j by omega] at this; simp [this, l]
      · simp [l]
      · have := inc (i - j - 1) j (by omega)
        rw [show j + (i - j - 1) + 1 = i by omega] at this
        simp only [this.le.not_gt, l.le.not_gt]
    intro i hi j hj
    simp only [shift, up, Int.cast_lt]
    rw [lt _ _ (by omega) (by omega), g i j hi hj]; omega
  · have g : ∀ i j, i < k → j < k → (A i < A j ↔ j < i) := by
      intro i j hi hj
      have := Penney.mOrder m j i hj hi
      simpa [neg] using this
    have inc : ∀ d i, i + d + 1 < k + s → x (i + d + 1) < x i := by
      intro d
      induction d with
      | zero =>
        intro i hi
        by_cases c : i + 1 < k
        · exact (h (i + 1) c i (by omega)).mpr (by simp [up, g (i + 1) i c (by omega)])
        · refine (r (i + 1) (by omega) (by omega) i (by omega) (by omega)).mpr ?_
          simp only [up, Int.cast_lt]; rw [g _ _ (by omega) (by omega)]; omega
      | succ d ih =>
        intro i hi
        refine lt_trans ?_ (ih i (by omega))
        by_cases c : i + d + 1 + 1 < k
        · exact (h _ c _ (by omega)).mpr (by simp [up, g (i + d + 1 + 1) (i + d + 1) c (by omega)])
        · refine (r (i + d + 1 + 1) (by omega) (by omega) (i + d + 1) (by omega) (by omega)).mpr ?_
          simp only [up, Int.cast_lt]; rw [g _ _ (by omega) (by omega)]; omega
    have lt : ∀ i j, i < k + s → j < k + s → (x i < x j ↔ j < i) := by
      intro i j hi hj
      rcases lt_trichotomy i j with l | l | l
      · have := inc (j - i - 1) i (by omega)
        rw [show i + (j - i - 1) + 1 = j by omega] at this
        simp only [this.le.not_gt, l.le.not_gt]
      · simp [l]
      · have := inc (i - j - 1) j (by omega)
        rw [show j + (i - j - 1) + 1 = i by omega] at this; simp [this, l]
    intro i hi j hj
    simp only [shift, up, Int.cast_lt]
    rw [lt _ _ (by omega) (by omega), g i j hi hj]; omega

variable [NullSingletonClass μ]

/-- Lemma 2(a) for the rotation: two endings in `A` one step after `R`. -/
lemma two_endings (hk : 2 ≤ k) (hA : Ranks k A) :
    2 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up A) (up (rot k A))) (typ k (up A)) 1) := by
  let f : Fin 2 → ℕ → ℤ := fun c i => if i = 0 then 2 * A (k - 1) - 1 + 2 * c else 2 * A (i - 1)
  refine le_near μ (c := 2) f ?_ ?_ ?_ ?_ ?_
  · intro c p hp q hq e
    simp only [f] at e
    split at e <;> split at e
    · omega
    · omega
    · omega
    · have := hA.inj (p - 1) (by omega) (q - 1) (by omega) (by omega); omega
  · intro c
    right
    intro p hp q hq
    have c2 := c.2
    simp only [f, rot, Nat.zero_add]
    have e : ∀ i, 0 < i → i < k → A (i - 1) ≠ A (k - 1) := fun i h0 hi e => by
      have := hA.inj _ (by omega) _ (by omega) e; omega
    split <;> split
    · omega
    · have := e q (by omega) hq; omega
    · have := e p (by omega) hp; omega
    · omega
  · intro c t; omega
  · intro c p hp q hq
    simp only [f, show 1 + p ≠ 0 by omega, show 1 + q ≠ 0 by omega, ite_false, Nat.add_sub_cancel_left]
    omega
  · intro i j ij
    have : (i : ℕ) = 0 ∧ (j : ℕ) = 1 := by omega
    refine ⟨0, by omega, k, by omega, ?_⟩
    simp only [f, this.1, this.2, show k ≠ 0 by omega, ite_true, ite_false]
    constructor <;> push_cast <;> omega

/-- For a monotone opening there is a third ending. -/
lemma three_endings (hk : 2 ≤ k) (hA : Ranks k A) (m : Mono k A) :
    3 * wt k 1 ≤ k ! * (law μ).real (near (hit k (up A) (up (rot k A))) (typ k (up A)) 1) := by
  let e : ℤ := if A 0 < A 1 then 1 else -1
  have g : ∀ i j, i < k → j < k → (A i < A j ↔ e * i < e * j) := by
    intro i j hi hj
    rcases m with m | m
    · have : e = 1 := by simp [e, m 0 (by omega)]
      rw [Penney.mOrder m i j hi hj, this]; omega
    · have l := m 0 (by omega)
      simp only [neg, Nat.zero_add] at l
      have : e = -1 := by simp only [e]; rw [ite_eq_right]; omega
      have := Penney.mOrder m j i hj hi
      simp only [neg] at this
      rw [show A i < A j ↔ j < i by omega, ‹e = -1›]; omega
  have e1 : e = 1 ∨ e = -1 := by simp only [e]; split <;> simp
  let f : Fin 3 → ℕ → ℤ := fun c i => if (c : ℕ) = 2 then e * i else
    if i = 0 then 2 * A (k - 1) - 1 + 2 * c else 2 * A (i - 1)
  have ne0 : A (0 : ℕ) ≠ A (k - 1) := fun h => by have := hA.inj 0 (by omega) (k - 1) (by omega) h; omega
  refine le_near μ (c := 3) f ?_ ?_ ?_ ?_ ?_
  · intro c p hp q hq h
    simp only [f] at h
    split at h
    · rcases e1 with h' | h' <;> rw [h'] at h <;> omega
    split at h <;> split at h
    · omega
    · omega
    · omega
    · have := hA.inj (p - 1) (by omega) (q - 1) (by omega) (by omega); omega
  · intro c
    by_cases c2 : (c : ℕ) = 2
    · left
      intro p hp q hq
      simp only [f, c2, ite_true, Nat.zero_add]
      exact (g p q hp hq).symm
    right
    intro p hp q hq
    simp only [f, c2, ite_false, rot, Nat.zero_add]
    have e : ∀ i, 0 < i → i < k → A (i - 1) ≠ A (k - 1) := fun i h0 hi e => by
      have := hA.inj _ (by omega) _ (by omega) e; omega
    split <;> split
    · omega
    · have := e q (by omega) hq; omega
    · have := e p (by omega) hp; omega
    · omega
  · intro c t; omega
  · intro c p hp q hq
    by_cases c2 : (c : ℕ) = 2
    · simp only [f, c2, ite_true]
      rw [g p q hp hq]
      rcases e1 with h' | h' <;> rw [h'] <;> push_cast <;> omega
    simp only [f, c2, ite_false, show 1 + p ≠ 0 by omega, show 1 + q ≠ 0 by omega, Nat.add_sub_cancel_left]
    omega
  · intro i j ij
    by_cases c2 : (j : ℕ) = 2
    · -- the first window is the rotation in one case and `A` in the other
      have i2 : (i : ℕ) ≠ 2 := by omega
      have k0 : k ≠ 0 := by omega
      have h1 : 1 ≤ k - 1 := by omega
      have e01 := g 0 (k - 1) (by omega) (by omega)
      have i3 : (i : ℕ) < 2 := by omega
      by_cases l : A 0 < A (k - 1)
      · have : e = 1 := by
          rcases e1 with h | h
          · exact h
          · rw [h] at e01; omega
        refine ⟨1, by omega, 0, by omega, ?_⟩
        simp only [f, c2, i2, this, ite_true, ite_false]
        constructor
        · simp; omega
        · simp
      · have : e = -1 := by
          rcases e1 with h | h
          · rw [h] at e01; omega
          · exact h
        refine ⟨0, by omega, 1, by omega, ?_⟩
        simp only [f, c2, i2, this, ite_true, ite_false]
        constructor
        · simp; omega
        · simp
    · have : (i : ℕ) = 0 ∧ (j : ℕ) = 1 := by omega
      refine ⟨0, by omega, k, by omega, ?_⟩
      simp only [f, this.1, this.2, show k ≠ 0 by omega, ite_true, ite_false]
      constructor <;> simp <;> omega

/-- If one entry of the first window compares in a known way with both new entries of the second, three orders remain. -/
lemma three_orders (hk : 2 < k)
    (h : (∀ x ∈ lap k 2 (up C) (up A), x 1 < x k ∧ x 1 < x (k + 1)) ∨
      (∀ x ∈ lap k 2 (up C) (up A), x k < x 1 ∧ x (k + 1) < x 1)) : ov μ k 2 C A ≤ 3 * wt k 2 := by
  refine ov_le_of μ (N := 3) ?_
  have := prob_le_choose μ (n := k + 2) (lap k 2 (up C) (up A)) {0} {k, k + 1}
    (by intro i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_range]; omega)
    (by simp; omega)
    (fun x hx y hy _ _ i hi j hj n1 n2 => by
      simp only [Finset.mem_singleton, Finset.mem_insert] at n1 n2
      by_cases c : i < k ∧ j < k
      · exact (hx.1 i c.1 j c.2).trans (hy.1 i c.1 j c.2).symm
      by_cases c' : 2 ≤ i ∧ 2 ≤ j
      · rw [lap_right hx c'.1 hi c'.2 hj, lap_right hy c'.1 hi c'.2 hj]
      have cases : (i = 1 ∧ (j = k ∨ j = k + 1)) ∨ (j = 1 ∧ (i = k ∨ i = k + 1)) := by omega
      rcases h with h | h
      · have hx := h x hx; have hy := h y hy
        rcases cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · simp [hx.1, hy.1]
        · simp [hx.2, hy.2]
        · simp [hx.1.le.not_gt, hy.1.le.not_gt]
        · simp [hx.2.le.not_gt, hy.2.le.not_gt]
      · have hx := h x hx; have hy := h y hy
        rcases cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · simp [hx.1.le.not_gt, hy.1.le.not_gt]
        · simp [hx.2.le.not_gt, hy.2.le.not_gt]
        · simp [hx.1, hy.1]
        · simp [hx.2, hy.2])
  simpa [Finset.card_pair (show k ≠ k + 1 by omega)] using this

/-- Section 5, shift two: `C → A` has at most three interleavings if `C` also overlaps `A` at shift one. -/
lemma ca_two (hk : 7 ≤ k) (hA : Ranks k A) (ex : ¬ Exc k A) (pre : overlap C A k 1) (ca : overlap C A k 2) :
    ov μ k 2 C A ≤ 3 * wt k 2 := by
  have sg : ∀ i, i < k - 2 → (Penney.edge A 0 ↔ Penney.edge A i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (Penney.caSigns (j := 1) pre ca i hi)
  have ne : ∀ i j, i < k → j < k → i ≠ j → A i ≠ A j := fun i j hi hj h e => h (hA.inj i hi j hj e)
  have noM : ¬ Mono k (rot k A) := fun m => ex (.inl m)
  have p01 := pre 0 1 (by omega) (by omega)
  simp only [Nat.zero_add, show 1 + 1 = 2 from rfl] at p01
  have x12 : ∀ x ∈ lap k 2 (up C) (up A), (x 1 < x 2 ↔ C 1 < C 2) ∧ (x 2 < x 1 ↔ C 2 < C 1) := fun x hx =>
    ⟨by simpa [up] using hx.1 1 (by omega) 2 (by omega), by simpa [up] using hx.1 2 (by omega) 1 (by omega)⟩
  have p10 := pre 1 0 (by omega) (by omega)
  simp only [Nat.zero_add, show 1 + 1 = 2 from rfl] at p10
  have r : ∀ x ∈ lap k 2 (up C) (up A), ∀ i < k, ∀ j < k, (x (2 + i) < x (2 + j) ↔ A i < A j) := by
    intro x hx i hi j hj
    rw [lap_right hx (by omega) (by omega) (by omega) (by omega)]; simp [up]
  refine three_orders μ (by omega) ?_
  by_cases up0 : A 0 < A 1
  · left
    have inc : ∀ i, 0 < i → i < k - 1 → A 0 < A i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro _ hi
        have h : A i < A (i + 1) := (sg i (by omega)).mp up0
        by_cases c : i = 0
        · subst c; exact h
        · exact (ih (by omega) (by omega)).trans h
    have l : A 0 < A (k - 1) := by
      by_contra c
      have c' := lt_of_le_of_ne (not_lt.mp c) (ne _ _ (by omega) (by omega) (by omega))
      apply noM; left
      intro i hi
      cases i with
      | zero => simpa using c'
      | succ i => rw [rot_succ, rot_succ]; exact (sg i (by omega)).mp up0
    intro x hx
    have a := (x12 x hx).1.mpr (p01.mpr up0)
    have b := (r x hx 0 (by omega) (k - 2) (by omega)).mpr (inc _ (by omega) (by omega))
    have c := (r x hx 0 (by omega) (k - 1) (by omega)).mpr l
    rw [show 2 + (k - 2) = k by omega] at b
    rw [show 2 + (k - 1) = k + 1 by omega] at c
    exact ⟨a.trans b, a.trans c⟩
  · right
    have dn0 : A 1 < A 0 := lt_of_le_of_ne (not_lt.mp up0) (ne _ _ (by omega) (by omega) (by omega))
    have step : ∀ i, i < k - 2 → A (i + 1) < A i := fun i hi =>
      lt_of_le_of_ne (not_lt.mp fun h => up0 ((sg i hi).mpr h)) (ne _ _ (by omega) (by omega) (by omega))
    have dec : ∀ i, 0 < i → i < k - 1 → A i < A 0 := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro _ hi
        have h := step i (by omega)
        by_cases c : i = 0
        · subst c; exact h
        · exact h.trans (ih (by omega) (by omega))
    have l : A (k - 1) < A 0 := by
      by_contra c
      have c' := lt_of_le_of_ne (not_lt.mp c) (ne _ _ (by omega) (by omega) (by omega))
      apply noM; right
      intro i hi
      cases i with
      | zero => simpa [neg] using c'
      | succ i => simpa [neg] using step i (by omega)
    intro x hx
    have a := (x12 x hx).2.mpr (p10.mpr dn0)
    have b := (r x hx (k - 2) (by omega) 0 (by omega)).mpr (dec _ (by omega) (by omega))
    have c := (r x hx (k - 1) (by omega) 0 (by omega)).mpr l
    rw [show 2 + (k - 2) = k by omega] at b
    rw [show 2 + (k - 1) = k + 1 by omega] at c
    exact ⟨b.trans a, c.trans a⟩

/-- The total of the four overlaps at one shift `s ≥ 2`. The first two spoil the rotation, the others the opening in
the race against `C`. -/
noncomputable def total (k s : ℕ) (A C : ℕ → ℤ) : ℝ :=
  ov μ k s A (rot k A) + ov μ k s (rot k A) (rot k A) +
    k ! * (law μ).real (near (hit k (up A) (up C)) (typ k (up A)) s)

lemma total_nonneg : 0 ≤ total μ k s A C := by
  unfold total; have := ov_nonneg μ (k := k) (s := s) (u := A) (v := rot k A)
  have := ov_nonneg μ (k := k) (s := s) (u := rot k A) (v := rot k A); positivity

lemma self_half (h : Ranks k u) (hs : s < k) (s0 : 0 < s) :
    2 * ov μ k s u u ≤ ((2 * s).choose s : ℕ) * wt k s :=
  ov_half μ hs.le h h ⟨0, s0, fun j a b e => by have := h.inj 0 (by omega) j b e; omega⟩

lemma ar_half (h : Ranks k A) (hs : s + 1 < k) (s0 : 0 < s) :
    2 * ov μ k s A (rot k A) ≤ ((2 * s).choose s : ℕ) * wt k s :=
  ov_half μ (by omega) h (h.rot (by omega)) ⟨0, s0, fun j a b e => by
    unfold rot at e; split at e
    · omega
    · have := h.inj 0 (by omega) _ (by omega) e; omega⟩

/-- From shift four on: at most `3 H_s` orders. -/
lemma total_large (hA : Ranks k A) (s0 : 0 < s) (hs : s < k) : total μ k s A C ≤ 3 * hw k s := by
  have h1 := ov_le μ (k := k) (s := s) (u := A) (v := rot k A) hs.le
  have h2 := self_half μ (hA.rot (by omega)) hs s0
  have h3 := near_le μ (k := k) (s := s) (a := A) (b := C) (v := A)
  have h4 := self_half μ hA hs s0
  have h5 := ov_le μ (k := k) (s := s) (u := C) (v := A) hs.le
  unfold total hw
  linarith

variable (hk : 7 ≤ k) (hA : Ranks k A) (ex : ¬ Exc k A)
include hk hA ex

omit [NullSingletonClass μ] in
lemma ar_or_rr (s2 : s = 2 ∨ s = 3) : ov μ k s A (rot k A) = 0 ∨ ov μ k s (rot k A) (rot k A) = 0 := by
  by_cases h : overlap A (rot k A) k s
  · refine .inr (ov_zero μ fun h' => ex (.inl ?_))
    exact Penney.arRR hk s2 (simple_rot hA) (by rwa [opener_rot]) h'
  · exact .inl (ov_zero μ h)

/-- The part of `total` that comes from the opening itself vanishes for monotone openings. -/
lemma near_split (s2 : 2 ≤ s) (hs : s < k) :
    ∃ t, 0 ≤ t ∧ t ≤ ov μ k s A A ∧ (Mono k A → t = 0) ∧
      k ! * (law μ).real (near (hit k (up A) (up C)) (typ k (up A)) s) ≤ t + ov μ k s C A := by
  by_cases m : Mono k A
  · exact ⟨0, le_rfl, ov_nonneg μ, fun _ => rfl, by simpa using near_mono μ m s2 hs⟩
  · exact ⟨_, ov_nonneg μ, le_rfl, fun h => absurd h m, near_le μ⟩

lemma total_two (pre : overlap C A k 1) : total μ k 2 A C ≤ 3 * wt k 2 := by
  obtain ⟨t, t0, t1, tm, h⟩ := near_split μ (C := C) hk hA ex (s := 2) le_rfl (by omega)
  have c : ((2 * 2).choose 2 : ℕ) = 6 := by decide
  have a1 := ar_half μ hA (s := 2) (by omega) (by omega)
  have a2 := self_half μ (hA.rot (by omega)) (s := 2) (by omega) (by omega)
  have a3 := self_half μ hA (s := 2) (by omega) (by omega)
  rw [c] at a1 a2 a3
  push_cast at a1 a2 a3
  have w := wt_pos k 2
  have n1 := ov_nonneg μ (k := k) (s := 2) (u := A) (v := rot k A)
  have n2 := ov_nonneg μ (k := k) (s := 2) (u := rot k A) (v := rot k A)
  have or1 := ar_or_rr μ hk hA ex (s := 2) (.inl rfl)
  unfold total
  by_cases ca : overlap C A k 2
  · have b := ca_two μ hk hA ex pre ca
    have m : Penney.M (rot k A) k ∨ Penney.M (neg (rot k A)) k → False := fun m => ex (.inl m)
    have z1 : ov μ k 2 A (rot k A) = 0 := ov_zero μ fun h => m
      (Penney.tailCA hk (simple_rot hA) (by rwa [opener_rot]) (by rwa [opener_rot]) (.inr (by rwa [opener_rot])))
    have z2 : ov μ k 2 (rot k A) (rot k A) = 0 := ov_zero μ fun h => m
      (Penney.tailCA hk (simple_rot hA) (by rwa [opener_rot]) (by rwa [opener_rot]) (.inl h))
    have z3 : t = 0 := by
      by_cases aa : overlap A A k 2
      · exact tm (mono_of_constant hA (Penney.aaCA hk (j := 1) (.inl rfl) pre ca aa))
      · have := ov_zero μ aa; linarith
    rw [z1, z2]; linarith
  · have z := ov_zero μ ca
    by_cases aa : overlap A A k 2
    · have z1 : ov μ k 2 A (rot k A) = 0 := ov_zero μ fun h => ex (.inl
        (Penney.arAA hk (simple_rot hA) (by rwa [opener_rot]) (by rwa [opener_rot])))
      have z2 : ov μ k 2 (rot k A) (rot k A) = 0 := ov_zero μ fun h => ex (.inr
        (Penney.simultaneous hk (rot_last (by omega)) (simple_rot hA) (by rwa [opener_rot]) h))
      linarith
    · have z1 := ov_zero μ aa
      rcases or1 with z2 | z2 <;> linarith

lemma total_two' : total μ k 2 A C ≤ 9 * wt k 2 := by
  obtain ⟨t, t0, t1, tm, h⟩ := near_split μ (C := C) hk hA ex (s := 2) le_rfl (by omega)
  have c : ((2 * 2).choose 2 : ℕ) = 6 := by decide
  have a1 := ar_half μ hA (s := 2) (by omega) (by omega)
  have a2 := self_half μ (hA.rot (by omega)) (s := 2) (by omega) (by omega)
  have a3 := self_half μ hA (s := 2) (by omega) (by omega)
  have a4 := ov_le μ (k := k) (s := 2) (u := C) (v := A) (by omega)
  rw [c] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  have or1 := ar_or_rr μ hk hA ex (s := 2) (.inl rfl)
  unfold total
  by_cases aa : overlap A A k 2
  · have z1 : ov μ k 2 A (rot k A) = 0 := ov_zero μ fun h => ex (.inl
      (Penney.arAA hk (simple_rot hA) (by rwa [opener_rot]) (by rwa [opener_rot])))
    have z2 : ov μ k 2 (rot k A) (rot k A) = 0 := ov_zero μ fun h => ex (.inr
      (Penney.simultaneous hk (rot_last (by omega)) (simple_rot hA) (by rwa [opener_rot]) h))
    linarith
  · have z1 := ov_zero μ aa
    rcases or1 with z2 | z2 <;> linarith

lemma total_three' : total μ k 3 A C ≤ 40 * wt k 3 := by
  obtain ⟨t, t0, t1, tm, h⟩ := near_split μ (C := C) hk hA ex (s := 3) (by omega) (by omega)
  have c : ((2 * 3).choose 3 : ℕ) = 20 := by decide
  have a1 := ar_half μ hA (s := 3) (by omega) (by omega)
  have a2 := self_half μ (hA.rot (by omega)) (s := 3) (by omega) (by omega)
  have a3 := self_half μ hA (s := 3) (by omega) (by omega)
  have a4 := ov_le μ (k := k) (s := 3) (u := C) (v := A) (by omega)
  rw [c] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  have or1 := ar_or_rr μ hk hA ex (s := 3) (.inr rfl)
  unfold total
  rcases or1 with z2 | z2 <;> linarith

lemma total_three (pre : overlap C A k 1) : total μ k 3 A C ≤ 30 * wt k 3 := by
  obtain ⟨t, t0, t1, tm, h⟩ := near_split μ (C := C) hk hA ex (s := 3) (by omega) (by omega)
  have c : ((2 * 3).choose 3 : ℕ) = 20 := by decide
  have a1 := ar_half μ hA (s := 3) (by omega) (by omega)
  have a2 := self_half μ (hA.rot (by omega)) (s := 3) (by omega) (by omega)
  have a3 := self_half μ hA (s := 3) (by omega) (by omega)
  have a4 := ov_le μ (k := k) (s := 3) (u := C) (v := A) (by omega)
  rw [c] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  have w := wt_pos k 3
  have or1 := ar_or_rr μ hk hA ex (s := 3) (.inr rfl)
  have z : t = 0 ∨ ov μ k 3 C A = 0 := by
    by_cases ca : overlap C A k 3
    · by_cases aa : overlap A A k 3
      · exact .inl (tm (mono_of_constant hA (Penney.aaCA hk (j := 2) (.inr rfl) pre ca aa)))
      · have := ov_zero μ aa; exact .inl (by linarith)
    · exact .inr (ov_zero μ ca)
  unfold total
  rcases or1 with z2 | z2 <;> rcases z with z3 | z3 <;> linarith

omit hA ex in
/-- The final inequality of Section 5. -/
lemma budget {c : ℝ} (T : ℕ → ℝ) (t4 : ∀ j, 4 ≤ j → j < k → T j ≤ 3 * hw k j)
    (h : c = 1 ∧ T 2 ≤ 3 * wt k 2 ∧ T 3 ≤ 30 * wt k 3 ∨ c = 0 ∧ T 2 ≤ 9 * wt k 2 ∧ T 3 ≤ 40 * wt k 3) :
    ∑ j ∈ Finset.Ico 2 k, T j + 2 / k ! < (2 - c) * wt k 1 := by
  have tail : ∑ j ∈ Finset.Ico 4 k, T j ≤ 315 * wt k 4 := by
    have g := geom_tail (hw k) (1 / 3) 4 (hw_nonneg k)
      (fun j hj => hw_ratio hj (by have : (7 : ℝ) ≤ k := by exact_mod_cast hk
                                   push_cast; linarith)) (by norm_num) k
    have e : hw k 4 = 70 * wt k 4 := by
      have c4 : (2 * 4).choose 4 = 70 := by decide
      unfold hw; rw [c4]; norm_num
    have : ∑ j ∈ Finset.Ico 4 k, T j ≤ 3 * ∑ j ∈ Finset.Ico 4 k, hw k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => t4 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    rw [e] at g; linarith
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have fac : (2 : ℝ) / k ! ≤ 16 / 5040 * wt k 1 := by
    have f := factorial_seven hk
    have w1 : wt k 1 = 1 / (k + 1) := by
      have := wt_succ k 0; rw [wt_zero] at this
      field_simp; push_cast at this; linarith
    rw [w1, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (5040 * (k + 1) : ℝ) ≤ 8 * k ! := by exact_mod_cast f
    linarith
  have w3 := wt_succ k 3
  have w2 := wt_succ k 2
  have w1 := wt_succ k 1
  have p := wt_pos k 4
  push_cast at w1 w2 w3
  obtain ⟨n, hn⟩ : ∃ n : ℝ, 0 ≤ n ∧ (k : ℝ) = n + 7 :=
    ⟨k - 7, by have : (7 : ℝ) ≤ k := by exact_mod_cast hk
               linarith, by ring⟩
  rw [hn.2] at w1 w2 w3
  simp only [show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl, show 1 + 1 = 2 from rfl] at *
  have key : 0 < wt k 4 * (n ^ 3 + n ^ 2 + n + 1) := by have := hn.1; positivity
  have n1 := mul_nonneg hn.1 p.le
  have n2 := mul_nonneg hn.1 n1
  have n3 := mul_nonneg hn.1 n2
  rcases h with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
  · rw [w1, w2, w3] at fac ⊢; rw [w2, w3] at h2; rw [w3] at h3
    nlinarith
  · rw [w1, w2, w3] at fac ⊢; rw [w2, w3] at h2; rw [w3] at h3
    nlinarith

/-- Section 5: the rotation beats every other reply to an ordinary opening. -/
theorem ordinary (hC : Ranks k C) (ca : ∃ i < k, C i ≠ A i) (cr : ∃ i < k, C i ≠ rot k A i) :
    score μ k (up A) (up (rot k A)) (up A) * score μ k (up A) (up C) (up C) <
      score μ k (up A) (up (rot k A)) (up (rot k A)) * score μ k (up A) (up C) (up A) := by
  have k0 : 0 < k := by omega
  have hR := hA.rot k0
  have arne : ¬ Same k (up A) (up (rot k A)) := fun h => by
    have := hA.eq_of_same hR h 0 k0
    rw [rot_zero] at this
    have := hA.inj _ k0 _ (by omega) this; omega
  have acne : ¬ Same k (up A) (up C) := fun h => by
    obtain ⟨i, hi, n⟩ := ca; exact n (hA.eq_of_same hC h i hi).symm
  -- the four scores
  have up1 := score_upper μ k0 hA.injOn hA.injOn (v := up A) hR.injOn arne (t := 1) (by omega)
  have lo1 := score_lower μ k0 hA.injOn hR.injOn (b := up (rot k A))
  have up2 := score_upper μ k0 hA.injOn hC.injOn (v := up C) hC.injOn acne (t := 0) (by omega)
  have lo2 := score_lower μ k0 hA.injOn hA.injOn (b := up C)
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one] at up1
  simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_div,
    add_zero, sub_zero] at up2
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at lo1 lo2
  -- shift one
  have w1 := wt_pos k 1
  have r1 : k ! * (law μ).real (near (hit k (up A) (up (rot k A))) (typ k (up (rot k A))) 1) ≤ 0 := by
    have inc := Penney.incoming (by omega) (rot_last k0) (simple_rot hA)
    rw [opener_rot] at inc
    have z1 := ov_zero μ (u := rot k A) (v := rot k A) (s := 1) fun h => ex (inc.mp (.inl h))
    have z2 := ov_zero μ (u := A) (v := rot k A) (s := 1) fun h => ex (inc.mp (.inr h))
    have := near_le μ (k := k) (s := 1) (a := A) (b := rot k A) (v := rot k A)
    linarith
  have half1 : ((2 * 1).choose 1 : ℕ) = 2 := by decide
  obtain ⟨g, g0, gup, glo⟩ : ∃ g : ℝ, 0 ≤ g ∧ ov μ k 1 A A ≤ g * wt k 1 ∧ (2 + g) * wt k 1 ≤
      k ! * (law μ).real (near (hit k (up A) (up (rot k A))) (typ k (up A)) 1) := by
    by_cases m : Mono k A
    · refine ⟨1, zero_le_one, ?_, by have := three_endings μ (by omega) hA m; linarith⟩
      have := self_half μ hA (s := 1) (by omega) one_pos
      rw [half1] at this; push_cast at this; linarith
    · refine ⟨0, le_rfl, ?_, by have := two_endings μ (by omega) hA; linarith⟩
      rw [ov_zero μ fun h => m (mono_of_self hA h)]; simp
  let D (j : ℕ) := (k ! : ℝ) * (law μ).real (near (hit k (up A) (up C)) (typ k (up A)) j)
  let E (j : ℕ) := (k ! : ℝ) * (law μ).real (near (hit k (up A) (up (rot k A))) (typ k (up (rot k A))) j)
  have near1 : D 1 ≤ ov μ k 1 A A + ov μ k 1 C A := near_le μ
  have T : ∀ j, E j + D j ≤ total μ k j A C := by
    intro j
    have := near_le μ (k := k) (s := j) (a := A) (b := rot k A) (v := rot k A)
    unfold total; simp only [D, E]; linarith
  have D0 : ∀ j, 0 ≤ D j := fun j => by positivity
  have E0 : ∀ j, 0 ≤ E j := fun j => by positivity
  obtain ⟨c, c0, cup, bud⟩ : ∃ c : ℝ, 0 ≤ c ∧ ov μ k 1 C A ≤ c * wt k 1 ∧
      ∑ j ∈ Finset.Ico 2 k, total μ k j A C + 2 / k ! < (2 - c) * wt k 1 := by
    by_cases pre : overlap C A k 1
    · refine ⟨1, zero_le_one, ?_, budget hk _ (fun j a b => total_large μ hA (by omega) b)
        (.inl ⟨rfl, total_two μ hk hA ex pre, total_three μ hk hA ex pre⟩)⟩
      have := ov_half μ (k := k) (s := 1) (u := C) (v := A) (by omega) hC hA ⟨0, one_pos, fun j a b e => ?_⟩
      · rw [half1] at this; push_cast at this; linarith
      -- otherwise `C` is the rotation
      have jk : j = k - 1 := by omega
      subst jk
      obtain ⟨i, hi, n⟩ := cr
      exact n (pred_unique hC hR (by rw [e, rot_zero]) (fun p q hp hq => by
        rw [rot_succ, rot_succ]; exact pre p q hp hq) i hi)
    · exact ⟨0, le_rfl, by rw [ov_zero μ pre]; simp, budget hk _ (fun j a b => total_large μ hA (by omega) b)
        (.inr ⟨rfl, total_two' μ hk hA ex, total_three' μ hk hA ex⟩)⟩
  -- the comparison
  have sumT : ∑ j ∈ Finset.Ico 2 k, E j + ∑ j ∈ Finset.Ico 2 k, D j ≤ ∑ j ∈ Finset.Ico 2 k, total μ k j A C := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => T j
  have SE : 0 ≤ ∑ j ∈ Finset.Ico 2 k, E j := Finset.sum_nonneg fun j _ => E0 j
  have SD : 0 ≤ ∑ j ∈ Finset.Ico 2 k, D j := Finset.sum_nonneg fun j _ => D0 j
  have hw1 : wt k 1 * (k + 1) = 1 := by have := wt_succ k 0; rw [wt_zero] at this; push_cast at this; linarith
  have k7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have small : wt k 1 ≤ 1 / 8 := by nlinarith
  have f0 : (0 : ℝ) ≤ 2 / k ! := by positivity
  have pA0 : 0 ≤ score μ k (up A) (up (rot k A)) (up A) := by unfold score; positivity
  simp only [show 1 + 1 = 2 from rfl] at lo1 lo2
  change 1 - (D 1 + ∑ j ∈ Finset.Ico 2 k, D j) ≤ _ at lo2
  change 1 - (_ + ∑ j ∈ Finset.Ico 2 k, E j) ≤ _ at lo1
  generalize ∑ j ∈ Finset.Ico 2 k, E j = L at *
  generalize ∑ j ∈ Finset.Ico 2 k, D j = J at *
  generalize score μ k (up A) (up (rot k A)) (up A) = pA at *
  generalize score μ k (up A) (up (rot k A)) (up (rot k A)) = pR at *
  generalize score μ k (up A) (up C) (up A) = pA' at *
  generalize score μ k (up A) (up C) (up C) = pC at *
  generalize wt k 1 = w at *
  have hL : 1 - L ≤ pR := by linarith
  have hA' : 1 - (g + c) * w - J ≤ pA' := by nlinarith
  have hA : pA ≤ 1 - (2 + g) * w + 2 / k ! := by linarith
  have hLJ : L + J + 2 / k ! < (2 - c) * w := by linarith
  have less : pA < 1 - L - ((g + c) * w + J) := by nlinarith
  have x0 : 0 ≤ (g + c) * w + J := by positivity
  have y0 : 0 < 1 - L := by linarith
  have z0 : 0 < 1 - ((g + c) * w + J) := by linarith
  calc pA * pC ≤ pA * 1 := by gcongr
    _ = pA := mul_one _
    _ < 1 - L - ((g + c) * w + J) := less
    _ ≤ (1 - L) * (1 - ((g + c) * w + J)) := by nlinarith [mul_nonneg SE x0]
    _ ≤ pR * pA' := by
        apply mul_le_mul hL (by linarith) z0.le (by linarith)

end Races
