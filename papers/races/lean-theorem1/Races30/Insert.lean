import Races30.Ordinary

/-! The replies `C(b)` as words. -/

open MeasureTheory Set
open scoped ENNReal Nat

namespace Races
open Penney (overlap opener neg Simple)

variable {k s : ℕ} {A C : ℕ → ℤ} {b : ℤ}

/-- `C(b)`: first `b`, then `a_1 ⋯ a_{k-1}` with the rank `a_k` closed and the rank `b` opened. -/
def ins (k : ℕ) (A : ℕ → ℤ) (b : ℤ) : ℕ → ℤ := fun i =>
  if i = 0 then b else
    let e := if A (i - 1) < A (k - 1) then A (i - 1) else A (i - 1) - 1
    if e < b then e else e + 1

@[simp] lemma ins_zero : ins k A b 0 = b := rfl

lemma ins_succ (i : ℕ) : ins k A b (i + 1) =
    if (if A i < A (k - 1) then A i else A i - 1) < b then (if A i < A (k - 1) then A i else A i - 1)
    else (if A i < A (k - 1) then A i else A i - 1) + 1 := by simp [ins]

lemma ne_last (hA : Ranks k A) {i : ℕ} (hi : i + 1 < k) : A i ≠ A (k - 1) := fun e => by
  have := hA.inj i (by omega) (k - 1) (by omega) e; omega

lemma ranks_ins (hA : Ranks k A) (b0 : 0 ≤ b) (b1 : b < k) : Ranks k (ins k A b) := by
  have v : ∀ i, i + 1 < k → 0 ≤ A i ∧ A i < k ∧ A i ≠ A (k - 1) := fun i hi =>
    ⟨hA.nonneg i (by omega), hA.lt i (by omega), ne_last hA hi⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · have l := hA.nonneg (k - 1) (by omega)
    cases i with
    | zero => exact b0
    | succ i => have := v i hi; rw [ins_succ]; split_ifs <;> omega
  · have l := hA.lt (k - 1) (by omega)
    cases i with
    | zero => exact b1
    | succ i => have := v i hi; rw [ins_succ]; split_ifs <;> omega
  · cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => rw [ins_succ, ins_zero] at e; split_ifs at e <;> omega
    | succ i =>
      cases j with
      | zero => rw [ins_succ, ins_zero] at e; split_ifs at e <;> omega
      | succ j =>
        have vi := v i hi; have vj := v j hj
        have : A i = A j := by rw [ins_succ, ins_succ] at e; split_ifs at e <;> omega
        have := hA.inj i (by omega) j (by omega) this; omega

lemma ins_order (hA : Ranks k A) {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) :
    ins k A b (i + 1) < ins k A b (j + 1) ↔ A i < A j := by
  have vi := ne_last hA hi; have vj := ne_last hA hj
  rw [ins_succ, ins_succ]; split_ifs <;> omega

lemma ins_pre (hA : Ranks k A) : overlap (ins k A b) A k 1 := fun _ _ hi hj => ins_order hA hi hj

/-- Every overlap at shift one with `A` comes from some `C(b)` (Lemma 2(a)). -/
lemma eq_ins (hA : Ranks k A) (hC : Ranks k C) (hk : 0 < k) (pre : overlap C A k 1) :
    ∀ i < k, C i = ins k A (C 0) i :=
  pred_unique hC (ranks_ins hA (hC.nonneg 0 hk) (hC.lt 0 hk)) rfl
    fun p q hp hq => by rw [ins_order hA hp hq]; exact pre p q hp hq

lemma ins_rot (hA : Ranks k A) (hk : 0 < k) : ∀ i < k, ins k A (A (k - 1)) i = rot k A i :=
  pred_unique (ranks_ins hA (hA.nonneg _ (by omega)) (hA.lt _ (by omega))) (hA.rot hk) rfl
    fun p q hp hq => by rw [ins_order hA hp hq, rot_succ, rot_succ]

/-- Events depend only on the first `k` letters of the words. -/
lemma typ_congr {u v : ℕ → ℤ} (h : ∀ i < k, u i = v i) : typ k (up u) = typ k (up v) := by
  ext x
  simp only [typ, mem_ofPred_eq, Same, up]
  exact forall₂_congr fun i hi => forall₂_congr fun j hj => by rw [h i hi, h j hj]

lemma score_congr (μ : Measure ℝ) {a b v a' b' v' : ℕ → ℤ} (ha : ∀ i < k, a i = a' i) (hb : ∀ i < k, b i = b' i)
    (hv : ∀ i < k, v i = v' i) : score μ k (up a) (up b) (up v) = score μ k (up a') (up b') (up v') := by
  unfold score hit; rw [typ_congr ha, typ_congr hb, typ_congr hv]

/-! ### The two exceptional openings -/

/-- `M`, ranks from zero. -/
def mW (k : ℕ) : ℕ → ℤ := fun i => if i + 1 = k then 0 else i + 1
/-- `Z`, ranks from zero. -/
def zW (k : ℕ) : ℕ → ℤ := fun i => if i % 2 = 0 then ((i / 2 : ℕ) : ℤ) else ((k / 2 + 1 + i / 2 : ℕ) : ℤ)

lemma ranks_mW (hk : 0 < k) : Ranks k (mW k) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · unfold mW; split <;> omega
  · unfold mW; split <;> omega
  · unfold mW at e; split at e <;> split at e <;> omega

lemma ranks_zW (hk : k % 2 = 1) : Ranks k (zW k) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · unfold zW; split <;> omega
  · unfold zW; split <;> omega
  · unfold zW at e; split at e <;> split at e <;> omega

/-- `C(b)` for `M`. -/
lemma ins_mW (hk : 2 ≤ k) {i : ℕ} (hi : i + 1 < k) :
    ins k (mW k) b (i + 1) = if (i : ℤ) < b then (i : ℤ) else i + 1 := by
  rw [ins_succ]
  simp only [mW, show i + 1 ≠ k by omega, show k - 1 + 1 = k by omega, ite_true, ite_false]
  split_ifs <;> omega

/-- `C(b)` for `Z`. -/
lemma ins_zW (hk : k % 2 = 1) {i : ℕ} (hi : i + 1 < k) : ins k (zW k) b (i + 1) =
    if i % 2 = 0 then (if ((i / 2 : ℕ) : ℤ) < b then ((i / 2 : ℕ) : ℤ) else ((i / 2 : ℕ) : ℤ) + 1)
    else (if ((k / 2 + i / 2 : ℕ) : ℤ) < b then ((k / 2 + i / 2 : ℕ) : ℤ) else ((k / 2 + i / 2 : ℕ) : ℤ) + 1) := by
  rw [ins_succ]
  simp only [zW, show (k - 1) % 2 = 0 by omega, ite_true]
  split_ifs <;> omega

end Races
