import Mathlib

/-! Copied without change of any statement or proof from the public repository Sinity/words-from-lists,
branch public/words-from-lists, commit 364de57d31528ec5931748395180a92f5ea850c8,
papers/races/programs/lean/penney/Starts.lean (private origin: codex/raceopt28, commit 0fae3ccc). Only the import and
the `#print axioms` lines differ. It gives the sign periods of overlaps (Lemmas 2(b) and 3 of the paper). -/

namespace Penney
abbrev Word := Nat → Int
def neg (x : Word) : Word := fun i => -x i
def Period (x : Word) (n s : Nat) : Prop :=
  ∀ i j, i+s ≤ n → j+s ≤ n → (x i < x j ↔ x (i+s) < x (j+s))
def LocalTwo (x : Word) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ i+2 → j+2 ≤ k → (x i < x j ↔ x (i+2) < x (j+2))
def Simple (x : Word) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ k → (i ≠ 0 ∨ j ≠ k) → x i ≠ x j
def M (x : Word) (k : Nat) : Prop := ∀ i, i+1 < k → x i < x (i+1)
def Z (x : Word) (k : Nat) : Prop :=
  k%2 = 1 ∧ ∀ i, i+2 ≤ k → x i < x (i+2)

variable {x : Word} {k : Nat}

private theorem chain (x : Word) (k : Nat)
    (step : ∀ i, i+2 ≤ k → x i < x (i+2))
    (i j : Nat) (lt : i < j) (bound : j ≤ k) (p : i%2 = j%2) : x i < x j := by
  by_cases e : j = i+2
  · subst j; exact step i bound
  have a := chain x k step i (j-2) (by omega) (by omega) (by omega)
  have b := step (j-2) (by omega)
  rw [show j-2+2 = j by omega] at b
  omega
termination_by j

private theorem propagate (h : LocalTwo x k) (i d : Nat)
    (dd : 1 ≤ d) (de : d ≤ 2) (b : i+d ≤ k) :
    (x i < x (i+d) ↔ x (i%2) < x (i%2+d)) := by
  by_cases sm : i < 2
  · rw [Nat.mod_eq_of_lt sm]
  have a := h (i-2) (i-2+d) (by omega) (by omega) (by omega)
  rw [show i-2+2 = i by omega, show i-2+d+2 = i+d by omega] at a
  have c := propagate h (i-2) d dd de (by omega)
  rw [show (i-2)%2 = i%2 by omega] at c
  exact a.symm.trans c
termination_by i

private theorem parityChain (h : LocalTwo x k) (i : Nat) (b : i+2 ≤ k) :
    (x (i%2) < x (i+2) ↔ x (i%2) < x (i%2+2)) := by
  have a := propagate h i 2 (by decide) (by decide) b
  by_cases sm : i < 2
  · rw [Nat.mod_eq_of_lt sm]
  have c := parityChain h (i-2) (by omega)
  rw [show i-2+2 = i by omega, show (i-2)%2 = i%2 by omega] at c
  omega
termination_by i

private theorem oriented (n : 3 ≤ k) (last : x k = x 0) (h : LocalTwo x k)
    (ne : x 0 ≠ x 1) (up : x 0 < x 2) : Z x k := by
  have a := parityChain h (k-2) (by omega)
  rw [show k-2+2 = k by omega] at a
  have odd : k%2 = 1 := by
    by_cases e : (k-2)%2 = 0
    · rw [e] at a; simp [last] at a; omega
    omega
  rw [show (k-2)%2 = 1 by omega] at a
  have b := parityChain h (k-3) (by omega)
  rw [show (k-3)%2 = 0 by omega, show k-3+2 = k-1 by omega] at b
  have c := propagate h (k-1) 1 (by decide) (by decide) (by omega)
  rw [show (k-1)%2 = 0 by omega, show k-1+1 = k by omega] at c
  refine ⟨odd, ?_⟩
  intro i hi
  have t := propagate h i 2 (by decide) (by decide) hi
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e <;> rw [e] at t <;> simp only [Nat.zero_add] at b c t <;> omega

theorem localZ (n : 3 ≤ k) (last : x k = x 0) (inj : Simple x k)
    (h : LocalTwo x k) : Z x k ∨ Z (neg x) k := by
  have ne := inj 0 1 (by decide) (by omega) (by omega)
  have neq := inj 0 2 (by decide) (by omega) (by omega)
  by_cases up : x 0 < x 2
  · exact .inl (oriented n last h ne up)
  right
  apply oriented n (by simp [neg,last]) _ (by simp [neg,ne]) (by simp [neg]; omega)
  intro i j ij d b
  have a := h i j ij d b
  have p := inj i j ij (by omega) (by omega)
  have q := inj (i+2) (j+2) (by omega) b (by omega)
  simp only [neg]; omega

/-- Exact order type of the two chains, including the repeated endpoint.
    Reading indices 1 through k gives the paper's Z. -/
theorem zOrder (last : x k = x 0) (z : Z x k) (i j : Nat)
    (a : i ≤ k) (b : j ≤ k) :
    x i < x j ↔ (i%2 = j%2 ∧ i < j) ∨
      (i%2 = 1 ∧ j%2 = 0 ∧ (i ≠ k ∨ j ≠ 0)) := by
  obtain ⟨odd,step⟩ := z
  have side : ∀ t, t ≤ k → (t%2 = 0 → t ≠ 0 → x 0 < x t) ∧
      (t%2 = 1 → t ≠ k → x t < x k) := by
    intro t ht
    constructor
    · intro p ne; exact chain x k step 0 t (by omega) ht (by omega)
    · intro p ne; exact chain x k step t k (by omega) (by omega) (by omega)
  have f := side i a
  have g := side j b
  have u := chain x k step i j
  have v := chain x k step j i
  by_cases e : i = j
  · subst j; omega
  by_cases i0 : i = 0 <;> by_cases j0 : j = 0 <;>
    by_cases ik : i = k <;> by_cases jk : j = k <;> subst_vars <;> omega

theorem zPeriod (last : x k = x 0) (z : Z x k) : Period x k 2 := by
  intro i j a b
  rw [zOrder last z i j (by omega) (by omega), zOrder last z _ _ a b]
  omega

theorem negPeriod {s : Nat} : Period (neg x) k s ↔ Period x k s := by
  simp only [Period, neg, Int.neg_lt_neg_iff]
  constructor <;> intro h i j a b <;> exact h j i b a

theorem arOne (n : 3 ≤ k) (last : x k = x 0) (inj : Simple x k) :
    Period x k 2 ↔ Z x k ∨ Z (neg x) k := by
  constructor
  · intro h
    exact localZ n last inj (fun i j ij _ b => h i j (by omega) b)
  · rintro (z|z)
    · exact zPeriod last z
    · exact negPeriod.mp (zPeriod (by simp [neg,last]) z)


private theorem rising (m : M x k) (i j : Nat) (lt : i < j) (b : j < k) :
    x i < x j := by
  have t := m (j-1) (by omega)
  rw [show j-1+1 = j by omega] at t
  by_cases e : i = j-1
  · rw [e]; exact t
  have := rising m i (j-1) (by omega) (by omega)
  omega
termination_by j

theorem mOrder (m : M x k) (i j : Nat) (a : i < k) (b : j < k) :
    x i < x j ↔ i < j := by
  by_cases e : i = j
  · subst j; omega
  have := rising m i j
  have := rising m j i
  omega

private theorem monoPeriod (m : M x k) : Period x (k-1) 1 := by
  intro i j a b
  rw [mOrder m i j (by omega) (by omega), mOrder m (i+1) (j+1) (by omega) (by omega)]
  omega

theorem rrOne (n : 3 ≤ k) (inj : Simple x k) :
    Period x (k-1) 1 ↔ M x k ∨ M (neg x) k := by
  constructor
  · intro h
    have same : ∀ i, i+1 < k → (x 0 < x 1 ↔ x i < x (i+1)) := by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro a
        exact (ih (by omega)).trans (h i (i+1) (by omega) (by omega))
    by_cases up : x 0 < x 1
    · exact .inl (fun i a => (same i a).mp up)
    right
    intro i a
    have := inj i (i+1) (by omega) (by omega) (by omega)
    have := same i a
    simp only [neg]; omega
  · rintro (m|m)
    · exact monoPeriod m
    · exact negPeriod.mp (monoPeriod m)

/-- R = x[0..k-1], A = x[1..k]. Compare suffix of U to prefix of V. -/
def overlap (u v : Word) (k s : Nat) : Prop :=
  ∀ i j, i+s < k → j+s < k → (u (i+s) < u (j+s) ↔ v i < v j)
def opener (x : Word) : Word := fun i => x (i+1)

theorem incoming (n : 3 ≤ k) (last : x k = x 0) (inj : Simple x k) :
    overlap x x k 1 ∨ overlap (opener x) x k 1 ↔
      (M x k ∨ M (neg x) k) ∨ (Z x k ∨ Z (neg x) k) := by
  rw [← rrOne n inj, ← arOne n last inj]
  apply or_congr
  · constructor <;> intro h i j a b <;> exact (h i j (by omega) (by omega)).symm
  · constructor <;> intro h i j a b <;> exact (h i j (by omega) (by omega)).symm

theorem simultaneous (n : 7 ≤ k) (last : x k = x 0) (inj : Simple x k)
    (aa : overlap (opener x) (opener x) k 2) (rr : overlap x x k 2) :
    Z x k ∨ Z (neg x) k := by
  apply localZ (by omega) last inj
  intro i j ij d b
  by_cases e : i = 0
  · exact (rr i j (by omega) (by omega)).symm
  have a := (aa (i-1) (j-1) (by omega) (by omega)).symm
  simp only [opener] at a
  rw [show i-1+2+1 = i+2 by omega, show j-1+2+1 = j+2 by omega,
      show i-1+1 = i by omega, show j-1+1 = j by omega] at a
  exact a
end Penney

namespace Penney
def edge (x : Word) (i : Nat) := x i < x (i+1)
def signPeriod (x : Word) (n p : Nat) :=
  ∀ i, i+p < n → (edge x i ↔ edge x (i+p))
def constant (x : Word) (n : Nat) := ∀ i, i < n → (edge x 0 ↔ edge x i)

variable {x : Word} {k j n p : Nat}

theorem adjacent (pos : 1 ≤ p) (len : 2*p ≤ n)
    (a : signPeriod x n p) (b : signPeriod x n (p+1)) : constant x n := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases large : p ≤ i
    · have h := a (i-p) (by omega)
      rw [show i-p+p = i by omega] at h
      exact (ih (i-p) (by omega) (by omega)).trans h
    cases i with
    | zero => rfl
    | succ i =>
      have h := b i (by omega)
      rw [show i+(p+1) = i.succ+p by omega] at h
      exact ((ih i (by omega) (by omega)).trans h).trans (a _ (by omega)).symm

theorem selfSigns (h : overlap x x k j) : signPeriod x (k-1) j := by
  intro i b
  have t := (h i (i+1) (by omega) (by omega)).symm
  rw [show i+1+j = i+j+1 by omega] at t
  exact t

theorem arSigns (h : overlap (opener x) x k j) : signPeriod x k (j+1) := by
  intro i b
  have t := (h i (i+1) (by omega) (by omega)).symm
  simp only [opener] at t
  rw [show i+1+j+1 = i+j+1+1 by omega] at t
  exact t

theorem caSigns {c : Word} (pre : overlap c x k 1)
    (ca : overlap c x k (j+1)) : signPeriod x (k-2) j := by
  intro i b
  have t := (ca i (i+1) (by omega) (by omega)).symm
  have u := pre (i+j) (i+j+1) (by omega) (by omega)
  rw [show i+1+(j+1) = i+j+1+1 by omega] at t
  exact t.trans u

theorem orientSigns (nk : 3 ≤ k) (inj : Simple x k) (h : constant x (k-1)) :
    M x k ∨ M (neg x) k := by
  by_cases up : edge x 0
  · exact .inl (fun i a => (h i (by omega)).mp up)
  right
  intro i a
  have ne := inj i (i+1) (by omega) (by omega) (by omega)
  have no : ¬edge x i := fun hi => up ((h i (by omega)).mpr hi)
  simp only [edge,neg] at *
  omega

theorem arRR (len : 7 ≤ k) (shift : j = 2 ∨ j = 3)
    (inj : Simple x k) (ar : overlap (opener x) x k j) (rr : overlap x x k j) :
    M x k ∨ M (neg x) k := by
  apply orientSigns (by omega) inj
  exact adjacent (by omega : 1 ≤ j) (by omega) (selfSigns rr)
    (fun i b => arSigns ar i (by omega))

theorem arAA (len : 7 ≤ k) (inj : Simple x k)
    (ar : overlap (opener x) x k 2) (aa : overlap (opener x) (opener x) k 2) :
    M x k ∨ M (neg x) k := by
  have h : constant (opener x) (k-2) := by
    apply adjacent (by decide : 1 ≤ 2) (by omega)
    · exact fun i b => selfSigns aa i (by omega)
    · intro i b
      have t := arSigns ar (i+1) (by omega)
      simp only [edge,opener] at *
      rw [show i+1+3 = i+3+1 by omega] at t
      exact t
  apply orientSigns (by omega) inj
  intro i a
  by_cases e : i = 0
  · subst i; rfl
  have t := (h 2 (by omega)).symm.trans (h (i-1) (by omega))
  change edge x 3 ↔ edge x (i-1+1) at t
  rw [show i-1+1 = i by omega] at t
  exact (arSigns ar 0 (by omega)).trans t

theorem aaCA {c : Word} (len : 7 ≤ k) (shift : j = 1 ∨ j = 2)
    (pre : overlap c x k 1) (ca : overlap c x k (j+1)) (aa : overlap x x k (j+1)) :
    constant x (k-1) := by
  have h : constant x (k-2) :=
    adjacent (by omega : 1 ≤ j) (by omega) (caSigns pre ca)
      (fun i b => selfSigns aa i (by omega))
  intro i a
  by_cases e : i < k-2
  · exact h i e
  have t := selfSigns aa (i-(j+1)) (by omega)
  rw [show i-(j+1)+(j+1) = i by omega] at t
  exact (h _ (by omega)).trans t

theorem tailCA {c : Word} (len : 7 ≤ k) (inj : Simple x k)
    (pre : overlap c (opener x) k 1) (ca : overlap c (opener x) k 2)
    (other : overlap x x k 2 ∨ overlap (opener x) x k 2) :
    M x k ∨ M (neg x) k := by
  have h : constant (opener x) (k-2) := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (caSigns (j := 1) pre ca i hi)
  have link : edge x 0 ↔ edge x 1 := by
    rcases other with rr|ar
    · exact (selfSigns rr 0 (by omega)).trans (h 1 (by omega)).symm
    · exact (arSigns ar 0 (by omega)).trans (h 2 (by omega)).symm
  apply orientSigns (by omega) inj
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact link.trans (h i (by omega))
end Penney
