/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
Powers in a random word.
-/
namespace Powers

/-- `f 0 + … + f (n-1)`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

/-- All words of length `n` over the letters `0, …, q-1`. -/
def words (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range q).flatMap fun c => (words q n).map fun w => c :: w

/-- The sum of `f` over all these words. -/
def total (q n : Nat) (f : List Nat → Nat) : Nat := ((words q n).map f).sum

/-- The `k` consecutive blocks of length `a` from position `i` lie in `w` and are equal. -/
def At (w : List Nat) (k i a : Nat) : Prop :=
  i + k * a ≤ w.length ∧ ∀ r, r < k → (w.drop (i + r * a)).take a = (w.drop i).take a

instance (w : List Nat) (k i a : Nat) : Decidable (At w k i a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ r, r < k → _))

/-- The number of occurrences of `k`-th powers in `w`: pairs of a position `i` and a period `a + 1`. -/
def occ (k : Nat) (w : List Nat) : Nat :=
  sum (fun a => sum (fun i => if At w k i (a + 1) then 1 else 0) w.length) w.length

example : occ 2 [0, 0, 0, 1, 0, 1] = 3 ∧ occ 3 [0, 0, 0, 1, 0, 1] = 1 := by decide

/-! ### Sums -/

theorem sum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) : sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sum_zero (n : Nat) : sum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; omega

theorem sum_const (c n : Nat) : sum (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum]; rw [ih, Nat.succ_mul]

theorem sum_add (f g : Nat → Nat) (n : Nat) : sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; omega

theorem mul_sum (c : Nat) (f : Nat → Nat) (n : Nat) : c * sum f n = sum (fun i => c * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [Nat.mul_add, ih]

theorem sum_mul (c : Nat) (f : Nat → Nat) (n : Nat) : sum f n * c = sum (fun i => f i * c) n := by
  rw [Nat.mul_comm, mul_sum]; exact sum_congr fun i _ => Nat.mul_comm _ _

theorem sum_comm (f : Nat → Nat → Nat) (n m : Nat) :
    sum (fun i => sum (fun j => f i j) m) n = sum (fun j => sum (fun i => f i j) n) m := by
  induction n with
  | zero => exact (sum_zero m).symm
  | succ n ih => simp only [sum]; rw [ih, ← sum_add]

/-- Terms that vanish can be left out at the end. -/
theorem sum_cut {f : Nat → Nat} {m n : Nat} (hm : m ≤ n) (h : ∀ i, m ≤ i → i < n → f i = 0) :
    sum f n = sum f m := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · obtain rfl : m = n + 1 := by omega
      rfl
    · simp only [sum]
      rw [ih hn fun i h1 h2 => h i h1 (by omega), h n hn (by omega)]; rfl

theorem term_le (f : Nat → Nat) {i n : Nat} (h : i < n) : f i ≤ sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    rcases Nat.lt_or_ge i n with hi | hi
    · have := ih hi; omega
    · obtain rfl : i = n := by omega
      omega

/-- Exactly one of the numbers below `q` is `x`. -/
theorem sum_one {q x : Nat} (h : x < q) (c : Nat) : sum (fun i => if i = x then c else 0) q = c := by
  induction q with
  | zero => omega
  | succ q ih =>
    simp only [sum]
    rcases Nat.lt_or_ge x q with hx | hx
    · rw [ih hx, ite_eq_right (by omega)]; rfl
    · obtain rfl : x = q := by omega
      rw [sum_congr (g := fun _ => 0) fun i hi => ite_eq_right (by omega), sum_zero]; simp

/-! ### Sums over words -/

theorem total_zero (q : Nat) (f : List Nat → Nat) : total q 0 f = f [] := by simp [total, words]

theorem flat_sum (l : Nat → List (List Nat)) (f : List Nat → Nat) (q : Nat) :
    (((List.range q).flatMap l).map f).sum = sum (fun c => ((l c).map f).sum) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [sum]

theorem total_succ (q n : Nat) (f : List Nat → Nat) :
    total q (n + 1) f = sum (fun c => total q n fun w => f (c :: w)) q := by
  unfold total
  rw [words, flat_sum]
  exact sum_congr fun c _ => by rw [List.map_map]; rfl

theorem mem_words {q n : Nat} {w : List Nat} : w ∈ words q n ↔ w.length = n ∧ ∀ c, c ∈ w → c < q := by
  induction n generalizing w with
  | zero =>
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h
  | succ n ih =>
    simp only [words, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := ih.mp hv
      refine ⟨by simp [h1], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact h2 d hd
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons c v =>
        exact ⟨c, h2 c (by simp), v, ih.mpr ⟨by simpa using h1, fun d hd => h2 d (by simp [hd])⟩, rfl⟩

theorem nodup_words (q n : Nat) : (words q n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp fun h h' => h (by injection h')
    · refine List.Pairwise.imp ?_ (List.nodup_range (n := q))
      intro c d hcd x hx y hy h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      injection h with h _; exact hcd h

theorem list_congr {l : List (List Nat)} {f g : List Nat → Nat} (h : ∀ w, w ∈ l → f w = g w) :
    (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem total_congr {q n : Nat} {f g : List Nat → Nat}
    (h : ∀ w, w.length = n → (∀ c, c ∈ w → c < q) → f w = g w) : total q n f = total q n g :=
  list_congr fun w hw => h w (mem_words.mp hw).1 (mem_words.mp hw).2

theorem total_le {q n : Nat} {f g : List Nat → Nat}
    (h : ∀ w, w.length = n → (∀ c, c ∈ w → c < q) → f w ≤ g w) : total q n f ≤ total q n g := by
  unfold total
  have h : ∀ w, w ∈ words q n → f w ≤ g w := fun w hw => h w (mem_words.mp hw).1 (mem_words.mp hw).2
  revert h
  generalize words q n = l
  intro h
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h w (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem total_add (q n : Nat) (f g : List Nat → Nat) :
    total q n (fun w => f w + g w) = total q n f + total q n g := by
  unfold total
  induction words q n with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem total_mul (q n c : Nat) (f : List Nat → Nat) : total q n (fun w => c * f w) = c * total q n f := by
  unfold total
  induction words q n with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem total_sum (q n m : Nat) (f : Nat → List Nat → Nat) :
    total q n (fun w => sum (fun i => f i w) m) = sum (fun i => total q n (f i)) m := by
  induction m with
  | zero =>
    simp only [sum]; unfold total
    induction words q n with
    | nil => rfl
    | cons w l ih => simp only [List.map_cons, List.sum_cons, ih]
  | succ m ih => simp only [sum]; rw [total_add, ih]

theorem total_one (q n : Nat) : total q n (fun _ => 1) = q ^ n := by
  induction n with
  | zero => simp [total_zero]
  | succ n ih => rw [total_succ, sum_congr fun _ _ => ih, sum_const, Nat.pow_succ, Nat.mul_comm]

/-- Every letter can be replaced by all letters in turn. -/
theorem total_set {q n p : Nat} (hp : p < n) (f : List Nat → Nat) :
    total q n (fun w => sum (fun c => f (w.set p c)) q) = q * total q n f := by
  induction n generalizing p f with
  | zero => omega
  | succ n ih =>
    rw [total_succ, total_succ]
    cases p with
    | zero =>
      simp only [List.set_cons_zero]
      rw [sum_const, total_sum]
    | succ p =>
      simp only [List.set_cons_succ]
      rw [mul_sum]
      exact sum_congr fun d _ => ih (by omega) fun w => f (d :: w)

/-- The number of words with a property. -/
def num (q n : Nat) (P : List Nat → Prop) [DecidablePred P] : Nat := total q n fun w => if P w then 1 else 0

theorem num_congr {q n : Nat} {P Q : List Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ w, w.length = n → (P w ↔ Q w)) : num q n P = num q n Q :=
  total_congr fun w hw _ => by simp only [h w hw]

theorem num_true (q n : Nat) (P : List Nat → Prop) [DecidablePred P] (h : ∀ w, w.length = n → P w) :
    num q n P = q ^ n := by
  rw [← total_one]; exact total_congr fun w hw _ => by rw [ite_eq_left (h w hw)]

/-- The condition that a letter agrees with another one divides the number of words by `q`,
if the remaining conditions do not depend on this letter. -/
theorem num_tie {q n p r : Nat} (hp : p < n) (hr : r < n) (hpr : p ≠ r) (P : List Nat → Prop) [DecidablePred P]
    (h : ∀ w c, P (w.set p c) ↔ P w) : q * num q n (fun w => P w ∧ w[p]? = w[r]?) = num q n P := by
  unfold num
  rw [← total_set hp]
  refine total_congr fun w hw hq => ?_
  have hx : w[r]? = some (w[r]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hx' : w[r]'(by omega) < q := hq _ (List.getElem_mem _)
  have : ∀ c, ((P (w.set p c) ∧ (w.set p c)[p]? = (w.set p c)[r]?) ↔ (P w ∧ c = w[r]'(by omega))) := by
    intro c
    rw [h w c, List.getElem?_set_self (by omega), List.getElem?_set_ne hpr, hx]
    simp
  simp only [this]
  by_cases hP : P w
  · simp only [hP, true_and, ite_true]; exact sum_one hx' 1
  · simp only [hP, false_and, ite_false]; exact sum_zero q

theorem mul3 (x y z : Nat) : x * (y * z) = z * x * y := by rw [← Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]

/-- `w` has period `a` on the `x` places from `i`. -/
def Per (w : List Nat) (i x a : Nat) : Prop := ∀ s, s + a < x → w[i + s]? = w[i + (s + a)]?

theorem per_iff {w : List Nat} {i x a : Nat} : Per w i x a ↔ ∀ s, s < x → s + a < x → w[i + s]? = w[i + (s + a)]? :=
  ⟨fun h s _ => h s, fun h s hs => h s (by omega) hs⟩

instance (w : List Nat) (i x a : Nat) : Decidable (Per w i x a) := decidable_of_iff' _ per_iff

/-- Without the last place. -/
theorem per_right {w : List Nat} {i x a : Nat} (h : a ≤ x) :
    Per w i (x + 1) a ↔ Per w i x a ∧ w[i + x]? = w[i + (x - a)]? := by
  constructor
  · intro H
    refine ⟨fun s hs => H s (by omega), ?_⟩
    have := H (x - a) (by omega)
    rw [this]; congr 2; omega
  · rintro ⟨H, e⟩ s hs
    rcases Nat.lt_or_ge (s + a) x with h1 | h1
    · exact H s h1
    · obtain rfl : s = x - a := by omega
      rw [← e]; congr 2; omega

/-- Without the first place. -/
theorem per_left {w : List Nat} {i x a : Nat} (h : a ≤ x) :
    Per w i (x + 1) a ↔ Per w (i + 1) x a ∧ w[i]? = w[i + a]? := by
  constructor
  · intro H
    refine ⟨fun s hs => ?_, ?_⟩
    · have := H (s + 1) (by omega)
      rw [show i + 1 + s = i + (s + 1) by omega, this]; congr 1; omega
    · have := H 0 (by omega)
      simpa using this
  · rintro ⟨H, e⟩ s hs
    cases s with
    | zero => simpa using e
    | succ s =>
      have := H s (by omega)
      rw [show i + (s + 1) = i + 1 + s by omega, this]; congr 1; omega

theorem per_void {w : List Nat} {i x a : Nat} (h : x ≤ a) : Per w i x a := fun s hs => by omega

/-- A letter outside of the interval has no influence. -/
theorem per_set {w : List Nat} {i x a p : Nat} (h : p < i ∨ i + x ≤ p) (c : Nat) :
    Per (w.set p c) i x a ↔ Per w i x a := by
  have key : ∀ s, s < x → (w.set p c)[i + s]? = w[i + s]? := fun s hs =>
    List.getElem?_set_ne (by omega)
  constructor
  · intro H s hs; rw [← key s (by omega), ← key (s + a) (by omega)]; exact H s hs
  · intro H s hs; rw [key s (by omega), key (s + a) (by omega)]; exact H s hs

/-- One step of the Euclidean algorithm. -/
theorem per_sub {w : List Nat} {i x a b : Nat} (h : a ≤ b) :
    (Per w i x a ∧ Per w i x b) ↔ (Per w i x a ∧ Per w i (x - a) (b - a)) := by
  constructor
  · rintro ⟨H, K⟩
    refine ⟨H, fun s hs => ?_⟩
    rw [K s (by omega), H (s + (b - a)) (by omega)]; congr 2; omega
  · rintro ⟨H, K⟩
    refine ⟨H, fun s hs => ?_⟩
    rw [K s (by omega), H (s + (b - a)) (by omega)]; congr 2; omega

/-- The number of words with one period. -/
theorem num_one {q n i a : Nat} (ha : 1 ≤ a) (x : Nat) (hx : i + x ≤ n) :
    num q n (fun w => Per w i x a) * q ^ (x - a) = q ^ n := by
  induction x with
  | zero => rw [num_true q n _ fun w _ => per_void (by omega)]; simp
  | succ x ih =>
    rcases Nat.lt_or_ge x a with h | h
    · rw [num_true q n _ fun w _ => per_void (by omega), show x + 1 - a = 0 by omega]; simp
    · have h1 : q * num q n (fun w => Per w i (x + 1) a) = num q n (fun w => Per w i x a) := by
        rw [← num_tie (q := q) (p := i + x) (r := i + (x - a)) (by omega) (by omega) (by omega)
          (fun w => Per w i x a) fun w c => per_set (by omega) c]
        exact congrArg _ (num_congr fun w _ => per_right h)
      rw [← ih (by omega), ← h1, show x + 1 - a = (x - a) + 1 by omega, Nat.pow_succ, mul3]

/-- The number of words with period `a` on one interval and `b` on another one, times `q` for every condition. -/
def Holds (q n i x a j y b : Nat) : Prop :=
  num q n (fun w => Per w i x a ∧ Per w j y b) * q ^ ((x - a) + (y - b)) =
    q ^ (n + (min (i + x) (j + y) - max i j + Nat.gcd a b - (a + b)))

theorem Holds.symm {q n i x a j y b : Nat} (h : Holds q n i x a j y b) : Holds q n j y b i x a := by
  unfold Holds at *
  rw [num_congr (Q := fun w => Per w i x a ∧ Per w j y b) fun w _ => And.comm, Nat.add_comm (y - b), h,
    Nat.min_comm, Nat.max_comm, Nat.gcd_comm, Nat.add_comm a b]

theorem holds {q n : Nat} (N : Nat) : ∀ i x a j y b, x + y = N → 1 ≤ a → 1 ≤ b → i + x ≤ n →
    j + y ≤ n → Holds q n i x a j y b := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
  -- the last or the first place belongs to one interval only
  have right : ∀ i x a j y b, x + y = N → 1 ≤ a → 1 ≤ b → i + x ≤ n → j + y ≤ n → a < x → j + y < i + x →
      Holds q n i x a j y b := by
    intro i x a j y b hN ha hb hi hj hx hr
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    have h := ih (x + y) (by omega) i x a j y b rfl ha hb (by omega) hj
    unfold Holds at *
    have h1 : q * num q n (fun w => Per w i (x + 1) a ∧ Per w j y b) = num q n (fun w => Per w i x a ∧ Per w j y b) := by
      rw [← num_tie (q := q) (p := i + x) (r := i + (x - a)) (by omega) (by omega) (by omega)
        (fun w => Per w i x a ∧ Per w j y b) fun w c => by rw [per_set (by omega) c, per_set (by omega) c]]
      refine congrArg _ (num_congr fun w _ => ?_)
      rw [per_right (by omega)]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [show min (i + (x + 1)) (j + y) = min (i + x) (j + y) by omega, ← h, ← h1,
      show x + 1 - a + (y - b) = (x - a + (y - b)) + 1 by omega, Nat.pow_succ, mul3]
  have left : ∀ i x a j y b, x + y = N → 1 ≤ a → 1 ≤ b → i + x ≤ n → j + y ≤ n → a < x → i < j →
      Holds q n i x a j y b := by
    intro i x a j y b hN ha hb hi hj hx hr
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    have h := ih (x + y) (by omega) (i + 1) x a j y b rfl ha hb (by omega) hj
    unfold Holds at *
    have h1 : q * num q n (fun w => Per w i (x + 1) a ∧ Per w j y b) =
        num q n (fun w => Per w (i + 1) x a ∧ Per w j y b) := by
      rw [← num_tie (q := q) (p := i) (r := i + a) (by omega) (by omega) (by omega)
        (fun w => Per w (i + 1) x a ∧ Per w j y b) fun w c => by rw [per_set (by omega) c, per_set (by omega) c]]
      refine congrArg _ (num_congr fun w _ => ?_)
      rw [per_left (by omega)]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [show min (i + (x + 1)) (j + y) - max i j = min (i + 1 + x) (j + y) - max (i + 1) j by omega, ← h, ← h1,
      show x + 1 - a + (y - b) = (x - a + (y - b)) + 1 by omega, Nat.pow_succ, mul3]
  -- equal intervals
  have same : ∀ i x a b, x + x = N → 1 ≤ a → 1 ≤ b → i + x ≤ n → a < x → a ≤ b → Holds q n i x a i x b := by
    intro i x a b hN ha hb hi hx hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hab
    · unfold Holds
      have h := num_one (q := q) ha x hi
      rw [num_congr (Q := fun w => Per w i x a) fun w _ => and_self_iff, Nat.pow_add, ← Nat.mul_assoc, h,
        ← Nat.pow_add, Nat.gcd_self]
      congr 1; omega
    · have h := ih (x + (x - a)) (by omega) i x a i (x - a) (b - a) rfl ha (by omega) hi (by omega)
      unfold Holds at *
      rw [num_congr fun w _ => per_sub (Nat.le_of_lt hab)]
      have hg : Nat.gcd a (b - a) = Nat.gcd a b := Nat.gcd_sub_self_right (Nat.le_of_lt hab)
      have hg1 : Nat.gcd a b ≤ a := Nat.gcd_le_left _ (by omega)
      rw [hg] at h
      rw [show x - a + (x - b) = x - a + (x - a - (b - a)) by omega, h]
      congr 1; omega
  intro i x a j y b hN ha hb hi hj
  have hga : Nat.gcd a b ≤ a := Nat.gcd_le_left _ (by omega)
  have hgb : Nat.gcd a b ≤ b := Nat.gcd_le_right _ (by omega)
  -- an interval without a condition
  have void : ∀ i x a j y b, x + y = N → 1 ≤ a → 1 ≤ b → i + x ≤ n → j + y ≤ n → x ≤ a → Holds q n i x a j y b := by
    intro i x a j y b hN ha hb hi hj hx
    have hgb : Nat.gcd a b ≤ b := Nat.gcd_le_right _ (by omega)
    unfold Holds
    rw [num_congr (Q := fun w => Per w j y b) fun w _ => and_iff_right (per_void hx),
      show x - a + (y - b) = y - b by omega, num_one hb y hj]
    congr 1; omega
  rcases Nat.lt_or_ge a x with hx | hx
  · rcases Nat.lt_or_ge b y with hy | hy
    · rcases Nat.lt_trichotomy (i + x) (j + y) with h | h | h
      · exact (right j y b i x a (by omega) hb ha hj hi hy h).symm
      · rcases Nat.lt_trichotomy i j with h' | h' | h'
        · exact left i x a j y b hN ha hb hi hj hx h'
        · obtain rfl := h'
          obtain rfl : x = y := by omega
          rcases Nat.le_total a b with hab | hab
          · exact same i x a b hN ha hb hi hx hab
          · exact (same i x b a hN hb ha hi hy hab).symm
        · exact (left j y b i x a (by omega) hb ha hj hi hy h').symm
      · exact right i x a j y b hN ha hb hi hj hx h
    · exact (void j y b i x a (by omega) hb ha hj hi hy).symm
  · exact void i x a j y b hN ha hb hi hj hx

theorem block {w : List Nat} (m a u : Nat) : ((w.drop m).take a)[u]? = if u < a then w[m + u]? else none := by
  rw [List.getElem?_take]; split
  · rw [List.getElem?_drop]
  · rfl

/-- Equal blocks are the same as a period. -/
theorem at_iff {w : List Nat} {k i a : Nat} (ha : 1 ≤ a) :
    At w k i a ↔ i + k * a ≤ w.length ∧ Per w i (k * a) a := by
  refine and_congr_right fun hl => ⟨fun H s hs => ?_, fun H r => ?_⟩
  · -- the place s in block r at u
    have h1 : a * (s / a) + s % a = s := Nat.div_add_mod s a
    have h2 : s % a < a := Nat.mod_lt _ (by omega)
    have hr : s / a + 1 < k := by
      refine Nat.lt_of_mul_lt_mul_right (a := a) ?_
      rw [Nat.succ_mul, Nat.mul_comm]; omega
    have e1 := congrArg (·[s % a]?) (H (s / a) (by omega))
    have e2 := congrArg (·[s % a]?) (H (s / a + 1) hr)
    simp only [block, h2, ite_true] at e1 e2
    have e3 := e1.trans e2.symm
    rw [Nat.succ_mul] at e3
    have h3 : s / a * a = a * (s / a) := Nat.mul_comm _ _
    rw [show i + s = i + s / a * a + s % a by omega, e3]; congr 1; omega
  · induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [← ih (by omega)]
      refine List.ext_getElem? fun u => ?_
      rw [block, block]
      split
      · rename_i hu
        have h1 : (r + 1 + 1) * a ≤ k * a := Nat.mul_le_mul_right _ hr
        simp only [Nat.succ_mul] at h1
        have := H (r * a + u) (by omega)
        rw [Nat.succ_mul, show i + r * a + u = i + (r * a + u) by omega, this]; congr 1; omega
      · rfl

/-- The number of words with a `k`-th power of period `a` at `i`. -/
theorem single {q n k i a : Nat} (ha : 1 ≤ a) (h : i + k * a ≤ n) :
    num q n (fun w => At w k i a) * q ^ ((k - 1) * a) = q ^ n := by
  rw [num_congr (Q := fun w => Per w i (k * a) a) fun w hw => by rw [at_iff ha, hw]; exact and_iff_right h,
    Nat.sub_mul, Nat.one_mul]
  exact num_one ha _ h

/-- **Two powers in one word.** The exponent on the right is `n + max (t - a - b + gcd a b) 0`, where `t` is the
number of common places of the two intervals. -/
theorem joint {q n k l i j a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hA : i + k * a ≤ n)
    (hB : j + l * b ≤ n) :
    num q n (fun w => At w k i a ∧ At w l j b) * q ^ ((k - 1) * a + (l - 1) * b) =
      q ^ (n + (min (i + k * a) (j + l * b) - max i j + Nat.gcd a b - (a + b))) := by
  rw [num_congr (Q := fun w => Per w i (k * a) a ∧ Per w j (l * b) b) fun w hw => by
      rw [at_iff ha, at_iff hb, hw]; exact and_congr (and_iff_right hA) (and_iff_right hB),
    Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul]
  exact holds _ i (k * a) a j (l * b) b rfl ha hb hA hB

/-- Sums over pairs. -/
def sum2 (f : Nat → Nat → Nat) (n : Nat) : Nat := sum (fun a => sum (fun i => f a i) n) n

theorem sum2_congr {f g : Nat → Nat → Nat} {n : Nat} (h : ∀ a i, a < n → i < n → f a i = g a i) : sum2 f n = sum2 g n :=
  sum_congr fun a ha => sum_congr fun i hi => h a i ha hi

theorem sum2_add (f g : Nat → Nat → Nat) (n : Nat) : sum2 (fun a i => f a i + g a i) n = sum2 f n + sum2 g n := by
  unfold sum2; rw [← sum_add]; exact sum_congr fun a _ => sum_add _ _ n

theorem mul_sum2 (c : Nat) (f : Nat → Nat → Nat) (n : Nat) : c * sum2 f n = sum2 (fun a i => c * f a i) n := by
  unfold sum2; rw [mul_sum]; exact sum_congr fun a _ => mul_sum _ _ n

theorem sum2_mul (c : Nat) (f : Nat → Nat → Nat) (n : Nat) : sum2 f n * c = sum2 (fun a i => f a i * c) n := by
  unfold sum2; rw [sum_mul]; exact sum_congr fun a _ => sum_mul _ _ n

theorem sum2_mul_sum2 (f g : Nat → Nat → Nat) (n : Nat) :
    sum2 f n * sum2 g n = sum2 (fun a i => sum2 (fun b j => f a i * g b j) n) n := by
  rw [sum2_mul]; exact sum2_congr fun a i _ _ => mul_sum2 _ _ n

theorem total_sum2 (q n m : Nat) (f : Nat → Nat → List Nat → Nat) :
    total q n (fun w => sum2 (fun a i => f a i w) m) = sum2 (fun a i => total q n (f a i)) m := by
  unfold sum2; rw [total_sum]; exact sum_congr fun a _ => total_sum q n m _

/-- The weight `q ^ n · q ^ (-(k-1)a)` of a period. -/
def pw (q n k a : Nat) : Nat := q ^ (n - (k - 1) * a)

/-- The exponent in the formula for two powers. -/
def ex (k l a b i j : Nat) : Nat := min (i + k * a) (j + l * b) - max i j + Nat.gcd a b - (a + b)

theorem km {k a n i : Nat} (h : i + k * a ≤ n) : (k - 1) * a ≤ n := by
  have : (k - 1) * a ≤ k * a := Nat.mul_le_mul_right _ (by omega)
  omega

theorem pw_mul {q n k a i : Nat} (h : i + k * a ≤ n) : pw q n k a * q ^ ((k - 1) * a) = q ^ n := by
  unfold pw; rw [← Nat.pow_add]; congr 1; have := km h; omega

theorem num_at {q n k i a : Nat} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    num q n (fun w => At w k i a) = if i + k * a ≤ n then pw q n k a else 0 := by
  split
  · rename_i h
    refine Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq (n := (k - 1) * a)) ?_
    rw [single ha h, pw_mul h]
  · rename_i h
    refine Eq.trans (total_congr (g := fun _ => 0 * 1) fun w hw _ => ?_) (by rw [total_mul]; simp)
    rw [ite_eq_right fun h' => h (hw ▸ h'.1)]

theorem num_two {q n k l i j a b : Nat} (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    q ^ n * num q n (fun w => At w k i a ∧ At w l j b) =
      num q n (fun w => At w k i a) * num q n (fun w => At w l j b) +
      if i + k * a ≤ n ∧ j + l * b ≤ n then pw q n k a * pw q n l b * (q ^ ex k l a b i j - 1) else 0 := by
  rw [num_at hq ha, num_at hq hb]
  by_cases h1 : i + k * a ≤ n
  · by_cases h2 : j + l * b ≤ n
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      have e1 := pw_mul (q := q) h1
      have e2 := pw_mul (q := q) h2
      have e3 := joint (q := q) (k := k) (l := l) ha hb h1 h2
      have hp : 1 ≤ q ^ ex k l a b i j := Nat.pow_pos hq
      have e4 : pw q n k a * pw q n l b + pw q n k a * pw q n l b * (q ^ ex k l a b i j - 1) =
          pw q n k a * pw q n l b * q ^ ex k l a b i j := by
        rw [Nat.mul_sub, Nat.mul_one]
        have := Nat.mul_le_mul_left (pw q n k a * pw q n l b) hp
        omega
      rw [e4]
      refine Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq (n := (k - 1) * a + (l - 1) * b)) ?_
      rw [Nat.mul_assoc, e3, Nat.pow_add, Nat.pow_add]
      rw [show min (i + k * a) (j + l * b) - max i j + a.gcd b - (a + b) = ex k l a b i j from rfl]
      calc q ^ n * (q ^ n * q ^ ex k l a b i j)
          = (pw q n k a * q ^ ((k - 1) * a)) * ((pw q n l b * q ^ ((l - 1) * b)) * q ^ ex k l a b i j) := by rw [e1, e2]
        _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · rw [ite_eq_right h2, ite_eq_right (c := i + k * a ≤ n ∧ j + l * b ≤ n) fun h => h2 h.2, Nat.mul_zero]
      refine Nat.mul_eq_zero.mpr (.inr ?_)
      refine Eq.trans (total_congr (g := fun _ => 0 * 1) fun w hw _ => ?_) (by rw [total_mul]; simp)
      rw [ite_eq_right fun h' => h2 (hw ▸ h'.2.1)]
  · rw [ite_eq_right h1, ite_eq_right (c := i + k * a ≤ n ∧ j + l * b ≤ n) fun h => h1 h.1, Nat.zero_mul]
    refine Nat.mul_eq_zero.mpr (.inr ?_)
    refine Eq.trans (total_congr (g := fun _ => 0 * 1) fun w hw _ => ?_) (by rw [total_mul]; simp)
    rw [ite_eq_right fun h' => h1 (hw ▸ h'.1.1)]

/-- `q ^ (2n)` times the covariance of the numbers of `k`-th and `l`-th powers, as a sum over all pairs of an
occurrence of period `a + 1` at `i` and one of period `b + 1` at `j`. -/
def cov (q n k l : Nat) : Nat :=
  sum2 (fun a i => sum2 (fun b j =>
    if i + k * (a + 1) ≤ n ∧ j + l * (b + 1) ≤ n then
      q ^ (n - (k - 1) * (a + 1)) * q ^ (n - (l - 1) * (b + 1)) *
        (q ^ (min (i + k * (a + 1)) (j + l * (b + 1)) - max i j + Nat.gcd (a + 1) (b + 1) - (a + 1 + (b + 1))) - 1)
    else 0) n) n

/-- **The covariance formula.** -/
theorem covariance {q : Nat} (hq : 1 ≤ q) (n k l : Nat) :
    q ^ n * total q n (fun w => occ k w * occ l w) = total q n (occ k) * total q n (occ l) + cov q n k l := by
  have h1 : ∀ k, total q n (occ k) = sum2 (fun a i => num q n fun w => At w k i (a + 1)) n := fun k => by
    rw [show (sum2 (fun a i => num q n fun w => At w k i (a + 1)) n) =
      sum2 (fun a i => total q n fun w => if At w k i (a + 1) then 1 else 0) n from rfl, ← total_sum2]
    exact total_congr fun w hw _ => by unfold occ sum2; rw [hw]
  have h2 : total q n (fun w => occ k w * occ l w) =
      sum2 (fun a i => sum2 (fun b j => num q n fun w => At w k i (a + 1) ∧ At w l j (b + 1)) n) n := by
    have : ∀ a i, sum2 (fun b j => num q n fun w => At w k i (a + 1) ∧ At w l j (b + 1)) n =
        total q n fun w => sum2 (fun b j => if At w k i (a + 1) ∧ At w l j (b + 1) then 1 else 0) n := fun a i =>
      (total_sum2 q n n _).symm
    simp only [this]
    rw [← total_sum2]
    refine total_congr fun w hw _ => ?_
    have e1 : occ k w = sum2 (fun a i => if At w k i (a + 1) then 1 else 0) n := by unfold occ sum2; rw [hw]
    have e2 : occ l w = sum2 (fun a i => if At w l i (a + 1) then 1 else 0) n := by unfold occ sum2; rw [hw]
    rw [e1, e2, sum2_mul_sum2]
    refine sum2_congr fun a i _ _ => sum2_congr fun b j _ _ => ?_
    by_cases hA : At w k i (a + 1) <;> by_cases hB : At w l j (b + 1) <;> simp [hA, hB]
  rw [h1, h1, h2, mul_sum2, sum2_mul_sum2]
  unfold cov
  rw [← sum2_add]
  refine sum2_congr fun a i _ _ => ?_
  rw [mul_sum2, ← sum2_add]
  exact sum2_congr fun b j _ _ => num_two hq (by omega) (by omega)

/-- **The mean.** There are `n + 1 - k a` places for period `a`. -/
theorem mean {q k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (n : Nat) :
    total q n (occ k) = sum (fun a => (n + 1 - k * (a + 1)) * q ^ (n - (k - 1) * (a + 1))) n := by
  have h1 : total q n (occ k) = sum2 (fun a i => num q n fun w => At w k i (a + 1)) n := by
    rw [show (sum2 (fun a i => num q n fun w => At w k i (a + 1)) n) =
      sum2 (fun a i => total q n fun w => if At w k i (a + 1) then 1 else 0) n from rfl, ← total_sum2]
    exact total_congr fun w hw _ => by unfold occ sum2; rw [hw]
  rw [h1]
  refine sum_congr fun a _ => ?_
  have hka : a + 1 ≤ k * (a + 1) := Nat.le_mul_of_pos_left _ hk
  rw [sum_congr fun i _ => num_at hq (by omega), sum_cut (m := n + 1 - k * (a + 1)) (by omega)
    fun i h1 _ => ite_eq_right (by omega), sum_congr (g := fun _ => pw q n k (a + 1)) fun i hi => ite_eq_left (by omega),
    sum_const]
  rfl

theorem geo (p e : Nat) : sum (fun u => p * (p + 1) ^ u) e + 1 = (p + 1) ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [sum]; rw [Nat.pow_succ, Nat.mul_succ, ← ih, Nat.mul_comm]; omega

/-- `q ^ e - 1` as a sum over the layers below `e`. -/
theorem layer {p e E : Nat} (h : e ≤ E) :
    (p + 1) ^ e - 1 = sum (fun u => if u < e then p * (p + 1) ^ u else 0) E := by
  rw [sum_cut h fun i h1 _ => ite_eq_right (by omega), sum_congr (g := fun u => p * (p + 1) ^ u) fun i hi =>
    ite_eq_left hi, ← geo p e]
  omega

/-- The number of places in an interval. -/
theorem between (l h X N : Nat) :
    sum (fun i => if l < i + X ∧ i < h then 1 else 0) N ≤ min N h + X - (l + 1) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih => simp only [sum]; split <;> omega

theorem closed (p L E : Nat) :
    p * sum (fun u => p * (p + 1) ^ u * (L + 2 * (E - 1 - u) + 1)) E + 2 * E * p + (L * p + p + 2) =
      (L * p + p + 2) * (p + 1) ^ E := by
  induction E with
  | zero => simp [sum]
  | succ E ih =>
    have h1 : sum (fun u => p * (p + 1) ^ u * (L + 2 * (E + 1 - 1 - u) + 1)) E =
        sum (fun u => p * (p + 1) ^ u * (L + 2 * (E - 1 - u) + 1)) E + 2 * sum (fun u => p * (p + 1) ^ u) E := by
      rw [mul_sum, ← sum_add]
      refine sum_congr fun u hu => ?_
      rw [show L + 2 * (E + 1 - 1 - u) + 1 = (L + 2 * (E - 1 - u) + 1) + 2 by omega, Nat.mul_add,
        Nat.mul_comm 2 (p * (p + 1) ^ u)]
    have h2 := geo p E
    simp only [sum]
    rw [h1, show E + 1 - 1 - E = 0 by omega, Nat.pow_succ]
    generalize sum (fun u => p * (p + 1) ^ u * (L + 2 * (E - 1 - u) + 1)) E = S at *
    generalize sum (fun u => p * (p + 1) ^ u) E = G at *
    generalize (p + 1) ^ E = Q at *
    subst h2
    have h3 : p * S + 2 * E * p + (L * p + p + 2) = (L * p + p + 2) * (G + 1) := ih
    grind

/-- For a fixed interval of period `b ≥ a` the sum over all places of the interval of period `a`. -/
theorem row {p k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a ≤ b) (n j N : Nat) :
    p * sum (fun i => if i + k * a ≤ n then (p + 1) ^ ex k k a b i j - 1 else 0) N +
        2 * ((k - 1) * a + Nat.gcd a b - b) * p + ((k * b - k * a) * p + p + 2) ≤
      ((k * b - k * a) * p + p + 2) * (p + 1) ^ ((k - 1) * a + Nat.gcd a b - b) := by
  have hg : Nat.gcd a b ≤ a := Nat.gcd_le_left _ (by omega)
  have hka : k * a ≤ k * b := Nat.mul_le_mul_left _ hab
  have hk1 : (k - 1) * a + a = k * a := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.succ_mul]; rfl
  generalize hL : k * b - k * a = L
  generalize hE : (k - 1) * a + Nat.gcd a b - b = E
  have hex : ∀ i, ex k k a b i j ≤ E := fun i => by unfold ex; omega
  rw [← closed p L E]
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) _
  calc sum (fun i => if i + k * a ≤ n then (p + 1) ^ ex k k a b i j - 1 else 0) N
      ≤ sum (fun i => sum (fun u => if u < ex k k a b i j then p * (p + 1) ^ u else 0) E) N := by
        refine sum_le fun i _ => ?_
        rw [← layer (hex i)]; split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    _ = sum (fun u => sum (fun i => if u < ex k k a b i j then p * (p + 1) ^ u else 0) N) E := sum_comm _ _ _
    _ ≤ _ := by
        refine sum_le fun u hu => ?_
        calc sum (fun i => if u < ex k k a b i j then p * (p + 1) ^ u else 0) N
            ≤ sum (fun i => p * (p + 1) ^ u * if j + (a + b - Nat.gcd a b + u) < i + k * a ∧
                i < j + k * b - (a + b - Nat.gcd a b + u) then 1 else 0) N := by
              refine sum_le fun i _ => ?_
              split
              · rename_i h
                unfold ex at h
                rw [ite_eq_left (by omega), Nat.mul_one]; exact Nat.le_refl _
              · exact Nat.zero_le _
          _ = p * (p + 1) ^ u * sum (fun i => if j + (a + b - Nat.gcd a b + u) < i + k * a ∧
                i < j + k * b - (a + b - Nat.gcd a b + u) then 1 else 0) N := (mul_sum _ _ _).symm
          _ ≤ _ := by
              refine Nat.mul_le_mul_left _ (Nat.le_trans (between _ _ _ _) ?_)
              omega

/-- The part of the covariance that belongs to two periods. -/
def part (q n k a b : Nat) : Nat :=
  sum2 (fun i j => if i + k * a ≤ n ∧ j + k * b ≤ n then pw q n k a * pw q n k b * (q ^ ex k k a b i j - 1) else 0) n

theorem cov_part (q n k : Nat) : cov q n k k = sum2 (fun a b => part q n k (a + 1) (b + 1)) n := by
  unfold cov sum2
  refine sum_congr fun a _ => ?_
  rw [sum_comm]
  refine sum_congr fun b _ => rfl

theorem ex_comm (k a b i j : Nat) : ex k k a b i j = ex k k b a j i := by
  unfold ex; rw [Nat.min_comm, Nat.max_comm, Nat.gcd_comm, Nat.add_comm a b]

theorem part_comm (q n k a b : Nat) : part q n k a b = part q n k b a := by
  unfold part sum2
  rw [sum_comm]
  refine sum_congr fun j _ => sum_congr fun i _ => ?_
  rw [ex_comm, Nat.mul_comm (pw q n k a)]
  by_cases h1 : i + k * a ≤ n <;> by_cases h2 : j + k * b ≤ n <;> simp [h1, h2]

theorem part_le {p k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a ≤ b) (n : Nat) :
    p * part (p + 1) n k a b + (n + 1 - k * b) * (pw (p + 1) n k a * pw (p + 1) n k b *
        (2 * ((k - 1) * a + Nat.gcd a b - b) * p + ((k * b - k * a) * p + p + 2))) ≤
      (n + 1 - k * b) * (pw (p + 1) n k a * pw (p + 1) n k b *
        (((k * b - k * a) * p + p + 2) * (p + 1) ^ ((k - 1) * a + Nat.gcd a b - b))) := by
  have hkb : b ≤ k * b := Nat.le_mul_of_pos_left _ hk
  have h1 : part (p + 1) n k a b = sum (fun j => pw (p + 1) n k a * pw (p + 1) n k b *
      sum (fun i => if i + k * a ≤ n then (p + 1) ^ ex k k a b i j - 1 else 0) n) (n + 1 - k * b) := by
    unfold part sum2
    rw [sum_comm, sum_cut (m := n + 1 - k * b) (by omega) fun j h1 _ => by
      rw [sum_congr (g := fun _ => 0) fun i _ => ite_eq_right (by omega), sum_zero]]
    refine sum_congr fun j hj => ?_
    rw [mul_sum]
    refine sum_congr fun i _ => ?_
    have h2 : j + k * b ≤ n := by omega
    by_cases h1 : i + k * a ≤ n <;> simp [h1, h2]
  have h2 : ∀ c, (n + 1 - k * b) * c = sum (fun _ => c) (n + 1 - k * b) := fun c => (sum_const _ _).symm
  rw [h1, mul_sum, h2, h2, ← sum_add]
  refine sum_le fun j _ => ?_
  have h := Nat.mul_le_mul_left (pw (p + 1) n k a * pw (p + 1) n k b) (row (p := p) hk ha hab n j n)
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  rw [Nat.mul_left_comm, ← Nat.mul_add, ← Nat.add_assoc]

/-- A symmetric double sum. -/
theorem sum_square (f : Nat → Nat → Nat) (h : ∀ a b, f a b = f b a) (n : Nat) :
    sum2 f n = sum (fun b => f b b + 2 * sum (fun a => f a b) b) n := by
  have key : ∀ m, sum (fun a => sum (fun i => f a i) m) m = sum (fun b => f b b + 2 * sum (fun a => f a b) b) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sum]
      rw [sum_add, ih, sum_congr (g := fun a => f a m) (f := fun i => f m i) fun i _ => h m i]
      omega
  exact key n

theorem pw_succ {p n k a : Nat} (h : (k - 1) * (a + 1) ≤ n) :
    pw (p + 1) n k a = (p + 1) ^ (k - 1) * pw (p + 1) n k (a + 1) := by
  unfold pw; rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ] at *; omega

/-- Equal periods. -/
theorem part_same {p k a : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (n : Nat) :
    p * part (p + 1) n k a a + (n + 1 - k * a) * (pw (p + 1) n k a * pw (p + 1) n k a *
        (2 * ((k - 1) * a) * p + (p + 2))) ≤ (p + 2) * ((p + 1) ^ n * ((n + 1 - k * a) * pw (p + 1) n k a)) := by
  have h := part_le (p := p) hk ha (Nat.le_refl a) n
  rw [Nat.gcd_self, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul, Nat.zero_add] at h
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  rcases Nat.lt_or_ge n (k * a) with hn | hn
  · rw [show n + 1 - k * a = 0 by omega]; simp
  · rw [← pw_mul (q := p + 1) (i := 0) (n := n) (k := k) (a := a) (by omega)]
    generalize pw (p + 1) n k a = P
    generalize (p + 1) ^ ((k - 1) * a) = Q
    generalize n + 1 - k * a = N
    generalize p + 2 = r
    simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- The bound for two different periods. -/
def cross (p n k a b : Nat) : Nat :=
  ((k * b - k * a) * p + p + 2) * (pw (p + 1) n k a * ((p + 1) ^ ((k - 1) * a + Nat.gcd a b - b) - 1))

theorem part_cross {p k a b : Nat} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : a ≤ b) (n : Nat) :
    p * part (p + 1) n k a b ≤ (n + 1 - k * b) * (pw (p + 1) n k b * cross p n k a b) := by
  have h := part_le (p := p) hk ha hab n
  unfold cross
  have hq : 1 ≤ (p + 1) ^ ((k - 1) * a + Nat.gcd a b - b) := Nat.pow_pos (by omega)
  generalize (p + 1) ^ ((k - 1) * a + Nat.gcd a b - b) = Q at *
  obtain ⟨Q, rfl⟩ : ∃ z, Q = z + 1 := ⟨Q - 1, by omega⟩
  generalize 2 * ((k - 1) * a + Nat.gcd a b - b) * p = X at *
  generalize (k * b - k * a) * p + p + 2 = K at *
  generalize n + 1 - k * b = N at *
  generalize pw (p + 1) n k a = P at *
  generalize pw (p + 1) n k b = R at *
  rw [Nat.add_sub_cancel]
  have e : N * (P * R * (K * (Q + 1))) = N * (R * (K * (P * Q))) + N * (P * R * K) := by grind
  have e2 : N * (P * R * (X + K)) = N * (P * R * X) + N * (P * R * K) := by grind
  omega

/-- The greatest common divisor is at most the difference. -/
theorem gcd_le {a b : Nat} (h : a < b) : Nat.gcd a b ≤ b - a := by
  rw [← Nat.gcd_sub_self_right (Nat.le_of_lt h)]; exact Nat.gcd_le_right _ (by omega)

theorem cross_two {p n a b : Nat} (h : a < b) : cross p n 2 a b = 0 := by
  have := gcd_le h
  unfold cross
  rw [show (2 - 1) * a + Nat.gcd a b - b = 0 by omega]; simp

theorem cross_one (p n k : Nat) (hk : 2 ≤ k) :
    cross p n k 1 2 = (k * p + p + 2) * (pw (p + 1) n k 1 * ((p + 1) ^ (k - 2) - 1)) := by
  unfold cross
  rw [show (k - 1) * 1 + Nat.gcd 1 2 - 2 = k - 2 by simp; omega, show k * 2 - k * 1 = k by omega]

theorem cross_far {p n k a b : Nat} (ha : 1 ≤ a) (hab : a < b) (hb : 3 ≤ b) (hn : k * b ≤ n) :
    cross p n k a b ≤ ((k * b - k * a) * p + p + 2) * (p + 1) ^ (n - 2) := by
  unfold cross
  refine Nat.mul_le_mul_left _ ?_
  have h1 := gcd_le hab
  have h2 : Nat.gcd a b ≤ a := Nat.gcd_le_left _ (by omega)
  have h3 : k * a ≤ k * b := Nat.mul_le_mul_left _ (by omega)
  have h4 := km (k := k) (a := a) (n := n) (i := 0) (by omega)
  rcases Nat.lt_or_ge b ((k - 1) * a + Nat.gcd a b) with h | h
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) ?_
    unfold pw
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [show (k - 1) * a + Nat.gcd a b - b = 0 by omega]; simp

/-- Twice the sum of the bounds for all periods below `b + 1`. -/
def below (p n k b : Nat) : Nat := 2 * sum (fun a => cross p n k (a + 1) (b + 1)) b

theorem triangle (k p b : Nat) :
    2 * sum (fun a => (k * (b + 1) - k * (a + 1)) * p + p + 2) b = b * (k * (b + 1) * p + 2 * (p + 2)) := by
  have key : ∀ m, m ≤ b → 2 * sum (fun a => (k * (b + 1) - k * (a + 1)) * p + p + 2) m + k * m * (m + 1) * p =
      m * (2 * (k * (b + 1) * p) + 2 * (p + 2)) := by
    intro m
    induction m with
    | zero => intro _; simp [sum]
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      obtain ⟨c, rfl⟩ : ∃ c, b = m + 1 + c := ⟨b - (m + 1), by omega⟩
      simp only [sum]
      have e : k * (m + 1 + c + 1) - k * (m + 1) = k * (c + 1) := by
        rw [show m + 1 + c + 1 = (m + 1) + (c + 1) by omega, Nat.mul_add k (m + 1), Nat.add_sub_cancel_left]
      rw [e]
      generalize sum (fun a => (k * (m + 1 + c + 1) - k * (a + 1)) * p + p + 2) m = S at *
      grind
  have h := key b (Nat.le_refl _)
  have e : k * b * (b + 1) * p = b * (k * (b + 1) * p) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have e2 : b * (2 * (k * (b + 1) * p) + 2 * (p + 2)) = b * (k * (b + 1) * p + 2 * (p + 2)) + b * (k * (b + 1) * p) := by
    rw [← Nat.mul_add b]; congr 1; omega
  omega

theorem below_far {p n k b : Nat} (hb : 2 ≤ b) (hn : k * (b + 1) ≤ n) :
    below p n k b ≤ (p + 1) ^ (n - 2) * (b * (k * (b + 1) * p + 2 * (p + 2))) := by
  unfold below
  rw [← triangle, Nat.mul_left_comm, mul_sum ((p + 1) ^ (n - 2))]
  refine Nat.mul_le_mul_left _ (sum_le fun a ha => ?_)
  rw [Nat.mul_comm]
  exact cross_far (by omega) (by omega) (by omega) hn

/-- The size of the terms with a longer period `b + 1`. -/
def far (p n k b : Nat) : Nat := pw (p + 1) n k (b + 1) * (b * (k * (b + 1) * p + 2 * (p + 2)))

/-- They halve at each step. -/
theorem far_succ {p n k b : Nat} (hp : 1 ≤ p) (hk : 3 ≤ k) (hb : 2 ≤ b) (hn : k * (b + 2) ≤ n) :
    2 * far p n k (b + 1) ≤ far p n k b := by
  unfold far
  have h1 : (k - 1) * (b + 1 + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  rw [pw_succ h1]
  have h2 : 4 ≤ (p + 1) ^ (k - 1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 2 : 2 ^ 2 ≤ (p + 1) ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  generalize pw (p + 1) n k (b + 1 + 1) = P
  have h3 : (b + 1) * (k * (b + 1 + 1) * p + 2 * (p + 2)) ≤ 2 * (b * (k * (b + 1) * p + 2 * (p + 2))) := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    have e : 2 * ((c + 2) * (k * (c + 2 + 1) * p + 2 * (p + 2))) =
        (c + 2 + 1) * (k * (c + 2 + 1 + 1) * p + 2 * (p + 2)) + (c + 3) * c * (k * p) + (c + 1) * (2 * (p + 2)) := by grind
    omega
  calc 2 * (P * ((b + 1) * (k * (b + 1 + 1) * p + 2 * (p + 2))))
      ≤ 2 * (P * (2 * (b * (k * (b + 1) * p + 2 * (p + 2))))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 4 * (P * (b * (k * (b + 1) * p + 2 * (p + 2)))) := by
        generalize b * (k * (b + 1) * p + 2 * (p + 2)) = Z
        rw [Nat.mul_left_comm P 2 Z]; omega
    _ ≤ (p + 1) ^ (k - 1) * (P * (b * (k * (b + 1) * p + 2 * (p + 2)))) := Nat.mul_le_mul_right _ h2
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- The contribution of period `b + 1` and all shorter ones. -/
def cost (p n k b : Nat) : Nat := (n + 1 - k * (b + 1)) * (pw (p + 1) n k (b + 1) * below p n k b)

theorem cost_far {p n k b : Nat} (hb : 2 ≤ b) (hn : k * (b + 1) ≤ n) :
    cost p n k b ≤ (n + 1 - k) * ((p + 1) ^ (n - 2) * far p n k b) := by
  unfold cost far
  have h : k ≤ k * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine Nat.mul_le_mul (by omega) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _ (below_far hb hn)) (Nat.le_of_eq ?_)
  rw [Nat.mul_left_comm]

theorem cost_sum {p n k : Nat} (hp : 1 ≤ p) (hk : 3 ≤ k) (m : Nat) (hn : k * (m + 3) ≤ n) :
    sum (cost p n k) (m + 3) + (n + 1 - k) * ((p + 1) ^ (n - 2) * far p n k (m + 2)) ≤
      cost p n k 1 + (n + 1 - k) * ((p + 1) ^ (n - 2) * (2 * far p n k 2)) := by
  induction m with
  | zero =>
    have h := cost_far (p := p) (b := 2) (by omega) hn
    have h0 : cost p n k 0 = 0 := by unfold cost below; simp [sum]
    have e : far p n k (0 + 2) = far p n k 2 := rfl
    simp only [sum, h0]
    rw [e, Nat.two_mul, Nat.mul_add, Nat.mul_add]; omega
  | succ m ih =>
    have hm : k * (m + 3) ≤ k * (m + 1 + 3) := Nat.mul_le_mul_left _ (by omega)
    have h := cost_far (p := p) (b := m + 3) (by omega) hn
    have h2 := far_succ (b := m + 2) hp hk (by omega) hn
    have h3 : (n + 1 - k) * ((p + 1) ^ (n - 2) * (2 * far p n k (m + 2 + 1))) ≤
        (n + 1 - k) * ((p + 1) ^ (n - 2) * far p n k (m + 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    rw [Nat.two_mul, Nat.mul_add, Nat.mul_add] at h3
    have := ih (by omega)
    rw [show m + 1 + 3 = m + 3 + 1 by omega]
    simp only [sum]
    simp only [sum] at this
    have e : far p n k (m + 1 + 2) = far p n k (m + 2 + 1) := rfl
    have e2 : far p n k (m + 3) = far p n k (m + 2 + 1) := rfl
    rw [e]; rw [e2] at h
    omega

/-- The numerical inequality behind the bound. Here `y = q ^ (k-2)`. -/
theorem poly {p m z : Nat} (hp : 1 ≤ p) (hz : 1 ≤ z) :
    2 * ((p + 1) * (p + 1)) * ((m + 3) * p + p + 2) * z + 4 * ((m + 3) * 3 * p + 2 * (p + 2)) ≤
      (p + 1) * (p + 1) * (p + 1) * (z + 1) * (2 * (m + 2) * p + p + 2) := by
  have h4 : 2 * 2 ≤ (p + 1) * (p + 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize hA : (p + 1) * (p + 1) = A at *
  -- the inequality after division by the square of q
  have key : 2 * ((m + 3) * p + p + 2) * z + (3 * (m * p) + 11 * p + 4) ≤
      (p + 1) * (z + 1) * (2 * (m + 2) * p + p + 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, z = s + 1 := ⟨z - 1, by omega⟩
    have e : (r + 1 + 1) * (s + 1 + 1) * (2 * (m + 2) * (r + 1) + (r + 1) + 2) =
        2 * ((m + 3) * (r + 1) + (r + 1) + 2) * (s + 1) + (3 * (m * (r + 1)) + 11 * (r + 1) + 4) +
        (2 * m * r * r * s + 4 * m * r * r + 4 * m * r * s + 5 * r * r * s + 7 * m * r + 2 * m * s + 10 * r * r +
          9 * r * s + 3 * m + 15 * r + 2 * s + 1) := by grind
    omega
  have h1 := Nat.mul_le_mul_left A key
  have h2 := Nat.mul_le_mul_right (3 * (m * p) + 11 * p + 4) h4
  have e1 : A * (2 * ((m + 3) * p + p + 2) * z + (3 * (m * p) + 11 * p + 4)) =
      2 * A * ((m + 3) * p + p + 2) * z + A * (3 * (m * p) + 11 * p + 4) := by grind
  have e2 : A * ((p + 1) * (z + 1) * (2 * (m + 2) * p + p + 2)) = A * (p + 1) * (z + 1) * (2 * (m + 2) * p + p + 2) := by
    simp only [Nat.mul_assoc]
  have e3 : 4 * ((m + 3) * 3 * p + 2 * (p + 2)) = 2 * 2 * (3 * (m * p) + 11 * p + 4) := by grind
  omega

/-- Three periods or more fit into the word. -/
theorem slack_three {p n m : Nat} (hp : 1 ≤ p) (hn : (m + 3) * 3 ≤ n) :
    pw (p + 1) n (m + 3) 2 * below p n (m + 3) 1 + (p + 1) ^ (n - 2) * (2 * far p n (m + 3) 2) ≤
      pw (p + 1) n (m + 3) 1 * pw (p + 1) n (m + 3) 1 * (2 * (m + 2) * p + p + 2) := by
  have hv : 1 ≤ (p + 1) ^ m := Nat.pow_pos (by omega)
  have h2 : pw (p + 1) n (m + 3) 2 = (p + 1) * (p + 1) * (p + 1) ^ m * pw (p + 1) n (m + 3) 3 := by
    rw [pw_succ (by omega), show m + 3 - 1 = m + 1 + 1 by omega, Nat.pow_succ', Nat.pow_succ']
    simp only [Nat.mul_assoc, Nat.reduceAdd]
  have h1 : pw (p + 1) n (m + 3) 1 = (p + 1) * (p + 1) * (p + 1) ^ m * pw (p + 1) n (m + 3) 2 := by
    rw [pw_succ (by omega), show m + 3 - 1 = m + 1 + 1 by omega, Nat.pow_succ', Nat.pow_succ']
    simp only [Nat.mul_assoc, Nat.reduceAdd]
  have h0 : (p + 1) ^ (n - 2) = pw (p + 1) n (m + 3) 1 * (p + 1) ^ m := by
    unfold pw; rw [← Nat.pow_add]; congr 1; omega
  have hb : below p n (m + 3) 1 = 2 * (((m + 3) * p + p + 2) * (pw (p + 1) n (m + 3) 1 * ((p + 1) * (p + 1) ^ m - 1))) := by
    unfold below
    rw [show sum (fun a => cross p n (m + 3) (a + 1) (1 + 1)) 1 = 0 + cross p n (m + 3) 1 2 from rfl, Nat.zero_add,
      cross_one _ _ _ (by omega), show m + 3 - 2 = m + 1 by omega, Nat.pow_succ, Nat.mul_comm ((p + 1) ^ m)]
  have hf : far p n (m + 3) 2 = pw (p + 1) n (m + 3) 3 * (2 * ((m + 3) * 3 * p + 2 * (p + 2))) := rfl
  have hz : 1 ≤ (p + 1) * (p + 1) ^ m - 1 := by
    have := Nat.mul_le_mul (show 2 ≤ p + 1 by omega) hv; omega
  have hz2 : (p + 1) * (p + 1) ^ m = ((p + 1) * (p + 1) ^ m - 1) + 1 := by omega
  have key := poly (p := p) (m := m) hp hz
  rw [hb, hf, h0]
  generalize (p + 1) * (p + 1) ^ m - 1 = z at *
  generalize 2 * (m + 2) * p + p + 2 = J at *
  generalize (m + 3) * p + p + 2 = K at *
  generalize (m + 3) * 3 * p + 2 * (p + 2) = T at *
  generalize pw (p + 1) n (m + 3) 3 = x at *
  generalize (p + 1) ^ m = v at *
  generalize p + 1 = q at *
  generalize hP : pw q n (m + 3) 1 = P at *
  have key := Nat.mul_le_mul_left (P * v * x) key
  have e1 : pw q n (m + 3) 2 * (2 * (K * (P * z))) + P * v * (2 * (x * (2 * T))) =
      P * v * x * (2 * (q * q) * K * z + 4 * T) := by rw [h2]; grind
  have e2 : P * P * J = P * v * x * (q * q * q * (z + 1) * J) := by
    rw [← hz2]
    have : P * P * J = P * (q * q * v * (q * q * v * x)) * J := by rw [← h2, ← h1]
    rw [this]; grind
  rw [e1, e2]; exact key

/-- Two periods fit into the word. -/
theorem slack_two {p n m : Nat} (hp : 1 ≤ p) (hn : (m + 3) * 2 ≤ n) :
    pw (p + 1) n (m + 3) 2 * below p n (m + 3) 1 ≤
      pw (p + 1) n (m + 3) 1 * pw (p + 1) n (m + 3) 1 * (2 * (m + 2) * p + p + 2) := by
  have h1 : pw (p + 1) n (m + 3) 1 = (p + 1) * ((p + 1) * (p + 1) ^ m) * pw (p + 1) n (m + 3) 2 := by
    rw [pw_succ (by omega), show m + 3 - 1 = m + 1 + 1 by omega, Nat.pow_succ', Nat.pow_succ']
  have hb : below p n (m + 3) 1 = 2 * (((m + 3) * p + p + 2) * (pw (p + 1) n (m + 3) 1 * ((p + 1) * (p + 1) ^ m - 1))) := by
    unfold below
    rw [show sum (fun a => cross p n (m + 3) (a + 1) (1 + 1)) 1 = 0 + cross p n (m + 3) 1 2 from rfl, Nat.zero_add,
      cross_one _ _ _ (by omega), show m + 3 - 2 = m + 1 by omega, Nat.pow_succ, Nat.mul_comm ((p + 1) ^ m)]
  have hK : (m + 3) * p + p + 2 ≤ 2 * (m + 2) * p + p + 2 := by
    refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _
  rw [hb]
  generalize 2 * (m + 2) * p + p + 2 = J at *
  generalize (m + 3) * p + p + 2 = K at *
  generalize hP : pw (p + 1) n (m + 3) 1 = P at *
  generalize pw (p + 1) n (m + 3) 2 = R at *
  generalize (p + 1) * (p + 1) ^ m = y at *
  calc R * (2 * (K * (P * (y - 1)))) ≤ R * ((p + 1) * (J * (P * y))) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hK (Nat.mul_le_mul_left _ (by omega))))
    _ = P * ((p + 1) * y * R) * J := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = P * P * J := by rw [← h1]

/-- The slack for period 1 pays for all pairs of different periods. -/
theorem cost_total {p n k : Nat} (hp : 1 ≤ p) (hk : 2 ≤ k) :
    sum (cost p n k) n ≤ (n + 1 - k) * (pw (p + 1) n k 1 * pw (p + 1) n k 1 * (2 * (k - 1) * p + p + 2)) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · rw [sum_congr (g := fun _ => 0) fun b _ => ?_, sum_zero]
    · exact Nat.zero_le _
    · unfold cost below
      rw [sum_congr (g := fun _ => 0) fun a ha => cross_two (by omega), sum_zero]; simp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h1 : (m + 3) * (n / (m + 3)) ≤ n := Nat.mul_div_le _ _
  have h2 : n < (m + 3) * (n / (m + 3) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h3 : n / (m + 3) ≤ n := Nat.div_le_self _ _
  generalize n / (m + 3) = M at *
  rw [sum_cut h3 fun b hb _ => ?_]
  · have h0 : cost p n (m + 3) 0 = 0 := by unfold cost below; simp [sum]
    have hc : cost p n (m + 3) 1 ≤ (n + 1 - (m + 3)) * (pw (p + 1) n (m + 3) 2 * below p n (m + 3) 1) := by
      unfold cost
      exact Nat.mul_le_mul_right _ (by omega)
    match M, h1 with
    | 0, _ => exact Nat.zero_le _
    | 1, _ => simp only [sum, h0]; exact Nat.zero_le _
    | 2, h1 =>
      simp only [sum, h0, Nat.zero_add]
      exact Nat.le_trans hc (Nat.mul_le_mul_left _ (slack_two hp h1))
    | M + 3, h1 =>
      have h := cost_sum (p := p) hp hk M h1
      have h4 : (m + 3) * 3 ≤ (m + 3) * (M + 3) := Nat.mul_le_mul_left _ (by omega)
      have h5 := Nat.mul_le_mul_left (n + 1 - (m + 3)) (slack_three (p := p) (m := m) (n := n) hp (by omega))
      rw [Nat.mul_add] at h5
      have h6 : 2 * (m + 3 - 1) * p + p + 2 = 2 * (m + 2) * p + p + 2 := rfl
      rw [h6]
      omega
  · have : (m + 3) * (M + 1) ≤ (m + 3) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold cost
    rw [show n + 1 - (m + 3) * (b + 1) = 0 by omega, Nat.zero_mul]

/-- **Upper bound for the variance.** -/
theorem cov_le {q k : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (n : Nat) :
    (q - 1) * cov q n k k ≤ (q + 1) * (q ^ n * total q n (occ k)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold cov sum2; simp [sum]
  rw [cov_part, sum_square _ fun a b => part_comm _ _ _ _ _, mean (by omega) (by omega)]
  -- the slack of every period
  have key : p * sum (fun b => part (p + 1) n k (b + 1) (b + 1) +
        2 * sum (fun a => part (p + 1) n k (a + 1) (b + 1)) b) n +
      sum (fun b => (n + 1 - k * (b + 1)) * (pw (p + 1) n k (b + 1) * pw (p + 1) n k (b + 1) *
        (2 * ((k - 1) * (b + 1)) * p + (p + 2)))) n ≤
      (p + 2) * ((p + 1) ^ n * sum (fun a => (n + 1 - k * (a + 1)) * pw (p + 1) n k (a + 1)) n) + sum (cost p n k) n := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add, ← sum_add]
    refine sum_le fun b _ => ?_
    have h1 := part_same (p := p) (k := k) (a := b + 1) (by omega) (by omega) n
    have h2 : p * (2 * sum (fun a => part (p + 1) n k (a + 1) (b + 1)) b) ≤ cost p n k b := by
      have h3 : ∀ a, a < b → p * part (p + 1) n k (a + 1) (b + 1) ≤
          (n + 1 - k * (b + 1)) * (pw (p + 1) n k (b + 1) * cross p n k (a + 1) (b + 1)) :=
        fun a ha => part_cross (by omega) (by omega) (by omega) n
      have h4 := Nat.mul_le_mul_left 2 (sum_le h3)
      rw [← mul_sum, ← mul_sum, ← mul_sum] at h4
      unfold cost below
      rw [Nat.mul_left_comm p 2, Nat.mul_left_comm (pw (p + 1) n k (b + 1)) 2, Nat.mul_left_comm _ 2]
      exact h4
    rw [Nat.mul_add]
    omega
  have h1 := cost_total (p := p) (n := n) (k := k) (by omega) hk
  have h2 := term_le (fun b => (n + 1 - k * (b + 1)) * (pw (p + 1) n k (b + 1) * pw (p + 1) n k (b + 1) *
        (2 * ((k - 1) * (b + 1)) * p + (p + 2)))) hn
  simp only [Nat.zero_add, Nat.mul_one] at h2
  rw [Nat.add_assoc (2 * (k - 1) * p)] at h1
  show p * _ ≤ (p + 1 + 1) * ((p + 1) ^ n * sum (fun a => (n + 1 - k * (a + 1)) * pw (p + 1) n k (a + 1)) n)
  show _ ≤ (p + 2) * _
  omega

/-- One occurrence together with itself. -/
theorem le_part {q k b : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (hb : 1 ≤ b) (n : Nat) :
    (q ^ (k - 1) - 1) * (q ^ n * ((n + 1 - k * b) * pw q n k b)) ≤ q ^ (k - 1) * part q n k b b := by
  have hkb : b ≤ k * b := Nat.le_mul_of_pos_left _ hk
  have h1 : (n + 1 - k * b) * (pw q n k b * pw q n k b * (q ^ ((k - 1) * b) - 1)) ≤ part q n k b b := by
    rw [← sum_const]
    unfold part sum2
    rw [sum_cut (m := n + 1 - k * b) (n := n) (by omega) fun i h1 _ => by
      rw [sum_congr (g := fun _ => 0) fun j _ => ite_eq_right (by omega), sum_zero]]
    refine sum_le fun i hi => ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (term_le _ (show i < n by omega))
    have e : ex k k b b i i = (k - 1) * b := by
      unfold ex; rw [Nat.gcd_self, Nat.min_self, Nat.max_self, Nat.sub_mul]; omega
    simp only [e]
    rw [ite_eq_left (by omega)]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ h1)
  rcases Nat.lt_or_ge n (k * b) with hn | hn
  · rw [show n + 1 - k * b = 0 by omega]; simp
  · have e := pw_mul (q := q) (i := 0) (n := n) (k := k) (a := b) (by omega)
    have h2 : q ^ (k - 1) * pw q n k b ≤ q ^ n := by
      rw [← e, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hb))
    have h3 : 1 ≤ q ^ (k - 1) := Nat.pow_pos hq
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc (pw q n k b), e]
    generalize q ^ n = T at *
    generalize pw q n k b = P at *
    generalize n + 1 - k * b = N at *
    generalize q ^ (k - 1) = Y at *
    obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h4 := Nat.mul_le_mul_left (N * P) h2
    have e1 : y * (T * (N * P)) + N * P * T = (y + 1) * (N * (P * T)) := by grind
    have e2 : N * P * ((y + 1) * P) = (y + 1) * (N * (P * P)) := by grind
    rw [Nat.mul_sub, Nat.mul_sub]
    omega

/-- **Lower bound for the variance.** -/
theorem le_cov {q k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (n : Nat) :
    (q ^ (k - 1) - 1) * (q ^ n * total q n (occ k)) ≤ q ^ (k - 1) * cov q n k k := by
  rw [cov_part, sum_square _ fun a b => part_comm _ _ _ _ _, mean hq hk, mul_sum, mul_sum, mul_sum]
  refine sum_le fun b _ => ?_
  refine Nat.le_trans (le_part hq hk (by omega) n) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem sum_first {f : Nat → Nat} {n : Nat} (hn : 1 ≤ n) (h : ∀ i, 1 ≤ i → i < n → f i = 0) : sum f n = f 0 := by
  rw [sum_cut hn h]; simp [sum]

theorem part_zero {q n k a b : Nat} (h : n + 1 ≤ k * a ∨ n + 1 ≤ k * b) : part q n k a b = 0 := by
  unfold part sum2
  rw [sum_congr (g := fun _ => 0) fun i _ => ?_, sum_zero]
  rw [sum_congr (g := fun _ => 0) fun j _ => ite_eq_right (by omega), sum_zero]

/-- Equality for `k = n`. -/
theorem cov_last {q n : Nat} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    q ^ (n - 1) * cov q n n n = (q ^ (n - 1) - 1) * (q ^ n * total q n (occ n)) := by
  have hlong : ∀ a, 1 ≤ a → n + 1 ≤ n * (a + 1) := fun a ha => by
    have : n * 2 ≤ n * (a + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 : total q n (occ n) = q ^ (n - (n - 1) * 1) := by
    rw [mean hq hn, sum_first hn fun a ha _ => by
      rw [show n + 1 - n * (a + 1) = 0 by have := hlong a ha; omega, Nat.zero_mul]]
    rw [show n + 1 - n * (0 + 1) = 1 by omega, Nat.one_mul]
  have h2 : cov q n n n = q ^ (n - (n - 1) * 1) * q ^ (n - (n - 1) * 1) * (q ^ (n - 1) - 1) := by
    rw [cov_part]
    unfold sum2
    rw [sum_first hn fun a ha _ => by
        rw [sum_congr (g := fun _ => 0) fun b _ => part_zero (.inl (hlong a ha)), sum_zero],
      sum_first hn fun b hb _ => part_zero (.inr (hlong b hb))]
    unfold part sum2
    rw [sum_first hn fun i hi _ => by
        rw [sum_congr (g := fun _ => 0) fun j _ => ite_eq_right (by omega), sum_zero],
      sum_first hn fun j hj _ => ite_eq_right (by omega), ite_eq_left (by omega)]
    have e : ex n n (0 + 1) (0 + 1) 0 0 = n - 1 := by unfold ex; simp
    rw [e]; rfl
  have h3 : q ^ (n - (n - 1) * 1) * q ^ (n - 1) = q ^ n := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2, ← h3]
  generalize q ^ (n - (n - 1) * 1) = P
  generalize q ^ (n - 1) = Y
  generalize Y - 1 = Z
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- The distance of two numbers. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

theorem gap_sq (x y : Nat) : gap x y * gap x y + 2 * (x * y) = x * x + y * y := by
  unfold gap
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [show x - (x + d) + (x + d - x) = d by omega]; grind
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [show y + d - y + (y - (y + d)) = d by omega]; grind

/-- The second moment around the mean. -/
theorem second {q : Nat} (hq : 1 ≤ q) (n k : Nat) :
    total q n (fun w => gap (q ^ n * occ k w) (total q n (occ k)) * gap (q ^ n * occ k w) (total q n (occ k))) =
      q ^ n * cov q n k k := by
  have h1 : total q n (fun w => gap (q ^ n * occ k w) (total q n (occ k)) * gap (q ^ n * occ k w) (total q n (occ k)) +
      2 * (q ^ n * occ k w * total q n (occ k))) =
      total q n (fun w => q ^ n * occ k w * (q ^ n * occ k w) + total q n (occ k) * total q n (occ k)) :=
    total_congr fun w _ _ => gap_sq _ _
  rw [total_add, total_add] at h1
  have h2 : total q n (fun w => 2 * (q ^ n * occ k w * total q n (occ k))) =
      2 * (q ^ n * (total q n (occ k) * total q n (occ k))) := by
    rw [total_congr (g := fun w => (2 * (q ^ n * total q n (occ k))) * occ k w) fun w _ _ => by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm], total_mul]
    simp only [Nat.mul_assoc]
  have h3 : total q n (fun w => q ^ n * occ k w * (q ^ n * occ k w)) =
      q ^ n * (total q n (occ k) * total q n (occ k) + cov q n k k) := by
    rw [← covariance hq, total_congr (g := fun w => (q ^ n * q ^ n) * (occ k w * occ k w)) fun w _ _ => by
      simp only [Nat.mul_assoc, Nat.mul_left_comm], total_mul, Nat.mul_assoc]
  have h4 : total q n (fun _ => total q n (occ k) * total q n (occ k)) =
      q ^ n * (total q n (occ k) * total q n (occ k)) := by
    rw [total_congr (g := fun _ => (total q n (occ k) * total q n (occ k)) * 1) fun _ _ _ => (Nat.mul_one _).symm,
      total_mul, total_one, Nat.mul_comm]
  rw [h2, h3, h4, Nat.mul_add] at h1
  omega

/-- Markov's inequality. -/
theorem markov (q n c : Nat) (P : List Nat → Prop) [DecidablePred P] (f : List Nat → Nat)
    (h : ∀ w, w.length = n → P w → c ≤ f w) : c * num q n P ≤ total q n f := by
  unfold num
  rw [← total_mul]
  refine total_le fun w hw _ => ?_
  split
  · rename_i hP; rw [Nat.mul_one]; exact h w hw hP
  · exact Nat.zero_le _

/-- The number of `k`-th powers differs from its mean by at least `r / s` times the mean. -/
def Off (q n k r s : Nat) (w : List Nat) : Prop :=
  r * total q n (occ k) ≤ s * gap (q ^ n * occ k w) (total q n (occ k))

instance (q n k r s : Nat) : DecidablePred (Off q n k r s) := fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- The mean is at least the contribution of period 1. -/
theorem mean_ge {q n k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n) :
    (n + 1 - k) * q ^ n ≤ total q n (occ k) * q ^ (k - 1) := by
  rw [mean hq hk]
  have h := term_le (fun a => (n + 1 - k * (a + 1)) * q ^ (n - (k - 1) * (a + 1))) (show 0 < n by omega)
  simp only [Nat.zero_add, Nat.mul_one] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

theorem mean_pos {q n k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n) : 0 < total q n (occ k) := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have hM := mean_ge hq hk hn
  rw [h, Nat.zero_mul] at hM
  have := Nat.mul_pos (show 0 < n + 1 - k by omega) (Nat.pow_pos hq (n := n)); omega

/-- One exponent. -/
theorem off_one {q n k r s : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n) :
    num q n (Off q n k r s) * (r * r * ((q - 1) * (n + 1 - k))) ≤ s * s * (q + 1) * q ^ n * q ^ (k - 1) := by
  have hM := mean_ge (q := q) (n := n) (k := k) (by omega) (by omega) hn
  have hT : 0 < q ^ n := Nat.pow_pos (by omega)
  have hM0 := mean_pos (q := q) (n := n) (k := k) (by omega) (by omega) hn
  have h1 := markov q n (r * total q n (occ k) * (r * total q n (occ k))) (Off q n k r s)
    (fun w => s * s * (gap (q ^ n * occ k w) (total q n (occ k)) * gap (q ^ n * occ k w) (total q n (occ k))))
    fun w _ hw => by
      refine Nat.le_trans (Nat.mul_le_mul hw hw) (Nat.le_of_eq ?_)
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [total_mul, second (by omega)] at h1
  have h2 := cov_le hq hk n
  generalize total q n (occ k) = M at *
  generalize cov q n k k = V at *
  generalize num q n (Off q n k r s) = X at *
  generalize q ^ n = T at *
  generalize q ^ (k - 1) = Y at *
  generalize n + 1 - k = N at *
  generalize q - 1 = p at *
  -- cancel M and T
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hM0 hT)
  calc M * T * (X * (r * r * (p * N))) = M * (X * (r * r * p)) * (N * T) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ M * (X * (r * r * p)) * (M * Y) := Nat.mul_le_mul_left _ hM
    _ = r * M * (r * M) * X * (p * Y) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ s * s * (T * V) * (p * Y) := Nat.mul_le_mul_right _ h1
    _ = s * s * (T * Y) * (p * V) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ s * s * (T * Y) * ((q + 1) * (T * M)) := Nat.mul_le_mul_left _ h2
    _ = M * T * (s * s * (q + 1) * T * Y) := by
        generalize q + 1 = c; generalize s * s = d; simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem num_or (q n : Nat) (P Q R : List Nat → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ w, P w → Q w ∨ R w) : num q n P ≤ num q n Q + num q n R := by
  unfold num
  rw [← total_add]
  refine total_le fun w _ _ => ?_
  by_cases hP : P w
  · rcases h w hP with h | h
    · rw [ite_eq_left hP, ite_eq_left h]; exact Nat.le_add_right _ _
    · rw [ite_eq_left hP, ite_eq_left h]; exact Nat.le_add_left _ _
  · rw [ite_eq_right hP]; exact Nat.zero_le _

theorem num_false (q n : Nat) (P : List Nat → Prop) [DecidablePred P] (h : ∀ w, ¬ P w) : num q n P = 0 := by
  unfold num
  rw [total_congr (g := fun _ => 0 * 1) fun w _ _ => by rw [ite_eq_right (h w)], total_mul, Nat.zero_mul]

/-- **All exponents up to `K` at once.** -/
theorem chebyshev {q n K r s : Nat} (hq : 2 ≤ q) (hn : K ≤ n) :
    num q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ Off q n k r s w) * (r * r * (n + 1 - K)) ≤
      6 * (s * s) * q ^ (K - 1) * q ^ n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  -- the union bound
  have h1 : ∀ J, J + 1 ≤ K → num (p + 1) n (fun w => ∃ k, k ≤ J + 1 ∧ 2 ≤ k ∧ Off (p + 1) n k r s w) *
      (r * r * (p * (n + 1 - K))) * p + s * s * (p + 1 + 1) * (p + 1) ^ n * (p + 1) ≤
      s * s * (p + 1 + 1) * (p + 1) ^ n * (p + 1) ^ (J + 1) := by
    intro J
    induction J with
    | zero =>
      intro _
      rw [num_false _ _ _ fun w => by rintro ⟨k, h1, h2, _⟩; omega]; simp
    | succ J ih =>
      intro hJ
      have h2 := num_or (p + 1) n (fun w => ∃ k, k ≤ J + 1 + 1 ∧ 2 ≤ k ∧ Off (p + 1) n k r s w)
        (fun w => ∃ k, k ≤ J + 1 ∧ 2 ≤ k ∧ Off (p + 1) n k r s w) (Off (p + 1) n (J + 2) r s) fun w => by
          rintro ⟨k, h1, h2, h3⟩
          rcases Nat.lt_or_ge k (J + 2) with h | h
          · exact .inl ⟨k, by omega, h2, h3⟩
          · obtain rfl : k = J + 2 := by omega
            exact .inr h3
      have h3 := off_one (q := p + 1) (n := n) (k := J + 2) (r := r) (s := s) hq (by omega) (by omega)
      rw [Nat.add_sub_cancel, show J + 2 - 1 = J + 1 by omega] at h3
      have h4 : r * r * (p * (n + 1 - K)) ≤ r * r * (p * (n + 1 - (J + 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have h5 := Nat.le_trans (Nat.mul_le_mul_left (num (p + 1) n (Off (p + 1) n (J + 2) r s)) h4) h3
      have h6 := ih (by omega)
      have h7 := Nat.mul_le_mul_right p (Nat.mul_le_mul_right (r * r * (p * (n + 1 - K))) h2)
      have h8 := Nat.mul_le_mul_right p h5
      rw [Nat.add_mul, Nat.add_mul] at h7
      have h9 : ∀ C, C * (p + 1) ^ (J + 1 + 1) = C * (p + 1) ^ (J + 1) * p + C * (p + 1) ^ (J + 1) := fun C => by
        rw [Nat.pow_succ (p + 1) (J + 1), ← Nat.mul_assoc]; exact Nat.mul_succ _ _
      rw [h9]
      omega
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [num_false _ _ _ fun w => by rintro ⟨k, h1, h2, _⟩; omega]; simp
  have h2 := h1 (K - 1) (by omega)
  rw [show K - 1 + 1 = K by omega] at h2
  have hp : 1 ≤ p := by omega
  have h3 : (p + 1 + 1) * (p + 1) ≤ 6 * (p * p) := by
    have := Nat.mul_le_mul hp hp
    have := Nat.mul_le_mul_left p hp
    have e : (p + 1 + 1) * (p + 1) = p * p + 3 * p + 2 := by grind
    omega
  have h4 : (p + 1) ^ K = (p + 1) * (p + 1) ^ (K - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h4] at h2
  generalize num (p + 1) n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ Off (p + 1) n k r s w) = X at *
  generalize (p + 1) ^ (K - 1) = Y at *
  generalize (p + 1) ^ n = T at *
  generalize n + 1 - K = N at *
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hp hp)
  calc p * p * (X * (r * r * N)) = X * (r * r * (p * N)) * p := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ s * s * (p + 1 + 1) * T * ((p + 1) * Y) := Nat.le_trans (Nat.le_add_right _ _) h2
    _ = (p + 1 + 1) * (p + 1) * (s * s * T * Y) := by
        generalize p + 1 + 1 = a; generalize p + 1 = b; generalize s * s = c
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ 6 * (p * p) * (s * s * T * Y) := Nat.mul_le_mul_right _ h3
    _ = p * p * (6 * (s * s) * Y * T) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-! ### The constant of the upper bound is best possible -/

theorem sum_split (f : Nat → Nat) (a b : Nat) : sum f (a + b) = sum f a + sum (fun i => f (a + i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [sum]; rw [ih, Nat.add_assoc]

/-- The mean is not much larger than the contribution of period 1. -/
theorem mean_le {p k : Nat} (hk : 1 ≤ k) (n : Nat) :
    ((p + 1) ^ (k - 1) - 1) * total (p + 1) n (occ k) ≤ (n + 1 - k) * (p + 1) ^ n := by
  have hq : 1 ≤ (p + 1) ^ (k - 1) := Nat.pow_pos (by omega)
  have h1 : ∀ A, k * A ≤ n → (p + 1) ^ (k - 1) * sum (fun a => pw (p + 1) n k (a + 1)) A + pw (p + 1) n k A =
      (p + 1) ^ n + sum (fun a => pw (p + 1) n k (a + 1)) A := by
    intro A
    induction A with
    | zero => intro _; simp [sum, pw]
    | succ A ih =>
      intro hA
      have h2 : k * A ≤ k * (A + 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 := pw_succ (p := p) (n := n) (k := k) (a := A) (km (i := 0) (by omega))
      have h4 := ih (by omega)
      simp only [sum]
      rw [Nat.mul_add, ← h3]; omega
  have h2 : k * (n / k) ≤ n := Nat.mul_div_le _ _
  have h3 : n < k * (n / k + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h4 : total (p + 1) n (occ k) ≤ (n + 1 - k) * sum (fun a => pw (p + 1) n k (a + 1)) (n / k) := by
    rw [mean (by omega) hk, sum_cut (Nat.div_le_self n k) fun a ha _ => ?_, mul_sum]
    · refine sum_le fun a _ => Nat.mul_le_mul_right _ ?_
      have : k * 1 ≤ k * (a + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have : k * (n / k + 1) ≤ k * (a + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [show n + 1 - k * (a + 1) = 0 by omega, Nat.zero_mul]
  have h5 := h1 _ h2
  refine Nat.le_trans (Nat.mul_le_mul_left _ h4) ?_
  rw [Nat.mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  rw [Nat.sub_mul, Nat.one_mul]; omega

/-- Pairs of runs at distance at most `t`. -/
theorem le_cov_run {p k n t : Nat} (ht : t ≤ k - 1) (hk : 1 ≤ k) (hn : k + t ≤ n + 1)
    (hs : (2 * t + 1) * p ≤ (p + 1) ^ (k - 1 - t)) (hp : 1 ≤ p) :
    pw (p + 1) n k 1 * pw (p + 1) n k 1 * ((n + 1 - k - t) * ((p + 2) * ((p + 1) ^ (k - 1) - (p + 1) ^ (k - 1 - t)))) ≤
      p * cov (p + 1) n k k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [show 0 + 1 - k - t = 0 by omega]; simp
  -- only period 1
  have h1 : part (p + 1) n k 1 1 ≤ cov (p + 1) n k k := by
    rw [cov_part]
    exact Nat.le_trans (term_le (fun b => part (p + 1) n k (0 + 1) (b + 1)) (show 0 < n by omega))
      (term_le (fun a => sum (fun b => part (p + 1) n k (a + 1) (b + 1)) n) (show 0 < n by omega))
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left p h1)
  have h2 : part (p + 1) n k 1 1 = pw (p + 1) n k 1 * pw (p + 1) n k 1 *
      sum2 (fun i j => (p + 1) ^ ex k k 1 1 i j - 1) (n + 1 - k) := by
    unfold part sum2
    rw [sum_cut (m := n + 1 - k) (by omega) fun i h1 _ => by
      rw [sum_congr (g := fun _ => 0) fun j _ => ite_eq_right (by omega), sum_zero], mul_sum]
    refine sum_congr fun i hi => ?_
    rw [sum_cut (m := n + 1 - k) (by omega) fun j h1 _ => ite_eq_right (by omega), mul_sum]
    exact sum_congr fun j hj => ite_eq_left (by omega)
  rw [h2, sum_square _ fun i j => by rw [ex_comm], Nat.mul_left_comm p]
  refine Nat.mul_le_mul_left _ ?_
  obtain ⟨N, hN⟩ : ∃ N, n + 1 - k = t + N := ⟨n + 1 - k - t, by omega⟩
  rw [hN, Nat.add_sub_cancel_left, sum_split, Nat.mul_add, mul_sum p _ N, ← sum_const]
  refine Nat.le_trans (sum_le fun j _ => ?_) (Nat.le_add_left _ _)
  -- the places from j to j + t
  have h3 : sum (fun e => (p + 1) ^ (k - 1 - t + e) - 1) t ≤
      sum (fun i => (p + 1) ^ ex k k 1 1 i (t + j) - 1) (t + j) := by
    rw [Nat.add_comm t j, sum_split]
    refine Nat.le_trans (Nat.le_of_eq (sum_congr fun e he => ?_)) (Nat.le_add_left _ _)
    congr 2; unfold ex; simp; omega
  have h4 : p * sum (fun e => (p + 1) ^ (k - 1 - t + e) - 1) t + (p + 1) ^ (k - 1 - t) + t * p = (p + 1) ^ (k - 1) := by
    have g := congrArg ((p + 1) ^ (k - 1 - t) * ·) (geo p t)
    rw [← Nat.pow_add, show k - 1 - t + t = k - 1 by omega, Nat.mul_succ, mul_sum] at g
    rw [← g, ← sum_const p t, mul_sum]
    have : sum (fun i => (p + 1) ^ (k - 1 - t) * (p * (p + 1) ^ i)) t =
        sum (fun i => p * ((p + 1) ^ (k - 1 - t + i) - 1)) t + sum (fun _ => p) t := by
      rw [← sum_add]
      refine sum_congr fun i _ => ?_
      have : 1 ≤ (p + 1) ^ (k - 1 - t + i) := Nat.pow_pos (by omega)
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ this), Nat.pow_add, Nat.mul_left_comm]
    rw [this]; omega
  have h5 : ex k k 1 1 (t + j) (t + j) = k - 1 := by unfold ex; simp
  rw [h5]
  have h6 : 1 ≤ (p + 1) ^ (k - 1) := Nat.pow_pos (by omega)
  have h7 := Nat.mul_le_mul_left p h3
  have h8 : 3 * (p + 1) ^ (k - 1 - t) ≤ (p + 2) * (p + 1) ^ (k - 1 - t) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_left_comm p 2]
  rw [Nat.add_mul, Nat.mul_assoc] at hs
  generalize sum (fun i => (p + 1) ^ ex k k 1 1 i (t + j) - 1) (t + j) = X at *
  generalize sum (fun e => (p + 1) ^ (k - 1 - t + e) - 1) t = X' at *
  generalize (p + 1) ^ (k - 1 - t) = Q' at *
  have h9 : (p + 2) * (p + 1) ^ (k - 1) = p * (p + 1) ^ (k - 1) + 2 * (p + 1) ^ (k - 1) := Nat.add_mul _ _ _
  have h10 := Nat.mul_le_mul_left p h6
  rw [Nat.mul_one] at h10
  rw [h9]
  omega

/-- The numerical part. -/
theorem sharp_num {s N Q Q' : Nat} (h1 : 3 * s + 3 ≤ Q) (h2 : (3 * s + 3) * (3 * s + 3) ≤ N) (h3 : (3 * s + 3) * Q' ≤ Q) :
    s * (N * (Q * Q)) ≤ (s + 1) * ((Q - 1) * ((N - (3 * s + 3)) * (Q - Q'))) := by
  have a1 : (3 * s + 2) * Q ≤ (3 * s + 3) * (Q - 1) := by
    rw [Nat.mul_sub, show 3 * s + 3 = 3 * s + 2 + 1 by omega, Nat.succ_mul (3 * s + 2)]; omega
  have a2 : (3 * s + 2) * N ≤ (3 * s + 3) * (N - (3 * s + 3)) := by
    rw [Nat.mul_sub]
    have : (3 * s + 3) * N = (3 * s + 2) * N + N := Nat.succ_mul _ _
    omega
  have a3 : (3 * s + 2) * Q ≤ (3 * s + 3) * (Q - Q') := by
    rw [Nat.mul_sub]
    have : (3 * s + 3) * Q = (3 * s + 2) * Q + Q := Nat.succ_mul _ _
    omega
  generalize Q - 1 = A at *
  generalize N - (3 * s + 3) = B at *
  generalize Q - Q' = C at *
  have a4 := Nat.mul_le_mul a1 (Nat.mul_le_mul a2 a3)
  have a5 : s * ((3 * s + 3) * ((3 * s + 3) * (3 * s + 3))) ≤ (s + 1) * ((3 * s + 2) * ((3 * s + 2) * (3 * s + 2))) := by
    have : (s + 1) * ((3 * s + 2) * ((3 * s + 2) * (3 * s + 2))) =
      s * ((3 * s + 3) * ((3 * s + 3) * (3 * s + 3))) + (9 * s * s + 17 * s + 8) := by grind
    omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (3 * s + 3) * ((3 * s + 3) * (3 * s + 3)) from
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  generalize 3 * s + 3 = t at *
  generalize 3 * s + 2 = u at *
  calc t * (t * t) * (s * (N * (Q * Q))) = s * (t * (t * t)) * (N * (Q * Q)) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (s + 1) * (u * (u * u)) * (N * (Q * Q)) := Nat.mul_le_mul_right _ a5
    _ = (s + 1) * (u * Q * (u * N * (u * Q))) := by
        generalize s + 1 = v; simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (s + 1) * (t * A * (t * B * (t * C))) := Nat.mul_le_mul_left _ a4
    _ = _ := by generalize s + 1 = v; simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- **The constant `(q + 1) / (q - 1)` cannot be improved**: for large `k` and `n - k` the quotient of the two sides
of the upper bound is at least `s / (s + 1)`. -/
theorem sharp {q : Nat} (hq : 2 ≤ q) (s : Nat) : ∃ K, ∀ k n, K ≤ k → k + K ≤ n →
    s * ((q + 1) * (q ^ n * total q n (occ k))) ≤ (s + 1) * ((q - 1) * cov q n k k) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  refine ⟨(3 * s + 3) * (3 * s + 3) + 3 * (3 * s + 3) + 3, fun k n hk hn => ?_⟩
  rw [Nat.add_sub_cancel]
  have big : ∀ e, e < (p + 1) ^ e := fun e => Nat.lt_pow_self (by omega)
  generalize ht : 3 * s + 3 = t at *
  have hm : t + (2 * t + 2) ≤ k - 1 := by omega
  have h0 : (2 * t + 1) * p ≤ (p + 1) ^ (k - 1 - t) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (big (2 * t + 1))) (Nat.le_succ p)) ?_
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 := le_cov_run (p := p) (k := k) (n := n) (t := t) (by omega) (by omega) (by omega) h0 (by omega)
  have h2 := mean_le (p := p) (k := k) (by omega) n
  have hT : pw (p + 1) n k 1 * (p + 1) ^ (k - 1) = (p + 1) ^ n := by
    have := pw_mul (q := p + 1) (i := 0) (n := n) (k := k) (a := 1) (by omega)
    rwa [Nat.mul_one] at this
  have hQ : t ≤ (p + 1) ^ (k - 1) := Nat.le_trans (Nat.le_of_lt (big t)) (Nat.pow_le_pow_right (by omega) (by omega))
  have hQ' : t * (p + 1) ^ (k - 1 - t) ≤ (p + 1) ^ (k - 1) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (big t))) ?_
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := sharp_num (s := s) (N := n + 1 - k) (Q := (p + 1) ^ (k - 1)) (Q' := (p + 1) ^ (k - 1 - t))
    (by omega) (by rw [ht]; omega) (by rw [ht]; exact hQ')
  rw [ht] at h3
  have hpos : 0 < (p + 1) ^ (k - 1) - 1 := by
    have := big (k - 1); omega
  rw [← hT] at h2 ⊢
  generalize (p + 1) ^ (k - 1) - 1 = Z at *
  generalize (p + 1) ^ (k - 1) - (p + 1) ^ (k - 1 - t) = Q'' at *
  generalize (p + 1) ^ (k - 1) = Q at *
  generalize pw (p + 1) n k 1 = P at *
  generalize total (p + 1) n (occ k) = M at *
  generalize cov (p + 1) n k k = V at *
  generalize n + 1 - k = N at *
  generalize N - t = N' at *
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [show p + 1 + 1 = p + 2 from rfl]
  generalize p + 2 = c at *
  calc Z * (s * (c * (P * Q * M))) = s * c * (P * Q) * (Z * M) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ s * c * (P * Q) * (N * (P * Q)) := Nat.mul_le_mul_left _ h2
    _ = c * (P * P) * (s * (N * (Q * Q))) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ c * (P * P) * ((s + 1) * (Z * (N' * Q''))) := Nat.mul_le_mul_left _ h3
    _ = Z * ((s + 1) * (P * P * (N' * (c * Q'')))) := by
        generalize s + 1 = v; simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ Z * ((s + 1) * (p * V)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

/-- **Squares with different periods are uncorrelated.** -/
theorem squares {q n a b : Nat} (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (i j : Nat) :
    q ^ n * num q n (fun w => At w 2 i a ∧ At w 2 j b) =
      num q n (fun w => At w 2 i a) * num q n (fun w => At w 2 j b) := by
  have h : ex 2 2 a b i j = 0 := by
    unfold ex
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have := gcd_le h; omega
    · have := gcd_le h; rw [Nat.gcd_comm] at this; omega
  rw [num_two hq ha hb, h]; simp

/-! ### No linear combination of the numbers of powers is constant -/

/-- `h` zeros and `m` ones. -/
def zeros (h m : Nat) : List Nat := List.replicate h 0 ++ List.replicate m 1

theorem zeros_length (h m : Nat) : (zeros h m).length = h + m := by simp [zeros]

theorem zeros_get {h m x : Nat} (hx : x < h + m) : (zeros h m)[x]? = some (if x < h then 0 else 1) := by
  unfold zeros
  rw [List.getElem?_append]
  split
  · rename_i h1
    rw [List.length_replicate] at h1
    rw [List.getElem?_replicate, ite_eq_left h1, ite_eq_left h1]
  · rename_i h1
    rw [List.length_replicate] at h1 ⊢
    rw [List.getElem?_replicate, ite_eq_left (by omega), ite_eq_right h1]

/-- The number of powers that begin at the first letter. -/
def front (k : Nat) (w : List Nat) : Nat := sum (fun a => if At w k 0 (a + 1) then 1 else 0) w.length

theorem per_cons (c : Nat) (v : List Nat) (i x a : Nat) : Per (c :: v) (i + 1) x a ↔ Per v i x a := by
  constructor
  · intro H s hs
    have := H s hs
    rwa [show i + 1 + s = i + s + 1 by omega, show i + 1 + (s + a) = i + (s + a) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ] at this
  · intro H s hs
    rw [show i + 1 + s = i + s + 1 by omega, show i + 1 + (s + a) = i + (s + a) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact H s hs

theorem at_cons {c : Nat} {v : List Nat} {k i a : Nat} (ha : 1 ≤ a) : At (c :: v) k (i + 1) a ↔ At v k i a := by
  rw [at_iff ha, at_iff ha, per_cons, List.length_cons]
  exact and_congr_left fun _ => by omega

theorem sum_head (f : Nat → Nat) (n : Nat) : sum f (n + 1) = f 0 + sum (fun i => f (i + 1)) n := by
  rw [Nat.add_comm n 1, sum_split]
  simp only [sum, Nat.zero_add, Nat.add_comm 1]

theorem occ_cons {k : Nat} (hk : 1 ≤ k) (c : Nat) (v : List Nat) : occ k (c :: v) = front k (c :: v) + occ k v := by
  unfold occ front
  rw [List.length_cons]
  have h1 : ∀ a, sum (fun i => if At (c :: v) k i (a + 1) then 1 else 0) (v.length + 1) =
      (if At (c :: v) k 0 (a + 1) then 1 else 0) + sum (fun i => if At v k i (a + 1) then 1 else 0) v.length := by
    intro a
    rw [sum_head]
    congr 1
    exact sum_congr fun i _ => by simp only [at_cons (c := c) (v := v) (k := k) (i := i) (a := a + 1) (by omega)]
  simp only [h1]
  rw [sum_add]
  congr 1
  simp only [sum]
  rw [sum_congr (g := fun _ => 0) (f := fun i => if At v k i (v.length + 1) then 1 else 0) fun i _ =>
    ite_eq_right fun h => by
      have := h.1
      have : v.length + 1 ≤ k * (v.length + 1) := Nat.le_mul_of_pos_left _ hk
      omega, sum_zero]
  rfl

/-- In `0 … 0 1 … 1` the powers at the first letter are the powers of zeros. -/
theorem front_zeros {k h m : Nat} (hk : 2 ≤ k) (hh : 1 ≤ h) : front k (zeros h m) = h / k := by
  have key : ∀ a, 1 ≤ a → (At (zeros h m) k 0 a ↔ k * a ≤ h) := by
    intro a ha
    have h2 : 2 * a ≤ k * a := Nat.mul_le_mul_right _ hk
    rw [at_iff ha, zeros_length]
    constructor
    · rintro ⟨h1, H⟩
      refine Nat.le_of_not_lt fun hlt => ?_
      rcases Nat.lt_or_ge h a with hah | hah
      · have := H 0 (by omega)
        rw [zeros_get (by omega), zeros_get (by omega), ite_eq_left (by omega), ite_eq_right (by omega)] at this
        injection this with this; omega
      · have := H (h - a) (by omega)
        rw [zeros_get (by omega), zeros_get (by omega), ite_eq_left (by omega), ite_eq_right (by omega)] at this
        injection this with this; omega
    · intro h1
      refine ⟨by omega, fun s hs => ?_⟩
      rw [zeros_get (by omega), zeros_get (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  unfold front
  have hd : h / k ≤ h := Nat.div_le_self _ _
  have h1 : k * (h / k) ≤ h := Nat.mul_div_le _ _
  have h2 : h < k * (h / k + 1) := Nat.lt_mul_div_succ _ (by omega)
  rw [zeros_length, sum_cut (m := h / k) (by omega) fun a ha _ => ite_eq_right fun H => by
    have := (key _ (by omega)).mp H
    have : k * (h / k + 1) ≤ k * (a + 1) := Nat.mul_le_mul_left _ (by omega)
    omega]
  rw [sum_congr (g := fun _ => 1) fun a ha => ite_eq_left ((key _ (by omega)).mpr (by
    have : k * (a + 1) ≤ k * (h / k) := Nat.mul_le_mul_left _ (by omega)
    omega)), sum_const, Nat.mul_one]

/-- In `1 0 … 0 1 … 1` no power begins at the first letter. -/
theorem front_one {k h m : Nat} (hk : 2 ≤ k) (hh : 1 ≤ h) : front k (1 :: zeros h m) = 0 := by
  unfold front
  rw [sum_congr (g := fun _ => 0) fun a _ => ite_eq_right fun H => ?_, sum_zero]
  have h2 : 2 * (a + 1) ≤ k * (a + 1) := Nat.mul_le_mul_right _ hk
  rw [at_iff (by omega), List.length_cons, zeros_length] at H
  obtain ⟨h1, H⟩ := H
  have e1 := H 0 (by omega)
  rw [show 0 + (0 + (a + 1)) = a + 1 by omega, List.getElem?_cons_succ, zeros_get (by omega)] at e1
  simp at e1
  have e2 := H 1 (by omega)
  rw [show 0 + (1 + (a + 1)) = a + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
    zeros_get (by omega), zeros_get (by omega), ite_eq_left (by omega), ite_eq_right (by omega)] at e2
  injection e2 with e2; omega

/-- Two words whose numbers of `k`-th powers differ by `h / k`. -/
theorem witness {k h m : Nat} (hk : 2 ≤ k) (hh : 1 ≤ h) :
    occ k (zeros (h + 1) m) = occ k (1 :: zeros h m) + (h + 1) / k := by
  have e : zeros (h + 1) m = 0 :: zeros h m := by simp [zeros, List.replicate_succ]
  have h1 := front_zeros (k := k) (h := h + 1) (m := m) hk (by omega)
  rw [e] at h1 ⊢
  rw [occ_cons (by omega), occ_cons (by omega), h1, front_one hk hh]; omega

/-! ### Rational numbers -/

/-- `f 0 + … + f (n-1)`. -/
def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumQ f n + f n

/-- The mean of `f` over all words of length `n` over `q` letters. -/
def E (q n : Nat) (f : List Nat → Rat) : Rat := ((words q n).map f).sum / (q : Rat) ^ n

/-- The covariance of `f` and `g` for a random word. -/
def Cov (q n : Nat) (f g : List Nat → Rat) : Rat := E q n (fun w => f w * g w) - E q n f * E q n g

/-- The probability of `P`. -/
def Pr (q n : Nat) (P : List Nat → Prop) [DecidablePred P] : Rat := E q n fun w => if P w then 1 else 0

/-- The number of `k`-th powers as a rational number. -/
def O (k : Nat) (w : List Nat) : Rat := occ k w

theorem sumQ_congr {f g : Nat → Rat} {n : Nat} (h : ∀ i, i < n → f i = g i) : sumQ f n = sumQ g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumQ]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem cast_sum (f : Nat → Nat) (n : Nat) : ((sum f n : Nat) : Rat) = sumQ (fun i => (f i : Rat)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, sumQ]; rw [← ih, Rat.natCast_add]

theorem mul_sumQ (c : Rat) (f : Nat → Rat) (n : Nat) : c * sumQ f n = sumQ (fun i => c * f i) n := by
  induction n with
  | zero => exact Rat.mul_zero c
  | succ n ih => simp only [sumQ]; rw [Rat.mul_add, ih]

theorem sumQ_div (c : Rat) (f : Nat → Rat) (n : Nat) : sumQ f n / c = sumQ (fun i => f i / c) n := by
  rw [Rat.div_def, Rat.mul_comm, mul_sumQ]
  exact sumQ_congr fun i _ => by rw [Rat.div_def, Rat.mul_comm]

theorem cast_total (q n : Nat) (f : List Nat → Nat) :
    ((total q n f : Nat) : Rat) = ((words q n).map fun w => (f w : Rat)).sum := by
  unfold total
  induction words q n with
  | nil => rfl
  | cons w l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih, Rat.natCast_add]

theorem E_nat (q n : Nat) (f : List Nat → Nat) : E q n (fun w => (f w : Rat)) = (total q n f : Rat) / (q : Rat) ^ n := by
  unfold E; rw [cast_total]

theorem E_O (q n k : Nat) : E q n (O k) = (total q n (occ k) : Rat) / (q : Rat) ^ n := E_nat q n (occ k)

theorem Pr_eq (q n : Nat) (P : List Nat → Prop) [DecidablePred P] : Pr q n P = (num q n P : Rat) / (q : Rat) ^ n := by
  unfold Pr num
  rw [← E_nat]
  congr 1; funext w; split <;> rfl

theorem q_pos {q : Nat} (hq : 1 ≤ q) (n : Nat) : (0 : Rat) < (q : Rat) ^ n :=
  Rat.pow_pos (Rat.natCast_pos.mpr hq)

theorem inv_pow {x : Rat} (hx : x ≠ 0) (s : Nat) : (1 / x) ^ s * x ^ s = 1 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Rat.pow_succ, Rat.pow_succ]; grind

theorem Cov_O {q : Nat} (hq : 1 ≤ q) (n k l : Nat) :
    Cov q n (O k) (O l) = (cov q n k l : Rat) / ((q : Rat) ^ n * (q : Rat) ^ n) := by
  have h1 : E q n (fun w => O k w * O l w) = (total q n (fun w => occ k w * occ l w) : Rat) / (q : Rat) ^ n := by
    rw [← E_nat]; congr 1; funext w; exact (Rat.natCast_mul _ _).symm
  have h2 := congrArg (Nat.cast (R := Rat)) (covariance hq n k l)
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow] at h2
  unfold Cov
  rw [h1, E_O, E_O]
  have hT := Rat.ne_of_gt (q_pos hq n)
  generalize (q : Rat) ^ n = T at *
  generalize (total q n (fun w => occ k w * occ l w) : Rat) = S at *
  generalize (total q n (occ k) : Rat) = X at *
  generalize (total q n (occ l) : Rat) = Y at *
  generalize (cov q n k l : Rat) = V at *
  have : V = T * S - X * Y := by grind
  subst this
  grind

theorem pow_addQ (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := Lean.Grind.Semiring.pow_add x a b

/-- **Theorem 2.1, the probability.** -/
theorem probability {q n k l i j a b : Nat} (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : i + k * a ≤ n) (hB : j + l * b ≤ n) :
    Pr q n (fun w => At w k i a ∧ At w l j b) =
      (1 / (q : Rat)) ^ ((k - 1) * a + (l - 1) * b) *
        (q : Rat) ^ (min (i + k * a) (j + l * b) - max i j + Nat.gcd a b - (a + b)) := by
  rw [Pr_eq]
  have h := congrArg (Nat.cast (R := Rat)) (joint (q := q) ha hb hA hB)
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, pow_addQ (q : Rat) n] at h
  have h1 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)) ((k - 1) * a + (l - 1) * b)
  have hT := Rat.ne_of_gt (q_pos hq n)
  generalize (q : Rat) ^ n = T at *
  generalize (num q n fun w => At w k i a ∧ At w l j b : Rat) = X at *
  generalize (1 / (q : Rat)) ^ ((k - 1) * a + (l - 1) * b) = Y at *
  generalize (q : Rat) ^ ((k - 1) * a + (l - 1) * b) = Z at *
  generalize (q : Rat) ^ (min (i + k * a) (j + l * b) - max i j + Nat.gcd a b - (a + b)) = W at *
  have : X = T * W * Y := by
    have h2 : X * Z * Y = T * W * Y := by rw [h]
    grind
  rw [this]
  grind

/-- **Squares with different periods are uncorrelated**, wherever they are. -/
theorem squares_eq {q n a b : Nat} (hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (i j : Nat) :
    Pr q n (fun w => At w 2 i a ∧ At w 2 j b) = Pr q n (fun w => At w 2 i a) * Pr q n (fun w => At w 2 j b) := by
  have h := congrArg (Nat.cast (R := Rat)) (squares (n := n) hq ha hb hab i j)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow] at h
  rw [Pr_eq, Pr_eq, Pr_eq]
  have hT := Rat.ne_of_gt (q_pos hq n)
  generalize (q : Rat) ^ n = T at *
  generalize (num q n fun w => At w 2 i a ∧ At w 2 j b : Rat) = X at *
  generalize (num q n fun w => At w 2 i a : Rat) = Y at *
  generalize (num q n fun w => At w 2 j b : Rat) = Z at *
  grind

/-- **The mean.** -/
theorem mean_eq {q k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (n : Nat) :
    E q n (O k) = sumQ (fun a => ((n + 1 - k * (a + 1) : Nat) : Rat) * (1 / (q : Rat)) ^ ((k - 1) * (a + 1))) n := by
  rw [E_O, mean hq hk, cast_sum, sumQ_div]
  refine sumQ_congr fun a _ => ?_
  rw [Rat.natCast_mul, Rat.natCast_pow]
  rcases Nat.lt_or_ge n (k * (a + 1)) with h | h
  · rw [show n + 1 - k * (a + 1) = 0 by omega]; simp [Rat.div_def]
  · have h1 : (k - 1) * (a + 1) ≤ k * (a + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 := pow_addQ (q : Rat) (n - (k - 1) * (a + 1)) ((k - 1) * (a + 1))
    rw [Nat.sub_add_cancel (by omega)] at h2
    have h3 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)) ((k - 1) * (a + 1))
    have hT := Rat.ne_of_gt (q_pos hq n)
    generalize (q : Rat) ^ n = T at *
    generalize (q : Rat) ^ (n - (k - 1) * (a + 1)) = X at *
    generalize (1 / (q : Rat)) ^ ((k - 1) * (a + 1)) = Y at *
    generalize (q : Rat) ^ ((k - 1) * (a + 1)) = Z at *
    grind

theorem le_div {x y c : Rat} (hc : 0 < c) : x ≤ y / c ↔ x * c ≤ y := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hc]

theorem div_le {x y c : Rat} (hc : 0 < c) : y / c ≤ x ↔ y ≤ x * c := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff hc]

theorem cast_pred {m : Nat} (h : 1 ≤ m) : ((m - 1 : Nat) : Rat) = (m : Rat) - 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind

/-- **Theorem 2.2, upper bound.** -/
theorem variance_le {q k : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (n : Nat) :
    Cov q n (O k) (O k) ≤ ((q : Rat) + 1) / ((q : Rat) - 1) * E q n (O k) := by
  have h := Rat.natCast_le_natCast.mpr (cov_le hq hk n)
  have h1 : (0 : Rat) < (q : Rat) - 1 := by
    rw [← cast_pred (by omega)]; exact Rat.natCast_pos.mpr (by omega)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, cast_pred (by omega)] at h
  simp only [Rat.natCast_ofNat] at h
  have hT := q_pos (show 1 ≤ q by omega) n
  rw [Cov_O (by omega), E_O, div_le (Rat.mul_pos hT hT)]
  have hT' := Rat.ne_of_gt hT
  have h1' := Rat.ne_of_gt h1
  generalize (q : Rat) ^ n = T at *
  generalize (total q n (occ k) : Rat) = M at *
  generalize (cov q n k k : Rat) = V at *
  rw [show ((q : Rat) + 1) / ((q : Rat) - 1) * (M / T) * (T * T) = ((q : Rat) + 1) * (T * M) / ((q : Rat) - 1) by grind,
    le_div h1]
  grind

/-- **Theorem 2.2, lower bound.** -/
theorem le_variance {q k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (n : Nat) :
    (1 - (1 / (q : Rat)) ^ (k - 1)) * E q n (O k) ≤ Cov q n (O k) (O k) := by
  have h := Rat.natCast_le_natCast.mpr (le_cov hq hk n)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, cast_pred (Nat.pow_pos hq), Rat.natCast_pow] at h
  have hT := q_pos hq n
  have hQ := q_pos hq (k - 1)
  have h1 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)) (k - 1)
  rw [Cov_O hq, E_O, le_div (Rat.mul_pos hT hT)]
  have hT' := Rat.ne_of_gt hT
  have hQ' := Rat.ne_of_gt hQ
  generalize (q : Rat) ^ n = T at *
  generalize (total q n (occ k) : Rat) = M at *
  generalize (cov q n k k : Rat) = V at *
  generalize (1 / (q : Rat)) ^ (k - 1) = Y at *
  generalize (q : Rat) ^ (k - 1) = Q at *
  refine Rat.le_of_mul_le_mul_left ?_ hQ
  rw [show Q * ((1 - Y) * (M / T) * (T * T)) = (Q - 1) * (T * M) by grind]
  exact h

/-- **Theorem 2.2, equality on the left for `k = n`.** -/
theorem variance_last {q n : Nat} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    Cov q n (O n) (O n) = (1 - (1 / (q : Rat)) ^ (n - 1)) * E q n (O n) := by
  have h := congrArg (Nat.cast (R := Rat)) (cov_last hq hn)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, cast_pred (Nat.pow_pos hq),
    Rat.natCast_pow, Rat.natCast_pow] at h
  have hT := q_pos hq n
  have hQ := q_pos hq (n - 1)
  have h1 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)) (n - 1)
  rw [Cov_O hq, E_O]
  have hT' := Rat.ne_of_gt hT
  have hQ' := Rat.ne_of_gt hQ
  generalize (q : Rat) ^ n = T at *
  generalize (total q n (occ n) : Rat) = M at *
  generalize (cov q n n n : Rat) = V at *
  generalize (1 / (q : Rat)) ^ (n - 1) = Y at *
  generalize (q : Rat) ^ (n - 1) = Q at *
  have : V = Y * ((Q - 1) * (T * M)) := by rw [← h]; grind
  rw [this]; grind

theorem num_den (x : Rat) : x * (x.den : Rat) = (x.num : Rat) := by
  have h := Rat.mkRat_self x
  rw [Rat.mkRat_eq_div] at h
  have hd : (x.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos)
  grind

theorem mean_nonneg (q n k : Nat) : (0 : Rat) ≤ (total q n (occ k) : Rat) := Rat.natCast_nonneg

/-- **Theorem 2.2, the constant on the right is best possible.** -/
theorem variance_sharp {q : Nat} (hq : 2 ≤ q) {ε : Rat} (hε : 0 < ε) : ∃ K, ∀ k n, K ≤ k → k + K ≤ n →
    (((q : Rat) + 1) / ((q : Rat) - 1) - ε) * E q n (O k) ≤ Cov q n (O k) (O k) := by
  obtain ⟨K, hK⟩ := sharp hq (3 * ε.den)
  refine ⟨K, fun k n h1 h2 => ?_⟩
  have h := Rat.natCast_le_natCast.mpr (hK k n h1 h2)
  have hq1 : (0 : Rat) < (q : Rat) - 1 := by
    rw [← cast_pred (by omega)]; exact Rat.natCast_pos.mpr (by omega)
  -- `(3 * den + 1) * ε ≥ 3`
  have e1 : (1 : Rat) ≤ ε * (ε.den : Rat) := by
    have h4 : 0 < ε.num := by
      have h5 := Rat.num_nonneg.mpr (Rat.le_of_lt hε)
      have h6 : ε.num ≠ 0 := fun h => Rat.ne_of_gt hε (Rat.num_eq_zero.mp h)
      omega
    rw [num_den]
    exact Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ ε.num by omega)
  have e2 : (q : Rat) + 1 ≤ 3 * ((q : Rat) - 1) := by
    have : ((2 : Nat) : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq
    simp only [Rat.natCast_ofNat] at this
    grind
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add,
    Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, cast_pred (by omega)] at h
  simp only [Rat.natCast_ofNat] at h
  have hT := q_pos (show 1 ≤ q by omega) n
  have hM := mean_nonneg q n k
  rw [Cov_O (by omega), E_O, le_div (Rat.mul_pos hT hT)]
  have hT' := Rat.ne_of_gt hT
  have h1' := Rat.ne_of_gt hq1
  have hd : (0 : Rat) < (ε.den : Rat) := Rat.natCast_pos.mpr ε.den_pos
  generalize (ε.den : Rat) = d at *
  generalize (q : Rat) ^ n = T at *
  generalize (total q n (occ k) : Rat) = M at *
  generalize (cov q n k k : Rat) = V at *
  generalize hx : (q : Rat) - 1 = x at *
  have hy : (q : Rat) + 1 = x + 2 := by grind
  rw [hy] at e2 h ⊢
  -- `x + 2 ≤ (3 d + 1) ε x`
  have e3 : x + 2 ≤ (3 * d + 1) * ε * x := by
    have a1 := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt hq1)
    have a2 := Rat.le_of_lt (Rat.mul_pos hε hq1)
    grind
  have hTM : 0 ≤ T * M := Rat.mul_nonneg (Rat.le_of_lt hT) hM
  have e4 := Rat.mul_le_mul_of_nonneg_right e3 hTM
  have hpos : 0 < (3 * d + 1) * x := Rat.mul_pos (by grind) hq1
  refine Rat.le_of_mul_le_mul_left ?_ hpos
  rw [show (3 * d + 1) * x * (((x + 2) / x - ε) * (M / T) * (T * T)) =
    (3 * d + 1) * (x + 2) * (T * M) - (3 * d + 1) * ε * x * (T * M) by grind]
  grind

/-! ### Means and second moments -/

theorem list_add (l : List (List Nat)) (f g : List Nat → Rat) :
    (l.map fun w => f w + g w).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => exact (Rat.add_zero 0).symm
  | cons w l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; grind

theorem list_mul (l : List (List Nat)) (c : Rat) (f : List Nat → Rat) :
    (l.map fun w => c * f w).sum = c * (l.map f).sum := by
  induction l with
  | nil => exact (Rat.mul_zero c).symm
  | cons w l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; grind

theorem list_nonneg {l : List (List Nat)} {f : List Nat → Rat} (h : ∀ w, w ∈ l → 0 ≤ f w) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (h w (by simp)) (ih fun v hv => h v (by simp [hv]))

theorem list_pos {l : List (List Nat)} {f : List Nat → Rat} (h : ∀ w, w ∈ l → 0 ≤ f w) {u : List Nat} (hu : u ∈ l)
    (hp : 0 < f u) : 0 < (l.map f).sum := by
  induction l with
  | nil => simp at hu
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h w (by simp)
    have h2 := list_nonneg (l := l) (f := f) fun v hv => h v (by simp [hv])
    rcases List.mem_cons.mp hu with rfl | hu
    · grind
    · have := ih (fun v hv => h v (by simp [hv])) hu
      grind

theorem E_add (q n : Nat) (f g : List Nat → Rat) : E q n (fun w => f w + g w) = E q n f + E q n g := by
  unfold E; rw [list_add]; grind

theorem E_mul (q n : Nat) (c : Rat) (f : List Nat → Rat) : E q n (fun w => c * f w) = c * E q n f := by
  unfold E; rw [list_mul]; grind

theorem E_one {q : Nat} (hq : 1 ≤ q) (n : Nat) (c : Rat) : E q n (fun _ => c) = c := by
  have h1 : E q n (fun _ => c) = c * E q n (fun _ => ((1 : Nat) : Rat)) := by
    rw [← E_mul]; congr 1; funext w; simp
  rw [h1, E_nat, total_one, Rat.natCast_pow]
  have := Rat.ne_of_gt (q_pos hq n)
  grind

theorem E_le {q n : Nat} (hq : 1 ≤ q) {f g : List Nat → Rat} (h : ∀ w, w ∈ words q n → f w ≤ g w) : E q n f ≤ E q n g := by
  have h1 : 0 ≤ E q n (fun w => g w + -1 * f w) := by
    unfold E
    rw [le_div (q_pos hq n), Rat.zero_mul]
    exact list_nonneg fun w hw => by have := h w hw; grind
  rw [E_add, E_mul] at h1
  grind

/-- The variance is the mean square distance from the mean. -/
theorem Cov_center {q : Nat} (hq : 1 ≤ q) (n : Nat) (f g : List Nat → Rat) :
    Cov q n f g = E q n fun w => (f w - E q n f) * (g w - E q n g) := by
  have h1 : (fun w => (f w - E q n f) * (g w - E q n g)) =
      fun w => (f w * g w + -(E q n g) * f w) + (-(E q n f) * g w + E q n f * E q n g) := by funext w; grind
  rw [h1, E_add, E_add, E_add, E_mul, E_mul, E_one hq]
  unfold Cov; grind

/-! ### Chebyshev's inequality -/

theorem abs_div {z m : Rat} (hm : 0 < m) : (z / m).abs = z.abs / m := by
  rcases Rat.le_total (a := 0) (b := z) with h | h
  · rw [Rat.abs_of_nonneg h, Rat.abs_of_nonneg ((le_div hm).mpr (by rwa [Rat.zero_mul]))]
  · rw [Rat.abs_of_nonpos h, Rat.abs_of_nonpos ((div_le hm).mpr (by rwa [Rat.zero_mul]))]; grind

theorem cast_gap (x y : Nat) : ((gap x y : Nat) : Rat) = ((x : Rat) - (y : Rat)).abs := by
  unfold gap
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [show x - (x + d) + (x + d - x) = d by omega, Rat.natCast_add,
      show (x : Rat) - ((x : Rat) + (d : Rat)) = -(d : Rat) by grind, Rat.abs_neg, Rat.abs_of_nonneg Rat.natCast_nonneg]
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [show y + d - y + (y - (y + d)) = d by omega, Rat.natCast_add,
      show (y : Rat) + (d : Rat) - (y : Rat) = (d : Rat) by grind, Rat.abs_of_nonneg Rat.natCast_nonneg]

theorem num_toNat {x : Rat} (hx : 0 < x) : x * (x.den : Rat) = ((x.num.toNat : Nat) : Rat) := by
  rw [num_den, ← Rat.intCast_natCast x.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.le_of_lt hx))]

theorem off_iff {q n k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n) {ε : Rat} (hε : 0 < ε) (w : List Nat) :
    ε ≤ (O k w / E q n (O k) - 1).abs ↔ Off q n k ε.num.toNat ε.den w := by
  have hT := q_pos hq n
  have hM : (0 : Rat) < (total q n (occ k) : Rat) := Rat.natCast_pos.mpr (mean_pos hq hk hn)
  have hd : (0 : Rat) < (ε.den : Rat) := Rat.natCast_pos.mpr ε.den_pos
  have h3 := num_toNat hε
  unfold Off
  rw [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_mul, cast_gap, Rat.natCast_mul, Rat.natCast_pow, ← h3, E_O]
  unfold O
  have hT' := Rat.ne_of_gt hT
  have hM' := Rat.ne_of_gt hM
  have e : (occ k w : Rat) / ((total q n (occ k) : Rat) / (q : Rat) ^ n) - 1 =
      ((q : Rat) ^ n * (occ k w : Rat) - (total q n (occ k) : Rat)) / (total q n (occ k) : Rat) := by
    generalize (total q n (occ k) : Rat) = M at *
    generalize (q : Rat) ^ n = T at *
    grind
  rw [e, abs_div hM, le_div hM]
  generalize ((q : Rat) ^ n * (occ k w : Rat) - (total q n (occ k) : Rat)).abs = G
  generalize (total q n (occ k) : Rat) = M at *
  generalize (ε.den : Rat) = d at *
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hd)
    grind
  · intro h
    refine Rat.le_of_mul_le_mul_left ?_ hd
    grind

/-- **Theorem 2.3.** The probability that one of the numbers `O_2, …, O_K` differs from its mean by at least `ε`
times the mean. -/
theorem deviation {q n K : Nat} (hq : 2 ≤ q) (hn : K ≤ n) {ε : Rat} (hε : 0 < ε) :
    Pr q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ ε ≤ (O k w / E q n (O k) - 1).abs) ≤
      6 * (q : Rat) ^ (K - 1) / (ε ^ 2 * ((n : Rat) - (K : Rat) + 1)) := by
  have h := Rat.natCast_le_natCast.mpr (chebyshev (r := ε.num.toNat) (s := ε.den) hq hn)
  have h1 : num q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ ε ≤ (O k w / E q n (O k) - 1).abs) =
      num q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ Off q n k ε.num.toNat ε.den w) :=
    num_congr fun w _ => exists_congr fun k => and_congr_right fun h1 => and_congr_right fun h2 =>
      off_iff (by omega) (by omega) (by omega) hε w
  rw [Pr_eq, h1]
  have hT := q_pos (show 1 ≤ q by omega) n
  have hd : (0 : Rat) < (ε.den : Rat) := Rat.natCast_pos.mpr ε.den_pos
  have h3 := num_toNat hε
  have hN : ((n + 1 - K : Nat) : Rat) = (n : Rat) - (K : Rat) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.le.dest hn
    rw [show K + m + 1 - K = m + 1 by omega, Rat.natCast_add, Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
  have hN0 : (0 : Rat) < (n : Rat) - (K : Rat) + 1 := by rw [← hN]; exact Rat.natCast_pos.mpr (by omega)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, hN, ← h3, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
    Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow] at h
  simp only [Rat.natCast_ofNat] at h
  have hε2 : (0 : Rat) < ε ^ 2 := Rat.pow_pos hε
  rw [le_div (Rat.mul_pos hε2 hN0), Rat.pow_succ, Rat.pow_one]
  generalize (num q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ Off q n k ε.num.toNat ε.den w) : Rat) = X at *
  generalize (n : Rat) - (K : Rat) + 1 = N at *
  generalize (q : Rat) ^ n = T at *
  generalize (q : Rat) ^ (K - 1) = Q at *
  generalize (ε.den : Rat) = d at *
  have hT' := Rat.ne_of_gt hT
  refine Rat.le_of_mul_le_mul_left ?_ (Rat.mul_pos hT (Rat.mul_pos hd hd))
  rw [show T * (d * d) * (X / T * (ε * ε * N)) = X * (ε * d * (ε * d) * N) by grind]
  rw [show T * (d * d) * (6 * Q) = 6 * (d * d) * Q * T by grind]
  exact h

/-- A sum over all pairs of numbers less than `n`. -/
def sumQ2 (f : Nat → Nat → Rat) (n : Nat) : Rat := sumQ (fun a => sumQ (fun i => f a i) n) n

theorem cast_sum2 (f : Nat → Nat → Nat) (n : Nat) : ((sum2 f n : Nat) : Rat) = sumQ2 (fun a i => (f a i : Rat)) n := by
  unfold sum2 sumQ2
  rw [cast_sum]
  exact sumQ_congr fun a _ => cast_sum _ _

theorem sumQ2_div (c : Rat) (f : Nat → Nat → Rat) (n : Nat) : sumQ2 f n / c = sumQ2 (fun a i => f a i / c) n := by
  unfold sumQ2
  rw [sumQ_div]
  exact sumQ_congr fun a _ => sumQ_div _ _ _

theorem sumQ2_congr {f g : Nat → Nat → Rat} {n : Nat} (h : ∀ a i, f a i = g a i) : sumQ2 f n = sumQ2 g n :=
  sumQ_congr fun a _ => sumQ_congr fun i _ => h a i

theorem cast_pw {q n k a : Nat} (hq : 1 ≤ q) (h : (k - 1) * a ≤ n) :
    ((q ^ (n - (k - 1) * a) : Nat) : Rat) / (q : Rat) ^ n = (1 / (q : Rat)) ^ ((k - 1) * a) := by
  rw [Rat.natCast_pow]
  have h2 := pow_addQ (q : Rat) (n - (k - 1) * a) ((k - 1) * a)
  rw [Nat.sub_add_cancel h] at h2
  have h3 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)) ((k - 1) * a)
  have hT := Rat.ne_of_gt (q_pos hq n)
  generalize (q : Rat) ^ n = T at *
  generalize (q : Rat) ^ (n - (k - 1) * a) = X at *
  generalize (1 / (q : Rat)) ^ ((k - 1) * a) = Y at *
  generalize (q : Rat) ^ ((k - 1) * a) = Z at *
  grind

/-- **Theorem 2.1, the covariance.** The sum is over the periods `a + 1`, `b + 1` and the places `i`, `j` of two
occurrences inside the word. -/
theorem covariance_eq {q : Nat} (hq : 1 ≤ q) (n k l : Nat) :
    Cov q n (O k) (O l) = sumQ2 (fun a i => sumQ2 (fun b j =>
      if i + k * (a + 1) ≤ n ∧ j + l * (b + 1) ≤ n then
        (1 / (q : Rat)) ^ ((k - 1) * (a + 1) + (l - 1) * (b + 1)) *
          ((q : Rat) ^ (min (i + k * (a + 1)) (j + l * (b + 1)) - max i j +
            Nat.gcd (a + 1) (b + 1) - (a + 1 + (b + 1))) - 1)
      else 0) n) n := by
  rw [Cov_O hq]
  unfold cov
  rw [cast_sum2, sumQ2_div]
  refine sumQ2_congr fun a i => ?_
  rw [cast_sum2, sumQ2_div]
  refine sumQ2_congr fun b j => ?_
  split
  · rename_i h
    have h1 : (k - 1) * (a + 1) ≤ k * (a + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (l - 1) * (b + 1) ≤ l * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Rat.natCast_mul, Rat.natCast_mul, cast_pred (Nat.pow_pos hq), pow_addQ,
      ← cast_pw hq (show (k - 1) * (a + 1) ≤ n by omega), ← cast_pw hq (show (l - 1) * (b + 1) ≤ n by omega),
      Rat.natCast_pow (a := q) (b := min _ _ - _ + _ - _)]
    have hT := Rat.ne_of_gt (q_pos hq n)
    generalize (q : Rat) ^ n = T at *
    grind
  · simp [Rat.div_def]

/-- No term of the covariance is negative. -/
theorem term_nonneg {q : Nat} (hq : 1 ≤ q) (u e : Nat) : 0 ≤ (1 / (q : Rat)) ^ u * ((q : Rat) ^ e - 1) := by
  have h1 : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr hq
  refine Rat.mul_nonneg (Rat.pow_nonneg ((le_div h1).mpr (by rw [Rat.zero_mul]; decide))) ?_
  rw [← Rat.natCast_pow, ← cast_pred (Nat.pow_pos hq)]
  exact Rat.natCast_nonneg

/-! ### The covariance matrix is positive definite -/

theorem sumQ_one {f : Nat → Rat} {i n : Nat} (hi : i < n) (h : ∀ j, j < n → j ≠ i → f j = 0) : sumQ f n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumQ]
    by_cases hin : i = n
    · subst hin
      rw [sumQ_congr (g := fun _ => 0) fun j hj => h j (by omega) (by omega)]
      have : ∀ m, sumQ (fun _ => 0) m = 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => simp only [sumQ]; rw [ih]; exact Rat.add_zero 0
      rw [this]; exact Rat.zero_add _
    · rw [ih (by omega) fun j hj => h j (by omega), h n (by omega) (by omega)]; exact Rat.add_zero _

theorem sumQ_add (f g : Nat → Rat) (n : Nat) : sumQ (fun i => f i + g i) n = sumQ f n + sumQ g n := by
  induction n with
  | zero => exact (Rat.add_zero 0).symm
  | succ n ih => simp only [sumQ]; rw [ih]; grind

/-- The combination `c 0 * O_2 + c 1 * O_3 + … + c (n-2) * O_n`. -/
def comb (n : Nat) (c : Nat → Rat) (w : List Nat) : Rat := sumQ (fun i => c i * O (i + 2) w) (n - 1)

/-- A function with two values has positive variance. -/
theorem Cov_pos {q n : Nat} (hq : 1 ≤ q) (f : List Nat → Rat) {u v : List Nat} (hu : u ∈ words q n) (hv : v ∈ words q n)
    (h : f u ≠ f v) : 0 < Cov q n f f := by
  rw [Cov_center hq]
  have h0 : ∀ x : Rat, 0 ≤ x * x := fun x => by
    rcases Rat.le_total (a := 0) (b := x) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
      grind
  have h1 : ∀ x : Rat, x ≠ 0 → 0 < x * x := fun x hx => by
    refine Rat.lt_of_le_of_ne (h0 x) fun h => hx ?_
    rcases Rat.mul_eq_zero.mp h.symm with h | h <;> exact h
  unfold E
  rw [Rat.lt_div_iff (q_pos hq n), Rat.zero_mul]
  by_cases hfu : f u = ((words q n).map f).sum / (q : Rat) ^ n
  · refine list_pos (fun w _ => h0 _) hv (h1 _ fun h2 => h ?_)
    rw [hfu]; grind
  · exact list_pos (fun w _ => h0 _) hu (h1 _ fun h2 => hfu (by grind))

/-- **The covariance matrix of `O_2, …, O_n` is positive definite.** -/
theorem definite {q n : Nat} (hq : 2 ≤ q) (c : Nat → Rat) (hc : ∃ i, i + 2 ≤ n ∧ c i ≠ 0) :
    0 < Cov q n (comb n c) (comb n c) := by
  by_cases hall : ∀ u v, u ∈ words q n → v ∈ words q n → comb n c u = comb n c v
  · exfalso
    obtain ⟨i, hi, hci⟩ := hc
    refine hci ?_
    clear hci
    induction i using Nat.strongRecOn with
    | _ i ih =>
      have hw : ∀ h m, h + m = n → zeros h m ∈ words q n := fun h m hm =>
        mem_words.mpr ⟨by rw [zeros_length, hm], fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · have := (List.mem_replicate.mp hx).2; omega
          · have := (List.mem_replicate.mp hx).2; omega⟩
      have hw1 : 1 :: zeros (i + 1) (n - (i + 2)) ∈ words q n :=
        mem_words.mpr ⟨by rw [List.length_cons, zeros_length]; omega, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          rcases List.mem_append.mp hx with hx | hx
          · have := (List.mem_replicate.mp hx).2; omega
          · have := (List.mem_replicate.mp hx).2; omega⟩
      have h1 := hall _ _ (hw (i + 1 + 1) (n - (i + 2)) (by omega)) hw1
      unfold comb at h1
      have h2 : sumQ (fun j => c j * O (j + 2) (zeros (i + 1 + 1) (n - (i + 2)))) (n - 1) =
          sumQ (fun j => c j * O (j + 2) (1 :: zeros (i + 1) (n - (i + 2)))) (n - 1) +
            sumQ (fun j => c j * (((i + 1 + 1) / (j + 2) : Nat) : Rat)) (n - 1) := by
        rw [← sumQ_add]
        refine sumQ_congr fun j _ => ?_
        unfold O
        rw [witness (k := j + 2) (h := i + 1) (m := n - (i + 2)) (by omega) (by omega), Rat.natCast_add, Rat.mul_add]
      rw [sumQ_one (f := fun j => c j * (((i + 1 + 1) / (j + 2) : Nat) : Rat)) (i := i) (by omega) fun j hj hji => ?_] at h2
      · rw [show i + 1 + 1 = i + 2 from rfl, Nat.div_self (by omega)] at h2
        rw [show i + 1 + 1 = i + 2 from rfl] at h1
        simp only [Rat.natCast_ofNat] at h2
        grind
      · rcases Nat.lt_or_gt_of_ne hji with h3 | h3
        · rw [ih j h3 (by omega)]; exact Rat.zero_mul _
        · rw [Nat.div_eq_of_lt (by omega)]; exact Rat.mul_zero _
  · obtain ⟨u, h1⟩ := Classical.not_forall.mp hall
    obtain ⟨v, h1⟩ := Classical.not_forall.mp h1
    obtain ⟨hu, h1⟩ := Classical.not_forall.mp h1
    obtain ⟨hv, h1⟩ := Classical.not_forall.mp h1
    exact Cov_pos (by omega) _ hu hv h1

/-! ### Chebyshev's inequality for all numbers at once -/

theorem sumQ_zero (n : Nat) : sumQ (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumQ]; rw [ih]; exact Rat.add_zero 0

theorem sumQ_mul (c : Rat) (f : Nat → Rat) (n : Nat) : sumQ f n * c = sumQ (fun i => f i * c) n := by
  rw [Rat.mul_comm, mul_sumQ]; exact sumQ_congr fun i _ => Rat.mul_comm _ _

theorem sumQ_comm (f : Nat → Nat → Rat) (n m : Nat) :
    sumQ (fun i => sumQ (fun j => f i j) m) n = sumQ (fun j => sumQ (fun i => f i j) n) m := by
  induction n with
  | zero => exact (sumQ_zero m).symm
  | succ n ih => simp only [sumQ]; rw [ih, ← sumQ_add]

theorem E_sumQ {q : Nat} (hq : 1 ≤ q) (n m : Nat) (f : Nat → List Nat → Rat) :
    E q n (fun w => sumQ (fun i => f i w) m) = sumQ (fun i => E q n (f i)) m := by
  induction m with
  | zero => exact E_one hq n 0
  | succ m ih => simp only [sumQ]; rw [E_add, ih]

theorem Cov_comm (q n : Nat) (f g : List Nat → Rat) : Cov q n f g = Cov q n g f := by
  unfold Cov
  rw [Rat.mul_comm (E q n f), show (fun w => f w * g w) = fun w => g w * f w from funext fun w => Rat.mul_comm _ _]

theorem Cov_nonneg {q : Nat} (hq : 1 ≤ q) (n : Nat) (f : List Nat → Rat) : 0 ≤ Cov q n f f := by
  rw [Cov_center hq, ← E_one hq n 0]
  refine E_le hq fun w _ => ?_
  generalize f w - E q n f = x
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

/-- The variance of a combination is the quadratic form of the covariance matrix. -/
theorem Cov_comb {q : Nat} (hq : 1 ≤ q) (n : Nat) (c : Nat → Rat) :
    Cov q n (comb n c) (comb n c) =
      sumQ (fun i => sumQ (fun j => c i * c j * Cov q n (O (i + 2)) (O (j + 2))) (n - 1)) (n - 1) := by
  have h1 : E q n (comb n c) = sumQ (fun i => c i * E q n (O (i + 2))) (n - 1) := by
    unfold comb; rw [E_sumQ hq]; exact sumQ_congr fun i _ => E_mul _ _ _ _
  have h2 : E q n (fun w => comb n c w * comb n c w) =
      sumQ (fun i => sumQ (fun j => c i * c j * E q n (fun w => O (i + 2) w * O (j + 2) w)) (n - 1)) (n - 1) := by
    have : (fun w => comb n c w * comb n c w) =
        fun w => sumQ (fun i => sumQ (fun j => c i * c j * (O (i + 2) w * O (j + 2) w)) (n - 1)) (n - 1) := by
      funext w
      unfold comb
      rw [sumQ_mul]
      refine sumQ_congr fun i _ => ?_
      rw [mul_sumQ]
      exact sumQ_congr fun j _ => by grind
    rw [this, E_sumQ hq]
    refine sumQ_congr fun i _ => ?_
    rw [E_sumQ hq]
    exact sumQ_congr fun j _ => E_mul _ _ _ _
  have h3 : ∀ f g : Nat → Nat → Rat, sumQ (fun i => sumQ (fun j => f i j - g i j) (n - 1)) (n - 1) =
      sumQ (fun i => sumQ (fun j => f i j) (n - 1)) (n - 1) - sumQ (fun i => sumQ (fun j => g i j) (n - 1)) (n - 1) := by
    intro f g
    have : ∀ m (f g : Nat → Rat), sumQ (fun i => f i - g i) m = sumQ f m - sumQ g m := fun m f g => by
      induction m with
      | zero => simp only [sumQ]; grind
      | succ m ih => simp only [sumQ]; rw [ih]; grind
    rw [← this]
    exact sumQ_congr fun i _ => this _ _ _
  unfold Cov at *
  rw [h2, h1, sumQ_mul]
  rw [sumQ_congr (g := fun i => sumQ (fun j => c i * E q n (O (i + 2)) * (c j * E q n (O (j + 2)))) (n - 1))
    (f := fun i => c i * E q n (O (i + 2)) * sumQ (fun i => c i * E q n (O (i + 2))) (n - 1))
    fun i _ => mul_sumQ _ _ _, ← h3]
  exact sumQ_congr fun i _ => sumQ_congr fun j _ => by grind

/-- **Positive definiteness**, written with the matrix. -/
theorem matrix_definite {q n : Nat} (hq : 2 ≤ q) (c : Nat → Rat) (hc : ∃ i, i + 2 ≤ n ∧ c i ≠ 0) :
    0 < sumQ (fun i => sumQ (fun j => c i * c j * Cov q n (O (i + 2)) (O (j + 2))) (n - 1)) (n - 1) := by
  rw [← Cov_comb (by omega)]; exact definite hq c hc

/-- The quadratic form of a matrix `S` in the deviations of `O_2, …, O_n` from their means. -/
def form (q n : Nat) (S : Nat → Nat → Rat) (w : List Nat) : Rat :=
  sumQ (fun i => sumQ (fun j =>
    S i j * ((O (i + 2) w - E q n (O (i + 2))) * (O (j + 2) w - E q n (O (j + 2))))) (n - 1)) (n - 1)

/-- **Chebyshev's inequality with the inverse matrix.** `S` is any matrix with `S Σ = 1`. -/
theorem matrix_chebyshev {q n : Nat} (hq : 1 ≤ q) (S : Nat → Nat → Rat)
    (hS : ∀ i j, i < n - 1 → j < n - 1 →
      sumQ (fun m => S i m * Cov q n (O (m + 2)) (O (j + 2))) (n - 1) = if i = j then 1 else 0)
    {r : Rat} (hr : 0 < r) : Pr q n (fun w => r ^ 2 ≤ form q n S w) ≤ ((n - 1 : Nat) : Rat) / r ^ 2 := by
  -- the mean of the form is the number of variables
  have h1 : E q n (form q n S) = ((n - 1 : Nat) : Rat) := by
    unfold form
    rw [E_sumQ hq]
    have : ∀ i, i < n - 1 → E q n (fun w => sumQ (fun j =>
        S i j * ((O (i + 2) w - E q n (O (i + 2))) * (O (j + 2) w - E q n (O (j + 2))))) (n - 1)) = 1 := by
      intro i hi
      have h := hS i i hi hi
      rw [ite_eq_left rfl] at h
      rw [E_sumQ hq, ← h]
      refine sumQ_congr fun j _ => ?_
      rw [E_mul, ← Cov_center hq, Cov_comm]
    rw [sumQ_congr this]
    generalize n - 1 = m
    induction m with
    | zero => rfl
    | succ m ih => simp only [sumQ]; rw [ih, Rat.natCast_add]; simp only [Rat.natCast_ofNat]
  -- the form is a variance
  have h2 : ∀ w, 0 ≤ form q n S w := by
    intro w
    have h3 := Cov_nonneg hq n (comb n fun m => sumQ (fun i => (O (i + 2) w - E q n (O (i + 2))) * S i m) (n - 1))
    rw [Cov_comb hq, sumQ_comm] at h3
    suffices h : form q n S w = _ by rw [h]; exact h3
    unfold form
    rw [sumQ_comm]
    refine (sumQ_congr fun j hj => ?_).symm
    generalize hZ : (fun i => O (i + 2) w - E q n (O (i + 2))) = Z
    have hZ' : ∀ i, O (i + 2) w - E q n (O (i + 2)) = Z i := fun i => by rw [← hZ]
    simp only [hZ']
    have h4 : sumQ (fun m => sumQ (fun i => Z i * S i m) (n - 1) * Cov q n (O (m + 2)) (O (j + 2))) (n - 1) = Z j := by
      rw [sumQ_congr (g := fun m => sumQ (fun i => Z i * (S i m * Cov q n (O (m + 2)) (O (j + 2)))) (n - 1)) fun m _ => by
        rw [sumQ_mul]; exact sumQ_congr fun i _ => Rat.mul_assoc _ _ _, sumQ_comm]
      rw [sumQ_one (i := j) hj fun i hi hij => by
        rw [← mul_sumQ, hS i j hi hj, ite_eq_right hij, Rat.mul_zero]]
      rw [← mul_sumQ, hS j j hj hj, ite_eq_left rfl, Rat.mul_one]
    rw [sumQ_congr (g := fun m => (sumQ (fun i => Z i * S i m) (n - 1) * Cov q n (O (m + 2)) (O (j + 2))) *
      sumQ (fun i => Z i * S i j) (n - 1)) fun m _ => by grind, ← sumQ_mul, h4, mul_sumQ]
    exact sumQ_congr fun i _ => by grind
  -- Markov's inequality
  have hr2 : (0 : Rat) < r ^ 2 := Rat.pow_pos hr
  rw [le_div hr2, ← h1, Rat.mul_comm]
  unfold Pr
  rw [← E_mul]
  refine E_le hq fun w _ => ?_
  split
  · rename_i h; rwa [Rat.mul_one]
  · rw [Rat.mul_zero]; exact h2 w

/-! ### Where the numbers of powers are close to their means -/

theorem le_pow {q : Nat} (hq : 2 ≤ q) {x : Rat} (hx : 0 < x) : x ≤ (q : Rat) ^ x.num.toNat := by
  have h1 := num_toNat hx
  have h2 : (1 : Rat) ≤ (x.den : Rat) := by
    have := Rat.natCast_le_natCast.mpr x.den_pos
    exact this
  have h3 : ((x.num.toNat : Nat) : Rat) ≤ ((q ^ x.num.toNat : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_pow_self (by omega)))
  rw [Rat.natCast_pow] at h3
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hx)
  grind

/-- **The numbers `O_2, …, O_K` are close to their means at the same time if `log_q n - K` is large.** -/
theorem concentration {q : Nat} (hq : 2 ≤ q) {ε δ : Rat} (hε : 0 < ε) (hδ : 0 < δ) : ∃ m, ∀ n K, q ^ (K + m) ≤ n →
    Pr q n (fun w => ∃ k, k ≤ K ∧ 2 ≤ k ∧ ε ≤ (O k w / E q n (O k) - 1).abs) ≤ δ := by
  have hεδ : 0 < ε ^ 2 * δ := Rat.mul_pos (Rat.pow_pos hε) hδ
  have hx : 0 < 6 / (ε ^ 2 * δ) := by rw [Rat.lt_div_iff hεδ, Rat.zero_mul]; decide
  refine ⟨(6 / (ε ^ 2 * δ)).num.toNat, fun n K hn => ?_⟩
  have h1 := le_pow hq hx
  generalize (6 / (ε ^ 2 * δ)).num.toNat = m at *
  have h2 : K - 1 < q ^ (K - 1) := Nat.lt_pow_self (by omega)
  have h3 : q ^ (K - 1) ≤ q ^ (K - 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hKn : K ≤ n ∧ q ^ (K - 1 + m) ≤ n + 1 - K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [Nat.zero_add] at hn
      rw [Nat.zero_sub, Nat.zero_add]; omega
    · have h4 : q ^ (K + m) = q ^ (K - 1 + m) * q := by rw [← Nat.pow_succ]; congr 1; omega
      have h5 := Nat.mul_le_mul_left (q ^ (K - 1 + m)) hq
      omega
  refine Rat.le_trans (deviation hq hKn.1 hε) ?_
  have hN : ((n + 1 - K : Nat) : Rat) = (n : Rat) - (K : Rat) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.le.dest hKn.1
    rw [show K + m + 1 - K = m + 1 by omega, Rat.natCast_add, Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
  have hN0 : (0 : Rat) < (n : Rat) - (K : Rat) + 1 := by rw [← hN]; exact Rat.natCast_pos.mpr (by omega)
  have h6 := Rat.natCast_le_natCast.mpr hKn.2
  rw [hN, Rat.natCast_pow, pow_addQ] at h6
  rw [div_le (Rat.mul_pos (Rat.pow_pos hε) hN0)]
  rw [div_le hεδ] at h1
  have h7 := q_pos (show 1 ≤ q by omega) (K - 1)
  have h8 := Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt hεδ)
  have h9 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt h7)
  generalize (n : Rat) - (K : Rat) + 1 = N at *
  generalize (q : Rat) ^ (K - 1) = Q at *
  generalize (q : Rat) ^ m = P at *
  generalize ε ^ 2 = e at *
  grind

/-- An upper bound for the mean. -/
theorem mean_upper {q k n : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n + 1) :
    E q n (O k) ≤ ((n : Rat) - (k : Rat) + 1) / ((q : Rat) ^ (k - 1) - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h := Rat.natCast_le_natCast.mpr (mean_le (p := p) (k := k) (by omega) n)
  have h1 : 1 < (p + 1) ^ (k - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hN : ((n + 1 - k : Nat) : Rat) = (n : Rat) - (k : Rat) + 1 := by
    have : ((n + 1 - k : Nat) : Rat) + (k : Rat) = (n : Rat) + 1 := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel hn, Rat.natCast_add]; simp only [Rat.natCast_ofNat]
    grind
  have h2 : (0 : Rat) < ((p + 1 : Nat) : Rat) ^ (k - 1) - 1 := by
    rw [← Rat.natCast_pow, ← cast_pred (by omega)]; exact Rat.natCast_pos.mpr (by omega)
  rw [Rat.natCast_mul, Rat.natCast_mul, cast_pred (by omega), hN, Rat.natCast_pow, Rat.natCast_pow] at h
  rw [E_O, le_div h2]
  have hT := q_pos (show 1 ≤ p + 1 by omega) n
  have hT' := Rat.ne_of_gt hT
  generalize ((p + 1 : Nat) : Rat) ^ n = T at *
  generalize ((p + 1 : Nat) : Rat) ^ (k - 1) - 1 = Q at *
  generalize (total (p + 1) n (occ k) : Rat) = M at *
  rw [show M / T * Q = Q * M / T by grind, div_le hT]
  exact h

theorem mean_posQ {q n k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n) : 0 < E q n (O k) := by
  rw [E_O, Rat.lt_div_iff (q_pos hq n), Rat.zero_mul]
  exact Rat.natCast_pos.mpr (mean_pos hq hk hn)

theorem half {q k : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) : 2 ≤ (q : Rat) ^ (k - 1) := by
  rw [← Rat.natCast_pow]
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans hq (Nat.le_self_pow (by omega) q))

/-- The mean square distance of `O_k / μ_k` from 1 is at least `1 / (2 μ_k)`. -/
theorem spread {q k n : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n) :
    1 / (2 * E q n (O k)) ≤ E q n fun w => (O k w / E q n (O k) - 1) ^ 2 := by
  have h1 := le_variance (q := q) (k := k) (by omega) (by omega) n
  have hμ := mean_posQ (q := q) (n := n) (k := k) (by omega) (by omega) hn
  have h2 := inv_pow (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < q by omega))) (k - 1)
  have h3 := half hq hk
  have h4 : (1 / (q : Rat)) ^ (k - 1) ≤ 1 / 2 := by
    have h0 : (0 : Rat) < (q : Rat) ^ (k - 1) := q_pos (by omega) _
    refine Rat.le_of_mul_le_mul_right ?_ h0
    rw [h2]; grind
  have h5 : (E q n fun w => (O k w / E q n (O k) - 1) ^ 2) = 1 / (E q n (O k) * E q n (O k)) * Cov q n (O k) (O k) := by
    rw [Cov_center (by omega), ← E_mul]
    congr 1; funext w
    have hμ' := Rat.ne_of_gt hμ
    generalize E q n (O k) = μ at *
    rw [Rat.pow_succ, Rat.pow_one]; grind
  rw [h5]
  have hμ' := Rat.ne_of_gt hμ
  have h6 := Rat.mul_le_mul_of_nonneg_right h4 (Rat.le_of_lt hμ)
  generalize E q n (O k) = μ at *
  generalize Cov q n (O k) (O k) = V at *
  generalize (1 / (q : Rat)) ^ (k - 1) = Y at *
  have hμ2 := Rat.mul_pos hμ hμ
  refine Rat.le_of_mul_le_mul_right ?_ hμ2
  rw [show 1 / (2 * μ) * (μ * μ) = μ / 2 by grind, show 1 / (μ * μ) * V * (μ * μ) = V by grind]
  grind

/-- **For `k = log_q n + O(1)` the means are bounded** … -/
theorem mean_bounded {q k n : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n) {C : Rat} (hC : (n : Rat) ≤ C * (q : Rat) ^ k) :
    E q n (O k) ≤ 2 * (q : Rat) * C := by
  have h1 := mean_upper hq hk (show k ≤ n + 1 by omega)
  have h3 := half hq hk
  have hμ := mean_posQ (q := q) (n := n) (k := k) (by omega) (by omega) hn
  have h4 : (q : Rat) ^ k = (q : Rat) ^ (k - 1) * (q : Rat) := by rw [← Rat.pow_succ]; congr 1; omega
  have hk1 : (1 : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ k by omega)
  rw [h4] at hC
  rw [le_div (by grind)] at h1
  have h0 : (0 : Rat) < (q : Rat) ^ (k - 1) := q_pos (by omega) _
  generalize E q n (O k) = μ at *
  generalize (q : Rat) ^ (k - 1) = Q at *
  refine Rat.le_of_mul_le_mul_right ?_ h0
  have h5 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hμ)
  grind

/-- … **and `O_k / μ_k` does not converge to 1 in mean square.** -/
theorem no_concentration {q k n : Nat} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n) {C : Rat}
    (hC : (n : Rat) ≤ C * (q : Rat) ^ k) : 1 / (4 * (q : Rat) * C) ≤ E q n fun w => (O k w / E q n (O k) - 1) ^ 2 := by
  refine Rat.le_trans ?_ (spread hq hk hn)
  have h1 := mean_bounded hq hk hn hC
  have hμ := mean_posQ (q := q) (n := n) (k := k) (by omega) (by omega) hn
  generalize E q n (O k) = μ at *
  have h2 : 0 < 4 * (q : Rat) * C := by grind
  have h3 : 0 < 2 * μ := by grind
  rw [div_le h2, show 1 / (2 * μ) * (4 * (q : Rat) * C) = 4 * (q : Rat) * C / (2 * μ) by grind, le_div h3]
  grind

end Powers

#print axioms Powers.probability
#print axioms Powers.covariance_eq
#print axioms Powers.term_nonneg
#print axioms Powers.squares_eq
#print axioms Powers.mean_eq
#print axioms Powers.le_variance
#print axioms Powers.variance_last
#print axioms Powers.variance_le
#print axioms Powers.variance_sharp
#print axioms Powers.deviation
#print axioms Powers.concentration
#print axioms Powers.mean_bounded
#print axioms Powers.no_concentration
#print axioms Powers.matrix_definite
#print axioms Powers.matrix_chebyshev
