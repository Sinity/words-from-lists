module

public import OneDeletion.Rule
public import OneDeletion.Accepted
public import Deletions.Rule
public import Deletions.Bounds
public import Deletions.Online
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
Independent copy of the definitions and the statements, in a fresh namespace.
Reading this file is enough to know what has been proved. `Challenge/Deletions.lean` contains the
same definitions and statements without proofs.
-/

namespace CheckDeletions

/-- A word with no factor `u u`, `u` nonempty. -/
def SquareFree {α : Type} (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Every word obtained from `w` by deleting at most `k` letters is square-free. -/
def Survives {α : Type} (k : ℕ) (w : List α) : Prop :=
  ∀ v : List α, v.Sublist w → w.length ≤ v.length + k → SquareFree v

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- The first `n` letters of a sequence. -/
def pre {α : Type} (f : ℕ → α) (n : ℕ) : List α := (List.range n).map f

/-- Equal blocks of length `m ≥ 1` start at distance greater than `d * m`. -/
def Apart {α : Type} (d : ℕ) (w : List α) : Prop :=
  ∀ i j m : ℕ, i < j → 0 < m → j + m ≤ w.length →
    (∀ n < m, w[i+n]? = w[j+n]?) → d * m < j - i

/-! ### Links to the libraries -/

lemma survives_iff {α : Type} {k : ℕ} {w : List α} : Survives k w ↔ ¬ Witness.Bad w k := by
  unfold Survives Witness.Bad
  push Not
  rfl

lemma mem_continuations {α : Type} (c : List α → Finset α) (n : ℕ) (u w : List α) :
    w ∈ WordBasics.continuations c u n ↔
      w.length = n ∧ ∀ x a y, w = x ++ a :: y → a ∈ c (u ++ x) := by
  classical
  induction n generalizing u w with
  | zero =>
    simp only [WordBasics.continuations, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, by simp⟩
    · exact fun h => List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    simp only [WordBasics.continuations, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      obtain ⟨len, path⟩ := (ih _ _).mp hv
      refine ⟨by simp [len], ?_⟩
      intro x b y e
      cases x with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons_eq_cons.mp e
        simpa using ha
      | cons c' x =>
        obtain ⟨h, tail⟩ := List.cons_eq_cons.mp e
        subst h
        simpa using path x b y tail
    · rintro ⟨len, path⟩
      cases w with
      | nil => simp at len
      | cons a v =>
        refine ⟨a, by simpa using path [] a v rfl, v, (ih _ _).mpr ⟨by simpa using len, ?_⟩, rfl⟩
        intro x b y e
        simpa using path (a :: x) b y (by rw [e]; rfl)

lemma paths_eq {α : Type} (c : List α → Finset α) (n : ℕ) :
    paths c n = ↑(WordBasics.continuations c [] n) := by
  ext w
  rw [Finset.mem_coe, mem_continuations]
  rfl

section One
open Steady
variable {α : Type} {w : List α}

lemma free (ok : ∀ h, 0 < h → ¬ ∃ s, Square w s h) : SquareFree w := by
  intro x u y ne e
  apply ok u.length (List.length_pos_iff.mpr ne)
  refine ⟨x.length, fun j hj => ⟨u[j], ?_, ?_⟩⟩ <;> subst e
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      show x.length + u.length + j - x.length = u.length + j by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

lemma erased {v w : List α} (h : v.Sublist w) (l : w.length = v.length + 1) :
    ∃ d < w.length, v = w.eraseIdx d := by
  induction h with
  | slnil => simp at l
  | @cons l₁ l₂ a h _ =>
    have := h.eq_of_length (by simpa using l.symm)
    exact ⟨0, by simp, by simp [this]⟩
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨d, hd, e⟩ := ih (by simpa using l)
    exact ⟨d+1, by simpa using hd, by simp [e]⟩

lemma one (ok : ∀ h, 0 < h → ¬ Steady.Bad w h) : Survives 1 w := by
  intro v sub len
  apply free
  intro h pos sq
  apply ok h pos
  rcases (show w.length = v.length ∨ w.length = v.length + 1 by have := sub.length_le; omega)
    with e | e
  · exact .inl (sub.eq_of_length e.symm ▸ sq)
  · obtain ⟨d, hd, rfl⟩ := erased sub e
    exact .inr ⟨d, hd, sq⟩

lemma offered [DecidableEq α] {L : Count.Laws α} {A : List α → Finset α} {p x : List α} {a : α}
    {y : List α} (path : L.Path A p (x ++ a :: y)) : a ∈ A (p ++ x) := by
  induction x generalizing p with
  | nil => simpa using path.2.1
  | cons b x ih => simpa using ih (p := p ++ [b]) path.2.2

end One

/-! ### One deletion -/

/-- Offers of five letters: one rule, fixed before the offers, writes an infinite sequence whose
prefixes all survive one deletion. -/
theorem five_letters (α : Type) :
    ∃ rule : List α → Finset α → Option α,
      ∀ choices : List α → Finset α, (∀ u, 5 ≤ (choices u).card) →
        ∃ f : ℕ → α, ∀ n,
          f n ∈ choices (pre f n) ∧ rule (pre f n) (choices (pre f n)) = some (f n) ∧
          Survives 1 (pre f n) := by
  classical
  obtain ⟨rule, h⟩ := Seven.online (α := α)
  refine ⟨rule, fun choices size => ?_⟩
  obtain ⟨p, p0, hp⟩ := h choices size
  choose safe f mem out next using hp
  have e (n : ℕ) : pre f n = p n := by
    induction n with
    | zero => rw [p0]; rfl
    | succ n ih => rw [next, ← ih]; simp [pre, List.range_succ]
  refine ⟨f, fun n => ?_⟩
  rw [e]
  exact ⟨mem n, out n, one (safe n)⟩

/-- Offers of five letters leave at least `2^n` words of length `n` that survive one deletion. -/
theorem five_letters_count (α : Type) (choices : List α → Finset α)
    (size : ∀ u, 5 ≤ (choices u).card) (n : ℕ) :
    2^n ≤ Set.ncard {w ∈ paths choices n | Survives 1 w} := by
  classical
  obtain ⟨S, card, good⟩ := Seven.count choices size n
  refine card.trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ?_
  · intro w hw
    obtain ⟨len, path, ok⟩ := good w hw
    refine ⟨⟨len, ?_⟩, one ok⟩
    rintro u a v rfl
    simpa using offered path
  · rw [paths_eq]
    exact (Finset.finite_toSet _).subset fun _ h => h.1

/-! ### Many deletions -/

/-- For every `k` one rule, fixed before the offers, keeps at least `t` letters of every offer of
`k+t+13` letters. All words written with the kept letters survive `k` deletions, and there are at
least `(t+12-303/800)^n` of length `n`. -/
theorem many_deletions (α : Type) (k : ℕ) :
    ∃ keep : List α → Finset α → Finset α,
      ∀ t : ℕ, 1 ≤ t → ∀ choices : List α → Finset α, (∀ u, k+t+13 ≤ (choices u).card) →
        ∀ n : ℕ,
          ((t:ℚ)+12-303/800)^n ≤ Set.ncard (paths (fun u => keep u (choices u)) n) ∧
          ∀ w ∈ paths (fun u => keep u (choices u)) n,
            Survives k w ∧ keep w (choices w) ⊆ choices w ∧ t ≤ (keep w (choices w)).card := by
  obtain ⟨keep, h⟩ := First.online13 α k
  refine ⟨keep, fun t ht choices size n => ?_⟩
  obtain ⟨count, good⟩ := h t ht choices size n
  rw [paths_eq, Set.ncard_coe_finset]
  refine ⟨count, fun w hw => ?_⟩
  obtain ⟨len, safe, open_⟩ := good w hw
  refine ⟨?_, open_ t ht (choices w) (size w)⟩
  intro v sub short
  exact safe w.length v (by simpa using sub) (by simpa using short)

/-- `k+2` letters are not enough, even if the same letters are offered each time: no word of
length `k+4` survives. -/
theorem few_letters (α : Type) (k : ℕ) (S : Finset α) (small : S.card ≤ k+2) (w : List α)
    (mem : ∀ a ∈ w, a ∈ S) (long : k+4 ≤ w.length) : ¬ Survives k w := by
  rw [survives_iff, not_not]
  exact Bounds.few_letters S small mem long

/-! ### Distance between equal blocks -/

/-- If equal blocks of length `m` start at distance greater than `(⌊3k/2⌋+1) m`, for every `m`,
then the word survives `k` deletions. -/
theorem apart (α : Type) (k : ℕ) (w : List α) (h : Apart (3*k/2+1) w) : Survives k w := by
  rw [survives_iff]
  refine Bounds.transfer fun i j m ij m0 l e => ?_
  have := h i j m ij m0 l e
  rw [Nat.mul_comm] at this
  omega

/-- For every `k` it is not enough to ask for distance at least `(⌊3k/2⌋+1) m`. -/
theorem apart_sharp (k : ℕ) : ∃ w : List ℕ, ¬ Survives k w ∧
    ∀ i j m : ℕ, i < j → 0 < m → j + m ≤ w.length →
      (∀ n < m, w[i+n]? = w[j+n]?) → (3*k/2+1) * m ≤ j - i := by
  obtain ⟨bad, far⟩ := Bounds.sharp k
  refine ⟨_, by rwa [survives_iff, not_not], fun i j m ij m0 l e => ?_⟩
  have := far i j m ij m0 l e
  rw [Nat.mul_comm] at this
  omega

/-- Offers of `⌊3k/2⌋+5` letters: one rule, fixed before the offers, writes an infinite sequence
whose prefixes all survive `k` deletions. -/
theorem few_deletions (α : Type) (k : ℕ) :
    ∃ rule : List α → Finset α → Option α,
      ∀ choices : List α → Finset α, (∀ u, 3*k/2+5 ≤ (choices u).card) →
        ∃ f : ℕ → α, ∀ n,
          f n ∈ choices (pre f n) ∧ rule (pre f n) (choices (pre f n)) = some (f n) ∧
          Survives k (pre f n) := by
  obtain ⟨rule, h⟩ := Online.uniform α (3*k/2+3) (by omega)
  refine ⟨rule, fun choices size => ?_⟩
  obtain ⟨f, step, _, gap⟩ := h choices size
  refine ⟨f, fun n => ⟨(step n).1, (step n).2, apart α k _ ?_⟩⟩
  intro i j m ij m0 l e
  have len : (pre f n).length = n := by simp [pre]
  rw [len] at l
  have get (p : ℕ) (hp : p < n) : (pre f n)[p]? = some (f p) := by simp [pre, hp]
  have g := gap i j m ij m0 (by
    intro a ha
    have := e a ha
    rwa [get _ (by omega), get _ (by omega), Option.some.injEq] at this)
  rw [show 3*k/2+3-2 = 3*k/2+1 by omega] at g
  omega

end CheckDeletions

#print axioms CheckDeletions.five_letters
#print axioms CheckDeletions.five_letters_count
#print axioms CheckDeletions.many_deletions
#print axioms CheckDeletions.few_letters
#print axioms CheckDeletions.apart
#print axioms CheckDeletions.apart_sharp
#print axioms CheckDeletions.few_deletions
