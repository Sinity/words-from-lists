import SquareFree
import Wordsbridge.RootedAdaptive
import Wordsbridge.RootedGain

/-!
# The conclusions of the short-window theorems without imported ternary estimates

The window 8, 9 and 10 arguments assume 116 rows of ternary counts and long bounds and conclude
`adaptive` and `rooted` below. Both hold unconditionally by the certificate of
`SquareFreeLists.Actual`. `rooted_gain` and `rooted_ratio` add a gain that the root edge leaves over.
No statement here certifies the shorter mixed windows themselves.
-/

namespace SquareFreeLists.WindowConclusions
open Finset Reversal Pure
open OMA.S_square_free_words_from_three_letter_lists
open scoped Classical
variable {α : Type} (choices : List α → Finset α)

/-- Offers may depend on the whole prefix. -/
theorem adaptive (n : ℕ) (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    ternaryCount n ≤ Adaptive.countFrom choices [] n :=
  SquareFreeLists.adaptive n choices h

theorem continuations_const (A : Finset α) (u : List α) (n : ℕ) :
    Adaptive.continuations (fun _ => A) u n = words (List.replicate n A) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Adaptive.continuations,ih]
    rfl

/-- Constant offers attain the bound. -/
theorem adaptive_attained (n : ℕ) :
    Adaptive.countFrom (fun _ => (univ : Finset (Fin 3))) [] n = ternaryCount n := by
  rw [← ternary_eq_ternaryCount,Adaptive.countFrom,continuations_const]
  simp [ternary,count]

variable {t : List α} {e : α → Letter} {d : α}

/-- The hypothesis on the offers concerns only the subtree below the fresh letter. -/
def Offers (choices : List α → Finset α) (root : List α) (n : ℕ) : Prop :=
  ∀ u, root <+: u → u.length < root.length + n → (choices u).card = 3

private theorem palette (he : Label t e) (hall : ∀ i : Letter, i ∈ t.map e) :
    t.toFinset.card = 3 := by
  have img : t.toFinset.image e = univ := by
    ext i
    simp only [mem_image, List.mem_toFinset, mem_univ, iff_true]
    exact List.mem_map.mp (hall i)
  rw [← card_image_of_injOn he.injOn,img]
  simp

private theorem old (he : Label t e) {z : α} (hz : z ∈ t) (n : ℕ) :
    value (t ++ [z]) n = F (t.map e ++ [e z]) n ∧ (t ++ [z]).toFinset.card ≤ 3 := by
  have hs : t ++ [z] ⊆ t := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact h
    simpa [List.mem_singleton.mp h] using hz
  have hl := he.restrict hs
  exact ⟨by rw [value_eq hl.small hl,List.map_append,List.map_singleton],hl.small⟩

/-- After a prefix on exactly three letters, an absent fourth letter followed by adaptive offers
does at least as well as any old letter followed by the ternary alphabet. -/
theorem rooted (he : Label t e) (hall : ∀ i : Letter, i ∈ t.map e) (hd : d ∉ t)
    (c : Letter) (n : ℕ) (hc : Offers choices (t ++ [d]) n) :
    F (t.map e ++ [c]) n ≤ Adaptive.countFrom choices (t ++ [d]) n := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hall c)
  rw [← (old he hz n).1]
  exact RootedAdaptive.comparison choices (Actual.certificate α)
    (Actual.ready QueryBatch.all10 α) t (palette he hall) d hd z hz n hc

/-- For prefixes of length at least fourteen the unspent crossing fee is a gain. `Q18.reference.W`
is a positive sequence with ratios between 1.30105 and 1.302861. -/
theorem rooted_gain (he : Label t e) (hall : ∀ i : Letter, i ∈ t.map e) (hd : d ∉ t)
    (hl : 14 ≤ t.length) (c : Letter) {n : ℕ} (hn : 3 ≤ n)
    (hc : Offers choices (t ++ [d]) n) (hpos : 0 < F (t.map e ++ [c]) n) :
    F (t.map e ++ [c]) n + rate13 n * Q18.reference.W n ≤
      Adaptive.countFrom choices (t ++ [d]) n := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hall c)
  rw [← (old he hz n).1] at hpos ⊢
  have h := RootedAdaptive.comparison_gain choices (Actual.certificate α)
    (Actual.ready QueryBatch.all10 α) t (palette he hall) d hd z hz n hc hpos
  rwa [RootedAdaptive.budget_eq _ (palette he hall) hd hl hn] at h

/-- The gain is at least `3/28` of every old continuation count. -/
theorem rooted_ratio (he : Label t e) (hall : ∀ i : Letter, i ∈ t.map e) (hd : d ∉ t)
    (hl : 14 ≤ t.length) (c : Letter) {n : ℕ} (hn : n = 3 ∨ 6 ≤ n)
    (hc : Offers choices (t ++ [d]) n) :
    31 * F (t.map e ++ [c]) n ≤ 28 * (Adaptive.countFrom choices (t ++ [d]) n : ℝ) := by
  rcases (F_nonneg (t.map e ++ [c]) n).eq_or_lt with h | h
  · rw [← h]
    simp
  have hg := rooted_gain choices he hall hd hl c (by omega) hc h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hall c)
  have hw := RootedAdaptive.long_word Q18.reference_sound rfl rfl Q18.reference_prefix
    (old he hz n).2 (by simp; omega) n hn
  rw [(old he hz n).1] at hw
  linarith

/-- The gain is at least `1/61` of the total number of ternary words of length `n`, whenever the
old letter has a continuation. -/
theorem rooted_total (he : Label t e) (hall : ∀ i : Letter, i ∈ t.map e) (hd : d ∉ t)
    (hl : 14 ≤ t.length) (c : Letter) {n : ℕ} (hn : n = 3 ∨ 6 ≤ n)
    (hc : Offers choices (t ++ [d]) n) (hpos : 0 < F (t.map e ++ [c]) n) :
    61 * F (t.map e ++ [c]) n + ternaryCount n ≤
      61 * (Adaptive.countFrom choices (t ++ [d]) n : ℝ) := by
  have hg := rooted_gain choices he hall hd hl c (by omega) hc hpos
  have ht := RootedAdaptive.total Q18.reference_sound rfl rfl Q18.reference_prefix
    Q18.reference_attested.down n hn
  rw [F_empty,ternary_eq_ternaryCount] at ht
  linarith

end SquareFreeLists.WindowConclusions

#print axioms SquareFreeLists.WindowConclusions.adaptive
#print axioms SquareFreeLists.WindowConclusions.adaptive_attained
#print axioms SquareFreeLists.WindowConclusions.rooted
#print axioms SquareFreeLists.WindowConclusions.rooted_gain
#print axioms SquareFreeLists.WindowConclusions.rooted_ratio
#print axioms SquareFreeLists.WindowConclusions.rooted_total
