import Races30.StopShift

namespace Races.Stopping
open Finset
variable {d m n : ℕ}

/-- Two targets cannot occupy all gaps among three distinct possible
positions of a new first observation. -/
lemma incompatible (v : Pattern (d+1)) (s : Prefix d) (i : Fin d) {u w : ℕ}
    (hu : u ≤ s i) (hw : s i < w) (a : fits v s u) (b : fits v s w) : False := by
  simp only [fits,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at a b
  have e := (a 0 i.succ).trans (b 0 i.succ).symm
  simp only [window,Fin.cons_zero,Fin.cons_succ,bump,if_neg (not_lt.mpr hu),if_pos hw] at e
  omega

lemma available (a b : Pattern (d+1)) (s : Prefix d) (i j : Fin d)
    (lt : s i < s j) (bound : s j < n) :
    ∃ u : Fin (n+1), (fits a s u.val || fits b s u.val) = false := by
  by_contra h
  have covered (x : ℕ) (hx : x ≤ n) : fits a s x = true ∨ fits b s x = true := by
    have t : (fits a s x || fits b s x) = true := by
      cases e : (fits a s x || fits b s x) with
      | false => exact (h ⟨⟨x,by omega⟩,e⟩).elim
      | true => rfl
    simpa only [Bool.or_eq_true] using t
  have bad (v : Pattern (d+1)) :
      ¬ (fits v s 0 = true ∧ fits v s (s j) = true) ∧
      ¬ (fits v s 0 = true ∧ fits v s n = true) ∧
      ¬ (fits v s (s j) = true ∧ fits v s n = true) :=
    ⟨fun g => incompatible v s i (Nat.zero_le _) lt g.1 g.2,
     fun g => incompatible v s j (Nat.zero_le _) bound g.1 g.2,
     fun g => incompatible v s j le_rfl bound g.1 g.2⟩
  have x := bad a
  have y := bad b
  have z := covered 0 (Nat.zero_le _)
  have w := covered (s j) bound.le
  have u := covered n le_rfl
  rcases z with z|z <;> rcases w with w|w
  · exact x.1 ⟨z,w⟩
  · exact u.elim (fun t => x.2.1 ⟨z,t⟩) (fun t => y.2.2 ⟨w,t⟩)
  · exact u.elim (fun t => x.2.2 ⟨w,t⟩) (fun t => y.2.1 ⟨z,t⟩)
  · exact y.1 ⟨z,w⟩

def Positive (d m : ℕ) (f : Prefix d → ℤ) :=
  ∀ π : Pattern (d+1+m), 0 < f (key (d := d) (m := m) π)

variable (a b : Pattern (d+1))

lemma preserve (hd : 2 ≤ d) {f : Prefix d → ℤ} (pos : Positive d (m+1) f) :
    Positive d m (pull a b (d+1+m) f) := by
  intro π
  let s := key (d := d) (m := m) π
  have bound (i : Fin d) : s i < d+1+m := (π ⟨i.val,by omega⟩).isLt
  have ne : s ⟨0,by omega⟩ ≠ s ⟨1,by omega⟩ := by
    intro e
    have g := π.injective (Fin.ext (show (π ⟨0,by omega⟩).val = (π ⟨1,by omega⟩).val from e))
    exact Nat.zero_ne_one (congrArg Fin.val g)
  obtain ⟨u,hu⟩ : ∃ u : Fin (d+1+m+1), (fits a s u.val || fits b s u.val) = false := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact available a b s _ _ h (bound _)
    · exact available a b s _ _ h (bound _)
  have p (v : Fin (d+1+m+1)) : 0 < f (nextKey s v.val) := by
    have g := pos (prependPerm v π)
    rw [key_next] at g
    exact g
  unfold pull
  apply sum_pos'
  · intro v _
    split
    · exact le_rfl
    · exact (p v).le
  · refine ⟨u,mem_univ _,?_⟩
    change 0 < if fits a s u.val || fits b s u.val then 0 else f (nextKey s u.val)
    rw [hu]
    exact p u

theorem persistent (hd : 2 ≤ d) {m : ℕ}
    (h : ∀ f, Positive d m f → 0 < diff a b m f) (n : ℕ) (hn : m ≤ n) :
    ∀ f, Positive d n f → 0 < diff a b n f := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro f hf
    rw [transfer]
    exact ih _ (preserve a b hd hf)

#print axioms persistent
end Races.Stopping
