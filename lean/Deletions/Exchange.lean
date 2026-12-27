module

public import Deletions.Words
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Choosing the second row as early as possible

Among all pairs of rows of a given length take one with the least sum of positions in the second
row. `exclude`: then a letter strictly between two consecutive places of the second row does not
occur at certain places of the first row.
-/
namespace Exchange
open Finset
variable {α : Type*} {w : List α} {k r i : ℕ} {a b : ℕ → ℕ}

-- The same six conditions as in `Witness.Hit`.
def hit (w : List α) (k r : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ j < r, a j < a (j+1)) ∧ (∀ j < r, b j < b (j+1)) ∧
  a r < b 0 ∧ b r < w.length ∧ (∀ j ≤ r, w[a j]? = w[b j]?) ∧
  b r + 1 ≤ a 0 + 2*(r+1) + k

def cost (r : ℕ) (b : ℕ → ℕ) := ∑ j ∈ range (r+1), b j

def minimal (w : List α) (k r : ℕ) (a b : ℕ → ℕ) : Prop :=
  hit w k r a b ∧ ∀ c d, hit w k r c d → cost r b ≤ cost r d

theorem select (h : hit w k r a b) : ∃ c d, minimal w k r c d := by
  classical
  have ex : ∃ n, ∃ c d, hit w k r c d ∧ cost r d = n := ⟨_, a,b,h,rfl⟩
  obtain ⟨c,d,t,e⟩ := Nat.find_spec ex
  exact ⟨c,d,t,fun u v hv => e ▸ Nat.find_min' ex ⟨u,v,hv,rfl⟩⟩

def replaceAt (a : ℕ → ℕ) (j p : ℕ) (s : ℕ) := if s = j then p else a s

lemma increasing (h : ∀ j < r, a j < a (j+1)) {p : ℕ}
    (lo : a i < p) (hi : i+1 < r → p < a (i+2)) :
    ∀ j < r, replaceAt a (i+1) p j < replaceAt a (i+1) p (j+1) := by
  intro j hj
  unfold replaceAt
  by_cases e : j = i
  · subst j
    simpa using lo
  by_cases e' : j = i+1
  · subst j
    simpa using hi hj
  simpa [e,e'] using h j hj

-- p can be anywhere before the next-next source, even after a(i+1).
theorem exclude (h : minimal w k r a b) (hi : i < r) {p q : ℕ}
    (pl : a i < p) (pu : i+1 < r → p < a (i+2))
    (endp : i+1 = r → p ≤ a r)
    (ql : b i < q) (qu : q < b (i+1)) : w[p]? ≠ w[q]? := by
  rintro eq
  obtain ⟨⟨ha,hb,seam,stop,same,span⟩,best⟩ := h
  let c := replaceAt a (i+1) p
  let d := replaceAt b (i+1) q
  have cr : c r ≤ a r := by
    unfold c replaceAt
    split
    · exact endp (by omega)
    · exact le_rfl
  have dr : d r ≤ b r := by
    unfold d replaceAt
    split
    · subst r
      exact qu.le
    · exact le_rfl
  have h' : hit w k r c d := by
    refine ⟨increasing ha pl pu, increasing hb ql (fun u => qu.trans (hb _ u)),
      ?_, dr.trans_lt stop, ?_, ?_⟩
    · simpa [d,replaceAt] using cr.trans_lt seam
    · intro j hj
      by_cases e : j = i+1
      · simpa [c,d,replaceAt,e] using eq
      · simpa [c,d,replaceAt,e] using same j hj
    · have zero : c 0 = a 0 := by simp [c,replaceAt]
      omega
  have cheaper : cost r d < cost r b := by
    apply sum_lt_sum
    · intro j _
      unfold d replaceAt
      split
      · subst j
        exact qu.le
      · exact le_rfl
    · exact ⟨i+1,mem_range.mpr (by omega),by simpa [d,replaceAt] using qu⟩
  exact (best c d h').not_gt cheaper

end Exchange
