import Std
namespace Penney
/-- n is the distance from scan start to the prescribed terminal hit.
    Actual pattern length is m+1. A jump past the target rejects it. -/
def accepts (m : Nat) (hit : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if hit (n+1) then
      if m ≤ n then accepts m hit (n-m) else false
    else accepts m hit n

variable {m n t : Nat} {hit : Nat → Bool}

theorem rejected (no : accepts m hit n = false) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ i ≤ n ∧ hit i = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [accepts] at no
    | succ n =>
      rw [accepts] at no
      split at no
      · rename_i h
        split at no
        · obtain ⟨i,a,b,c,d⟩ := ih (n-m) (by omega) no
          exact ⟨i,a,b,by omega,d⟩
        · exact ⟨n+1,by omega,by omega,by omega,h⟩
      · obtain ⟨i,a,b,c,d⟩ := ih n (by omega) no
        exact ⟨i,a,b,by omega,d⟩

theorem blocked (yes : accepts m hit n = true) (i : Nat)
    (ip : 1 ≤ i) (im : i ≤ m) (seen : i ≤ n) (hi : hit i = true) :
    ∃ j, m+1 ≤ j ∧ j ≤ m+i ∧ j ≤ n ∧ hit j = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [accepts] at yes
      split at yes
      · rename_i h
        split at yes
        · by_cases s : i ≤ n-m
          · obtain ⟨j,a,b,c,d⟩ := ih (n-m) (by omega) yes s
            exact ⟨j,a,b,by omega,d⟩
          · exact ⟨n+1,by omega,by omega,by omega,h⟩
        · contradiction
      · have ne : i ≠ n+1 := by intro e; subst i; contradiction
        obtain ⟨j,a,b,c,d⟩ := ih n (by omega) yes (by omega)
        exact ⟨j,a,b,by omega,d⟩

def near (hit : Nat → Bool) (t : Nat) := ∃ i, 1 ≤ i ∧ i ≤ t ∧ hit i = true
def direct (hit : Nat → Bool) (i : Nat) :=
  1 ≤ i ∧ hit i = true ∧ ∀ j, 1 ≤ j → j < i → hit j = false

theorem partition : near hit t ↔ ∃ i, i ≤ t ∧ direct hit i := by
  constructor
  · induction t with
    | zero => rintro ⟨i,a,b,_⟩; omega
    | succ t ih =>
      rintro ⟨i,a,b,c⟩
      by_cases h : near hit t
      · obtain ⟨j,u,v⟩ := ih h
        exact ⟨j,by omega,v⟩
      refine ⟨i,b,a,c,?_⟩
      intro j p q
      cases hj : hit j with
      | false => rfl
      | true => exact False.elim (h ⟨j,p,by omega,hj⟩)
  · rintro ⟨i,b,a,c,_⟩; exact ⟨i,a,b,c⟩

theorem uniqueDirect {i j : Nat} (a : direct hit i) (b : direct hit j) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := b.2.2 i a.1 h; simp [a.2.1] at this
  · exact h
  · have := a.2.2 j b.1 h; simp [b.2.1] at this

/-- Permanence for arbitrary older observations, using only the recurrence. -/
theorem permanent {v : Bool} (run : ∀ i, t ≤ i → i ≤ t+m → accepts m hit i = v)
    (a : t ≤ n) : accepts m hit n = v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n ≤ t+m
    · exact run n a b
    cases n with
    | zero => omega
    | succ n =>
      rw [accepts, ite_eq_left (show m ≤ n by omega)]
      split
      · exact ih (n-m) (by omega) (by omega)
      · exact ih n (by omega) (by omega)
#print axioms rejected
#print axioms blocked
#print axioms partition
#print axioms uniqueDirect
#print axioms permanent
end Penney

namespace Penney
open Classical in
noncomputable def count (f : (Nat → Bool) → Prop) (xs : List (Nat → Bool)) :=
  (xs.filter (fun h => decide (f h))).length

/-- Finite version of both sides of (1). far is the union event,
    before applying the disjoint-window probability estimate. -/
theorem sandwich {t m n : Nat} (tm : t ≤ m) (mn : m ≤ n) (xs : List (Nat → Bool)) :
    let a := count (fun h => accepts m h n = true) xs
    xs.length ≤ a + count (fun h => near h m) xs ∧
    a + count (fun h => near h t) xs ≤ xs.length +
      count (fun h => ∃ j, m+1 ≤ j ∧ j ≤ m+t ∧ h j = true) xs := by
  classical
  induction xs with
  | nil => simp [count]
  | cons h xs ih =>
    have lo : accepts m h n = true ∨ near h m := by
      cases e : accepts m h n with
      | true => exact .inl rfl
      | false =>
        obtain ⟨i,a,b,_,d⟩ := rejected e
        exact .inr ⟨i,a,b,d⟩
    have hi : accepts m h n = true → near h t →
        ∃ j, m+1 ≤ j ∧ j ≤ m+t ∧ h j = true := by
      rintro e ⟨i,a,b,c⟩
      obtain ⟨j,p,q,_,d⟩ := blocked e i a (by omega) (by omega) c
      exact ⟨j,p,by omega,d⟩
    simp only [count, List.filter_cons, decide_eq_true_eq, List.length_cons] at *
    constructor <;> (repeat' split) <;> (try simp only [List.length_cons]) <;> grind
#print axioms sandwich
end Penney
