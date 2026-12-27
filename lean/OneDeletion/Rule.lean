module

public import OneDeletion.Strategy
public import OneDeletion.Accepted

@[expose] public section

/-!
# Five letters survive one deletion

`online` gives one rule for all offers of five letters, `count` at least `2^n` words of length `n`.
-/

namespace Seven
open Steady
variable {α : Type*} [DecidableEq α]

theorem online :
    ∃ f : List α → Finset α → Option α,
    ∀ A : List α → Finset α, (∀ p, 5 ≤ (A p).card) →
    ∃ p : ℕ → List α, p 0 = [] ∧ ∀ n,
      (∀ h, 0 < h → ¬ Bad (p n) h) ∧
      ∃ a ∈ A (p n), f (p n) (A (p n)) = some a ∧ p (n+1) = p n ++ [a] :=
  Steady.Integrated.online checked

theorem count (A : List α → Finset α) (size : ∀ p, 5 ≤ (A p).card) (n : ℕ) :
    ∃ S : Finset (List α), 2^n ≤ S.card ∧
      ∀ u ∈ S, u.length = n ∧ (Join.assemble checked (LastReplay.last checked)).Path A [] u ∧
        ∀ h, 0 < h → ¬ Bad u h :=
  Steady.Integrated.count checked A size n

end Seven
