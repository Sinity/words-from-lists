import Std
namespace SeedStop

-- Rows in manuscript order, true means reversed.
def flags : Fin 3 → List Bool
  | 0 => [false,false,true,false,false,true]
  | 1 => [false,true,false,false,true,false]
  | 2 => [false,true,false,true,false,true]

def weight (a shift : Fin 3) (u : Nat) :=
  ((flags (a + shift)).take u).count true

def stars (xs : List (Fin 3)) (a : Fin 3) (u : Nat) (shift : Fin 3) :=
  ((xs.map (fun x => weight x shift 6)).sum) + weight a shift u

theorem averaging (xs : List (Fin 3)) (a : Fin 3) (u : Fin 6) :
    ∃ d : Fin 3, 7*(6*xs.length+u.val) ≤ 18*stars xs a u.val d + 12 := by
  have full : ∀ x : Fin 3, weight x 0 6 + weight x 1 6 + weight x 2 6 = 7 := by decide
  have part : ∀ x : Fin 3, ∀ i : Fin 6, 7*i.val ≤
      6*(weight x 0 i.val + weight x 1 i.val + weight x 2 i.val) + 12 := by decide
  have sum : 7*(6*xs.length+u.val) ≤
      6*(stars xs a u.val 0 + stars xs a u.val 1 + stars xs a u.val 2) + 12 := by
    induction xs with
    | nil => simpa [stars] using part a u
    | cons x xs ih =>
      have := full x
      simp only [stars,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  apply Classical.byContradiction
  intro no
  have h (d : Fin 3) : ¬ 7*(6*xs.length+u.val) ≤ 18*stars xs a u.val d + 12 :=
    fun e => no ⟨d,e⟩
  have := h 0
  have := h 1
  have := h 2
  omega

-- Mark reversed positions preferentially. The expression t + 2*min ... is
-- the potential under the manuscript's f+3b formula.
theorem density (n : Nat) (hn : 1739 ≤ n) :
    ∃ r t : Nat, 1 ≤ t ∧ t ≤ r-1 ∧ n+t = 98+41*r ∧ 40*t+1738 ≥ n ∧
      ∀ (xs : List (Fin 3)) (a : Fin 3) (u : Fin 6), 6*xs.length+u.val = r-1 →
        ∃ d : Fin 3, 2*n ≤ 45*(t+2*min t (stars xs a u.val d))+3422 := by
  let r := (n-99)/40
  let s := (n-99)%40
  let t := r-1-s
  have eq : n = 99+40*r+s := by unfold r s; omega
  have small : s ≤ 39 := by unfold s; omega
  have ht : t+1+s = r := by unfold t; omega
  refine ⟨r,t,by omega,by omega,by omega,by omega,?_⟩
  intro xs a u len
  obtain ⟨d,h⟩ := averaging xs a u
  exact ⟨d,by omega⟩

#print axioms averaging
#print axioms density
end SeedStop
