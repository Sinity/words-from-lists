import Races30.StopFinite
import Races30.StopCases

namespace Races.Stopping
open MeasureTheory
variable {d : ℕ}

def nameOf (a : Pattern (d+1)) := List.ofFn fun i => (a i).val

lemma name_injective : Function.Injective (nameOf (d := d)) := by
  intro a b h
  have e : (fun i => (a i).val) = (fun i => (b i).val) := List.ofFn_injective h
  exact Equiv.ext fun i => Fin.ext (congrFun e i)

def covers (l : List (Pattern (d+1))) : Bool :=
  (allPerms (d+1)).all fun a => l.any fun b =>
    nameOf a == nameOf b || nameOf a == nameOf (co b)

def Wins (b : Pattern (d+1)) : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν], Advantage ν b

lemma by_cover (l : List (Pattern (d+1))) (h : covers l = true)
    (w : ∀ b ∈ l, Wins b) (a : Pattern (d+1)) : Wins a := by
  obtain ⟨b,hb,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a (mem_allPerms a))
  simp only [Bool.or_eq_true] at e
  rcases e with e|e
  · rw [name_injective (eq_of_beq e)]
    exact w b hb
  · rw [name_injective (eq_of_beq e)]
    intro ν _ _
    exact complement b ν (w b hb)

lemma complete (three : ∀ a : Pattern 3, Wins (d := 2) a)
    (four : ∀ a : Pattern 4, Wins (d := 3) a)
    (hd : 2 ≤ d) (a : Pattern (d+1)) : Wins a := by
  by_cases big : 5 ≤ d+1
  · intro μ _ _
    exact from_five μ big a
  have e : d = 2 ∨ d = 3 := by omega
  rcases e with rfl|rfl
  · exact three a
  · exact four a

#print axioms complete
end Races.Stopping
