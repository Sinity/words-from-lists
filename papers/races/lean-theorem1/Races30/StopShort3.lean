import Races30.StopCover
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

private def a012 : Pattern 3 := (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
private lemma win_a012 : Wins (d := 2) a012 := by
  intro μ _ _
  apply sufficient a012 μ (by decide) 3
  decide +kernel

private def a021 : Pattern 3 := (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
private lemma win_a021 : Wins (d := 2) a021 := by
  intro μ _ _
  apply sufficient a021 μ (by decide) 7
  decide +kernel

private def a102 : Pattern 3 := (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0)))))
private lemma win_a102 : Wins (d := 2) a102 := by
  intro μ _ _
  apply sufficient a102 μ (by decide) 6
  decide +kernel

theorem short3 (a : Pattern 3) : Wins (d := 2) a := by
  apply by_cover [a012,a021,a102] _ _ a
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact win_a012
    · exact win_a021
    · exact win_a102
#print axioms short3
end Races.Stopping
