import Races30.Stop4_1032
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a1203 : Pattern 4 := (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a1203 : Wins (d := 3) a1203 := by
  intro μ _ _
  apply sufficient a1203 μ (by decide) 6
  decide +kernel
end Races.Stopping
