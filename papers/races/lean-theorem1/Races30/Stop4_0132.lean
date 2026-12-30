import Races30.StopPilot4
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a0132 : Pattern 4 := (prependPerm (n := 3) 0 (prependPerm (n := 2) 0 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a0132 : Wins (d := 3) a0132 := by
  intro μ _ _
  apply sufficient a0132 μ (by decide) 5
  decide +kernel
end Races.Stopping
