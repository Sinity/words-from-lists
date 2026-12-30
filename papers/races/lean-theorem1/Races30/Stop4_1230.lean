import Races30.Stop4_1203
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a1230 : Pattern 4 := (prependPerm (n := 3) 1 (prependPerm (n := 2) 1 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a1230 : Wins (d := 3) a1230 := by
  intro μ _ _
  apply sufficient a1230 μ (by decide) 7
  decide +kernel
end Races.Stopping
