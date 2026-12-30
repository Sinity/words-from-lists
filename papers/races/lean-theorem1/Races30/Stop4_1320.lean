import Races30.Stop4_1302
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a1320 : Pattern 4 := (prependPerm (n := 3) 1 (prependPerm (n := 2) 2 (prependPerm (n := 1) 1 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a1320 : Wins (d := 3) a1320 := by
  intro μ _ _
  apply sufficient a1320 μ (by decide) 5
  decide +kernel
end Races.Stopping
