import Races30.Stop4_0321
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a1023 : Pattern 4 := (prependPerm (n := 3) 1 (prependPerm (n := 2) 0 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a1023 : Wins (d := 3) a1023 := by
  intro μ _ _
  apply sufficient a1023 μ (by decide) 5
  decide +kernel
end Races.Stopping
