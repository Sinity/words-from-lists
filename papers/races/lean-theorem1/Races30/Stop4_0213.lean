import Races30.Stop4_0132
namespace Races.Stopping
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def a0213 : Pattern 4 := (prependPerm (n := 3) 0 (prependPerm (n := 2) 1 (prependPerm (n := 1) 0 (prependPerm (n := 0) 0 (Equiv.refl (Fin 0))))))
lemma win_a0213 : Wins (d := 3) a0213 := by
  intro μ _ _
  apply sufficient a0213 μ (by decide) 5
  decide +kernel
end Races.Stopping
