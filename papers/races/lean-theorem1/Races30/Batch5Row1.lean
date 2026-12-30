import Races30.Batch5Row0
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b510 : batch (m := 3) 1 0 = true := by decide +kernel
lemma b511 : batch (m := 3) 1 1 = true := by decide +kernel
lemma b512 : batch (m := 3) 1 2 = true := by decide +kernel
lemma b513 : batch (m := 3) 1 3 = true := by decide +kernel
end Races.Cert
