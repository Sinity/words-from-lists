import Races30.Batch6Row0
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b610 : batch (m := 4) 1 0 = true := by decide +kernel
lemma b611 : batch (m := 4) 1 1 = true := by decide +kernel
lemma b612 : batch (m := 4) 1 2 = true := by decide +kernel
lemma b613 : batch (m := 4) 1 3 = true := by decide +kernel
lemma b614 : batch (m := 4) 1 4 = true := by decide +kernel
end Races.Cert
