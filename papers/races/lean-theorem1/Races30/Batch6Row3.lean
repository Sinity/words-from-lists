import Races30.Batch6Row2
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b630 : batch (m := 4) 3 0 = true := by decide +kernel
lemma b631 : batch (m := 4) 3 1 = true := by decide +kernel
lemma b632 : batch (m := 4) 3 2 = true := by decide +kernel
lemma b633 : batch (m := 4) 3 3 = true := by decide +kernel
lemma b634 : batch (m := 4) 3 4 = true := by decide +kernel
end Races.Cert
