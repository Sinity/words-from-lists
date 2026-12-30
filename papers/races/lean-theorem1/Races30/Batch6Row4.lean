import Races30.Batch6Row3
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b640 : batch (m := 4) 4 0 = true := by decide +kernel
lemma b641 : batch (m := 4) 4 1 = true := by decide +kernel
lemma b642 : batch (m := 4) 4 2 = true := by decide +kernel
lemma b643 : batch (m := 4) 4 3 = true := by decide +kernel
lemma b644 : batch (m := 4) 4 4 = true := by decide +kernel
end Races.Cert
