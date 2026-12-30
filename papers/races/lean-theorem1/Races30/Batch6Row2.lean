import Races30.Batch6Row1
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b620 : batch (m := 4) 2 0 = true := by decide +kernel
lemma b621 : batch (m := 4) 2 1 = true := by decide +kernel
lemma b622 : batch (m := 4) 2 2 = true := by decide +kernel
lemma b623 : batch (m := 4) 2 3 = true := by decide +kernel
lemma b624 : batch (m := 4) 2 4 = true := by decide +kernel
end Races.Cert
