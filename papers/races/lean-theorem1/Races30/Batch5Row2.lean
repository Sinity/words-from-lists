import Races30.Batch5Row1
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b520 : batch (m := 3) 2 0 = true := by decide +kernel
lemma b521 : batch (m := 3) 2 1 = true := by decide +kernel
lemma b522 : batch (m := 3) 2 2 = true := by decide +kernel
lemma b523 : batch (m := 3) 2 3 = true := by decide +kernel
end Races.Cert
