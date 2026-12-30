import Races30.Batch5Row2
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b530 : batch (m := 3) 3 0 = true := by decide +kernel
lemma b531 : batch (m := 3) 3 1 = true := by decide +kernel
lemma b532 : batch (m := 3) 3 2 = true := by decide +kernel
lemma b533 : batch (m := 3) 3 3 = true := by decide +kernel
end Races.Cert
