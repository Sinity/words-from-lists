import Races30.BoundedRows
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b600 : batch (m := 4) 0 0 = true := by decide +kernel
lemma b601 : batch (m := 4) 0 1 = true := by decide +kernel
lemma b602 : batch (m := 4) 0 2 = true := by decide +kernel
lemma b603 : batch (m := 4) 0 3 = true := by decide +kernel
lemma b604 : batch (m := 4) 0 4 = true := by decide +kernel
end Races.Cert
