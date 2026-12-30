import Races30.BoundedRows
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b500 : batch (m := 3) 0 0 = true := by decide +kernel
lemma b501 : batch (m := 3) 0 1 = true := by decide +kernel
lemma b502 : batch (m := 3) 0 2 = true := by decide +kernel
lemma b503 : batch (m := 3) 0 3 = true := by decide +kernel
end Races.Cert
