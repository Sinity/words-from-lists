import Races30.Batch5Row3
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b540 : batch (m := 3) 4 0 = true := by decide +kernel
lemma b541 : batch (m := 3) 4 1 = true := by decide +kernel
lemma b542 : batch (m := 3) 4 2 = true := by decide +kernel
lemma b543 : batch (m := 3) 4 3 = true := by decide +kernel
lemma batches5 (p : Fin 5) (q : Fin 4) : batch p q = true := by
  fin_cases p <;> fin_cases q
  · exact b500
  · exact b501
  · exact b502
  · exact b503
  · exact b510
  · exact b511
  · exact b512
  · exact b513
  · exact b520
  · exact b521
  · exact b522
  · exact b523
  · exact b530
  · exact b531
  · exact b532
  · exact b533
  · exact b540
  · exact b541
  · exact b542
  · exact b543
#print axioms batches5
end Races.Cert
