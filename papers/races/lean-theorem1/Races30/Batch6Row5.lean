import Races30.Batch6Row4
namespace Races.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
lemma b650 : batch (m := 4) 5 0 = true := by decide +kernel
lemma b651 : batch (m := 4) 5 1 = true := by decide +kernel
lemma b652 : batch (m := 4) 5 2 = true := by decide +kernel
lemma b653 : batch (m := 4) 5 3 = true := by decide +kernel
lemma b654 : batch (m := 4) 5 4 = true := by decide +kernel
lemma batches6 (p : Fin 6) (q : Fin 5) : batch p q = true := by
  fin_cases p <;> fin_cases q
  · exact b600
  · exact b601
  · exact b602
  · exact b603
  · exact b604
  · exact b610
  · exact b611
  · exact b612
  · exact b613
  · exact b614
  · exact b620
  · exact b621
  · exact b622
  · exact b623
  · exact b624
  · exact b630
  · exact b631
  · exact b632
  · exact b633
  · exact b634
  · exact b640
  · exact b641
  · exact b642
  · exact b643
  · exact b644
  · exact b650
  · exact b651
  · exact b652
  · exact b653
  · exact b654
#print axioms batches6
end Races.Cert
