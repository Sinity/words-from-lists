module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 14
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok149 : accepted 7 t b149 = true := by decide +kernel
theorem ok148 : accepted 7 t b148 = true := by decide +kernel
theorem ok147 : accepted 7 t b147 = true := by decide +kernel
theorem ok146 : accepted 7 t b146 = true := by decide +kernel
theorem ok145 : accepted 7 t b145 = true := by decide +kernel
theorem ok143 : accepted 7 t b143 = true := by decide +kernel
theorem ok142 : accepted 7 t b142 = true := by decide +kernel
theorem ok141 : accepted 7 t b141 = true := by decide +kernel
theorem ok140 : accepted 7 t b140 = true := by decide +kernel
def group14 := [b140,b141,b142,b143,b144,b145,b146,b147,b148,b149]
theorem batch14 : group14.all (accepted 7 t) = true :=
  cons ok140 (cons ok141 (cons ok142 (cons ok143 (cons ok144 (cons ok145 (cons ok146 (cons ok147 (cons ok148 (cons ok149 (rfl))))))))))
end Seven
