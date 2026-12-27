module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 11
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok119 : accepted 7 t b119 = true := by decide +kernel
theorem ok118 : accepted 7 t b118 = true := by decide +kernel
theorem ok117 : accepted 7 t b117 = true := by decide +kernel
theorem ok116 : accepted 7 t b116 = true := by decide +kernel
theorem ok115 : accepted 7 t b115 = true := by decide +kernel
theorem ok114 : accepted 7 t b114 = true := by decide +kernel
theorem ok113 : accepted 7 t b113 = true := by decide +kernel
theorem ok112 : accepted 7 t b112 = true := by decide +kernel
theorem ok111 : accepted 7 t b111 = true := by decide +kernel
theorem ok110 : accepted 7 t b110 = true := by decide +kernel
def group11 := [b110,b111,b112,b113,b114,b115,b116,b117,b118,b119]
theorem batch11 : group11.all (accepted 7 t) = true :=
  cons ok110 (cons ok111 (cons ok112 (cons ok113 (cons ok114 (cons ok115 (cons ok116 (cons ok117 (cons ok118 (cons ok119 (rfl))))))))))
end Seven
