module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 20
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok209 : accepted 7 t b209 = true := by decide +kernel
theorem ok208 : accepted 7 t b208 = true := by decide +kernel
theorem ok207 : accepted 7 t b207 = true := by decide +kernel
theorem ok206 : accepted 7 t b206 = true := by decide +kernel
theorem ok205 : accepted 7 t b205 = true := by decide +kernel
theorem ok204 : accepted 7 t b204 = true := by decide +kernel
theorem ok203 : accepted 7 t b203 = true := by decide +kernel
theorem ok202 : accepted 7 t b202 = true := by decide +kernel
theorem ok201 : accepted 7 t b201 = true := by decide +kernel
theorem ok200 : accepted 7 t b200 = true := by decide +kernel
def group20 := [b200,b201,b202,b203,b204,b205,b206,b207,b208,b209]
theorem batch20 : group20.all (accepted 7 t) = true :=
  cons ok200 (cons ok201 (cons ok202 (cons ok203 (cons ok204 (cons ok205 (cons ok206 (cons ok207 (cons ok208 (cons ok209 (rfl))))))))))
end Seven
