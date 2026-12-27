module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 21
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok219 : accepted 7 t b219 = true := by decide +kernel
theorem ok218 : accepted 7 t b218 = true := by decide +kernel
theorem ok217 : accepted 7 t b217 = true := by decide +kernel
theorem ok216 : accepted 7 t b216 = true := by decide +kernel
theorem ok215 : accepted 7 t b215 = true := by decide +kernel
theorem ok214 : accepted 7 t b214 = true := by decide +kernel
theorem ok213 : accepted 7 t b213 = true := by decide +kernel
theorem ok212 : accepted 7 t b212 = true := by decide +kernel
theorem ok211 : accepted 7 t b211 = true := by decide +kernel
theorem ok210 : accepted 7 t b210 = true := by decide +kernel
def group21 := [b210,b211,b212,b213,b214,b215,b216,b217,b218,b219]
theorem batch21 : group21.all (accepted 7 t) = true :=
  cons ok210 (cons ok211 (cons ok212 (cons ok213 (cons ok214 (cons ok215 (cons ok216 (cons ok217 (cons ok218 (cons ok219 (rfl))))))))))
end Seven
