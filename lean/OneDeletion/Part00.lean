module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 00
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok9 : accepted 7 t b9 = true := by decide +kernel
theorem ok8 : accepted 7 t b8 = true := by decide +kernel
theorem ok7 : accepted 7 t b7 = true := by decide +kernel
theorem ok6 : accepted 7 t b6 = true := by decide +kernel
theorem ok5 : accepted 7 t b5 = true := by decide +kernel
theorem ok4 : accepted 7 t b4 = true := by decide +kernel
theorem ok3 : accepted 7 t b3 = true := by decide +kernel
theorem ok2 : accepted 7 t b2 = true := by decide +kernel
theorem ok1 : accepted 7 t b1 = true := by decide +kernel
def group0 := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
theorem batch0 : group0.all (accepted 7 t) = true :=
  cons ok0 (cons ok1 (cons ok2 (cons ok3 (cons ok4 (cons ok5 (cons ok6 (cons ok7 (cons ok8 (cons ok9 (rfl))))))))))
end Seven
