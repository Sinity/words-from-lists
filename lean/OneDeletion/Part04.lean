module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 04
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok49 : accepted 7 t b49 = true := by decide +kernel
theorem ok48 : accepted 7 t b48 = true := by decide +kernel
theorem ok47 : accepted 7 t b47 = true := by decide +kernel
theorem ok46 : accepted 7 t b46 = true := by decide +kernel
theorem ok45 : accepted 7 t b45 = true := by decide +kernel
theorem ok44 : accepted 7 t b44 = true := by decide +kernel
theorem ok43 : accepted 7 t b43 = true := by decide +kernel
theorem ok42 : accepted 7 t b42 = true := by decide +kernel
theorem ok41 : accepted 7 t b41 = true := by decide +kernel
theorem ok40 : accepted 7 t b40 = true := by decide +kernel
def group4 := [b40,b41,b42,b43,b44,b45,b46,b47,b48,b49]
theorem batch4 : group4.all (accepted 7 t) = true :=
  cons ok40 (cons ok41 (cons ok42 (cons ok43 (cons ok44 (cons ok45 (cons ok46 (cons ok47 (cons ok48 (cons ok49 (rfl))))))))))
end Seven
