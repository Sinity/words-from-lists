module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 18
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok189 : accepted 7 t b189 = true := by decide +kernel
theorem ok188 : accepted 7 t b188 = true := by decide +kernel
theorem ok187 : accepted 7 t b187 = true := by decide +kernel
theorem ok186 : accepted 7 t b186 = true := by decide +kernel
theorem ok185 : accepted 7 t b185 = true := by decide +kernel
theorem ok184 : accepted 7 t b184 = true := by decide +kernel
theorem ok183 : accepted 7 t b183 = true := by decide +kernel
theorem ok182 : accepted 7 t b182 = true := by decide +kernel
theorem ok181 : accepted 7 t b181 = true := by decide +kernel
theorem ok180 : accepted 7 t b180 = true := by decide +kernel
def group18 := [b180,b181,b182,b183,b184,b185,b186,b187,b188,b189]
theorem batch18 : group18.all (accepted 7 t) = true :=
  cons ok180 (cons ok181 (cons ok182 (cons ok183 (cons ok184 (cons ok185 (cons ok186 (cons ok187 (cons ok188 (cons ok189 (rfl))))))))))
end Seven
