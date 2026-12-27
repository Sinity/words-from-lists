module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 13
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok139 : accepted 7 t b139 = true := by decide +kernel
theorem ok138 : accepted 7 t b138 = true := by decide +kernel
theorem ok137 : accepted 7 t b137 = true := by decide +kernel
theorem ok136 : accepted 7 t b136 = true := by decide +kernel
theorem ok135 : accepted 7 t b135 = true := by decide +kernel
theorem ok134 : accepted 7 t b134 = true := by decide +kernel
theorem ok133 : accepted 7 t b133 = true := by decide +kernel
theorem ok132 : accepted 7 t b132 = true := by decide +kernel
theorem ok131 : accepted 7 t b131 = true := by decide +kernel
theorem ok130 : accepted 7 t b130 = true := by decide +kernel
def group13 := [b130,b131,b132,b133,b134,b135,b136,b137,b138,b139]
theorem batch13 : group13.all (accepted 7 t) = true :=
  cons ok130 (cons ok131 (cons ok132 (cons ok133 (cons ok134 (cons ok135 (cons ok136 (cons ok137 (cons ok138 (cons ok139 (rfl))))))))))
end Seven
