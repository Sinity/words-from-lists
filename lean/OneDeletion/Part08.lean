module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 08
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok89 : accepted 7 t b89 = true := by decide +kernel
theorem ok88 : accepted 7 t b88 = true := by decide +kernel
theorem ok87 : accepted 7 t b87 = true := by decide +kernel
theorem ok86 : accepted 7 t b86 = true := by decide +kernel
theorem ok85 : accepted 7 t b85 = true := by decide +kernel
theorem ok84 : accepted 7 t b84 = true := by decide +kernel
theorem ok83 : accepted 7 t b83 = true := by decide +kernel
theorem ok82 : accepted 7 t b82 = true := by decide +kernel
theorem ok81 : accepted 7 t b81 = true := by decide +kernel
theorem ok80 : accepted 7 t b80 = true := by decide +kernel
def group8 := [b80,b81,b82,b83,b84,b85,b86,b87,b88,b89]
theorem batch8 : group8.all (accepted 7 t) = true :=
  cons ok80 (cons ok81 (cons ok82 (cons ok83 (cons ok84 (cons ok85 (cons ok86 (cons ok87 (cons ok88 (cons ok89 (rfl))))))))))
end Seven
