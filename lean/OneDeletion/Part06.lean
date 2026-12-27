module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 06
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok69 : accepted 7 t b69 = true := by decide +kernel
theorem ok68 : accepted 7 t b68 = true := by decide +kernel
theorem ok67 : accepted 7 t b67 = true := by decide +kernel
theorem ok66 : accepted 7 t b66 = true := by decide +kernel
theorem ok65 : accepted 7 t b65 = true := by decide +kernel
theorem ok64 : accepted 7 t b64 = true := by decide +kernel
theorem ok63 : accepted 7 t b63 = true := by decide +kernel
theorem ok62 : accepted 7 t b62 = true := by decide +kernel
theorem ok61 : accepted 7 t b61 = true := by decide +kernel
theorem ok60 : accepted 7 t b60 = true := by decide +kernel
def group6 := [b60,b61,b62,b63,b64,b65,b66,b67,b68,b69]
theorem batch6 : group6.all (accepted 7 t) = true :=
  cons ok60 (cons ok61 (cons ok62 (cons ok63 (cons ok64 (cons ok65 (cons ok66 (cons ok67 (cons ok68 (cons ok69 (rfl))))))))))
end Seven
