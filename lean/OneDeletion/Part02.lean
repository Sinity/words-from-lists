module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 02
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok29 : accepted 7 t b29 = true := by decide +kernel
theorem ok28 : accepted 7 t b28 = true := by decide +kernel
theorem ok27 : accepted 7 t b27 = true := by decide +kernel
theorem ok26 : accepted 7 t b26 = true := by decide +kernel
theorem ok25 : accepted 7 t b25 = true := by decide +kernel
theorem ok24 : accepted 7 t b24 = true := by decide +kernel
theorem ok23 : accepted 7 t b23 = true := by decide +kernel
theorem ok22 : accepted 7 t b22 = true := by decide +kernel
theorem ok21 : accepted 7 t b21 = true := by decide +kernel
theorem ok20 : accepted 7 t b20 = true := by decide +kernel
def group2 := [b20,b21,b22,b23,b24,b25,b26,b27,b28,b29]
theorem batch2 : group2.all (accepted 7 t) = true :=
  cons ok20 (cons ok21 (cons ok22 (cons ok23 (cons ok24 (cons ok25 (cons ok26 (cons ok27 (cons ok28 (cons ok29 (rfl))))))))))
end Seven
