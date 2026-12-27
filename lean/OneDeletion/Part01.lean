module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 01
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok19 : accepted 7 t b19 = true := by decide +kernel
theorem ok18 : accepted 7 t b18 = true := by decide +kernel
theorem ok17 : accepted 7 t b17 = true := by decide +kernel
theorem ok16 : accepted 7 t b16 = true := by decide +kernel
theorem ok15 : accepted 7 t b15 = true := by decide +kernel
theorem ok14 : accepted 7 t b14 = true := by decide +kernel
theorem ok13 : accepted 7 t b13 = true := by decide +kernel
theorem ok12 : accepted 7 t b12 = true := by decide +kernel
theorem ok11 : accepted 7 t b11 = true := by decide +kernel
theorem ok10 : accepted 7 t b10 = true := by decide +kernel
def group1 := [b10,b11,b12,b13,b14,b15,b16,b17,b18,b19]
theorem batch1 : group1.all (accepted 7 t) = true :=
  cons ok10 (cons ok11 (cons ok12 (cons ok13 (cons ok14 (cons ok15 (cons ok16 (cons ok17 (cons ok18 (cons ok19 (rfl))))))))))
end Seven
