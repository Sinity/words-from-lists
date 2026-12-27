module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 07
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok79 : accepted 7 t b79 = true := by decide +kernel
theorem ok78 : accepted 7 t b78 = true := by decide +kernel
theorem ok77 : accepted 7 t b77 = true := by decide +kernel
theorem ok76 : accepted 7 t b76 = true := by decide +kernel
theorem ok75 : accepted 7 t b75 = true := by decide +kernel
theorem ok74 : accepted 7 t b74 = true := by decide +kernel
theorem ok73 : accepted 7 t b73 = true := by decide +kernel
theorem ok72 : accepted 7 t b72 = true := by decide +kernel
theorem ok71 : accepted 7 t b71 = true := by decide +kernel
theorem ok70 : accepted 7 t b70 = true := by decide +kernel
def group7 := [b70,b71,b72,b73,b74,b75,b76,b77,b78,b79]
theorem batch7 : group7.all (accepted 7 t) = true :=
  cons ok70 (cons ok71 (cons ok72 (cons ok73 (cons ok74 (cons ok75 (cons ok76 (cons ok77 (cons ok78 (cons ok79 (rfl))))))))))
end Seven
