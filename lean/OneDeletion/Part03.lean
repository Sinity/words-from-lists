module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 03
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok39 : accepted 7 t b39 = true := by decide +kernel
theorem ok38 : accepted 7 t b38 = true := by decide +kernel
theorem ok37 : accepted 7 t b37 = true := by decide +kernel
theorem ok36 : accepted 7 t b36 = true := by decide +kernel
theorem ok35 : accepted 7 t b35 = true := by decide +kernel
theorem ok34 : accepted 7 t b34 = true := by decide +kernel
theorem ok33 : accepted 7 t b33 = true := by decide +kernel
theorem ok32 : accepted 7 t b32 = true := by decide +kernel
theorem ok31 : accepted 7 t b31 = true := by decide +kernel
theorem ok30 : accepted 7 t b30 = true := by decide +kernel
def group3 := [b30,b31,b32,b33,b34,b35,b36,b37,b38,b39]
theorem batch3 : group3.all (accepted 7 t) = true :=
  cons ok30 (cons ok31 (cons ok32 (cons ok33 (cons ok34 (cons ok35 (cons ok36 (cons ok37 (cons ok38 (cons ok39 (rfl))))))))))
end Seven
