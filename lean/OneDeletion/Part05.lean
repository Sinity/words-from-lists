module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 05
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok59 : accepted 7 t b59 = true := by decide +kernel
theorem ok58 : accepted 7 t b58 = true := by decide +kernel
theorem ok57 : accepted 7 t b57 = true := by decide +kernel
theorem ok56 : accepted 7 t b56 = true := by decide +kernel
theorem ok55 : accepted 7 t b55 = true := by decide +kernel
theorem ok54 : accepted 7 t b54 = true := by decide +kernel
theorem ok53 : accepted 7 t b53 = true := by decide +kernel
theorem ok52 : accepted 7 t b52 = true := by decide +kernel
theorem ok51 : accepted 7 t b51 = true := by decide +kernel
theorem ok50 : accepted 7 t b50 = true := by decide +kernel
def group5 := [b50,b51,b52,b53,b54,b55,b56,b57,b58,b59]
theorem batch5 : group5.all (accepted 7 t) = true :=
  cons ok50 (cons ok51 (cons ok52 (cons ok53 (cons ok54 (cons ok55 (cons ok56 (cons ok57 (cons ok58 (cons ok59 (rfl))))))))))
end Seven
