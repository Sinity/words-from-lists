module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 09
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok99 : accepted 7 t b99 = true := by decide +kernel
theorem ok98 : accepted 7 t b98 = true := by decide +kernel
theorem ok97 : accepted 7 t b97 = true := by decide +kernel
theorem ok96 : accepted 7 t b96 = true := by decide +kernel
theorem ok95 : accepted 7 t b95 = true := by decide +kernel
theorem ok94 : accepted 7 t b94 = true := by decide +kernel
theorem ok93 : accepted 7 t b93 = true := by decide +kernel
theorem ok92 : accepted 7 t b92 = true := by decide +kernel
theorem ok91 : accepted 7 t b91 = true := by decide +kernel
theorem ok90 : accepted 7 t b90 = true := by decide +kernel
def group9 := [b90,b91,b92,b93,b94,b95,b96,b97,b98,b99]
theorem batch9 : group9.all (accepted 7 t) = true :=
  cons ok90 (cons ok91 (cons ok92 (cons ok93 (cons ok94 (cons ok95 (cons ok96 (cons ok97 (cons ok98 (cons ok99 (rfl))))))))))
end Seven
