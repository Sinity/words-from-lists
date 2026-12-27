module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 23
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok238 : accepted 7 t b238 = true := by decide +kernel
theorem ok237 : accepted 7 t b237 = true := by decide +kernel
theorem ok236 : accepted 7 t b236 = true := by decide +kernel
theorem ok235 : accepted 7 t b235 = true := by decide +kernel
theorem ok234 : accepted 7 t b234 = true := by decide +kernel
theorem ok233 : accepted 7 t b233 = true := by decide +kernel
theorem ok232 : accepted 7 t b232 = true := by decide +kernel
theorem ok231 : accepted 7 t b231 = true := by decide +kernel
theorem ok230 : accepted 7 t b230 = true := by decide +kernel
def group23 := [b230,b231,b232,b233,b234,b235,b236,b237,b238,b239]
theorem batch23 : group23.all (accepted 7 t) = true :=
  cons ok230 (cons ok231 (cons ok232 (cons ok233 (cons ok234 (cons ok235 (cons ok236 (cons ok237 (cons ok238 (cons ok239 (rfl))))))))))
end Seven
