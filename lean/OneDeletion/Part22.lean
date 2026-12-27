module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 22
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok229 : accepted 7 t b229 = true := by decide +kernel
theorem ok228 : accepted 7 t b228 = true := by decide +kernel
theorem ok227 : accepted 7 t b227 = true := by decide +kernel
theorem ok226 : accepted 7 t b226 = true := by decide +kernel
theorem ok225 : accepted 7 t b225 = true := by decide +kernel
theorem ok224 : accepted 7 t b224 = true := by decide +kernel
theorem ok223 : accepted 7 t b223 = true := by decide +kernel
theorem ok222 : accepted 7 t b222 = true := by decide +kernel
theorem ok221 : accepted 7 t b221 = true := by decide +kernel
theorem ok220 : accepted 7 t b220 = true := by decide +kernel
def group22 := [b220,b221,b222,b223,b224,b225,b226,b227,b228,b229]
theorem batch22 : group22.all (accepted 7 t) = true :=
  cons ok220 (cons ok221 (cons ok222 (cons ok223 (cons ok224 (cons ok225 (cons ok226 (cons ok227 (cons ok228 (cons ok229 (rfl))))))))))
end Seven
