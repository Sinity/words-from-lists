module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 17
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok179 : accepted 7 t b179 = true := by decide +kernel
theorem ok178 : accepted 7 t b178 = true := by decide +kernel
theorem ok177 : accepted 7 t b177 = true := by decide +kernel
theorem ok176 : accepted 7 t b176 = true := by decide +kernel
theorem ok175 : accepted 7 t b175 = true := by decide +kernel
theorem ok174 : accepted 7 t b174 = true := by decide +kernel
theorem ok173 : accepted 7 t b173 = true := by decide +kernel
theorem ok172 : accepted 7 t b172 = true := by decide +kernel
theorem ok171 : accepted 7 t b171 = true := by decide +kernel
theorem ok170 : accepted 7 t b170 = true := by decide +kernel
def group17 := [b170,b171,b172,b173,b174,b175,b176,b177,b178,b179]
theorem batch17 : group17.all (accepted 7 t) = true :=
  cons ok170 (cons ok171 (cons ok172 (cons ok173 (cons ok174 (cons ok175 (cons ok176 (cons ok177 (cons ok178 (cons ok179 (rfl))))))))))
end Seven
