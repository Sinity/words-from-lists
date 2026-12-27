module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 16
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok169 : accepted 7 t b169 = true := by decide +kernel
theorem ok168 : accepted 7 t b168 = true := by decide +kernel
theorem ok167 : accepted 7 t b167 = true := by decide +kernel
theorem ok166 : accepted 7 t b166 = true := by decide +kernel
theorem ok165 : accepted 7 t b165 = true := by decide +kernel
theorem ok164 : accepted 7 t b164 = true := by decide +kernel
theorem ok163 : accepted 7 t b163 = true := by decide +kernel
theorem ok162 : accepted 7 t b162 = true := by decide +kernel
theorem ok161 : accepted 7 t b161 = true := by decide +kernel
theorem ok160 : accepted 7 t b160 = true := by decide +kernel
def group16 := [b160,b161,b162,b163,b164,b165,b166,b167,b168,b169]
theorem batch16 : group16.all (accepted 7 t) = true :=
  cons ok160 (cons ok161 (cons ok162 (cons ok163 (cons ok164 (cons ok165 (cons ok166 (cons ok167 (cons ok168 (cons ok169 (rfl))))))))))
end Seven
