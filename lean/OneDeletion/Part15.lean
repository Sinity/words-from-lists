module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 15
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok159 : accepted 7 t b159 = true := by decide +kernel
theorem ok158 : accepted 7 t b158 = true := by decide +kernel
theorem ok157 : accepted 7 t b157 = true := by decide +kernel
theorem ok156 : accepted 7 t b156 = true := by decide +kernel
theorem ok155 : accepted 7 t b155 = true := by decide +kernel
theorem ok154 : accepted 7 t b154 = true := by decide +kernel
theorem ok153 : accepted 7 t b153 = true := by decide +kernel
theorem ok152 : accepted 7 t b152 = true := by decide +kernel
theorem ok151 : accepted 7 t b151 = true := by decide +kernel
theorem ok150 : accepted 7 t b150 = true := by decide +kernel
def group15 := [b150,b151,b152,b153,b154,b155,b156,b157,b158,b159]
theorem batch15 : group15.all (accepted 7 t) = true :=
  cons ok150 (cons ok151 (cons ok152 (cons ok153 (cons ok154 (cons ok155 (cons ok156 (cons ok157 (cons ok158 (cons ok159 (rfl))))))))))
end Seven
