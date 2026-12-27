module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 19
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok199 : accepted 7 t b199 = true := by decide +kernel
theorem ok198 : accepted 7 t b198 = true := by decide +kernel
theorem ok197 : accepted 7 t b197 = true := by decide +kernel
theorem ok196 : accepted 7 t b196 = true := by decide +kernel
theorem ok195 : accepted 7 t b195 = true := by decide +kernel
theorem ok194 : accepted 7 t b194 = true := by decide +kernel
theorem ok193 : accepted 7 t b193 = true := by decide +kernel
theorem ok192 : accepted 7 t b192 = true := by decide +kernel
theorem ok191 : accepted 7 t b191 = true := by decide +kernel
theorem ok190 : accepted 7 t b190 = true := by decide +kernel
def group19 := [b190,b191,b192,b193,b194,b195,b196,b197,b198,b199]
theorem batch19 : group19.all (accepted 7 t) = true :=
  cons ok190 (cons ok191 (cons ok192 (cons ok193 (cons ok194 (cons ok195 (cons ok196 (cons ok197 (cons ok198 (cons ok199 (rfl))))))))))
end Seven
