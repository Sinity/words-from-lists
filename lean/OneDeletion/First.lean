module

public import OneDeletion.Cover

@[expose] public section

/-!
# Three blocks
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem sample : agrees t b144.db = true := by decide +kernel
theorem ok0 : accepted 7 t b0 = true := by decide +kernel
theorem ok144 : accepted 7 t b144 = true := by decide +kernel
theorem ok239 : accepted 7 t b239 = true := by decide +kernel
theorem subsetProof : [b0,b144,b239].all (accepted 7 t) = true :=
  cons ok0 (cons ok144 (cons ok239 rfl))
end Seven
