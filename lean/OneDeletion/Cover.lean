module

public import OneDeletion.Table

@[expose] public section

/-!
# The blocks cover the table
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem root : header 7 t = true := by decide +kernel
theorem coverage : covers t parts = true := by decide +kernel
theorem finish (h : parts.all (accepted 7 t) = true) : check 7 t = true :=
  assemble root coverage (List.all_eq_true.mp h)
theorem cons {b : Chunk} {bs : List Chunk}
    (h : accepted 7 t b = true) (hs : bs.all (accepted 7 t) = true) :
    (b :: bs).all (accepted 7 t) = true := Bool.and_eq_true_iff.mpr ⟨h,hs⟩
end Seven
