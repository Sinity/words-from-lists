module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 12
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok129 : accepted 7 t b129 = true := by decide +kernel
theorem ok128 : accepted 7 t b128 = true := by decide +kernel
theorem ok127 : accepted 7 t b127 = true := by decide +kernel
theorem ok126 : accepted 7 t b126 = true := by decide +kernel
theorem ok125 : accepted 7 t b125 = true := by decide +kernel
theorem ok124 : accepted 7 t b124 = true := by decide +kernel
theorem ok123 : accepted 7 t b123 = true := by decide +kernel
theorem ok122 : accepted 7 t b122 = true := by decide +kernel
theorem ok121 : accepted 7 t b121 = true := by decide +kernel
theorem ok120 : accepted 7 t b120 = true := by decide +kernel
def group12 := [b120,b121,b122,b123,b124,b125,b126,b127,b128,b129]
theorem batch12 : group12.all (accepted 7 t) = true :=
  cons ok120 (cons ok121 (cons ok122 (cons ok123 (cons ok124 (cons ok125 (cons ok126 (cons ok127 (cons ok128 (cons ok129 (rfl))))))))))
end Seven
