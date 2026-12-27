module

public import OneDeletion.First

@[expose] public section

/-!
# Blocks of the table, part 10
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem ok109 : accepted 7 t b109 = true := by decide +kernel
theorem ok108 : accepted 7 t b108 = true := by decide +kernel
theorem ok107 : accepted 7 t b107 = true := by decide +kernel
theorem ok106 : accepted 7 t b106 = true := by decide +kernel
theorem ok105 : accepted 7 t b105 = true := by decide +kernel
theorem ok104 : accepted 7 t b104 = true := by decide +kernel
theorem ok103 : accepted 7 t b103 = true := by decide +kernel
theorem ok102 : accepted 7 t b102 = true := by decide +kernel
theorem ok101 : accepted 7 t b101 = true := by decide +kernel
theorem ok100 : accepted 7 t b100 = true := by decide +kernel
def group10 := [b100,b101,b102,b103,b104,b105,b106,b107,b108,b109]
theorem batch10 : group10.all (accepted 7 t) = true :=
  cons ok100 (cons ok101 (cons ok102 (cons ok103 (cons ok104 (cons ok105 (cons ok106 (cons ok107 (cons ok108 (cons ok109 (rfl))))))))))
end Seven
