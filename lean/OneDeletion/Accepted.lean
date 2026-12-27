module

public import OneDeletion.Part00
public import OneDeletion.Part01
public import OneDeletion.Part02
public import OneDeletion.Part03
public import OneDeletion.Part04
public import OneDeletion.Part05
public import OneDeletion.Part06
public import OneDeletion.Part07
public import OneDeletion.Part08
public import OneDeletion.Part09
public import OneDeletion.Part10
public import OneDeletion.Part11
public import OneDeletion.Part12
public import OneDeletion.Part13
public import OneDeletion.Part14
public import OneDeletion.Part15
public import OneDeletion.Part16
public import OneDeletion.Part17
public import OneDeletion.Part18
public import OneDeletion.Part19
public import OneDeletion.Part20
public import OneDeletion.Part21
public import OneDeletion.Part22
public import OneDeletion.Part23

@[expose] public section

/-!
# The table is accepted
-/

open Budget
namespace Seven
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
def joined : List Chunk := ((((group0 ++ (group1 ++ group2)) ++ (group3 ++ (group4 ++ group5))) ++ ((group6 ++ (group7 ++ group8)) ++ (group9 ++ (group10 ++ group11)))) ++ (((group12 ++ (group13 ++ group14)) ++ (group15 ++ (group16 ++ group17))) ++ ((group18 ++ (group19 ++ group20)) ++ (group21 ++ (group22 ++ group23)))))
theorem joinedCoverage : covers t joined = true := by decide +kernel
theorem joinedProof : joined.all (accepted 7 t) = true := by
  have h := (Budget.join (Budget.join (Budget.join (Budget.join batch0 (Budget.join batch1 batch2)) (Budget.join batch3 (Budget.join batch4 batch5))) (Budget.join (Budget.join batch6 (Budget.join batch7 batch8)) (Budget.join batch9 (Budget.join batch10 batch11)))) (Budget.join (Budget.join (Budget.join batch12 (Budget.join batch13 batch14)) (Budget.join batch15 (Budget.join batch16 batch17))) (Budget.join (Budget.join batch18 (Budget.join batch19 batch20)) (Budget.join batch21 (Budget.join batch22 batch23)))))
  exact h
theorem checked : check 7 t = true := assemble root joinedCoverage (List.all_eq_true.mp joinedProof)
end Seven
