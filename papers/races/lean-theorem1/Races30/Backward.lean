import Races30.Kernel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Backward renewal counts. Each continuation has a scalar value for each
endpoint of the interval. A certificate can reuse continuations at joins. -/
namespace Races.Backward
variable {k : ℕ} (a b : Equiv.Perm (Fin k))

def mult : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, d+1 => (n+1) * mult (n+1) d

def value (q : ℕ) : ℕ → ℕ → DPState → ℕ
  | _, 0, s => match s with
    | .dead => 0
    | .full => 1
    | .live _ _ => q
  | n, d+1, s => match s with
    | .dead => 0
    | .full => mult n (d+1)
    | .live u m => ((List.range (n+1)).map fun x =>
        value q (n+1) d (stepDPState k a b (.live u m) x)).sum

lemma full (q n d : ℕ) : value a b q n d .full = mult n d := by
  cases d <;> rfl
lemma dead (q n d : ℕ) : value a b q n d .dead = 0 := by
  cases d <;> rfl

abbrev Rows := List (LiveState × ℕ)
def weight (f : DPState → ℕ) (rows : Rows) :=
  (rows.map fun r => r.2 * f (.live r.1.1 r.1.2)).sum

lemma cons (f : DPState → ℕ) (x : LiveState × ℕ) (l : Rows) :
    weight f (x :: l) = x.2 * f (.live x.1.1 x.1.2) + weight f l := by
  simp [weight]

lemma add (f : DPState → ℕ) (x : LiveState × ℕ) (l : Rows) :
    weight f (addWeight x l) = weight f (x :: l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [addWeight]
    split
    · next h => simp only [cons,eq_of_beq h,Nat.add_mul,Nat.add_assoc]
    · rw [cons,ih,cons,cons,cons,Nat.add_left_comm]

lemma dedup (f : DPState → ℕ) (l : Rows) :
    weight f (dedupSum l) = weight f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change weight f (addWeight x (dedupSum xs)) = _
    rw [add,cons,ih,cons]

abbrev Table := ℕ × Rows
def total (f : DPState → ℕ) (t : Table) := t.1 * f .full + weight f t.2

def push (p : LiveState × ℕ) (t : Table) (x : ℕ) : Table :=
  match stepDPState k a b (.live p.1.1 p.1.2) x with
  | .full => (t.1 + p.2,t.2)
  | .dead => t
  | .live u m => (t.1, ((u,m),p.2)::t.2)

lemma push_sum (f : DPState → ℕ) (h : f .dead = 0) (p : LiveState × ℕ)
    (t : Table) (l : List ℕ) :
    total f (l.foldl (push a b p) t) = total f t +
      p.2 * (l.map fun x => f (stepDPState k a b (.live p.1.1 p.1.2) x)).sum := by
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.mul_add,← Nat.add_assoc]
    congr 1
    unfold push
    cases stepDPState k a b (.live p.1.1 p.1.2) x <;>
      simp only [total,cons,h] <;> ring

lemma step (q n d : ℕ) (t : Table) :
    total (value a b q (n+1) d) (dpStepTable k a b n t.1 t.2) =
      total (value a b q n (d+1)) t := by
  let f := value a b q (n+1) d
  let g := value a b q n (d+1)
  let go := fun (acc : Table) (p : LiveState × ℕ) =>
    (List.range (n+1)).foldl (push a b p) acc
  have H (l : Rows) (acc : Table) :
      total f (l.foldl go acc) = total f acc + weight g l := by
    induction l generalizing acc with
    | nil => simp [weight]
    | cons p ps ih =>
      rw [List.foldl_cons,ih,cons,← Nat.add_assoc]
      unfold go
      rw [push_sum a b f (dead a b q (n+1) d)]
      rfl
  let u := t.2.foldl go (t.1 * (n+1),[])
  change u.1 * f .full + weight f (dedupSum u.2) = total g t
  rw [dedup]
  change total f u = _
  unfold u
  rw [H]
  simp [total,weight,f,g,full,mult,Nat.mul_assoc]

lemma iterate (q n d : ℕ) (t : Table) :
    total (value a b q (n+d) 0) (dpRunAux k a b n d t) =
      total (value a b q n d) t := by
  induction d generalizing n t with
  | zero => rfl
  | succ d ih =>
    obtain ⟨z,l⟩ := t
    rw [dpRunAux,show n + (d+1) = n+1+d by omega,ih]
    exact step a b q n d (z,l)

theorem counts (v : Equiv.Perm (Fin k)) (d : ℕ) (h : (1 == dpFullMask k) = false) :
    dpRun k a b v d =
      (value a b 0 k d (.live (trimProper a b (patList v)) 1),
       value a b 1 k d (.live (trimProper a b (patList v)) 1)) := by
  let t : Table := (0, [((trimProper a b (patList v), 1),1)])
  have H (q : ℕ) := iterate a b q k d t
  have E (q : ℕ) : total (value a b q k d) t =
      value a b q k d (.live (trimProper a b (patList v)) 1) := by
    simp [total,t,weight]
  have low (u : Table) : total (value a b 0 (k+d) 0) u = u.1 := by
    obtain ⟨z,l⟩ := u
    induction l with
    | nil => simp [total,weight,value]
    | cons x xs ih =>
      simp only [total,cons,value,Nat.mul_zero,zero_add] at ih ⊢
      exact ih
  have high (u : Table) : total (value a b 1 (k+d) 0) u = u.1 + (u.2.map Prod.snd).sum := by
    simp [total,weight,value]
  simp only [dpRun,h,Bool.false_eq_true,↓reduceIte]
  rw [← E 0,← E 1,← H 0,← H 1,low,high]
  all_goals rfl

lemma node {q n d : ℕ} {u : List ℕ} {m : ℕ} {states : List DPState} {z : ℕ}
    (h : (List.range (n+1)).map (stepDPState k a b (.live u m)) = states)
    (s : (states.map (value a b q (n+1) d)).sum = z) :
    value a b q n (d+1) (.live u m) = z := by
  rw [← h,List.map_map] at s
  exact s

#print axioms counts
end Races.Backward
