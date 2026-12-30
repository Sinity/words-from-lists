import Races30.Backward

/-! A continuation can stop early if all remaining choices of hit flags
give the same terminal indicator. No property of the ranks is needed. -/
namespace Races.Backward

def nextMask (k m : ℕ) (hit : Bool) :=
  ((m <<< 1) &&& dpFullMask k) |||
    (if hit then (m >>> (k - 1)) &&& 1 else m &&& 1)

def forced (k q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1, m =>
    [false,true].all fun hit =>
      let r := nextMask k m hit
      if r == dpFullMask k then q == 1
      else if r == 0 then q == 0
      else forced k q d r

variable {k : ℕ} (a b : Equiv.Perm (Fin k))

theorem forced_value (q n d m : ℕ) (u : List ℕ) (h : forced k q d m = true) :
    value a b q n d (.live u m) = q * mult n d := by
  induction d generalizing n m u with
  | zero => simp [value,mult]
  | succ d ih =>
    have H (x : ℕ) :
        value a b q (n+1) d (stepDPState k a b (.live u m) x) = q * mult (n+1) d := by
      let w := x :: u.map (bump x)
      let hit := w.length == k && (stList w == patList a || stList w == patList b)
      let r := nextMask k m hit
      rw [forced] at h
      have hh := List.all_eq_true.mp h hit (by cases hit <;> simp)
      change (if r == dpFullMask k then q == 1 else if r == 0 then q == 0
        else forced k q d r) = true at hh
      change value a b q (n+1) d
        (if r == dpFullMask k then .full else if r == 0 then .dead
          else .live (trimProper a b w) r) = _
      split
      · next e =>
        rw [if_pos e] at hh
        rw [full,eq_of_beq hh,one_mul]
      · next e =>
        rw [if_neg e] at hh
        split
        · next hz =>
          rw [if_pos hz] at hh
          rw [dead,eq_of_beq hh,zero_mul]
        · next hz =>
          rw [if_neg hz] at hh
          exact ih _ _ _ hh
    rw [value,mult]
    simp only [H,List.map_const',List.length_range,List.sum_replicate_nat]
    <;> ring

#print axioms forced_value
end Races.Backward
