import Terminal
namespace SeedStop

-- A square survives arbitrary context on either side.
theorem persists {w : W} (l r : W) (bad : free w ≠ true) :
    free (l ++ (w ++ r)) ≠ true := by
  intro good
  apply bad
  apply (free_iff w).2
  intro a p
  by_cases h : 0 < p ∧ a+2*p ≤ w.length
  · have eq := (free_iff _).1 good (l.length+a) p
    have strip (i : Nat) (hi : i+p ≤ w.length) :
        ((l ++ (w ++ r)).drop (l.length+i)).take p = (w.drop i).take p := by
      rw [← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    apply Bool.eq_false_iff.mpr
    replace eq := Bool.eq_false_iff.mp eq
    simp only [repeatsAt, ne_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at eq ⊢
    intro sq
    apply eq
    refine ⟨⟨h.1, by simp; omega⟩, ?_⟩
    rw [strip a (by omega), Nat.add_assoc, strip (a+p) (by omega)]
    exact sq.2
  · simp [repeatsAt,h]

def Dead (w : W) (i : Nat) := ∀ c, free (put w i c) ≠ true
def Locked (w : W) := ∀ i, 0 < i → i ≤ w.length → Dead w i
def Joint (x y : W) := ∀ c : Fin 3, free (x ++ c :: y) ≠ true

theorem shift (l w r : W) (i : Nat) (hi : i ≤ w.length) (c : Fin 3) :
    put (l ++ (w ++ r)) (l.length+i) c = l ++ (put w i c ++ r) := by
  unfold put
  rw [← List.drop_drop, List.drop_left, List.drop_append_of_le_length hi,
    List.take_append, Nat.add_sub_cancel_left, List.take_append_of_le_length hi,
    List.take_of_length_le (by omega : l.length ≤ l.length+i)]
  simp

theorem liftDead (l w r : W) (i : Nat) (hi : i ≤ w.length) (d : Dead w i) :
    Dead (l ++ (w ++ r)) (l.length+i) := by
  intro c
  rw [shift l w r i hi]
  exact persists l r (d c)

theorem joined {x y : W} (lock : Locked y) (joint : Joint x y)
    (i : Nat) (lo : x.length ≤ i) (hi : i ≤ (x ++ y).length) : Dead (x ++ y) i := by
  by_cases e : i = x.length
  · subst i
    simpa [Dead,put,Joint] using joint
  · simp only [List.length_append] at hi
    have d := liftDead x y [] (i-x.length) (by omega) (lock _ (by omega) (by omega))
    simpa [Nat.add_sub_of_le lo] using d

def Inside (w : W) := ∀ i, 0 < i → i < w.length → Dead w i

theorem extend {x y : W} (lock : Locked y) (joint : Joint x y) (inside : Inside x) :
    Locked (x ++ y) := by
  intro i lo hi
  by_cases e : i < x.length
  · simpa using liftDead [] x y i (by omega) (inside i lo e)
  · exact joined lock joint i (by omega) hi

theorem noScan {w : W} {i : Nat} (d : Dead w i) : scan w i = none := by
  have empty : letters w i = [] := List.filter_eq_nil_iff.mpr fun c _ => d c
  simp [scan,empty]

theorem ordered {w v : W} {i : Nat} (hi : i ≤ w.length)
    (hit : scan w i = some v) (later : ∀ j, i < j → j ≤ w.length → Dead w j) :
    step w = some v := by
  have split : List.range (w.length+1) = List.range (i+1) ++
      (List.range (w.length-i)).map (fun j => i+1+j) := by
    conv => lhs; arg 1; rw [show w.length+1 = i+1+(w.length-i) by omega]
    exact List.range_add
  have skip : (((List.range (w.length-i)).map (fun j => i+1+j)).reverse.findSome?
      (scan w)) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro j hj
    simp only [List.mem_reverse,List.mem_map,List.mem_range] at hj
    obtain ⟨k,hk,rfl⟩ := hj
    exact noScan (later _ (by omega) (by omega))
  unfold step
  rw [split,List.reverse_append,List.findSome?_append,skip,List.range_succ]
  simp [hit]

-- Consume the body blocks from the right. The suffix starts as final body + cap.
-- No hypothesis about the greedy step, the orbit or the potential.
inductive Plan : W → W → Nat → W → Prop where
  | cap {p s : W} (left : ∀ i, i < p.length → Dead p i) (edge : Joint p s)
      (good : free (p ++ s)) : Plan p s 0 (p ++ s)
  | whole {p x s z : W} {t : Nat} (inside : Inside x) (edge : Joint x s)
      (rest : Plan p (x ++ s) t z) : Plan (p ++ x) s t z
  | mark {p x s z : W} {t k : Nat} {c : Fin 3}
      (pos : 0 < k) (fit : k < x.length)
      (unique : ∀ d, d ≠ c → free (put x k d) ≠ true)
      (tail : ∀ j, k < j → j < x.length → Dead x j)
      (edge : Joint x s) (inside : Inside (put x k c)) (fixedEdge : Joint (put x k c) s)
      (good : free (p ++ (x ++ s))) (rest : Plan p (put x k c ++ s) t z) :
      Plan (p ++ x) s (t+1) z

theorem Plan.valid {p s z : W} {t : Nat} (h : Plan p s t z) : free (p ++ s) := by
  induction h with
  | cap _ _ good => exact good
  | whole _ _ _ ih => simpa using ih
  | mark _ _ _ _ _ _ _ good _ _ => simpa using good

theorem run_next {w v : W} (hit : step w = some v) (t : Nat) :
    run w (t+1) = run v t := by
  induction t with
  | zero => exact hit
  | succ t ih => rw [run,ih,← run]

theorem repair {p x s : W} {k : Nat} {c : Fin 3}
    (fit : k < x.length) (unique : ∀ d, d ≠ c → free (put x k d) ≠ true)
    (tail : ∀ j, k < j → j < x.length → Dead x j)
    (edge : Joint x s) (lock : Locked s) (ok : free (p ++ (put x k c ++ s))) :
    step (p ++ (x ++ s)) = some (p ++ (put x k c ++ s)) := by
  apply ordered (i := p.length+k) (by simp; omega)
  · have one : letters (p ++ (x ++ s)) (p.length+k) = [c] := by
      have test (d : Fin 3) : free (put (p ++ (x ++ s)) (p.length+k) d) = decide (d = c) := by
        rw [shift p x s k (by omega)]
        by_cases e : d = c
        · simpa [e] using ok
        · simp [e, Bool.eq_false_iff.mpr (persists p s (unique d e))]
      unfold letters
      simp only [test]
      exact (by decide : ∀ a : Fin 3, (List.finRange 3).filter (fun d => decide (d = a)) = [a]) c
    rw [scan, one]
    exact congrArg some (shift p x s k (by omega) c)
  · intro j lo hi
    simp only [List.length_append] at hi
    have d : Dead (x ++ s) (j-p.length) := by
      by_cases e : j-p.length < x.length
      · simpa using liftDead [] x s (j-p.length) (by omega) (tail _ (by omega) e)
      · exact joined lock edge _ (by omega) (by simp; omega)
    simpa [Nat.add_sub_of_le (by omega : p.length ≤ j)] using
      liftDead p (x ++ s) [] (j-p.length) (by simp; omega) d

theorem finish {p s z : W} {t : Nat} (h : Plan p s t z) (lock : Locked s) :
    run (p ++ s) t = some z ∧ free z ∧ step z = none := by
  induction h with
  | @cap p s left edge good =>
    refine ⟨rfl,good,List.findSome?_eq_none_iff.mpr ?_⟩
    intro i hi
    simp at hi
    apply noScan
    by_cases e : i < p.length
    · simpa using liftDead [] p s i (by omega) (left i e)
    · exact joined lock edge i (by omega) (by simp; omega)
  | whole inside edge _ ih => simpa using ih (extend lock edge inside)
  | mark _ fit unique tail edge inside fixedEdge _ rest ih =>
    rw [List.append_assoc,run_next (repair fit unique tail edge lock rest.valid)]
    exact ih (extend lock fixedEdge inside)

#print axioms repair
#print axioms finish
end SeedStop
