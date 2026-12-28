import Tangrams

namespace Tangram.Four
abbrev W := Word 4
-- Use a generic additive measurement to cover both length and multiplicity.
theorem measurePerm (m : W → Nat) (add : ∀ x y, m (x ++ y) = m x + m y)
    {ps qs : List W} (h : ps.Perm qs) : m ps.flatten = m qs.flatten := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.flatten_cons, add, ih]
  | swap a b t =>
    simp only [List.flatten_cons, add]
    omega
  | trans _ _ ih jh => exact ih.trans jh

def oddLetter (w : W) : Bool :=
  (w.count 0 % 2 == 1) || (w.count 1 % 2 == 1) ||
  (w.count 2 % 2 == 1) || (w.count 3 % 2 == 1)

theorem necessary {w : W} {k : Nat} (h : Cut w k) :
    w ≠ [] ∧ oddLetter w = false := by
  obtain ⟨ps, u, v, rfl, _, _, hp, eq, hn⟩ := h
  have even (a : Fin 4) : ps.flatten.count a % 2 = 0 := by
    have e := measurePerm (fun t => t.count a) (by intros; simp only [List.count_append]) hp
    change ps.flatten.count a = (u ++ v).flatten.count a at e
    rw [e, List.flatten_append, List.count_append, ← eq]
    omega
  constructor
  · intro he
    have e := measurePerm (fun t => t.length) (by intros; simp) hp
    change ps.flatten.length = (u ++ v).flatten.length at e
    rw [he, List.length_nil, List.flatten_append, List.length_append] at e
    exact hn (List.length_eq_zero_iff.mp (by omega))
  · simp [oddLetter, even]

-- Test every nonempty extension of acc along the current suffix.
def scan (acc : W) : W → Bool
  | [] => true
  | x :: xs => oddLetter (acc ++ [x]) && scan (acc ++ [x]) xs

def clean : W → Bool
  | [] => true
  | x :: xs => scan [] (x :: xs) && clean xs

theorem scan_sound (f s acc : W) (ne : f ≠ [])
    (h : scan acc (f ++ s) = true) : oddLetter (acc ++ f) = true := by
  induction f generalizing acc with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    simp only [List.cons_append, scan, Bool.and_eq_true] at h
    by_cases e : xs = []
    · subst xs
      exact h.1
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ih (acc ++ [x]) e h.2

theorem clean_sound (p f s : W) (ne : f ≠ [])
    (h : clean (p ++ f ++ s) = true) : oddLetter f = true := by
  induction p with
  | nil =>
    cases f with
    | nil => exact False.elim (ne rfl)
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, clean, Bool.and_eq_true] at h
      exact scan_sound (x :: xs) s [] ne h.1
  | cons a p ih =>
    simp only [List.cons_append, clean, Bool.and_eq_true] at h
    exact ih h.2

def example15 : W := [0,1,0,2,0,1,0,3,0,1,0,2,0,1,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked15 : clean example15 = true := by decide

theorem sharp (k : Nat) : example15.length = 15 ∧ Avoids example15 k := by
  refine ⟨rfl, ?_⟩
  intro p f s e hf
  obtain ⟨ne, ho⟩ := necessary hf
  have hh := clean_sound p f s ne (e ▸ checked15)
  rw [ho] at hh
  contradiction

end Tangram.Four
#print axioms Tangram.Four.sharp
