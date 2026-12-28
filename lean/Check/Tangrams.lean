module

public import Tangrams
public import TangramSix.Certificate

@[expose] public section

/-!
# Words that avoid tangrams: definitions and statements

Reading this file is enough to know what has been proved. `Challenge/Tangrams.lean` contains the same
definitions and statements without proofs.
-/

namespace CheckTangrams

/-- Words on `q` letters. -/
abbrev Word (q : ℕ) := List (Fin q)

/-- `w` can be divided into at most `k + 1` nonempty pieces, that is by at most `k` cuts, and these can be
distributed to two sides and ordered so that both sides read the same nonempty word. -/
def Cut {q : ℕ} (w : Word q) (k : ℕ) : Prop :=
  ∃ ps u v : List (Word q), ps.flatten = w ∧ [] ∉ ps ∧
    ps.length ≤ k + 1 ∧ ps.Perm (u ++ v) ∧ u.flatten = v.flatten ∧ u.flatten ≠ []

/-- No block of `w` is a tangram with at most `k` cuts. -/
def Avoids {q : ℕ} (w : Word q) (k : ℕ) : Prop :=
  ∀ a f z : Word q, w = a ++ f ++ z → ¬ Cut f k

/-- There are arbitrarily long words on `q` letters without a tangram with at most `k` cuts. The number
`t(k)` is the least such `q`. -/
def Admits (q k : ℕ) : Prop := ∀ n : ℕ, ∃ w : Word q, n ≤ w.length ∧ Avoids w k

/-- The answer to the question whether `t(k) ≤ log₂ k + C`: no constant `C` works. -/
theorem problem_one :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∃ q : ℕ, Admits q k ∧ (q : ℝ) ≤ Real.logb 2 k + C :=
  Tangram.problem_one

/-- For every `C` and all large `k`, one word of length `2 ^ q` without tangrams with at most `k` cuts is
possible only if `q > log₂ k + C`. -/
theorem finite_gap (C : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (q : ℕ) (w : Word q), 2 ^ q ≤ w.length → Avoids w k →
      Real.logb 2 k + C < (q : ℝ) :=
  Tangram.finite_gap C

/-- The same with `log k + log log k - log log log k - ε`, to base 2. -/
theorem finite_lead {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (q : ℕ) (w : Word q), 2 ^ q ≤ w.length → Avoids w k →
      let L := Real.logb 2 k
      L + Real.logb 2 L - Real.logb 2 (Real.logb 2 L) - ε < (q : ℝ) :=
  Tangram.finite_lead hε

/-- Four letters are not enough for six or more cuts, that is `t(6) ≥ 5`. Every word of length 16 on at most
four letters contains a tangram with at most `k` cuts, for every `k ≥ 6`. -/
theorem four_letters {q k : ℕ} (hq : q ≤ 4) (hk : 6 ≤ k) (w : Word q) (hw : 16 ≤ w.length) :
    ¬ Avoids w k :=
  TangramSix.four_letters hq hk w hw

end CheckTangrams

#print axioms CheckTangrams.problem_one
#print axioms CheckTangrams.finite_gap
#print axioms CheckTangrams.finite_lead
#print axioms CheckTangrams.four_letters
