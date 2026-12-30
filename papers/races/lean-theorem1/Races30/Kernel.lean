import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange

/-! Computable renewal transitions, independent of the measure theory. -/
namespace Races

def prependPerm {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr e).trans (finSuccEquiv' p).symm)

def bump (x y : ℕ) : ℕ := if y < x then y else y + 1

def stList (w : List ℕ) : List ℕ :=
  w.map fun x => w.countP fun y => decide (y < x)

def patList {k : ℕ} (pat : Equiv.Perm (Fin k)) : List ℕ :=
  (List.finRange k).map fun i => (pat i).1

def isProperSuffix {k : ℕ} (a b : Equiv.Perm (Fin k)) (t : List ℕ) : Bool :=
  decide (0 < t.length ∧ t.length < k) &&
    (stList t == stList ((patList a).drop (k - t.length)) ||
     stList t == stList ((patList b).drop (k - t.length)))

def trimProperAux {k : ℕ} (a b : Equiv.Perm (Fin k)) (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | l + 1 =>
    let t := w.take (l + 1)
    if isProperSuffix a b t then t else trimProperAux a b w l

def trimProper {k : ℕ} (a b : Equiv.Perm (Fin k)) (w : List ℕ) : List ℕ :=
  trimProperAux a b w (min w.length (k - 1))

abbrev LiveState := List ℕ × ℕ

inductive DPState where
  | full
  | dead
  | live (u : List ℕ) (mask : ℕ)
  deriving DecidableEq

def dpFullMask (k : ℕ) : ℕ := (1 <<< k) - 1

def stepDPState (k : ℕ) (a b : Equiv.Perm (Fin k)) (s : DPState) (x : ℕ) : DPState :=
  match s with
  | .full => .full
  | .dead => .dead
  | .live u m =>
    let w := x :: u.map (bump x)
    let hit := w.length == k && (stList w == patList a || stList w == patList b)
    let push := (m <<< 1) &&& dpFullMask k
    let bit0 := if hit then (m >>> (k - 1)) &&& 1 else m &&& 1
    let r := push ||| bit0
    if r == dpFullMask k then .full
    else if r == 0 then .dead
    else .live (trimProper a b w) r

def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listLt as bs else a < b

def stateLe (p q : LiveState × ℕ) : Bool :=
  if p.1.2 == q.1.2 then !listLt q.1.1 p.1.1 else p.1.2 < q.1.2

/-- Structural recursion lets the kernel check a concrete table without unfolding
a well-founded recursion proof. Order is irrelevant to the counting invariant. -/
def addWeight (x : LiveState × ℕ) : List (LiveState × ℕ) → List (LiveState × ℕ)
  | [] => [x]
  | y :: ys => if x.1 == y.1 then (x.1, x.2 + y.2) :: ys else y :: addWeight x ys

def dedupSum (l : List (LiveState × ℕ)) := l.foldr addWeight []

def dpStepTable (k : ℕ) (a b : Equiv.Perm (Fin k)) (n : ℕ) (full : ℕ) (states : List (LiveState × ℕ)) :
    ℕ × List (LiveState × ℕ) :=
  let (full', raw) := states.foldl (fun (acc : ℕ × List (LiveState × ℕ)) ((u, m), z) =>
    (List.range (n + 1)).foldl (fun (acc2 : ℕ × List (LiveState × ℕ)) x =>
      match stepDPState k a b (.live u m) x with
      | .full => (acc2.1 + z, acc2.2)
      | .dead => acc2
      | .live u' m' => (acc2.1, ((u', m'), z) :: acc2.2)
    ) acc
  ) (full * (n + 1), [])
  (full', dedupSum raw)

def dpRunAux (k : ℕ) (a b : Equiv.Perm (Fin k)) : ℕ → ℕ → ℕ × List (LiveState × ℕ) → ℕ × List (LiveState × ℕ)
  | _, 0, st => st
  | n, d + 1, (full, states) => dpRunAux k a b (n + 1) d (dpStepTable k a b n full states)

/-- Run the renewal DP for `d` steps starting from pattern `v`, returning `(full, maybe)`
where `full = #{π ∈ S_{d+k} | allAcc}` and `maybe = #{π ∈ S_{d+k} | anyAcc}`. -/
def dpRun (k : ℕ) (a b v : Equiv.Perm (Fin k)) (d : ℕ) : ℕ × ℕ :=
  let init : ℕ × List (LiveState × ℕ) :=
    if 1 == dpFullMask k then (1, [])
    else (0, [((trimProper a b (patList v), 1), 1)])
  let (full, states) := dpRunAux k a b k d init
  (full, full + (states.map Prod.snd).sum)

end Races
