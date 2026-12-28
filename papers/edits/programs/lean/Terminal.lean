import Std
namespace SeedStop

abbrev W := List (Fin 3)
def put (w : W) (i : Nat) (c : Fin 3) : W := w.take i ++ c :: w.drop i

def repeatsAt (w : W) (a p : Nat) : Bool :=
  0 < p && a + 2*p ≤ w.length &&
    (w.drop a).take p == (w.drop (a+p)).take p

def free (w : W) : Bool :=
  (List.range w.length).all fun a =>
    (List.range ((w.length-a)/2)).all fun i => !repeatsAt w a (i+1)

theorem free_iff (w : W) : free w ↔ ∀ a p, repeatsAt w a p = false := by
  simp only [free, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h a p
    by_cases fit : 0 < p ∧ a+2*p ≤ w.length
    · simpa [show p-1+1 = p by omega] using h a (by omega) (p-1) (by omega)
    · simp [repeatsAt, show ¬ (0 < p ∧ a+2*p ≤ w.length) from fit]
  · exact fun h a _ i _ => h a (i+1)

def letters (w : W) (i : Nat) := (List.finRange 3).filter fun c => free (put w i c)
def scan (w : W) (i : Nat) := (letters w i).head?.map (put w i)
def step (w : W) := (List.range (w.length+1)).reverse.findSome? (scan w)
def internal (w : W) := ((List.range (w.length-1)).flatMap fun i =>
  (letters w (i+1)).map (put w (i+1))).eraseDups

def run (s : W) : Nat → Option W
  | 0 => some s
  | n+1 => (run s n).bind step

def seed : W := [2,0,1,2]
def lastWord : W := [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]
def choices : List W :=
  [[0,1],[2],[1],[0,2],[1,2],[2],[0,1],[1,2],[0],[2],[0,1],
   [1],[2],[0,1],[2],[1],[0,2],[1,2],[2],[0,1],[1,2]]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem initial : free seed ∧ internal seed = [[2,1,0,1,2],[2,0,2,1,2],[2,0,1,0,2]] ∧
    step seed = some [2,0,1,2,0] ∧ free [2,0,1,2,0] ∧
    internal [2,0,1,2,0] = [[2,1,0,1,2,0],[2,0,2,1,2,0],[2,0,1,0,2,0],[2,0,1,2,1,0]] := by
  decide +kernel

theorem trajectory :
    (List.range 21).map (fun i => letters (lastWord.take (4+i)) (4+i)) = choices ∧
    (List.range 22).map (run seed) =
      (List.range 22).map (fun i => some (lastWord.take (4+i))) := by
  decide +kernel

theorem shortest (w : W) (small : w.length < 4) (ok : free w) :
    (internal w).length ≤ 2 := by
  have check : ∀ a b c : Fin 3, ∀ n : Fin 4,
      free ([a,b,c].take n.val) → (internal ([a,b,c].take n.val)).length ≤ 2 := by
    decide +kernel
  match w with
  | [] => exact check 0 0 0 0 ok
  | [a] => exact check a 0 0 1 ok
  | [a,b] => exact check a b 0 2 ok
  | [a,b,c] => exact check a b c 3 ok
  | _::_::_::_::_ => simp at small; omega

-- One (start, period) per gap and letter in ascending lexicographic order.
def witnesses : List (Nat × Nat) :=
  [(0, 13), (0, 3), (0, 1),
   (1, 1), (0, 6), (0, 1),
   (1, 1), (2, 1), (0, 4),
   (3, 2), (2, 1), (3, 1),
   (4, 1), (3, 3), (3, 1),
   (4, 1), (0, 3), (5, 1),
   (3, 2), (6, 1), (5, 1),
   (7, 1), (6, 1), (6, 3),
   (7, 1), (8, 1), (4, 3),
   (6, 2), (8, 1), (9, 1),
   (10, 1), (10, 2), (9, 1),
   (10, 1), (11, 1), (1, 6),
   (12, 1), (11, 1), (12, 2),
   (12, 1), (10, 2), (13, 1),
   (14, 1), (12, 6), (13, 1),
   (14, 1), (15, 1), (12, 2),
   (16, 2), (15, 1), (16, 1),
   (17, 1), (16, 3), (16, 1),
   (17, 1), (13, 3), (18, 1),
   (16, 2), (19, 1), (18, 1),
   (20, 1), (19, 1), (19, 3),
   (20, 1), (21, 1), (17, 3),
   (19, 2), (21, 1), (22, 1),
   (23, 1), (18, 4), (22, 1),
   (23, 1), (24, 1), (14, 6),
   (0, 13), (24, 1), (20, 3)]

theorem obstruction : lastWord.length = 25 ∧ witnesses.length = 78 ∧
    ∀ i : Fin 26, ∀ c : Fin 3, ∃ ab ∈ witnesses[3*i.val+c.val]?.toList,
      repeatsAt (put lastWord i.val c) ab.1 ab.2 := by
  decide +kernel

theorem terminal : free lastWord ∧ step lastWord = none := by decide +kernel

theorem counterexample : ¬ (∀ w : W, free w → 2 < (internal w).length →
    ∀ n, (run w n).isSome = true) := by
  intro h
  have bad := h seed initial.1 (by rw [initial.2.1]; decide) 22
  have hit := congrArg (fun l : List (Option W) => l[21]?) trajectory.2
  simp only [List.getElem?_map] at hit
  have endAt : run seed 21 = some lastWord := by
    exact Option.some.inj hit
  rw [run,endAt,Option.bind_some,terminal.2] at bad
  contradiction

#print axioms free_iff
#print axioms initial
#print axioms trajectory
#print axioms shortest
#print axioms obstruction
#print axioms terminal
#print axioms counterexample
end SeedStop
