import Std
namespace Penney
open Lean.Grind Std
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

/-- Joint masses for each cycle start time before the cutoff.
    The two columns include the eventual winner of the unfinished cycle.
    Normalization of all masses is by k!/N. -/
structure Row (K : Type) where
  start : K
  win : K
  lose : K

def total (rows : List (Row K)) (field : Row K → K) :=
  (rows.map field).sum

def Fresh (w : K) (row : Row K) :=
  0 ≤ row.start ∧ row.win = w*row.start ∧ row.lose = (1-w)*row.start

theorem aggregate {rows : List (Row K)} {w : K} (h : ∀ i ∈ rows, Fresh w i) :
    0 ≤ total rows Row.start ∧ total rows Row.win = w*total rows Row.start ∧
    total rows Row.lose = (1-w)*total rows Row.start := by
  induction rows with
  | nil => simp [total]; grind
  | cons i rows ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [Fresh, total, List.map_cons, List.sum_cons] at *
    grind

structure Horizon (w x y δ : K) (rows : List (Row K)) : Prop where
  restart : ∀ i ∈ rows, Fresh w i
  winLo : x ≤ total rows Row.win
  winHi : total rows Row.win ≤ x+δ
  loseLo : y ≤ total rows Row.lose
  loseHi : total rows Row.lose ≤ y+δ

/-- Finite substitute for renewal limits. The slack charge 3δ suffices
    as soon as N ≥ k!. No comparison between the two start masses. -/
theorem finiteWins {w v x y z d δ : K} {rows cols : List (Row K)}
    (b : Horizon w x y δ rows) (c : Horizon v z d δ cols)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (byy : y ≤ 1) (cz : z ≤ 1) (small : δ ≤ 1) (pos : 0 ≤ δ)
    (gap : z*y+3*δ < x*d) : v < w := by
  have lower : x*d ≤ total rows Row.win * total cols Row.lose := by
    have := OrderedRing.mul_le_mul_of_nonneg_right b.winLo hd
    have := OrderedRing.mul_le_mul_of_nonneg_left c.loseLo
      (show 0 ≤ total rows Row.win from le_trans hx b.winLo)
    grind
  have upper : total cols Row.win * total rows Row.lose ≤ z*y+3*δ := by
    have := OrderedRing.mul_le_mul_of_nonneg_right c.winHi
      (show 0 ≤ total rows Row.lose from le_trans hy b.loseLo)
    have := OrderedRing.mul_le_mul_of_nonneg_left b.loseHi (show 0 ≤ z+δ by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left byy pos
    have := OrderedRing.mul_le_mul_of_nonneg_left cz pos
    have := OrderedRing.mul_le_mul_of_nonneg_left small pos
    grind
  obtain ⟨p,h,j⟩ := aggregate b.restart
  obtain ⟨q,g,l⟩ := aggregate c.restart
  rw [h,l] at lower
  rw [g,j] at upper
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ v-w by grind) (OrderedRing.mul_nonneg p q)
  grind
#print axioms aggregate
#print axioms finiteWins

/-- Cycles beginning strictly before N. The next cycle starts k places
    after the winning window's start, and a cycle can cross the cutoff. -/
structure Cycle where
  start : Nat
  hit : Nat
  reply : Bool

inductive Schedule (k N : Nat) : Nat → List Cycle → Prop
  | stop {s} : N ≤ s → Schedule k N s []
  | next {c cs} : c.start < N → c.start ≤ c.hit →
      Schedule k N (c.hit+k) cs → Schedule k N c.start (c::cs)

def named (v : Bool) (cs : List Cycle) :=
  (cs.filter fun c => c.reply == v).length
def observed (v : Bool) (N : Nat) (cs : List Cycle) :=
  (cs.filter fun c => c.reply == v && decide (c.hit < N)).length

theorem boundary {N k s : Nat} {cs : List Cycle} (v : Bool)
    (h : Schedule k N s cs) :
    observed v N cs ≤ named v cs ∧ named v cs ≤ observed v N cs + 1 := by
  induction h with
  | stop => simp [observed, named]
  | @next c cs _ _ rest ih =>
    by_cases early : c.hit < N
    · simp only [observed,named,List.filter_cons,early,decide_true,Bool.and_true] at *
      split <;> (try simp only [List.length_cons]) <;> omega
    · have nil : ∀ t xs, N ≤ t → Schedule k N t xs → xs = [] := by
        intro t xs late run
        cases run with
        | stop => rfl
        | next => omega
      have e := nil _ _ (by omega : N ≤ c.hit+k) rest
      subst cs
      simp [observed,named,early,List.filter_cons]
      grind
#print axioms boundary
end Penney
