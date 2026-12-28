import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra

/- Definitions from @winsid96's LTS statement at ba04a84533c780dc9fb7e2801480896467404622.
   No import of the open theorem. Source: https://lefttosolve.com/p/nonchalant-words-three-letters -/
namespace OMA.S_nonchalant_words_three_letters

/-- A square starts at the beginning of some suffix and consists of two
equal blocks of positive length. Only test lengths that fit twice. -/
def squareFree (w : List (Fin 3)) : Bool :=
  w.tails.all fun s =>
    (List.range (s.length / 2)).all fun i =>
      let k := i + 1
      s.take k != (s.drop k).take k

/-- Try the shortest suffix first, including the empty suffix. At each cut
try the letters in increasing order. Return none if no insertion works. -/
def step (w : List (Fin 3)) : Option (List (Fin 3)) :=
  (List.range (w.length + 1)).findSome? fun suffixLength =>
    let i := w.length - suffixLength
    ((List.finRange 3).map fun a => w.take i ++ (a :: w.drop i)).find? squareFree

/-- The word after n insertions, with failure propagated to all later steps. -/
def word : ℕ → Option (List (Fin 3))
  | 0 => some []
  | n + 1 => (word n).bind step

end OMA.S_nonchalant_words_three_letters

namespace Nonchalant
open OMA.S_nonchalant_words_three_letters
/- The following list interface through avoid_neighbors is from LTS R1.H1
   (@a458312, @cenyejinxi, @winsid96). No packing theorem is assumed. -/
abbrev W := List (Fin 3)

variable {w : W} {c : Fin 3} {S : Finset ℕ} {n u v i j a b x y k m t p r s : ℕ}

def Square (w : W) (a p : ℕ) : Prop :=
  0 < p ∧ a+2*p ≤ w.length ∧ ∀ t < p, w[a+t]? = w[a+p+t]?

lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

lemma test_iff : squareFree w ↔ ∀ a p, ¬Square w a p := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · rintro h a p ⟨hp,he,e⟩
    apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
    rw [show p-1+1=p by omega, List.drop_drop]
    exact eq_blocks.2 e
  · intro h s hs i hi e
    have := hs.length_le
    rw [List.suffix_iff_eq_drop.1 hs, List.drop_drop] at e
    exact h _ (i+1) ⟨by omega, by omega, eq_blocks.1 e⟩

def put (w : W) (i : ℕ) (c : Fin 3) := w.take i ++ (c :: w.drop i)

lemma size_put (hi : i ≤ w.length) : (put w i c).length = w.length + 1 := by
  simp [put]; omega

lemma getp (hi : i ≤ w.length) (h : t < i ∧ s = t ∨ i < t ∧ t = s+1) :
    (put w i c)[t]? = w[s]? := by
  unfold put
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hi,
      Nat.sub_add_comm (by omega), List.getElem?_cons_succ, List.getElem?_drop,
      Nat.add_sub_cancel' (by omega)]

lemma at_put (hi : i ≤ w.length) (h : t = i) : (put w i c)[t]? = some c := by
  subst h
  unfold put
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

lemma through_cut (hs : squareFree w) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : a ≤ i ∧ i < a+2*p := by
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  constructor <;> by_contra! h <;>
    exact test_iff.1 hs (a - min 1 (a+2*p-i)) p ⟨hp, by omega, fun t ht =>
      (getp hi (by omega)).symm.trans ((E t ht).trans (getp hi (by omega)))⟩

lemma avoid_neighbors (hi : i ≤ w.length) (tiny : ∀ a, ¬Square (put w i c) a 1) :
    (0 < i → some c ≠ w[i-1]?) ∧ (i < w.length → some c ≠ w[i]?) :=
  ⟨fun l h => tiny (i-1) ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (getp hi (by omega)).trans (h.symm.trans (at_put hi (by omega)).symm)⟩,
   fun l h => tiny i ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (at_put hi (by omega)).trans (h.trans (getp hi (by omega)).symm)⟩⟩

/- New proofs begin here. Cuts are measured from the left, depths from the right.
   We count pairs so that distinct letters at the final gap count separately. -/
abbrev Trial := ℕ × Fin 3
variable {D h q : ℕ} {u₁ u₂ : Trial} {T : Finset Trial}

def Local (w : W) (D m : ℕ) (u : Trial) : Prop :=
  u.1 ≤ w.length ∧ w.length ≤ u.1 + D ∧
  ∀ a p, p < m → ¬Square (put w u.1 u.2) a p

/-- A backward match reaching from n+1-p up to the cut, with mismatch at the cut. -/
structure Block (w : W) (D : ℕ) (u : Trial) (p : ℕ) : Prop where
  inside : u.1 ≤ w.length
  depth : w.length ≤ u.1 + D
  large : D < p
  fits : 2*p ≤ w.length + 1
  before : ∀ t, w.length + 1 ≤ t + p → t < u.1 → w[t-p]? = w[t]?
  atCut : w[u.1-p]? = some u.2
  different : u.1 < w.length → some u.2 ≠ w[u.1]?

theorem blocked (hs : squareFree w) (hm : D < m) (hm' : 1 < m)
    (ok : Local w D m u₁) (no : ¬squareFree (put w u₁.1 u₁.2)) :
    ∃ p, m ≤ p ∧ Block w D u₁ p := by
  obtain ⟨hi,hd,short⟩ := ok
  rw [test_iff] at no
  obtain ⟨a,no⟩ := not_forall.mp no
  obtain ⟨p,no⟩ := not_forall.mp no
  have sq := Classical.not_not.mp no
  have ge := le_of_not_gt (fun lt => short a p lt sq)
  obtain ⟨_,hr⟩ := through_cut hs hi sq
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  refine ⟨p,ge,hi,hd,by omega,by omega,?_,?_,(avoid_neighbors hi (fun a => short a 1 hm')).2⟩
  · intro l hl lt
    exact (getp hi (by omega)).symm.trans
      ((E (l-p-a) (by omega)).trans (getp hi (by omega)))
  · exact (getp hi (by omega)).symm.trans
      ((E (u₁.1-p-a) (by omega)).trans (at_put hi (by omega)))

theorem same_period (x : Block w D u₁ p) (y : Block w D u₂ p) : u₁ = u₂ := by
  have mono {u v : Trial} (b : Block w D u p) (c : Block w D v p) : v.1 ≤ u.1 := by
    have := b.depth
    have := b.large
    have := c.inside
    by_contra! lt
    exact b.different (by omega) (b.atCut.symm.trans (c.before _ (by omega) lt))
  have e := le_antisymm (mono y x) (mono x y)
  refine Prod.ext e (Option.some.inj ?_)
  rw [← x.atCut, ← y.atCut, e]

/-- Two distinct failed trials force doubling of the excess over the depth. -/
theorem doubling (hs : squareFree w) (x : Block w D u₁ p) (y : Block w D u₂ q)
    (ne : u₁ ≠ u₂) (le : p ≤ q) : 2*(p-D) ≤ q-D := by
  have : p ≠ q := by
    rintro rfl
    exact ne (same_period x y)
  have := x.depth
  have := y.depth
  have := x.large
  have := y.fits
  by_contra! bad
  -- The two copies of [n+1-p,n-D) agree for at least q-p places.
  apply test_iff.mp hs (w.length + 1 - p - q) (q-p)
  refine ⟨by omega,by omega,fun t ht => ?_⟩
  let l := w.length + 1 - p + t
  have eq := (y.before l (by unfold l; omega) (by unfold l; omega)).trans
    (x.before l (by unfold l; omega) (by unfold l; omega)).symm
  rw [show w.length + 1 - p - q + t = l - q by unfold l; omega,
      show w.length + 1 - p - q + (q-p) + t = l - p by unfold l; omega]
  exact eq

/-- The full length must pay for a geometric progression of periods. -/
theorem exponential {D h : ℕ} {T : Finset Trial} (hs : squareFree w) (ne : T.Nonempty)
    (all : ∀ u ∈ T, ∃ p, D+h ≤ p ∧ Block w D u p) :
    2*D + 2^T.card * h ≤ w.length + 1 := by
  classical
  have existsP : ∃ p, ∃ u ∈ T, D+h ≤ p ∧ Block w D u p := by
    obtain ⟨u,hu⟩ := ne
    obtain ⟨p,b⟩ := all u hu
    exact ⟨p,u,hu,b⟩
  let p := Nat.find existsP
  obtain ⟨u,hu,lo,x⟩ : ∃ u ∈ T, D+h ≤ p ∧ Block w D u p := Nat.find_spec existsP
  have card := Finset.card_erase_add_one hu
  rw [← card, Nat.pow_succ, Nat.mul_assoc]
  rcases (T.erase u).eq_empty_or_nonempty with e|ne'
  · rw [e, Finset.card_empty, Nat.pow_zero, Nat.one_mul]
    have := x.fits
    omega
  · apply exponential (D := D) (h := 2*h) (T := T.erase u) hs ne'
    intro v hv
    obtain ⟨nv,mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨q,hq,y⟩ := all v mem
    have le : p ≤ q := Nat.find_min' existsP ⟨v,mem,hq,y⟩
    have := doubling hs x y (Ne.symm nv) le
    exact ⟨q,by omega,y⟩
termination_by T.card
decreasing_by omega


/-- Starting at depth D and reading leftwards, copy the first L letters
    at offset p, then repeat with the entire enlarged interval. This
    describes disjoint copies at all subset sums of b successive offsets. -/
inductive Copies (w : W) (D : ℕ) : ℕ → ℕ → Prop where
  | base {L} (fit : D + L ≤ w.length) : Copies w D L 0
  | extend {L p b} (sep : L ≤ p)
      (eqs : ∀ j < L, w[w.length-1-D-j-p]? = w[w.length-1-D-j]?)
      (rest : Copies w D (L+p) b) : Copies w D L (b+1)

/-- The endpoint matches nest if the first period has enough slack. -/
theorem nested {D L : ℕ} {T : Finset Trial} (hs : squareFree w) (ne : T.Nonempty)
    (all : ∀ u ∈ T, ∃ p, L + T.card * D + 1 ≤ p ∧ Block w D u p) :
    Copies w D L T.card := by
  classical
  have existsP : ∃ p, ∃ u ∈ T, L + T.card * D + 1 ≤ p ∧ Block w D u p := by
    obtain ⟨u,hu⟩ := ne
    obtain ⟨p,b⟩ := all u hu
    exact ⟨p,u,hu,b⟩
  let p := Nat.find existsP
  obtain ⟨u,hu,lo,x⟩ : ∃ u ∈ T, L + T.card * D + 1 ≤ p ∧ Block w D u p :=
    Nat.find_spec existsP
  have card := Finset.card_erase_add_one hu
  rw [← card, Nat.add_mul, Nat.one_mul] at lo
  have fit := x.fits
  have depth := x.depth
  rw [← card]
  refine Copies.extend (p := p) (by omega) ?_ ?_
  · intro j hj
    exact x.before _ (by omega) (by omega)
  rcases (T.erase u).eq_empty_or_nonempty with e|ne'
  · rw [e, Finset.card_empty]
    exact Copies.base (by omega)
  · apply nested (D := D) (L := L+p) (T := T.erase u) hs ne'
    intro v hv
    obtain ⟨nv,mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨q,hq,y⟩ := all v mem
    have le : p ≤ q := Nat.find_min' existsP ⟨v,mem,hq,y⟩
    have := doubling hs x y (Ne.symm nv) le
    exact ⟨q,by omega,y⟩
termination_by T.card
decreasing_by omega

theorem copies_of_failure {L : ℕ} (hs : squareFree w) (ne : T.Nonempty)
    (hm : D < m) (hm' : 1 < m) (room : L + T.card * D + 1 ≤ m)
    (ok : ∀ u ∈ T, Local w D m u)
    (no : ∀ u ∈ T, ¬squareFree (put w u.1 u.2)) :
    Copies w D L T.card := by
  apply nested hs ne
  intro u hu
  obtain ⟨p,ge,x⟩ := blocked hs hm hm' (ok u hu) (no u hu)
  exact ⟨p,le_trans room ge,x⟩

#print axioms copies_of_failure
#check copies_of_failure

def Pool (w : W) (D h : ℕ) (T : Finset Trial) : Prop :=
  0 < h ∧ 1 < D+h ∧ T.Nonempty ∧ w.length + 1 < 2*D + 2^T.card*h ∧
  ∀ u ∈ T, Local w D (D+h) u

theorem survives (hs : squareFree w) (rich : Pool w D h T) :
    ∃ u ∈ T, squareFree (put w u.1 u.2) = true := by
  obtain ⟨pos,hm,ne,lt,ok⟩ := rich
  by_contra no
  apply (not_lt_of_ge (exponential (D := D) (h := h) hs ne ?_)) lt
  exact fun u hu => blocked hs (by omega) hm (ok u hu) (fun good => no ⟨u,hu,good⟩)

/-- The test is local. It suffices to check a suffix of the trial word of length
    at most D+2*(m-1), including the newly inserted letter. -/
theorem window (hs : squareFree w) (hi : u₁.1 ≤ w.length) (hd : w.length ≤ u₁.1+D)
    (ok : squareFree ((put w u₁.1 u₁.2).drop (w.length + 1 - (D+2*(m-1))))) :
    Local w D m u₁ := by
  refine ⟨hi,hd,?_⟩
  intro a p lt sq
  obtain ⟨_,r⟩ := through_cut hs hi sq
  obtain ⟨hp,he,E⟩ := sq
  let k := w.length + 1 - (D+2*(m-1))
  have le : k ≤ a := by unfold k; omega
  apply test_iff.mp ok (a-k) p
  refine ⟨hp,by rw [List.length_drop]; omega,fun t ht => ?_⟩
  rw [List.getElem?_drop, List.getElem?_drop, show k+(a-k+t) = a+t by omega,
      show k+(a-k+p+t) = a+p+t by omega]
  exact E t ht

def scan (w : W) (d : ℕ) : Option W :=
  ((List.finRange 3).map fun c => put w (w.length-d) c).find? squareFree

/-- The actual ordered scan succeeds within D and preserves the earlier prefix. -/
theorem advance (hs : squareFree w) (rich : Pool w D h T) :
    ∃ v, step w = some v ∧ squareFree v = true ∧ v.length = w.length+1 ∧
      v.take (w.length-D) = w.take (w.length-D) := by
  obtain ⟨u,hu,good⟩ := survives hs rich
  obtain ⟨hi,hd,_⟩ := rich.2.2.2.2 u hu
  let r := min D w.length + 1
  have yes : ((List.range r).findSome? (scan w)).isSome := by
    apply List.findSome?_isSome_iff.mpr
    refine ⟨w.length-u.1,List.mem_range.mpr (by unfold r; omega),?_⟩
    apply List.find?_isSome.mpr
    exact ⟨_,List.mem_map.mpr ⟨u.2,List.mem_finRange _,congrArg
      (fun i => put w i u.2) (by omega : w.length - (w.length - u.1) = u.1)⟩,good⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨l,d,s,e,hit,_⟩ := List.findSome?_eq_some_iff.mp hv
  have mem : d ∈ List.range r := by rw [e]; simp
  have bound := List.mem_range.mp mem
  have free := List.find?_some hit
  refine ⟨v,?_,free,?_⟩
  · change (List.range (w.length+1)).findSome? (scan w) = some v
    rw [show w.length+1 = r + (w.length+1-r) by unfold r; omega,
        List.range_add, List.findSome?_append, hv]
    rfl
  · obtain ⟨c,_,defv⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    change put w (w.length-d) c = v at defv
    rw [← defv]
    refine ⟨size_put (by omega),?_⟩
    have le : w.length-D ≤ w.length-d := by unfold r at bound; omega
    unfold put
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left le]

/-- Only the supply of local trials along the specified orbit is assumed.
    The depth, offset and set may vary at each time. -/
theorem infinite_of_pools
    (supply : ∀ n w, word n = some w → ∃ D h T, Pool w D h T) :
    ∀ n : ℕ, (word n).isSome = true := by
  intro n
  suffices ∃ w, word n = some w ∧ squareFree w = true by
    obtain ⟨w,hw,_⟩ := this
    simp [hw]
  induction n with
  | zero => exact ⟨[],rfl,by decide⟩
  | succ n ih =>
    obtain ⟨w,hw,free⟩ := ih
    obtain ⟨D,h,T,rich⟩ := supply n w hw
    obtain ⟨v,hv,hf,_⟩ := advance free rich
    exact ⟨v,by rw [word,hw,Option.bind_some,hv],hf⟩

#print axioms doubling
#print axioms exponential
#print axioms window
#print axioms advance
#print axioms infinite_of_pools
#check infinite_of_pools
end Nonchalant

/- Counterexample to the arbitrary-initial-word criterion of Grytczuk,
   Kordulewski and Pawlik, JIS 24 (2021), Conjecture 11. -/
namespace Seed
open OMA.S_nonchalant_words_three_letters

abbrev W := List (Fin 3)

/-- All distinct square-free extensions at the strictly internal gaps 1,...,n-1. -/
def internal (w : W) : List W :=
  (((List.range (w.length-1)).flatMap fun i =>
    (List.finRange 3).map fun c => w.take (i+1) ++ (c :: w.drop (i+1))).filter
    squareFree).eraseDups

def orbit (s : W) : ℕ → Option W
  | 0 => some s
  | k+1 => (orbit s k).bind step

def start : W := [2,0,1,2]
def nextSeed : W := [2,0,1,2,0]
def terminal : W := [2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1]

def Conjecture11 : Prop := ∀ s : W, squareFree s = true → 2 < (internal s).length →
    ∀ k, (orbit s k).isSome = true

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem start_ok : squareFree start = true ∧ (internal start).length = 3 ∧
    step start = some nextSeed ∧ squareFree nextSeed = true ∧
    (internal nextSeed).length = 4 := by decide +kernel

theorem reached : orbit start 21 = some terminal := by decide +kernel

theorem terminal_blocked : squareFree terminal = true ∧ step terminal = none := by
  decide +kernel

theorem stops : orbit start 22 = none := by
  rw [orbit,reached,Option.bind_some,terminal_blocked.2]

theorem refutation : ¬ Conjecture11 := by
  intro h
  have yes := h start start_ok.1 (by rw [start_ok.2.1]; decide) 22
  rw [stops] at yes
  contradiction

theorem different_start : word 4 = some [0,1,0,2] ∧ word 4 ≠ some start := by
  decide +kernel

#print axioms start_ok
#print axioms reached
#print axioms terminal_blocked
#print axioms refutation
#print axioms different_start
end Seed
