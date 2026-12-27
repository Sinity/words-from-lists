module

public import Deletions.Witness
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Few letters are not enough, and distance between equal blocks is

`few_letters`: a word of length `k+4` over `k+2` letters has a square after some `k` deletions.

`transfer`: if equal blocks of length `m` always start at distance greater than `m (3k/2 + 1)`
(the fraction is rounded down), no `k` deletions produce a square. `sharp`: if the distance may
also be equal to this number, the statement is false, for every `k`.
-/
namespace Bounds
open Witness WordBasics Finset
variable {α : Type} {w : List α} {k r : ℕ} {a b : ℕ → ℕ}

/-! ## Lower bound -/

theorem few_letters (S : Finset α) (small : S.card ≤ k+2) (mem : ∀ x ∈ w, x ∈ S)
    (long : k+4 ≤ w.length) : Bad w k := by
  classical
  by_cases near : ∃ i j, i < j ∧ j < w.length ∧ j ≤ i+k+1 ∧ w[i]? = w[j]?
  · obtain ⟨i,j,ij,jl,gap,eq⟩ := near
    refine Hit.bad (r:=0) (a:=fun _ => i) (b:=fun _ => j) ⟨?_,?_,ij,jl,fun _ _ => eq,by omega⟩ <;>
      intro m hm <;> omega
  push Not at near
  have rep (i : ℕ) (hi : i ≤ 1) : w[i]? = w[i+(k+2)]? := by
    let f : ℕ → α := fun d => if h : i+d < w.length then w[i+d] else w[i]
    have maps : ∀ d ∈ range (k+3), f d ∈ S := by
      intro d _
      unfold f
      split <;> exact mem _ (List.getElem_mem _)
    obtain ⟨d,hd,e,he,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [card_range]; omega) maps
    rw [mem_range] at hd he
    have dl : i+d < w.length := by omega
    have el : i+e < w.length := by omega
    have eq' : w[i+d]? = w[i+e]? := by
      unfold f at eq
      rw [dite_eq_left dl,dite_eq_left el] at eq
      rw [List.getElem?_eq_getElem dl,List.getElem?_eq_getElem el,eq]
    rcases lt_or_gt_of_ne ne with lt | lt
    · by_cases far : i+e ≤ i+d+k+1
      · exact (near _ _ (by omega) el far eq').elim
      · obtain rfl : d = 0 := by omega
        obtain rfl : e = k+2 := by omega
        exact eq'
    · by_cases far : i+d ≤ i+e+k+1
      · exact (near _ _ (by omega) dl far eq'.symm).elim
      · obtain rfl : e = 0 := by omega
        obtain rfl : d = k+2 := by omega
        exact eq'.symm
  refine Hit.bad (r:=1) (a:=fun i => i) (b:=fun i => i+(k+2)) ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i _; exact Nat.lt_succ_self i
  · intro i _; change i+(k+2) < i+1+(k+2); omega
  · omega
  · omega
  · intro i hi; exact rep i hi
  · omega

/-! ## Distance between equal blocks -/

/-- Equal blocks of length `m ≥ 1` start at distance greater than `m * t`. -/
def Spaced (t : ℕ) (w : List α) : Prop :=
  ∀ i j m : ℕ, i < j → 0 < m → j+m ≤ w.length →
    (∀ n < m, w[i+n]? = w[j+n]?) → i+m*t < j

/-- Breaks among the steps `0, …, n-1`. -/
def breaks (c : ℕ → Prop) [DecidablePred c] : ℕ → ℕ
  | 0 => 0
  | n+1 => breaks c n + if c n then 0 else 1

/-- Number of places in the unbroken run that ends at `n`. -/
def last (c : ℕ → Prop) [DecidablePred c] : ℕ → ℕ
  | 0 => 1
  | n+1 => if c n then last c n + 1 else 1

variable (c : ℕ → Prop) [DecidablePred c]

lemma last_pos (n : ℕ) : 0 < last c n ∧ last c n ≤ n+1 := by
  induction n with
  | zero => simp [last]
  | succ n ih => rw [last]; split <;> omega

lemma last_run (n i : ℕ) (hi : i < n) (h : n < i + last c n) : c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [last] at h
    split at h
    · rename_i hc
      by_cases e : i = n
      · exact e ▸ hc
      · exact ih (by omega) (by omega)
    · omega

lemma runs (M : ℕ) (n : ℕ) (hM : ∀ m ≤ n, last c m ≤ M) :
    n+1 ≤ breaks c n * M + last c n := by
  induction n with
  | zero => simp [breaks,last]
  | succ n ih =>
    have h := ih (fun m hm => hM m (by omega))
    have l := hM n (by omega)
    rw [breaks,last]
    by_cases hc : c n
    · rw [ite_eq_left hc,ite_eq_left hc,Nat.add_zero (breaks c n)]; omega
    · rw [ite_eq_right hc,ite_eq_right hc,Nat.add_mul]; omega

lemma no_breaks (n : ℕ) (h : breaks c n = 0) : last c n = n+1 ∧ ∀ i < n, c i := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    rw [breaks] at h
    split at h
    · rename_i hc
      obtain ⟨e,f⟩ := ih (by omega)
      refine ⟨by rw [last,ite_eq_left hc,e],fun i hi => ?_⟩
      by_cases z : i = n
      · exact z ▸ hc
      · exact f i (by omega)
    · omega

/-- The first run ends at `f`. The first and the last run together contain all places that the
runs between them cannot contain. -/
lemma both_ends (M n : ℕ) (hM : ∀ m ≤ n, last c m ≤ M) :
    ∃ f ≤ n, breaks c f = 0 ∧ (breaks c n = 0 ∨
      n+1+M ≤ (f+1) + breaks c n * M + last c n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl,.inl rfl⟩
  | succ n ih =>
    have l := hM n (by omega)
    obtain ⟨f,fn,zero,alt⟩ := ih (fun m hm => hM m (by omega))
    by_cases hc : c n
    · have eb : breaks c (n+1) = breaks c n := by rw [breaks,ite_eq_left hc,Nat.add_zero]
      have el : last c (n+1) = last c n + 1 := by rw [last,ite_eq_left hc]
      rcases alt with z | alt
      · exact ⟨n+1,le_rfl,eb.trans z,.inl (eb.trans z)⟩
      · exact ⟨f,by omega,zero,.inr (by rw [eb,el]; omega)⟩
    · have eb : breaks c (n+1) = breaks c n + 1 := by rw [breaks,ite_eq_right hc]
      have el : last c (n+1) = 1 := by rw [last,ite_eq_right hc]
      rcases alt with z | alt
      · exact ⟨n,by omega,z,.inr (by rw [eb,el,z]; omega)⟩
      · exact ⟨f,by omega,zero,.inr (by rw [eb,el,Nat.add_mul]; omega)⟩

/-- Unused positions between consecutive places pay for the breaks. -/
lemma breaks_le (ha : Inc a r) (hb : Inc b r) (n : ℕ) (hn : n ≤ r) :
    breaks (fun i => a (i+1) = a i + 1 ∧ b (i+1) = b i + 1) n + 2*n + a 0 + b 0 ≤ a n + b n := by
  induction n with
  | zero => simp [breaks]
  | succ n ih =>
    have h := ih (by omega)
    have := ha n (by omega)
    have := hb n (by omega)
    rw [breaks]
    split
    · omega
    · rename_i no
      have : a (n+1) ≠ a n + 1 ∨ b (n+1) ≠ b n + 1 := by
        by_contra! e
        exact no e
      omega

/-- The run of matched pairs that ends at `n` is a pair of equal blocks. -/
lemma run_far {t : ℕ} (h : Hit w k r a b) (sp : Spaced t w) (n : ℕ) (hn : n ≤ r) :
    let m := last (fun i => a (i+1) = a i + 1 ∧ b (i+1) = b i + 1) n
    a n + m*t < b n := by
  intro m
  obtain ⟨m0,m1⟩ := last_pos (fun i => a (i+1) = a i + 1 ∧ b (i+1) = b i + 1) n
  have line : ∀ d < m, a (n+1-m) + d = a (n+1-m+d) ∧ b (n+1-m) + d = b (n+1-m+d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨e,f⟩ := ih (by omega)
      have s := last_run (fun i => a (i+1) = a i + 1 ∧ b (i+1) = b i + 1) n (n+1-m+d)
        (by omega) (by change n < _ + m; omega)
      obtain ⟨u,v⟩ := s
      rw [show n+1-m+(d+1) = n+1-m+d+1 by omega,u,v]
      omega
  obtain ⟨e,f⟩ := line (m-1) (by omega)
  rw [show n+1-m+(m-1) = n by omega] at e f
  have br := h.right.dist (i:=n) (j:=r) hn le_rfl
  have ar := h.left.dist (i:=n) (j:=r) hn le_rfl
  have b0 := h.right.dist (i:=0) (j:=n) (by omega) hn
  have := h.seam
  have := h.stop
  have key := sp (a (n+1-m)) (b (n+1-m)) m (by omega) m0 (by omega) (by
    intro d hd
    obtain ⟨u,v⟩ := line d hd
    rw [u,v]
    exact h.same _ (by omega))
  omega

theorem transfer (sp : Spaced (3*k/2+1) w) : ¬ Bad w k := by
  intro bad
  obtain ⟨r,a,b,h⟩ := deletion_iff.mp bad
  let c : ℕ → Prop := fun i => a (i+1) = a i + 1 ∧ b (i+1) = b i + 1
  let q := k/2
  have hq : k < 2*q+2 := by unfold q; omega
  rw [show 3*k/2+1 = k+q+1 by unfold q; omega] at sp
  have seam := h.seam
  have span := h.span
  have ar := h.left.dist (i:=0) (j:=r) (by omega) le_rfl
  have br := h.right.dist (i:=0) (j:=r) (by omega) le_rfl
  have far (n : ℕ) (hn : n ≤ r) : a n + last c n * (k+q+1) < b n := run_far h sp n hn
  -- no run is longer than `M`
  let M := (r+k)/(k+q+1)
  have cap : M * (k+q+1) ≤ r+k := Nat.div_mul_le_self _ _
  have short (n : ℕ) (hn : n ≤ r) : last c n ≤ M := by
    have f := far n hn
    have a1 := h.left.dist (i:=0) (j:=n) (by omega) hn
    have b1 := h.right.dist (i:=n) (j:=r) hn le_rfl
    have p := (last_pos c n).1
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    omega
  have count := runs c M r short
  have pay : breaks c r + 2*r + a 0 + b 0 ≤ a r + b r := breaks_le h.left h.right r le_rfl
  have fr := far r le_rfl
  have lr := short r le_rfl
  have lp := (last_pos c r).1
  obtain ⟨f,fle,zero,alt⟩ := both_ends c M r short
  obtain ⟨lf,run⟩ := no_breaks c f zero
  have ff := far f fle
  rw [lf] at ff
  have start : a f = a 0 + f ∧ b f = b 0 + f := by
    clear ff lf zero alt
    induction f with
    | zero => simp
    | succ f ih =>
      obtain ⟨u,v⟩ := ih (by omega) (fun i hi => run i (by omega))
      obtain ⟨x,y⟩ := run f (by omega)
      omega
  obtain ⟨af,bf⟩ := start
  have bk : breaks c r ≤ k := by omega
  generalize hL : last c r = L at *
  generalize hB : breaks c r = B at *
  -- distance of the first pair plus distance of the last pair
  have total : (f+1+L)*(k+q+1) + a 0 + a r + 2 ≤ b 0 + b r := by
    have : (f+1+L)*(k+q+1) = (f+1)*(k+q+1) + L*(k+q+1) := by ring
    omega
  rcases alt with none | alt
  · have e : L = r+1 := by rw [← hL]; exact (no_breaks c r (hB.trans none)).1
    subst e
    nlinarith
  by_cases one : M = 1
  · rw [one] at count lr alt
    have : 2*(k+q+1) ≤ (f+1+L)*(k+q+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have two : 2 ≤ M := by omega
  have ex : M*(k+q+1) = M*k + M*q + M := by ring
  have q2 : 2*q ≤ M*q := Nat.mul_le_mul_right _ two
  have full : M*k + M ≤ r+1 := by omega
  have Bk : B = k := by
    by_contra ne
    have : (B+1)*M ≤ k*M := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k M] at this
    omega
  subst Bk
  rw [Nat.mul_comm B M] at alt count
  have ends : 2*M ≤ f+1+L := by omega
  have low : 2*M*(B+q+1) ≤ (f+1+L)*(B+q+1) := Nat.mul_le_mul_right _ ends
  have ex2 : 2*M*(B+q+1) = 2*(M*B) + 2*(M*q) + 2*M := by ring
  omega

/-! ## The distance cannot be smaller

The word is two copies of `0, a 1, ..., a k`, with new letters in the first `k/2` gaps of the
second copy and in the other gaps of the first copy. -/

/-- The letter at position `p`. Here `q = k/2`. -/
def letter (k q p : ℕ) : ℕ :=
  if p < 2*k+1-q then p
  else if p ≤ 2*k+1+q then (if (p-(2*k+1-q))%2 = 0 then (p-(2*k+1-q))/2 else p)
  else 2*(p-(2*k+1))-q

def example_ (k : ℕ) : List ℕ := (List.range (3*k+2)).map (letter k (k/2))

lemma letter_far {k q p p' : ℕ} (h1 : 2*q ≤ k) (h2 : k ≤ 2*q+1) (lt : p < p') (l : p' < 3*k+2)
    (e : letter k q p = letter k q p') : p+(k+q+1) ≤ p' := by
  unfold letter at e
  split_ifs at e <;> omega

lemma letter_two {k q p p' : ℕ} (h1 : 2*q ≤ k) (h2 : k ≤ 2*q+1) (lt : p < p')
    (l : p'+1 < 3*k+2) (e : letter k q p = letter k q p')
    (e' : letter k q (p+1) = letter k q (p'+1)) : False := by
  unfold letter at e e'
  split_ifs at e e' <;> omega

lemma example_get {k p : ℕ} (h : p < 3*k+2) : (example_ k)[p]? = some (letter k (k/2) p) := by
  simp [example_,h]

theorem sharp (k : ℕ) : Bad (example_ k) k ∧
    ∀ i j m : ℕ, i < j → 0 < m → j+m ≤ (example_ k).length →
      (∀ n < m, (example_ k)[i+n]? = (example_ k)[j+n]?) → i+m*(3*k/2+1) ≤ j := by
  have h1 : 2*(k/2) ≤ k := by omega
  have h2 : k ≤ 2*(k/2)+1 := by omega
  have len : (example_ k).length = 3*k+2 := by simp [example_]
  constructor
  · generalize hq : k/2 = q at h1 h2
    refine Hit.bad (r:=k) (a:=fun i => if i ≤ q then i else 2*i-q)
      (b:=fun i => 2*k+1-q+i+min i q) ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i _; dsimp only; split_ifs <;> omega
    · intro i _; dsimp only; omega
    · split_ifs <;> omega
    · omega
    · intro i hi
      rw [example_get (by split_ifs <;> omega),example_get (by omega),hq]
      congr 1
      unfold letter
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro i j m ij m0 jm eq
    rw [len] at jm
    have at' (n : ℕ) (hn : n < m) : letter k (k/2) (i+n) = letter k (k/2) (j+n) := by
      have := eq n hn
      rwa [example_get (by omega),example_get (by omega),Option.some.injEq] at this
    by_cases one : m = 1
    · subst one
      have := letter_far h1 h2 ij (by omega) (at' 0 m0)
      omega
    · exact (letter_two h1 h2 ij (by omega) (at' 0 m0) (at' 1 (by omega))).elim

end Bounds
