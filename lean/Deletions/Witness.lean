module

public import Deletions.Words

@[expose] public section

/-!
# Squares that appear after deletions

`Hit w k r a b` says that `w` has two increasing rows of `r+1` positions, the first row `a`
before the second row `b`, with equal letters in corresponding places, and that at most `k`
positions between the first and the last of them are not used. `deletion_iff`: such rows exist if
and only if some word obtained from `w` by deleting at most `k` letters contains a square.
The rest of the file describes rows for which `r` is as small as possible.
-/
namespace Witness
open WordBasics List
variable {α : Type} {w : List α} {k r : ℕ} {a b : ℕ → ℕ}

def Bad (w : List α) (k : ℕ) : Prop :=
  ∃ v : List α, v <+ w ∧ w.length ≤ v.length + k ∧ ¬ Good v

def Inc (a : ℕ → ℕ) (r : ℕ) : Prop := ∀ i < r, a i < a (i+1)

lemma Inc.dist (h : Inc a r) {i j : ℕ} (ij : i ≤ j) (jr : j ≤ r) :
    a i + j ≤ a j + i := by
  induction ij with
  | refl => omega
  | step h' ih =>
    have := h _ jr
    specialize ih (by omega)
    simp only [Nat.succ_eq_add_one] at *
    omega

structure Hit (w : List α) (k r : ℕ) (a b : ℕ → ℕ) : Prop where
  left : Inc a r
  right : Inc b r
  seam : a r < b 0
  stop : b r < w.length
  same : ∀ i ≤ r, w[a i]? = w[b i]?
  span : b r + 1 ≤ a 0 + 2*(r+1) + k

lemma bad_hit (h : Bad w k) : ∃ r a b, Hit w k r a b := by
  obtain ⟨v,hv,len,hg⟩ := h
  rw [good_iff] at hg
  push Not at hg
  obtain ⟨s,_|r,hp,hs,eq⟩ := hg
  · omega
  obtain ⟨f,hf⟩ := sublist_iff_exists_orderEmbedding_getElem?_eq.mp hv
  have inside (i : ℕ) (hi : i < v.length) : f i < w.length := by
    by_contra! hn
    have e := hf i
    rw [getElem?_eq_none hn, getElem?_eq_getElem hi] at e
    contradiction
  have shift : Inc f (v.length - 1) := fun i _ => f.strictMono (Nat.lt_succ_self i)
  refine ⟨r,fun i => f (s+i),fun i => f (s+(r+1)+i),
    fun i _ => f.strictMono (by omega), fun i _ => f.strictMono (by omega),
    f.strictMono (by omega), inside _ (by omega), ?_, ?_⟩
  · intro i hi
    rw [← hf, ← hf]
    exact eq i (by omega)
  · have l := shift.dist (i:=0) (j:=s+0) (by omega) (by omega)
    have u := shift.dist (i:=s+(r+1)+r) (j:=v.length-1) (by omega) (by omega)
    have := inside (v.length-1) (by omega)
    omega

lemma Hit.bad (h : Hit w k r a b) : Bad w k := by
  let s := a 0
  let t := s + (r+1)
  let e := t + (r+1)
  let m := e + (w.length - (b r + 1))
  let f := fun i : ℕ => if i < s then i else if i < t then a (i-s)
    else if i < e then b (i-t) else b r + 1 + (i-e)
  have st : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hs : s = a 0 := rfl
    have ht : t = s + (r+1) := rfl
    have he : e = t + (r+1) := rfl
    have ha := h.left
    have hb := h.right
    have seam := h.seam
    by_cases x : i+1 = s
    · simp [f,x,show i < s by omega,show s < t by omega]; omega
    by_cases y : i+1 = t
    · simp [f,y,show ¬i < s by omega,show i < t by omega,show ¬t < s by omega,
        show t < e by omega, show i-s = r by omega, seam]
    by_cases z : i+1 = e
    · simp [f,z,show ¬i < s by omega,show ¬i < t by omega,show i < e by omega,
        show ¬e < s by omega,show ¬e < t by omega,show i-t = r by omega]
    by_cases p : i < s
    · simp [f,p,show i+1 < s by omega]
    by_cases q : i < t
    · simp [f,p,q,show ¬i+1 < s by omega,show i+1 < t by omega,
        show i+1-s = i-s+1 by omega,ha (i-s) (by omega)]
    by_cases u : i < e
    · simp [f,p,q,u,show ¬i+1 < s by omega,show ¬i+1 < t by omega,
        show i+1 < e by omega,show i+1-t = i-t+1 by omega,hb (i-t) (by omega)]
    simp [f,p,q,u,show ¬i+1 < s by omega,show ¬i+1 < t by omega,
      show ¬i+1 < e by omega]
    omega
  have endeq : f m = w.length := by
    have := h.stop
    have me : e ≤ m := by unfold m; omega
    have et : t ≤ e := by unfold e; omega
    have ts : s ≤ t := by unfold t; omega
    simp [f,show ¬m < s by omega,show ¬m < t by omega,show ¬m < e by omega,m]
    omega
  let v := List.ofFn (fun i : Fin m => w[f i.val]'(endeq ▸ st i.isLt))
  have vl : v.length = m := length_ofFn
  have eq (i : ℕ) : v[i]? = w[f i]? := by
    by_cases hi : i < m
    · have hfi := st hi
      rw [endeq] at hfi
      rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem hfi]
      simp [v]
    · have hfi := st.monotone (le_of_not_gt hi)
      rw [endeq] at hfi
      rw [getElem?_eq_none (by omega), getElem?_eq_none hfi]
  refine ⟨v, sublist_iff_exists_orderEmbedding_getElem?_eq.mpr
    ⟨OrderEmbedding.ofStrictMono f st,eq⟩, ?_, ?_⟩
  · have := h.span
    unfold m e t s at vl
    omega
  · intro hg
    apply (good_iff v).mp hg s (r+1)
    refine ⟨by omega,by unfold m e t at vl; omega,?_⟩
    intro i hi
    rw [eq,eq]
    change w[f (s+i)]? = w[f (t+i)]?
    have ht : t = s + (r+1) := rfl
    have he : e = t + (r+1) := rfl
    simp [f,show s+i < t by omega,show ¬t+i < s by omega,show t+i < e by omega,
      h.same i (by omega)]

theorem deletion_iff : Bad w k ↔ ∃ r a b, Hit w k r a b :=
  ⟨bad_hit,fun ⟨_,_,_,h⟩ => h.bad⟩


def Filtered (w : List α) (k : ℕ) : Prop :=
  ∀ i j, i < j → j < w.length → j ≤ i+k+1 → w[i]? ≠ w[j]?

def Least (w : List α) (k r : ℕ) : Prop :=
  ∀ t < r, ∀ c d, ¬Hit w k t c d

lemma minimum (h : Bad w k) : ∃ r a b, Hit w k r a b ∧ Least w k r := by
  classical
  have e := bad_hit h
  obtain ⟨a,b,hab⟩ := Nat.find_spec e
  exact ⟨_,a,b,hab,fun t ht c d H => Nat.find_min e ht ⟨c,d,H⟩⟩

lemma Hit.pos (h : Hit w k r a b) (hf : Filtered w k) : 0 < r := by
  by_contra! hz
  obtain rfl : r = 0 := by omega
  exact hf _ _ h.seam h.stop (by have := h.span; omega) (h.same 0 le_rfl)

lemma Hit.trim (h : Hit w k r a b) (mn : Least w k r) {i : ℕ} (hi : 0 < i)
    (ir : i ≤ r) :
    a i + 2*(r-i+1)+k < b r+1 ∧ a 0 + 2*(r-i+1)+k < b (r-i)+1 := by
  have br := h.right.dist (i:=0) (j:=i) (by omega) ir
  have ar := h.left.dist (i:=r-i) (j:=r) (by omega) le_rfl
  have bb := h.right.dist (i:=r-i) (j:=r) (by omega) le_rfl
  have := h.seam
  have := h.stop
  constructor
  · by_contra! hn
    apply mn (r-i) (by omega) (fun j => a (i+j)) (fun j => b (i+j))
    refine ⟨fun j hj => h.left (i+j) (by omega),fun j hj => h.right (i+j) (by omega),
      ?_,?_,fun j hj => h.same (i+j) (by omega),?_⟩ <;>
      simp only [Nat.add_sub_of_le ir, Nat.add_zero] <;> omega
  · by_contra! hn
    exact mn (r-i) (by omega) a b ⟨fun j hj => h.left j (by omega),
      fun j hj => h.right j (by omega),by omega,by omega,fun j hj => h.same j (by omega),hn⟩

def Profile (p : ℕ → ℕ) (r : ℕ) : Prop :=
  p 0 = 0 ∧ Inc p r ∧ ∀ i, 0 < i → i ≤ r → p i < 2*i

def front (a : ℕ → ℕ) (i : ℕ) := a i - a 0
def back (b : ℕ → ℕ) (r i : ℕ) := b r - b (r-i)

theorem Hit.shape (h : Hit w k r a b) (mn : Least w k r) (hr : 0 < r) :
    b r + 1 = a 0 + 2*(r+1)+k ∧ Profile (front a) r ∧ Profile (back b r) r := by
  have span := h.span
  have first := (h.trim mn (i:=1) (by omega) hr).1
  have d := h.left 0 hr
  change a 0 < a 1 at d
  refine ⟨by omega,⟨by simp [front],?_,?_⟩,by simp [back],?_,?_⟩
  · intro j hj
    have := h.left.dist (Nat.zero_le j) (by omega)
    have := h.left j hj
    unfold front
    omega
  · intro i hi ir
    have := (h.trim mn hi ir).1
    unfold front
    omega
  · intro j hj
    have := h.right.dist (i:=r-j) (j:=r) (by omega) le_rfl
    have h' := h.right (r-(j+1)) (by omega)
    rw [show r-(j+1)+1 = r-j by omega] at h'
    unfold back
    omega
  · intro i hi ir
    have := (h.trim mn hi ir).2
    unfold back
    omega


end Witness
