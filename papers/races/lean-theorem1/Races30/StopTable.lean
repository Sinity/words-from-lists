import Races30.StopPositive

namespace Races.Stopping
open Finset
variable {d : ℕ}

abbrev Rows (d : ℕ) := List (Prefix d × ℤ)

def eval (f : Prefix d → ℤ) (l : Rows d) := (l.map fun z => z.2 * f z.1).sum

@[simp] lemma eval_cons (f : Prefix d → ℤ) (x : Prefix d × ℤ) (xs : Rows d) :
    eval f (x :: xs) = x.2 * f x.1 + eval f xs := by simp [eval]

def merge (x : Prefix d × ℤ) : Rows d → Rows d
  | [] => [x]
  | y :: ys => if List.ofFn x.1 == List.ofFn y.1 then (x.1,x.2+y.2) :: ys else x :: y :: ys

lemma eval_merge (f : Prefix d → ℤ) (x : Prefix d × ℤ) (xs : Rows d) :
    eval f (merge x xs) = x.2 * f x.1 + eval f xs := by
  cases xs with
  | nil => simp [merge,eval]
  | cons y ys =>
    rw [merge]
    split
    · rename_i h
      have e : x.1 = y.1 := List.ofFn_injective (eq_of_beq h)
      simp [e,add_mul,add_assoc]
    · rw [eval_cons]

/-- The new first rank is the outer loop. Older ranks keep their relative
order, so equal retained prefixes are adjacent. Correctness requires no
ordering hypothesis, since each adjacent merge preserves evaluation. -/
def compress (l : Rows d) : Rows d := l.foldr merge []

lemma eval_compress (f : Prefix d → ℤ) (l : Rows d) : eval f (compress l) = eval f l := by
  unfold compress
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,eval_merge,ih,eval_cons]

variable (a b : Pattern (d+1))

def insertRank (u : ℕ) (x : Prefix d × ℤ) : Prefix d × ℤ :=
  (nextKey x.1 u, if fits a x.1 u || fits b x.1 u then 0 else x.2)

def slab (u : ℕ) (l : Rows d) : Rows d :=
  compress ((l.map (insertRank a b u)).filter fun z => z.2 != 0)

def advance (n : ℕ) (l : Rows d) : Rows d :=
  (List.ofFn fun u : Fin (n+1) => slab a b u.val l).flatten

lemma eval_slab (u : ℕ) (f : Prefix d → ℤ) (l : Rows d) :
    eval f (slab a b u l) = eval f (l.map (insertRank a b u)) := by
  have g (t : Rows d) : eval f (t.filter fun z => z.2 != 0) = eval f t := by
    induction t with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.2 = 0 <;> simp [h,ih]
  rw [slab,eval_compress,g]

lemma eval_advance (n : ℕ) (f : Prefix d → ℤ) (l : Rows d) :
    eval f (advance a b n l) = eval (pull a b n f) l := by
  have flat (t : List (Rows d)) : eval f t.flatten = (t.map (eval f)).sum := by
    induction t with
    | nil => rfl
    | cons x xs ih =>
      have add (u v : Rows d) : eval f (u ++ v) = eval f u + eval f v := by simp [eval]
      rw [List.flatten_cons,add,ih,List.map_cons,List.sum_cons]
  rw [advance,flat,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,eval_slab]
  induction l with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [List.map_cons,eval_cons,sum_add_distrib,ih]
    rw [pull,mul_sum]
    congr 1
    apply sum_congr rfl
    intro u _
    unfold insertRank
    dsimp only
    split <;> simp

def table : ℕ → Rows d
  | 0 => [(key (d := d) (m := 0) b,1),(key (d := d) (m := 0) a,-1)]
  | m+1 => advance a b (d+1+m) (table m)

lemma start (v : Pattern (d+1)) (f : Prefix d → ℤ) :
    weighted a b v 0 f = f (key (d := d) (m := 0) v) := by
  have h (π : Pattern (d+1+0)) : lastHit a b v 0 π = true ↔ π = v := by
    rw [spec,formsAt_eq_true_iff]
    have e : shift 0 (up (toWord π)) = up (toWord π) := by funext i; simp [shift]
    rw [e]
    simp only [Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true]
    exact same_toWord_eq
  simp only [weighted,h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem table_correct (m : ℕ) (f : Prefix d → ℤ) : eval f (table a b m) = diff a b m f := by
  induction m generalizing f with
  | zero => simp [table,eval,diff,start,sub_eq_add_neg]
  | succ m ih => rw [table,eval_advance,ih,transfer]

def check (l : Rows d) := l.all (fun z => decide (0 ≤ z.2)) &&
  l.any (fun z => decide (0 < z.2))

lemma check_sound (l : Rows d) (h : check l = true) (f : Prefix d → ℤ)
    (hf : ∀ s, 0 < f s) : 0 < eval f l := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [eval_cons]
    simp only [List.mem_cons] at h
    rcases h with ⟨p,z,hz,g⟩
    have e (y) (hy : y ∈ xs) := p y (.inr hy)
    rcases hz with rfl|hz
    · have nonneg (t : Rows d) (a : ∀ y ∈ t, 0 ≤ y.2) : 0 ≤ eval f t := by
        apply List.sum_nonneg
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact mul_nonneg (a y hy) (hf _).le
      exact add_pos_of_pos_of_nonneg (mul_pos g (hf _)) (nonneg xs e)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (p _ (.inl rfl)) (hf _).le) (ih ⟨e,z,hz,g⟩)

theorem certified (hd : 2 ≤ d) (m : ℕ) (h : check (table a b m) = true) (n : ℕ) (hn : m ≤ n) :
    0 < diff a b n (fun _ => 1) := by
  apply persistent a b hd (m := m) _ n hn _ (fun _ => by decide)
  intro f hf
  let g (s : Prefix d) := max 1 (f s)
  have e (v : Pattern (d+1)) : weighted a b v m g = weighted a b v m f := by
    apply sum_congr rfl
    intro π _
    rw [show g (key (d := d) (m := m) π) = f (key (d := d) (m := m) π) from
      max_eq_right (by have := hf π; omega)]
  have p := check_sound _ h g (fun s => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  rwa [table_correct,diff,e,e] at p

#print axioms certified
end Races.Stopping
