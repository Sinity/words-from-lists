import SquareFree.Core

/-!
# The root crossing fee against the ternary count

Every good ternary history of nine letters has at most `28/3 * rate13 n * W n` continuations of
length `n`, for `n = 3` and all `n ≥ 6`. The finite rows are those of `Q22.book`.
-/

namespace SquareFreeLists.RootedAdaptive
open Finset Reversal SquareFreeLists.Pure Transport PriceSupport Canonical

/-- The rate of `rate13` in thousandths. -/
def milli (n : ℕ) : ℕ :=
  if n = 4 ∨ n = 5 then 0 else if n = 6 then 70 else if n = 9 then 64 else 75

theorem milli_eq (n : ℕ) : rate13 n = (milli n : ℝ) / 1000 := by
  unfold rate13 milli
  split_ifs <;> norm_num

def rowTest (u : List ℕ) : Bool :=
  decide (Q22.hi u ≤ 70000000) &&
  (List.range 22).all fun n =>
    decide (n < 3 ∨ n = 4 ∨ n = 5) || decide (3000 * Q22.count u n * Q22.d ≤ 28 * milli n * Q22.W n)

def nineTest : Bool := (grow [0,1] 11).all fun u => decide (u.length ≠ 9) || rowTest u

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem nineTest_ok : nineTest = true := by decide +kernel

open scoped Classical
variable {α : Type} {σ : Scaling.Scales}

theorem nine_letters (hb : Sound σ Q22.book) (hc : σ.cut = 22) (hK : σ.K = 100000000)
    (hw : ∀ j, j < 22 → (Q22.W j : ℝ) = 270964795978980 * σ.W j)
    {s : List α} (hs : s.toFinset.card ≤ 3) (hl : s.length = 9) (n : ℕ) (hn : n = 3 ∨ 6 ≤ n) :
    3 * value s n ≤ 28 * (rate13 n * σ.W n) := by
  have hWn := σ.hW n
  have hr := rate13_nonneg n
  by_cases hg : Good s
  swap
  · rw [value_bad hg]
    have := mul_nonneg hr hWn.le
    linarith
  have hv := valid_key hs hg (by omega) (by omega)
  have ht := List.all_eq_true.mp nineTest_ok _ (valid_mem hv)
  have h9 : ((key s).map Fin.val).length = 9 := by rw [List.length_map,key_length hs,hl]
  simp only [h9,ne_eq,not_true_eq_false,decide_false,Bool.false_or,rowTest,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true] at ht
  rw [value_eq_key hs]
  by_cases h : n < 22
  · rw [hb.exact _ hv n (hc ▸ h)]
    have hx := (ht.2 n h).resolve_left (by omega)
    have hx' : (3000 : ℝ) * (Q22.book.count (key s) n : ℝ) * 270964795978980 ≤
        28 * milli n * Q22.W n := by exact_mod_cast hx
    rw [hw n h] at hx'
    rw [milli_eq]
    linarith
  · have hh := (hb.band _ hv n (by omega)).2
    have hhi : (Q22.book.hi (key s) : ℝ) ≤ 70000000 := by exact_mod_cast ht.1
    rw [hK] at hh
    have : (Q22.book.hi (key s) : ℝ) / (100000000 : ℕ) * σ.W n ≤ 0.7 * σ.W n := by
      apply mul_le_mul_of_nonneg_right _ hWn.le
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      linarith
    rw [rate13_long n (by omega)]
    linarith

/-- The same bound for every longer ternary word. -/
theorem long_word (hb : Sound σ Q22.book) (hc : σ.cut = 22) (hK : σ.K = 100000000)
    (hw : ∀ j, j < 22 → (Q22.W j : ℝ) = 270964795978980 * σ.W j)
    {s : List α} (hs : s.toFinset.card ≤ 3) (hl : 9 ≤ s.length) (n : ℕ) (hn : n = 3 ∨ 6 ≤ n) :
    3 * value s n ≤ 28 * (rate13 n * σ.W n) := by
  have hd : s.drop (s.length-9) <:+ s := List.drop_suffix _ _
  have h := nine_letters hb hc hK hw ((card_le_card (subset_finset hd.subset)).trans hs)
    (by rw [List.length_drop]; omega) n hn
  linarith [value_suffix_le hd n]

/-! ## The total ternary count -/

private theorem renamed (π : Equiv.Perm Letter) {s v : List Letter} (h : v.map π = s) (n : ℕ) :
    F s n = F v n := by
  rw [← h,F_relabel]

/-- Split the ternary count by its first three letters. -/
theorem ternary_split (n : ℕ) :
    F ([] : List Letter) (n+3) = 6 * (F ([0,1,0] : List Letter) n + F ([0,1,2] : List Letter) n) := by
  have bad (a b : Letter) (l : List Letter) (h : a = b) (r : List Letter) :
      F (l ++ [a] ++ [b] ++ r) n = 0 := by
    subst h
    exact F_bad (fun hg => hg l [a] r (by simp) (by simp)) n
  have h1 : F ([0,2,0] : List Letter) n = F ([0,1,0] : List Letter) n := renamed (Equiv.swap 1 2) (by decide) n
  have h2 : F ([0,2,1] : List Letter) n = F ([0,1,2] : List Letter) n := renamed (Equiv.swap 1 2) (by decide) n
  have h3 : F ([1,0,1] : List Letter) n = F ([0,1,0] : List Letter) n := renamed (Equiv.swap 0 1) (by decide) n
  have h4 : F ([1,0,2] : List Letter) n = F ([0,1,2] : List Letter) n := renamed (Equiv.swap 0 1) (by decide) n
  have h5 : F ([1,2,1] : List Letter) n = F ([0,1,0] : List Letter) n := renamed (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) n
  have h6 : F ([1,2,0] : List Letter) n = F ([0,1,2] : List Letter) n := renamed (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) n
  have h7 : F ([2,0,2] : List Letter) n = F ([0,1,0] : List Letter) n := renamed (Equiv.swap 1 2 * Equiv.swap 0 1) (by decide) n
  have h8 : F ([2,0,1] : List Letter) n = F ([0,1,2] : List Letter) n := renamed (Equiv.swap 1 2 * Equiv.swap 0 1) (by decide) n
  have h9 : F ([2,1,2] : List Letter) n = F ([0,1,0] : List Letter) n := renamed (Equiv.swap 0 2) (by decide) n
  have h10 : F ([2,1,0] : List Letter) n = F ([0,1,2] : List Letter) n := renamed (Equiv.swap 0 2) (by decide) n
  have l (a b : Letter) : F ([a,a,b] : List Letter) n = 0 := bad a a [] rfl [b]
  have r (a b : Letter) : F ([b,a,a] : List Letter) n = 0 := bad a a [b] rfl []
  have three (f : Letter → ℝ) : ∑ a, f a = f 0 + f 1 + f 2 := by
    rw [show (univ : Finset Letter) = {0,1,2} from by decide,sum_insert (by decide),
      sum_insert (by decide),sum_singleton,add_assoc]
  simp only [F_step,three,List.nil_append,List.cons_append]
  rw [l 0 0,l 0 1,l 0 2,l 1 0,l 1 1,l 1 2,l 2 0,l 2 1,l 2 2,r 1 0,r 2 0,r 0 1,r 2 1,r 0 2,r 1 2,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  ring

private theorem good_letters {v : List Letter} (h : good (v.map Fin.val) = true) : Good v := by
  intro p x y hx he
  refine (good_iff _).mp h (p.map Fin.val) (x.map Fin.val) (y.map Fin.val) (by simpa) ?_
  rw [he]
  simp only [List.map_append]

def totalTest : Bool :=
  (List.range 22).all fun n =>
    (decide (n < 3 ∨ n = 4 ∨ n = 5) || decide (6000 * (Q22.count [0,1,0] (n-3) +
      Q22.count [0,1,2] (n-3)) * Q22.d ≤ 61 * milli n * Q22.W n)) &&
    (decide (n < 19) || decide (10000 * (Q22.count [0,1,0] n + Q22.count [0,1,2] n) * Q22.d ≤
      16790 * Q22.W n))

theorem totalTest_ok : totalTest = true := by decide +kernel

/-- `T_n ≤ 61 * rate13 n * W n` for `n = 3` and `n ≥ 6`. -/
theorem total (hb : Sound σ Q22.book) (hc : σ.cut = 22) (hK : σ.K = 100000000)
    (hw : ∀ j, j < 22 → (Q22.W j : ℝ) = 270964795978980 * σ.W j)
    (hgrow : ∀ j, 26021 * σ.W j ≤ 20000 * σ.W (j+1)) (n : ℕ) (hn : n = 3 ∨ 6 ≤ n) :
    F ([] : List Letter) n ≤ 61 * (rate13 n * σ.W n) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  rw [ternary_split]
  have v0 : Valid [0,1,0] := by
    refine ⟨good_letters (by decide +kernel),by decide +kernel,by decide,by decide⟩
  have v2 : Valid [0,1,2] := by
    refine ⟨good_letters (by decide +kernel),by decide +kernel,by decide,by decide⟩
  have ht (k : ℕ) (hk : k < 22) := List.all_eq_true.mp totalTest_ok k (List.mem_range.mpr hk)
  have ex (k : ℕ) (hk : k < 22) : F ([0,1,0] : List Letter) k + F ([0,1,2] : List Letter) k =
      ((Q22.count [0,1,0] k + Q22.count [0,1,2] k : ℕ) : ℝ) := by
    rw [hb.exact _ v0 k (hc ▸ hk),hb.exact _ v2 k (hc ▸ hk)]
    push_cast
    rfl
  by_cases h : m+3 < 22
  · have hx := ht _ h
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] at hx
    have hx := hx.1.resolve_left (by omega)
    have hx' : (6000 : ℝ) * ((Q22.count [0,1,0] m + Q22.count [0,1,2] m : ℕ) : ℝ) *
        270964795978980 ≤ 61 * milli (m+3) * Q22.W (m+3) := by exact_mod_cast hx
    rw [hw _ h,← ex m (by omega)] at hx'
    rw [milli_eq]
    linarith
  · have hs : F ([0,1,0] : List Letter) m + F ([0,1,2] : List Letter) m ≤ 1.679 * σ.W m := by
      by_cases h' : m < 22
      · have hx := ht m h'
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
        have hx := hx.2.resolve_left (by omega)
        have hx' : (10000 : ℝ) * ((Q22.count [0,1,0] m + Q22.count [0,1,2] m : ℕ) : ℝ) *
            270964795978980 ≤ 16790 * Q22.W m := by exact_mod_cast hx
        rw [hw _ h',← ex m h'] at hx'
        linarith
      · have a := (hb.band _ v0 m (by omega)).2
        have b := (hb.band _ v2 m (by omega)).2
        have e0 : Q22.book.hi [0,1,0] = 64172300 := by decide +kernel
        have e2 : Q22.book.hi [0,1,2] = 102146800 := by decide +kernel
        rw [e0,hK] at a
        rw [e2,hK] at b
        push_cast at a b
        linarith [(σ.hW m).le]
    rw [rate13_long _ (by omega)]
    linarith [hgrow m,hgrow (m+1),hgrow (m+2),(σ.hW m).le]

end SquareFreeLists.RootedAdaptive

#print axioms SquareFreeLists.RootedAdaptive.long_word
#print axioms SquareFreeLists.RootedAdaptive.total
