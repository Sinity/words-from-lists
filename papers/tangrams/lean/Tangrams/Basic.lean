import Tangrams.Statement

/-! # Basic facts on cuts and on the maximum and minimum in the definitions

`restore`, `pairs`, `pairLetters` and `evenFactor` are taken from `lean/Tangrams.lean` on the branch
`public/words-from-lists`, commit 364de57d31528ec5931748395180a92f5ea850c8, for any finite type of letters. -/

namespace Tangrams
open List
variable {α β : Type*}

/-! ## Cuts -/

theorem Cut.mono {w : List α} {k l : ℕ} (h : Cut w k) (hl : k ≤ l) : Cut w l :=
  let ⟨ps, u, v, h1, h2, h3, h4⟩ := h
  ⟨ps, u, v, h1, h2, by omega, h4⟩

theorem Avoids.anti {w : List α} {k l : ℕ} (h : Avoids w l) (hl : k ≤ l) : Avoids w k :=
  fun a f z e hc => h a f z e (hc.mono hl)

theorem Avoids.of_append {x y z : List α} {k : ℕ} (h : Avoids (x ++ y ++ z) k) : Avoids y k := by
  rintro a f e rfl hc
  exact h (x ++ a) f (e ++ z) (by simp) hc

theorem Avoids.left {x y : List α} {k : ℕ} (h : Avoids (x ++ y) k) : Avoids x k :=
  Avoids.of_append (x := []) (z := y) (by simpa using h)

theorem Admits.anti {q k l : ℕ} (h : Admits q l) (hl : k ≤ l) : Admits q k := fun n =>
  let ⟨w, h1, h2⟩ := h n
  ⟨w, h1, h2.anti hl⟩

theorem Cut.ne_nil {w : List α} {k : ℕ} (h : Cut w k) : w ≠ [] := by
  obtain ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  rintro rfl
  have := h4.flatten
  rw [h1, flatten_append] at this
  have := this.nil_eq
  simp_all

theorem Cut.map {w : List α} {k : ℕ} (f : α → β) (h : Cut w k) : Cut (w.map f) k := by
  obtain ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨ps.map (List.map f), u.map (List.map f), v.map (List.map f), ?_, ?_, by simpa using h3, ?_, ?_, ?_⟩
  · rw [← map_flatten, h1]
  · simpa using h2
  · simpa using h4.map (List.map f)
  · rw [← map_flatten, ← map_flatten, h5]
  · rw [← map_flatten]; simpa using h6

theorem Cut.of_map {w : List α} {k : ℕ} {f : α → β} (hf : Function.Injective f)
    (h : Cut (w.map f) k) : Cut w k := by
  have hw : w ≠ [] := by
    have := h.ne_nil
    simpa using this
  have : Nonempty α := ⟨w.head hw⟩
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  have := h.map g
  rwa [map_map, hg.comp_eq_id, map_id] at this

theorem Avoids.map {w : List α} {k : ℕ} {f : α → β} (hf : Function.Injective f) (h : Avoids w k) :
    Avoids (w.map f) k := by
  intro a x z e hc
  obtain ⟨y, z', rfl, h1, rfl⟩ := map_eq_append_iff.mp e
  obtain ⟨a', x', rfl, rfl, rfl⟩ := map_eq_append_iff.mp h1
  exact h a' x' z' rfl (hc.of_map hf)

/-- Admissible words may be written with any type of `q` letters. -/
theorem admits_of [Fintype α] {q k : ℕ} (hq : Fintype.card α ≤ q)
    (h : ∀ n : ℕ, ∃ w : List α, n ≤ w.length ∧ Avoids w k) : Admits q k := by
  intro n
  obtain ⟨w, h1, h2⟩ := h n
  let f : α → Fin q := fun a => Fin.castLE hq (Fintype.equivFin α a)
  have hf : Function.Injective f := (Fin.castLE_injective hq).comp (Fintype.equivFin α).injective
  exact ⟨w.map f, by simpa using h1, h2.map hf⟩

theorem Admits.mono {p q k : ℕ} (h : Admits p k) (hq : p ≤ q) : Admits q k :=
  admits_of (α := Fin p) (by simpa using hq) h

/-! ## Even words -/

/-- Every letter occurs an even number of times. -/
def EvenWord [DecidableEq α] (w : List α) : Prop := ∀ a, w.count a % 2 = 0

theorem Cut.even [DecidableEq α] {w : List α} {k : ℕ} (h : Cut w k) : EvenWord w := by
  obtain ⟨ps, u, v, h1, h2, h3, h4, h5, h6⟩ := h
  intro a
  rw [← h1, h4.flatten.count_eq, flatten_append, count_append, h5]
  omega

theorem pairs (l : List α) :
    ∃ p r : List α, l.Perm (p ++ p ++ r) ∧ r.Nodup := by
  classical
  induction l with
  | nil => exact ⟨[], [], .nil, .nil⟩
  | cons a l ih =>
    obtain ⟨p,r,h,hr⟩ := ih
    by_cases ha : a ∈ r
    · obtain ⟨s,t,e⟩ := List.append_of_mem ha
      subst r
      refine ⟨a :: p, s ++ t, ?_, ?_⟩
      · have u := (List.perm_middle (a := a) (l₁ := s) (l₂ := t))
        have v := (List.perm_middle (a := a) (l₁ := p) (l₂ := s ++ t))
        apply Perm.trans (h.cons a)
        simp only [cons_append, append_assoc]
        apply Perm.cons
        exact ((u.append_left p).trans v).append_left p
      · exact hr.sublist ((List.sublist_cons_self a t).append_left s)
    · refine ⟨p, a :: r, (h.cons a).trans ?_, nodup_cons.mpr ⟨ha,hr⟩⟩
      exact perm_middle.symm

theorem pairLetters [DecidableEq α] (w : List α) (he : EvenWord w) :
    ∃ s, w.Perm (s ++ s) := by
  obtain ⟨s,r,h,hr⟩ := pairs w
  refine ⟨s, ?_⟩
  cases r with
  | nil => simpa using h
  | cons a t =>
    have ha := nodup_iff_count_eq_one.mp hr a (by simp : a ∈ a :: t)
    specialize he a
    rw [h.count_eq, count_append, count_append, ha] at he
    omega

/-- Cut a word into its letters. -/
def singles (w : List α) : List (List α) := w.map (fun a => [a])

@[simp] theorem flatten_singles (w : List α) : (singles w).flatten = w := by
  induction w <;> simp_all [singles]

@[simp] theorem length_singles (w : List α) : (singles w).length = w.length := by simp [singles]

@[simp] theorem singles_append (v w : List α) : singles (v ++ w) = singles v ++ singles w := by
  simp [singles]

@[simp] theorem singles_nil : singles ([] : List α) = [] := rfl

theorem nil_notMem_singles (w : List α) : [] ∉ singles w := by simp [singles]

/-- Pull the groups of pieces back to the original order. -/
theorem restore (l : List (List α)) (g : List (List (List α)))
    (h : l.Perm (g.map flatten)) :
    ∃ ps : List (List α), ps.flatten = l.flatten ∧ ps.Perm g.flatten := by
  have hh : Relation.Comp (· = List.map flatten ·) (· ~ ·) l g := by
    rw [eq_map_comp_perm]
    exact h
  obtain ⟨gs,rfl,hg⟩ := hh
  refine ⟨gs.flatten, ?_, hg.flatten⟩
  clear hg h
  induction gs <;> simp_all

/-- A word with at least `2 ^ q` letters, `q` different ones, contains an even block (Lemma 1). -/
theorem evenFactor [Fintype α] [DecidableEq α] (w : List α) (hw : 2 ^ Fintype.card α ≤ w.length) :
    ∃ a f z : List α, w = a ++ f ++ z ∧ f ≠ [] ∧ f.length ≤ 2 ^ Fintype.card α ∧ EvenWord f := by
  let parity : Fin (2 ^ Fintype.card α + 1) → α → Fin 2 :=
    fun i a => ⟨(w.take i.val).count a % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt parity
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  suffices ∀ i j : Fin (2 ^ Fintype.card α + 1), i.val < j.val → parity i = parity j →
      ∃ a f z : List α, w = a ++ f ++ z ∧ f ≠ [] ∧ f.length ≤ 2 ^ Fintype.card α ∧ EvenWord f by
    rcases lt_or_gt_of_ne hij with h|h
    · exact this i j h he
    · exact this j i h he.symm
  intro u v huv e
  let f := (w.drop u.val).take (v.val - u.val)
  have ht : w.take v.val = w.take u.val ++ f := by
    unfold f
    rw [← take_add, Nat.add_sub_of_le huv.le]
  have hf : f.length = v.val - u.val := by
    simp only [f,length_take,length_drop]; omega
  refine ⟨w.take u.val,f,w.drop v.val,?_,?_,by omega,?_⟩
  · rw [← ht, take_append_drop]
  · intro hn
    rw [hn,length_nil] at hf
    omega
  · intro a
    have hc := congrArg Fin.val (congrFun e a)
    change (w.take u.val).count a % 2 = (w.take v.val).count a % 2 at hc
    rw [ht, count_append] at hc
    omega

end Tangrams
