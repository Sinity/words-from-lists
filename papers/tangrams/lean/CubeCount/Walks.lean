import CubeCount.Covers

/-! # Closed walks in the hypercube

`card_cycles_le`: the number of directed cycles of length `l` in `Q_d` is at most
`2 ^ d * √(l d) ^ l`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- Change one coordinate. -/
def flip {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i (!x i)

section
variable {ι : Type*} [DecidableEq ι]

@[simp] theorem flip_same (i : ι) (x : ι → Bool) : flip i x i = !x i := by simp [flip]

@[simp] theorem flip_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : flip i x j = x j := by simp [flip, h]

@[simp] theorem flip_flip (i : ι) (x : ι → Bool) : flip i (flip i x) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flip_index {i j : ι} {x : ι → Bool} (h : flip i x = flip j x) : i = j := by
  by_contra hne
  have := congrFun h i
  rw [flip_same, flip_ne hne] at this
  simp at this

theorem flip_injective (i : ι) : Function.Injective (flip i) :=
  Function.LeftInverse.injective (flip_flip i)

/-- Words as vectors over `ZMod 2`. -/
def vec (x : ι → Bool) : ι → ZMod 2 := fun i => if x i then 1 else 0

theorem vec_flip (i : ι) (x : ι → Bool) : vec (flip i x) = vec x + Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h
    cases hx : x j <;> simp [vec, hx]
    decide
  · simp [vec, h]
end

variable {d : ℕ}

theorem cube_adj {x y : Fin d → Bool} : (cube d).Adj x y ↔ ∃ i, y = flip i x := by
  change hammingDist x y = 1 ↔ _
  rw [hammingDist, card_eq_one]
  refine exists_congr fun i => ⟨fun h => ?_, fun h => ?_⟩
  · ext j
    have := congrArg (j ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_iff_iff] at this
    by_cases hj : j = i
    · subst hj
      rw [flip_same]
      have := this.mpr rfl
      cases h1 : x j <;> cases h2 : y j <;> simp_all
    · rw [flip_ne hj]
      by_contra h'
      exact hj (this.mp (Ne.symm h'))
  · ext j
    rw [h]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

instance : DecidableRel (cube d).Adj := fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

theorem flip_adj (i : Fin d) (x : Fin d → Bool) : (cube d).Adj x (flip i x) := cube_adj.mpr ⟨i, rfl⟩

theorem card_nbrs (x : Fin d → Bool) : #{y | (cube d).Adj x y} = d := by
  have : (univ.filter fun y => (cube d).Adj x y) = univ.image fun i => flip i x := by
    ext y
    simp [cube_adj, eq_comm]
  rw [this, card_image_of_injective _ fun i j h => flip_index h, card_univ, Fintype.card_fin]

/-- Words in the directions that use every direction an even number of times. -/
def evenWords (d l : ℕ) : Finset (Fin l → Fin d) :=
  univ.filter fun w => ∑ k, (Pi.single (w k) 1 : Fin d → ZMod 2) = 0

theorem card_evenWords_step (d l : ℕ) :
    (evenWords d (l + 2)).card ≤ (l + 1) * d * (evenWords d l).card := by
  -- the last letter occurs earlier, at a position `j`
  have hj : ∀ w ∈ evenWords d (l + 2), ∃ j : Fin (l + 1), w j.castSucc = w (Fin.last _) := by
    intro w hw
    by_contra hn
    push Not at hn
    have h1 := congrFun (mem_filter.mp hw).2 (w (Fin.last _))
    rw [Fin.sum_univ_castSucc, Pi.add_apply, Finset.sum_apply] at h1
    rw [sum_eq_zero fun j _ => by rw [Pi.single_apply, ite_eq_right (hn j).symm]] at h1
    simp at h1
  classical
  let J : (Fin (l + 2) → Fin d) → Fin (l + 1) := fun w =>
    if h : ∃ j : Fin (l + 1), w j.castSucc = w (Fin.last _) then h.choose else 0
  have hJ : ∀ w ∈ evenWords d (l + 2), w (J w).castSucc = w (Fin.last _) := by
    intro w hw
    simp only [J, hj w hw, dite_true]
    exact (hj w hw).choose_spec
  have : (l + 1) * d * (evenWords d l).card =
      ((univ : Finset (Fin (l + 1) × Fin d)) ×ˢ evenWords d l).card := by simp
  rw [this]
  refine card_le_card_of_injOn
    (fun w => ((J w, w (Fin.last _)), fun k => w ((J w).succAbove k).castSucc)) ?_ ?_
  · intro w hw
    have h1 := (mem_filter.mp hw).2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ (J w), hJ w hw] at h1
    refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h2 : (Pi.single (w (Fin.last _)) 1 : Fin d → ZMod 2) +
        Pi.single (w (Fin.last _)) 1 = 0 := by
      rw [← Pi.single_add]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, Pi.single_zero]
    rw [add_right_comm, h2, zero_add] at h1
    exact h1
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ext1 k
    refine Fin.lastCases h2 (fun k => ?_) k
    by_cases hk : k = J w
    · rw [hk, hJ w hw, h1, hJ w' hw', h2]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
      have := congrFun h3 m
      rw [this, h1]

theorem card_evenWords_le (d : ℕ) : ∀ l : ℕ, ((evenWords d l).card : ℝ) ≤ √(l * d) ^ l
  | 0 => by
    have : (evenWords d 0).card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    rw [pow_zero]
    exact_mod_cast this
  | 1 => by
    have : evenWords d 1 = ∅ := by
      ext w
      simp only [evenWords, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      rw [Fin.sum_univ_one] at h
      have := congrFun h (w 0)
      simp at this
    rw [this]
    simp
  | l + 2 => by
    have h1 : ((evenWords d (l + 2)).card : ℝ) ≤ (l + 1) * d * (evenWords d l).card := by
      exact_mod_cast card_evenWords_step d l
    have h2 := card_evenWords_le d l
    have h3 : √((l + 2 : ℕ) * d) ^ (l + 2) = (l + 2 : ℕ) * d * √((l + 2 : ℕ) * d) ^ l := by
      rw [pow_add, Real.sq_sqrt (by positivity), mul_comm]
    rw [h3]
    refine h1.trans ?_
    push_cast
    gcongr
    · linarith
    · refine h2.trans ?_
      gcongr
      linarith

/-- The direction of an edge. -/
noncomputable def dir (x y : Fin d → Bool) (h : (cube d).Adj x y) : Fin d := (cube_adj.mp h).choose

theorem flip_dir {x y : Fin d → Bool} (h : (cube d).Adj x y) : flip (dir x y h) x = y :=
  (cube_adj.mp h).choose_spec.symm

theorem card_cycles_le_words (d l : ℕ) :
    #{c ∈ graphCycles (cube d) | c.supportFinset.card = l} ≤ 2 ^ d * (evenWords d l).card := by
  classical
  have : 2 ^ d * (evenWords d l).card =
      ((univ : Finset (Fin d → Bool)) ×ˢ evenWords d l).card := by simp
  rw [this]
  have hc : ∀ c ∈ {c ∈ graphCycles (cube d) | c.supportFinset.card = l}, ∃ (v : Fin d → Bool)
      (w : Fin l → Fin d), v ∈ c.supportFinset ∧ w ∈ evenWords d l ∧
        ∀ k : Fin l, (c ^ (k + 1 : ℕ)) v = flip (w k) ((c ^ (k : ℕ)) v) := by
    intro c hc
    obtain ⟨h1, hl⟩ := mem_filter.mp hc
    obtain ⟨h2, h3⟩ := mem_graphCycles.mp h1
    obtain ⟨v, hv⟩ := h2.nonempty_supportFinset
    have h4 : ∀ k : ℕ, (cube d).Adj ((c ^ k) v) ((c ^ (k + 1)) v) := by
      intro k
      rw [pow_succ', mul_apply]
      exact h3 _ (pow_apply_mem_supportFinset.mpr hv)
    refine ⟨v, fun k => dir _ _ (h4 k), hv, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      fun k => (flip_dir (h4 k)).symm⟩
    have h5 : ∀ k : ℕ, (Pi.single (dir _ _ (h4 k)) 1 : Fin d → ZMod 2) =
        vec ((c ^ (k + 1)) v) - vec ((c ^ k) v) := by
      intro k
      conv_rhs => rw [← flip_dir (h4 k), vec_flip]
      simp
    rw [Fin.sum_univ_eq_sum_range (fun k => (Pi.single (dir _ _ (h4 k)) 1 : Fin d → ZMod 2)) l,
      sum_congr rfl fun k _ => h5 k, sum_range_sub (fun k => vec ((c ^ k) v))]
    have : c ^ l = 1 := by rw [← hl, ← h2.orderOf, pow_orderOf_eq_one]
    simp [this]
  -- the walk determines the cycle
  have half : ∀ c ∈ {c ∈ graphCycles (cube d) | c.supportFinset.card = l}, ∀ c' : Perm (Fin d → Bool),
      ∀ v ∈ c.supportFinset, (∀ k : ℕ, k ≤ l → (c ^ k) v = (c' ^ k) v) →
      ∀ x ∈ c.supportFinset, c x = c' x := by
    intro c hc c' v hv key x hx
    obtain ⟨h1, hl⟩ := mem_filter.mp hc
    obtain ⟨h2, _⟩ := mem_graphCycles.mp h1
    obtain ⟨k, hk, rfl⟩ := (h2.sameCycle (mem_supportFinset_iff.mp hv)
      (mem_supportFinset_iff.mp hx)).exists_pow_eq'
    rw [h2.orderOf, hl] at hk
    have h3 := key (k + 1) hk
    rw [pow_succ', pow_succ', mul_apply, mul_apply] at h3
    rw [h3, key k hk.le]
  refine card_le_card_of_forall_subsingleton (fun c q => q.1 ∈ c.supportFinset ∧
    ∀ k : Fin l, (c ^ (k + 1 : ℕ)) q.1 = flip (q.2 k) ((c ^ (k : ℕ)) q.1)) ?_ ?_
  · intro c h
    obtain ⟨v, w, h1, h2, h3⟩ := hc c h
    exact ⟨(v, w), mem_product.mpr ⟨mem_univ _, h2⟩, h1, h3⟩
  · rintro ⟨v, w⟩ _ c ⟨hc, h1, h2⟩ c' ⟨hc', h1', h2'⟩
    simp only at h1 h2 h1' h2'
    have key : ∀ k : ℕ, k ≤ l → (c ^ k) v = (c' ^ k) v := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have a := h2 ⟨k, hk⟩
        have b := h2' ⟨k, hk⟩
        simp only at a b
        rw [a, ih (by omega), b]
    have a := half c hc c' v h1 key
    have b := half c' hc' c v h1' fun k hk => (key k hk).symm
    ext1 x
    by_cases hx : x ∈ c.supportFinset
    · exact a x hx
    · by_cases hx' : x ∈ c'.supportFinset
      · exact (b x hx').symm
      · rw [mem_supportFinset_iff, not_not] at hx hx'
        rw [hx, hx']

/-- The number of directed cycles of length `l`. -/
theorem card_cycles_le (d l : ℕ) :
    (#{c ∈ graphCycles (cube d) | c.supportFinset.card = l} : ℝ) ≤ 2 ^ d * √(l * d) ^ l := by
  refine (Nat.cast_le.mpr (card_cycles_le_words d l)).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (card_evenWords_le d l) (by positivity)

end CubeCount
