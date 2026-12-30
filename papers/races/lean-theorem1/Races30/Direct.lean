import Races30.Finite

/-! A short certificate for the contribution at each shift. For a lower
bound, list distinct words with no intervening hit. For an upper bound,
list words with an intervening hit and subtract them from the overlap bound.
Neither list needs to be exhaustive. -/
open MeasureTheory Set
open scoped ENNReal Nat
namespace Races
namespace Direct
variable {k j : ℕ} (a b v : Pattern k)

def middle (π : Pattern (k+j)) : Bool :=
  (List.finRange j).any fun t =>
    decide (0 < t.val) && hitAt k a b t.val π (by omega)

def valid (skip : Bool) (π : Pattern (k+j)) : Bool :=
  hitAt k a b 0 π (by omega) && formsAt k v j π (by omega) &&
    (middle (j := j) a b π == skip)

def event (j : ℕ) :=
  near (hit k (up (toWord a)) (up (toWord b))) (typ k (up (toWord v))) j

def raw (j : ℕ) :=
  lap k j (up (toWord a)) (up (toWord v)) ∪ lap k j (up (toWord b)) (up (toWord v))

lemma transfer {x : ℕ → ℝ} {π : Pattern (k+j)} (h : Same (k+j) x (up (toWord π)))
    (t : ℕ) (ht : t ≤ j) (p : Pattern k) :
    formsAt k p t π (by omega) = true ↔ shift t x ∈ typ k (up (toWord p)) := by
  rw [formsAt_eq_true_iff]
  have hs : Same k (shift t x) (shift t (up (toWord π))) :=
    fun i hi l hl => h (t+i) (by omega) (t+l) (by omega)
  exact ⟨fun e => hs.trans e,fun e => hs.symm.trans e⟩

lemma transfer_hit {x : ℕ → ℝ} {π : Pattern (k+j)} (h : Same (k+j) x (up (toWord π)))
    (t : ℕ) (ht : t ≤ j) :
    hitAt k a b t π (by omega) = true ↔
      shift t x ∈ hit k (up (toWord a)) (up (toWord b)) := by
  simp only [hitAt,Bool.or_eq_true,transfer h t ht,hit,mem_union]

def words (L : List (Pattern (k+j))) :=
  {x | ∃ π ∈ L, Same (k+j) x (up (toWord π))}

lemma covers {s : Bool} (L : List (Pattern (k+j))) (hv : L.all (valid (j := j) a b v s) = true)
    {x} (hx : x ∈ words (k := k) (j := j) L) :
    x ∈ raw a b v j ∧ (x ∈ event a b v j ↔ s = false) := by
  obtain ⟨π,hπ,h⟩ := hx
  have H := List.all_eq_true.mp hv π hπ
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at H
  have ha := (transfer_hit a b h 0 (by omega)).mp H.1.1
  rw [shift_zero] at ha
  have hb := (transfer h j le_rfl v).mp H.1.2
  refine ⟨ha.imp (⟨·,hb⟩) (⟨·,hb⟩),?_⟩
  have hm : middle (j := j) a b π = true ↔
      ∃ i, 0 < i ∧ i < j ∧ shift i x ∈ hit k (up (toWord a)) (up (toWord b)) := by
    simp only [middle,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i.val,hi,i.isLt,(transfer_hit a b h i.val i.isLt.le).mp he⟩
    · rintro ⟨i,hi,hj,he⟩
      exact ⟨⟨i,hj⟩,hi,(transfer_hit a b h i hj.le).mpr he⟩
  rw [H.2] at hm
  simp only [event,near,mem_setOf_eq,ha,hb,true_and,and_true]
  rw [← not_iff_not]
  push Not
  simpa using hm.symm

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

lemma word_mass (L : List (Pattern (k+j))) (hn : L.Nodup) :
    (k ! : ℝ) * (law μ).real (words (k := k) (j := j) L) = L.length * wt k j := by
  classical
  have H := measureReal_of_permPred μ (k+j) (fun π => decide (π ∈ L))
  have e : Finset.univ.filter (fun π => decide (π ∈ L) = true) = L.toFinset := by
    ext; simp
  rw [e,List.toFinset_card_of_nodup hn] at H
  simp only [decide_eq_true_eq] at H
  unfold words wt
  rw [H]
  ring

lemma lower (L : List (Pattern (k+j))) (hn : L.Nodup)
    (hv : L.all (valid (j := j) a b v false) = true) :
    L.length * wt k j ≤ (k ! : ℝ) * (law μ).real (event a b v j) := by
  rw [← word_mass (k := k) (j := j) μ L hn]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx =>
    (covers a b v L hv hx).2.mpr rfl)) (by positivity)

lemma upper (hj : j ≤ k) (L : List (Pattern (k+j))) (hn : L.Nodup)
    (hv : L.all (valid (j := j) a b v true) = true) :
    (k ! : ℝ) * (law μ).real (event a b v j) + L.length * wt k j ≤
      (ovCount a v j : ℝ) * wt k j + (ovCount b v j : ℝ) * wt k j := by
  let U := words (k := k) (j := j) L
  let E := event a b v j
  have he : MeasurableSet E := measurable_near measurable_hit measurable_typ _
  have hd : Disjoint U E := Set.disjoint_left.mpr fun _ hu hx =>
    (by decide : true ≠ false) ((covers a b v L hv hu).2.mp hx)
  have sub : U ∪ E ⊆ raw a b v j := by
    rintro x (hu|⟨h,_,hx⟩)
    · exact (covers a b v L hv hu).1
    · exact h.imp (⟨·,hx⟩) (⟨·,hx⟩)
  rw [← word_mass (k := k) (j := j) μ L hn,add_comm,← mul_add,← measureReal_union hd he]
  refine le_trans ?_ (add_le_add (ov_le_ovCount μ hj a v) (ov_le_ovCount μ hj b v))
  unfold ov
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono sub).trans (measureReal_union_le _ _))
    (by positivity)

#print axioms lower
#print axioms upper
end Direct
end Races
