import CubeCount.Connector
import CubeCount.Cycles

/-! # A large family that can be joined

`exists_family`: from any set of covers of `Q_p` with at most `m` cycles one can select a large part
that satisfies the hypotheses of `join_count` for one small set `S` (Lemma 4.1).
`hamilton_lower`: the resulting lower bound for the number of Hamilton cycles of `Q_(p+1)`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

theorem exists_markers {V : Type*} [Fintype V] [DecidableEq V] {σ : Perm V} (h : ∀ v, σ v ≠ v) :
    ∃ X : Finset V, X.card ≤ σ.cycleFactorsFinset.card ∧ ∀ v, ∃ x ∈ X, σ.SameCycle v x := by
  classical
  have hx : ∀ c ∈ σ.cycleFactorsFinset, ∃ x, x ∈ c.supportFinset := fun c hc =>
    (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, fun v => isEmptyElim v⟩
  choose! x hx using hx
  refine ⟨σ.cycleFactorsFinset.image x, card_image_le, fun v => ?_⟩
  have h1 : σ.cycleOf v ∈ σ.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr (h v))
  exact ⟨_, mem_image_of_mem x h1, (mem_supportFinset_cycleOf_iff.mp (hx _ h1)).1⟩

theorem card_small_sets {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) :
    #{X : Finset V | X.card ≤ m} = ∑ i ∈ range (m + 1), (Fintype.card V).choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (m + 1)) fun X hX => by
    have := (mem_filter.mp hX).2
    simpa using Nat.lt_succ_of_le this]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext X
  have := mem_range.mp hi
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, and_iff_right_iff_imp]
  omega

theorem connector' {p a r j : ℕ} (hp : p = a + 1 + r + (j + 1)) (hr : r + 2 ≤ 2 ^ (j + 1))
    (X : Finset (Fin p → Bool)) : ∃ κ : Perm (Fin p → Bool),
      (∀ x ∈ κ.supportFinset, ∃ i, κ x = flip i x) ∧
      (∀ x ∈ κ.supportFinset, ∀ y ∈ κ.supportFinset, κ.SameCycle x y) ∧ X ⊆ κ.supportFinset ∧
      κ.supportFinset.card ≤ 2 ^ (j + 1) * (2 ^ (a + 1) + X.card * (r + 1)) := by
  subst hp
  exact connector a r j hr X

theorem exists_family {p a r j m s : ℕ} (hp : p = a + 1 + r + (j + 1)) (hr : r + 2 ≤ 2 ^ (j + 1))
    (hs : 2 ^ (j + 1) * (2 ^ (a + 1) + m * (r + 1)) ≤ s)
    (𝒢 : Finset (Perm (Fin p → Bool)))
    (h1 : ∀ σ ∈ 𝒢, ∀ v, (cube _).Adj v (σ v)) (h2 : ∀ σ ∈ 𝒢, σ.cycleFactorsFinset.card ≤ m) :
    ∃ κ : Perm (Fin p → Bool),
      (∀ t ∈ κ.supportFinset, κ t ∈ κ.supportFinset ∧ (cube _).Adj t (κ t)) ∧
      (∀ t ∈ κ.supportFinset, ∀ t' ∈ κ.supportFinset, κ.SameCycle t t') ∧
      κ.supportFinset.card ≤ s ∧ ∃ F ⊆ 𝒢,
        (∀ σ ∈ F, ∀ v, ∃ t ∈ κ.supportFinset, σ.SameCycle v t) ∧
        (∀ σ ∈ F, ∀ σ' ∈ F, ∀ t ∈ κ.supportFinset, σ t = σ' t ∧ σ⁻¹ t = σ'⁻¹ t) ∧
        𝒢.card ≤ (∑ i ∈ range (m + 1), (2 ^ p).choose i) *
          p ^ (2 * s) * F.card := by
  classical
  choose κ k1 k2 k3 k4 using connector' hp hr
  -- markers
  have ex : ∀ σ ∈ 𝒢, ∃ X : Finset (Fin p → Bool), X.card ≤ m ∧ ∀ v, ∃ x ∈ X, σ.SameCycle v x := by
    intro σ hσ
    obtain ⟨X, h3, h4⟩ := exists_markers fun v => (h1 σ hσ v).ne'
    exact ⟨X, h3.trans (h2 σ hσ), h4⟩
  choose! X x1 x2 using ex
  have hS : ∀ Y : Finset (Fin p → Bool), Y.card ≤ m → (κ Y).supportFinset.card ≤ s := fun Y hY =>
    (k4 Y).trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hY) _)).trans hs)
  -- the values next to `S`
  let nb : Finset (Fin p → Bool) → Finset ((Fin p → Bool) → Fin p → Bool) := fun Y =>
    Fintype.piFinset fun v => if v ∈ (κ Y).supportFinset then
      (univ.filter fun w => (cube p).Adj v w) else {v}
  have cnb : ∀ Y : Finset (Fin p → Bool), Y.card ≤ m → (nb Y).card ≤ p ^ s := by
    intro Y hY
    rw [Fintype.card_piFinset]
    have : ∀ v, (if v ∈ (κ Y).supportFinset then (univ.filter fun w => (cube p).Adj v w)
        else {v} : Finset (Fin p → Bool)).card = if v ∈ (κ Y).supportFinset then p else 1 := by
      intro v
      split_ifs
      · exact card_nbrs v
      · simp
    rw [prod_congr rfl fun v _ => this v, prod_ite_mem, univ_inter, prod_const]
    exact Nat.pow_le_pow_right (by omega) (hS Y hY)
  let T := ((univ : Finset (Finset (Fin p → Bool))).filter fun Y => Y.card ≤ m).sigma
    fun Y => nb Y ×ˢ nb Y
  have cT : T.card ≤ (∑ i ∈ range (m + 1), (2 ^ p).choose i) * p ^ (2 * s) := by
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ (p ^ (2 * s)) fun Y hY => ?_).trans_eq ?_
    · have := cnb Y (mem_filter.mp hY).2
      rw [card_product, two_mul, pow_add]
      exact Nat.mul_le_mul this this
    · rw [card_small_sets, smul_eq_mul]
      simp
  let val : Finset (Fin p → Bool) → Perm (Fin p → Bool) → (Fin p → Bool) → Fin p → Bool :=
    fun Y σ v => if v ∈ (κ Y).supportFinset then σ v else v
  let Φ : Perm (Fin p → Bool) → Σ _ : Finset (Fin p → Bool),
      ((Fin p → Bool) → Fin p → Bool) × ((Fin p → Bool) → Fin p → Bool) := fun σ =>
    ⟨X σ, val (X σ) σ, val (X σ) σ⁻¹⟩
  have hΦ : ∀ σ ∈ 𝒢, Φ σ ∈ T := by
    intro σ hσ
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, x1 σ hσ⟩, mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun v => ?_, Fintype.mem_piFinset.mpr fun v => ?_⟩⟩
    · by_cases h : v ∈ (κ (X σ)).supportFinset
      · simpa only [Φ, val, h, ite_true, mem_filter, mem_univ, true_and] using h1 σ hσ v
      · simp only [Φ, val, h, ite_false, mem_singleton]
    · by_cases h : v ∈ (κ (X σ)).supportFinset
      · have := (h1 σ hσ (σ⁻¹ v)).symm
        rw [ap_inv] at this
        simpa only [Φ, val, h, ite_true, mem_filter, mem_univ, true_and] using this
      · simp only [Φ, val, h, ite_false, mem_singleton]
  -- the largest class
  obtain ⟨y, hy, hF⟩ : ∃ y ∈ insert ⟨∅, id, id⟩ T, 𝒢.card ≤ T.card * #{σ ∈ 𝒢 | Φ σ = y} := by
    rcases T.eq_empty_or_nonempty with h | h
    · refine ⟨_, mem_insert_self _ _, ?_⟩
      have : 𝒢 = ∅ := eq_empty_of_forall_notMem fun σ hσ => by simpa [h] using hΦ σ hσ
      simp [this]
    · obtain ⟨y, hy, hmax⟩ := exists_max_image T (fun y => #{σ ∈ 𝒢 | Φ σ = y}) h
      refine ⟨y, mem_insert_of_mem hy, ?_⟩
      rw [card_eq_sum_card_fiberwise hΦ]
      exact (sum_le_card_nsmul _ _ _ hmax).trans_eq (smul_eq_mul _ _)
  obtain ⟨Y, f, g⟩ := y
  refine ⟨κ Y, fun t ht => ⟨apply_mem_supportFinset.mpr ht, ?_⟩, k2 Y, ?_, 𝒢.filter fun σ =>
    Φ σ = ⟨Y, f, g⟩, filter_subset _ _, ?_, ?_, ?_⟩
  · exact cube_adj.mpr (k1 Y t ht)
  · refine hS Y ?_
    rcases mem_insert.mp hy with h | h
    · rw [(Sigma.mk.inj h).1]; simp
    · exact (mem_filter.mp (mem_sigma.mp h).1).2
  · intro σ hσ v
    obtain ⟨h3, h4⟩ := mem_filter.mp hσ
    have h5 : X σ = Y := (Sigma.mk.inj h4).1
    obtain ⟨x, hx, h6⟩ := x2 σ h3 v
    exact ⟨x, k3 Y (h5 ▸ hx), h6⟩
  · intro σ hσ σ' hσ' t ht
    have h4 := (mem_filter.mp hσ).2.trans (mem_filter.mp hσ').2.symm
    have h5 : X σ = Y := (Sigma.mk.inj (mem_filter.mp hσ).2).1
    have h5' : X σ' = Y := (Sigma.mk.inj (mem_filter.mp hσ').2).1
    simp only [Φ, h5, h5', Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h4
    have a1 := congrFun h4.1 t
    have a2 := congrFun h4.2 t
    simp only [val, ht, ite_true] at a1 a2
    exact ⟨a1, a2⟩
  · exact hF.trans (Nat.mul_le_mul_right _ cT)

/-- The words of length `p + 1` as a prism. -/
def prismEquiv (p : ℕ) : (Fin p → Bool) × Bool ≃ (Fin (p + 1) → Bool) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Bool)

theorem prismEquiv_adj {p : ℕ} {w w' : (Fin p → Bool) × Bool} (h : prism (cube p) w w') :
    (cube (p + 1)).Adj (prismEquiv p w) (prismEquiv p w') := by
  obtain ⟨x, b⟩ := w
  obtain ⟨y, c⟩ := w'
  rw [cube_adj]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, hi⟩ := cube_adj.mp h1
    simp only at h2 hi
    subst h2 hi
    refine ⟨i.succ, ?_⟩
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [prismEquiv, Fin.consEquiv, (Fin.succ_ne_zero i).symm]
    · by_cases h : j = i
      · subst h; simp [prismEquiv, Fin.consEquiv]
      · simp [prismEquiv, Fin.consEquiv, h]
  · simp only at h1 h2
    subst h1 h2
    refine ⟨0, ?_⟩
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [prismEquiv, Fin.consEquiv]
    · simp [prismEquiv, Fin.consEquiv]

theorem edges_congr {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (e : W ≃ W') (τ : Perm W) : edges (e.permCongr τ) = (edges τ).image (Sym2.map e) := by
  ext x
  simp only [edges, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨e.symm w, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨e w, by simp⟩

theorem hamiltonCycles_finite (d : ℕ) : (hamiltonCycles d).Finite := Set.toFinite _

/-- Cyclic permutations along edges of the prism give Hamilton cycles of the next cube. -/
theorem prism_count {p : ℕ} (hp : 1 ≤ p) :
    {E : Finset (Sym2 ((Fin p → Bool) × Bool)) | ∃ τ : Perm ((Fin p → Bool) × Bool),
      (∀ w, prism (cube p) w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧ edges τ = E}.ncard ≤
        H (p + 1) := by
  rw [H]
  refine Set.ncard_le_ncard_of_injOn (fun E => E.image (Sym2.map (prismEquiv p))) ?_ ?_
    (hamiltonCycles_finite _)
  · intro E hE
    obtain ⟨τ, h1, h2, rfl⟩ := hE
    have h3 : 3 ≤ Fintype.card (Fin (p + 1) → Bool) := by
      have : 2 ^ 2 ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
      omega
    have := cyclic_edges (Γ := cube (p + 1)) h3 (τ := (prismEquiv p).permCongr τ) (fun v => ?_)
      fun v w => ?_
    · rw [edges_congr] at this
      exact this
    · obtain ⟨w, rfl⟩ := (prismEquiv p).surjective v
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact prismEquiv_adj (h1 w)
    · obtain ⟨v, rfl⟩ := (prismEquiv p).surjective v
      obtain ⟨w, rfl⟩ := (prismEquiv p).surjective w
      exact sameCycle_congr _ (h2 v w)
  · exact (Finset.image_injective (Sym2.map.injective (prismEquiv p).injective)).injOn

/-- **Lower bound for Hamilton cycles from covers with few cycles.** -/
theorem hamilton_lower {p a r j m s : ℕ} (hp : p = a + 1 + r + (j + 1)) (hr : r + 2 ≤ 2 ^ (j + 1))
    (hs : 2 ^ (j + 1) * (2 ^ (a + 1) + m * (r + 1)) ≤ s) (𝒢 : Finset (Perm (Fin p → Bool)))
    (h1 : ∀ σ ∈ 𝒢, ∀ v, (cube _).Adj v (σ v)) (h2 : ∀ σ ∈ 𝒢, σ.cycleFactorsFinset.card ≤ m) :
    𝒢.card ^ 2 ≤ ((∑ i ∈ range (m + 1), (2 ^ p).choose i) * p ^ (2 * s)) ^ 2 * H (p + 1) := by
  obtain ⟨κ, k1, k2, _, F, hF, f1, f2, f3⟩ := exists_family hp hr hs 𝒢 h1 h2
  have h3 := join_count (Γ := cube p) (par := odd) (fun u v h => by
    obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u) k1 k2 F (fun σ hσ => h1 σ (hF hσ)) f1 f2
  have h4 : F.card ^ 2 ≤ H (p + 1) := h3.trans (prism_count (by omega))
  generalize (∑ i ∈ range (m + 1), (2 ^ p).choose i) * p ^ (2 * s) = T at f3 ⊢
  calc 𝒢.card ^ 2 ≤ (T * F.card) ^ 2 := Nat.pow_le_pow_left f3 2
    _ = T ^ 2 * F.card ^ 2 := mul_pow _ _ _
    _ ≤ T ^ 2 * H (p + 1) := Nat.mul_le_mul_left _ h4

/-- **Upper bound for Hamilton cycles from Brègman's theorem.** -/
theorem H_le (d : ℕ) : (H d : ℝ) ≤ Real.exp (G d) ^ 2 ^ d := by
  have h := card_cov_le (Γ := cube d) (D := d) (fun v => (card_nbrs v).le) univ
  rw [card_univ] at h
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin] at h
  refine le_trans (Nat.cast_le.mpr ?_) h
  rw [H]
  refine le_trans (Set.ncard_le_ncard (t := ((cov (graphCycles (cube d)) univ).image edges :
    Finset _)) ?_ (Set.toFinite _)) ((Set.ncard_coe_finset _).trans_le card_image_le)
  rintro E ⟨v, w, hw, rfl⟩
  obtain ⟨τ, h1, h2⟩ := exists_perm hw
  refine mem_coe.mpr (mem_image.mpr ⟨τ, mem_cov_graph.mpr ⟨?_, fun v _ => h1 v⟩, h2⟩)
  ext x
  simpa using (h1 x).ne'

end CubeCount
