import SquareFree.Adaptive

/-!
# The rooted comparison for offers that depend on the entire prefix

`first_departure_adaptive` starts the charged tree of `SquareFree/Adaptive.lean` at an arbitrary
good vertex instead of the empty word. After a prefix `t` on exactly three letters the first copy of
every missed square uses a fourth letter, so its second copy starts after the root edge. The root
edge therefore never spends its crossing fee, and that fee is an explicit gain.

The credit lemmas are adapted from the private lemmas of `SquareFree/Adaptive.lean`.
-/

namespace SquareFreeLists.RootedAdaptive
open Finset FirstPrice SquareFreeLists.Adaptive SquareFreeLists.Pure Certificate
open scoped Classical
noncomputable section
variable {α : Type}

/-! ## Counting and levels -/

theorem countFrom_zero (choices : List α → Finset α) {u : List α} (hg : Good u) :
    (countFrom choices u 0 : ℝ) = 1 := by
  simp [countFrom,continuations,filter_singleton,hg]

theorem countFrom_step (choices : List α → Finset α) (u : List α) (n : ℕ) :
    (countFrom choices u (n+1) : ℝ) =
      ∑ a ∈ choices u, (countFrom choices (u ++ [a]) n : ℝ) := by
  unfold countFrom
  rw [continuations, filter_biUnion, card_biUnion, Nat.cast_sum]
  · apply sum_congr rfl
    intro a _
    rw [filter_image, card_image_of_injective _ List.cons_injective]
    simp
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨t, _, ht⟩ := mem_image.mp (mem_filter.mp hb).1
    exact hne (List.cons.inj ht).1.symm

theorem levels_length (choices : List α → Finset α) (P : List (Finset α)) (n : ℕ) :
    (levels choices P n).length = n := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => simp [levels, ih]

/-- The product of singletons that contains just the word `u`. -/
def path (u : List α) : List (Finset α) := u.map fun a => {a}

theorem path_length (u : List α) : (path u).length = u.length := by simp [path]

private theorem wordsCons (A : Finset α) (R : List (Finset α)) :
    words (A :: R) = A.biUnion fun a => (words R).image (List.cons a) := rfl

theorem words_path (u : List α) : words (path u) = {u} := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [show path (a :: u) = {a} :: path u from rfl, wordsCons, ih]
    simp

private theorem snoc {P : List (Finset α)} {A : Finset α} {u : List α} {a : α}
    (hu : u ∈ words P) (ha : a ∈ A) : u ++ [a] ∈ words (P ++ [A]) := by
  induction P generalizing u with
  | nil =>
    have : u = [] := mem_singleton.mp hu
    subst u
    rw [List.nil_append, wordsCons]
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨[], mem_singleton_self _, rfl⟩⟩
  | cons C P ih =>
    rw [wordsCons] at hu
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    rw [List.cons_append, wordsCons]
    exact mem_biUnion.mpr ⟨c, hc, mem_image.mpr ⟨v ++ [a], ih hv, rfl⟩⟩

/-! ## Credits -/

private theorem prefixes_snoc (u : List α) (a : α) :
    nonemptyPrefixes (u ++ [a]) = insert (u ++ [a]) (nonemptyPrefixes u) := by
  ext v
  simp [nonemptyPrefixes, List.inits_append]
  by_cases h : v = u ++ [a]
  · simp [h]
  · simp [h]

private theorem credit_nn {B : Finset (List α)} {charge : List α → List α → ℝ}
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t) {u v : List α}
    (hu : u <+: v) : 0 ≤ Adaptive.treeCredit B charge u v := by
  apply sum_nonneg
  intro b hb
  obtain ⟨hb, hv⟩ := mem_filter.mp hb
  apply sum_nonneg
  intro t ht
  obtain ⟨hne, htu⟩ := mem_nonemptyPrefixes.mp ht
  exact hn b hb t (mem_nonemptyPrefixes.mpr ⟨hne, (htu.trans hu).trans hv⟩)

private theorem credit_step (B : Finset (List α)) (charge : List α → List α → ℝ)
    (u : List α) (a : α) :
    Adaptive.treeCredit B charge (u ++ [a]) (u ++ [a]) =
      Adaptive.treeCredit B charge u (u ++ [a]) +
      ∑ b ∈ B with u ++ [a] <+: b, charge b (u ++ [a]) := by
  unfold Adaptive.treeCredit
  rw [← sum_add_distrib, prefixes_snoc]
  apply sum_congr rfl
  intro b _
  rw [sum_insert, add_comm]
  intro h
  have := (mem_nonemptyPrefixes.mp h).2.length_le
  simp at this

private theorem credit_split {B : Finset (List α)} {charge : List α → List α → ℝ}
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t)
    (u : List α) (A : Finset α) :
    (∑ a ∈ A, Adaptive.treeCredit B charge u (u ++ [a])) ≤
      Adaptive.treeCredit B charge u u := by
  simp only [Adaptive.treeCredit, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  by_cases h : ∃ a ∈ A, u ++ [a] <+: b
  · obtain ⟨a, ha, hp⟩ := h
    rw [sum_eq_single_of_mem a ha, ite_eq_left hp, ite_eq_left ((List.prefix_append u [a]).trans hp)]
    intro c _ hne
    apply ite_eq_right
    intro hc
    have e : u ++ [c] = u ++ [a] := by
      have h₁ := List.prefix_iff_eq_take.mp hc
      have h₂ := List.prefix_iff_eq_take.mp hp
      simp only [List.length_append, List.length_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
    exact hne (by simpa using e)
  · rw [sum_eq_zero (fun a ha => ite_eq_right (fun hp => h ⟨a, ha, hp⟩))]
    split
    · rename_i hu
      apply sum_nonneg
      intro t ht
      obtain ⟨hne, htu⟩ := mem_nonemptyPrefixes.mp ht
      exact hn b hb t (mem_nonemptyPrefixes.mpr ⟨hne, htu.trans hu⟩)
    · exact le_rfl

variable (choices : List α → Finset α)

/-- The charged tree bound at an arbitrary good root. All conditions are required only at
descendants of the root. The right side keeps every charge laid on the root path. -/
theorem treeBoundAt (L : List (Finset α)) (root : List α) (S : List (Finset α))
    (hL : L = path root ++ S) (hroot : Good root)
    (hcovers : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, root <+: u → choices u ⊆ A)
    (H fee : List α → ℝ) (keep : List α → Prop)
    (B : Finset (List α)) (charge : List α → List α → ℝ)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, root <+: u → Good u →
      H u ≤ ∑ a ∈ choices u,
        if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, root <+: u → Good u → H u ≤ 1)
    (bad : ∀ b ∈ firstErrors L keep, b ∈ B ∧
      max (H b - fee b) 0 ≤ ∑ t ∈ properPrefixes b, charge b t)
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, root <+: u → Good u → ∀ a ∈ A,
      keep (u ++ [a]) → Good (u ++ [a]) →
      (∑ b ∈ B with u ++ [a] <+: b, charge b (u ++ [a])) ≤ fee (u ++ [a])) :
    H root ≤ (countFrom choices root S.length : ℝ) + Adaptive.treeCredit B charge root root := by
  have bound (R P : List (Finset α)) (hP : L = P ++ R) (u : List α)
      (hu : u ∈ words P) (hr : root <+: u) (hg : Good u) :
      H u ≤ (countFrom choices u R.length : ℝ) + Adaptive.treeCredit B charge u u := by
    induction R generalizing P u with
    | nil =>
      rw [List.append_nil] at hP
      change _ ≤ (countFrom choices u 0 : ℝ) + _
      rw [countFrom_zero choices hg]
      exact (leaf u (hP.symm ▸ hu) hr hg).trans
        (le_add_of_nonneg_right (credit_nn hn (List.prefix_refl u)))
    | cons A R ih =>
      apply (step P A R hP u hu hr hg).trans
      rw [List.length_cons,countFrom_step]
      apply le_trans _ (add_le_add le_rfl (credit_split hn u (choices u)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a hf
      have ha := hcovers P A R hP u hu hr hf
      have hl : 0 ≤ (countFrom choices (u ++ [a]) R.length : ℝ) := Nat.cast_nonneg _
      have hc := credit_nn hn (List.prefix_append u [a])
      by_cases hk : keep (u ++ [a])
      · rw [ite_eq_left hk]
        by_cases hgood : Good (u ++ [a])
        · refine max_le ?_ (add_nonneg hl hc)
          have child := ih (P ++ [A]) (by simpa using hP) _ (snoc hu ha)
            (hr.trans (List.prefix_append _ _)) hgood
          rw [credit_step] at child
          linarith only [child, paid P A R hP u hu hr hg a ha hk hgood]
        · obtain ⟨hb, hbnd⟩ := bad _ (mem_firstErrors.mpr ⟨hk, hgood, P, A, R, u, a,
            hP, hu, hg, ha, rfl⟩)
          rw [properPrefixes_snoc] at hbnd
          apply hbnd.trans
          apply le_add_of_nonneg_of_le hl
          unfold Adaptive.treeCredit
          refine single_le_sum (f := fun b => ∑ t ∈ nonemptyPrefixes u, charge b t)
            (s := B.filter fun b => u ++ [a] <+: b) ?_ (mem_filter.mpr ⟨hb, List.prefix_refl _⟩)
          intro b h
          obtain ⟨hb', hp⟩ := mem_filter.mp h
          apply sum_nonneg
          intro t ht
          obtain ⟨hne, ht⟩ := mem_nonemptyPrefixes.mp ht
          exact hn b hb' t (mem_nonemptyPrefixes.mpr
            ⟨hne, (ht.trans (List.prefix_append u [a])).trans hp⟩)
      · rw [ite_eq_right hk]
        exact add_nonneg hl hc
  exact bound S (path root) hL root (by rw [words_path]; exact mem_singleton_self _)
    (List.prefix_refl _) hroot

/-! ## The certificate started at a fresh fourth letter -/

private theorem at_level (P : List (Finset α)) (n : ℕ)
    (Q : List (Finset α)) (A : Finset α) (R : List (Finset α))
    (he : levels choices P n = Q ++ A :: R) :
    ∀ u ∈ words (P ++ Q), choices u ⊆ A := by
  induction n generalizing P Q with
  | zero => simpa [levels] using congrArg List.length he
  | succ n ih =>
    rw [levels] at he
    cases Q with
    | nil =>
      rw [List.append_nil]
      have hh : (words P).biUnion choices = A := (List.cons.inj he).1
      intro u hu a ha
      rw [← hh]
      exact mem_biUnion.mpr ⟨u,hu,ha⟩
    | cons B Q =>
      have h := List.cons.inj he
      have h' := ih (P ++ [(words P).biUnion choices]) Q h.2
      rw [h.1,List.append_assoc,List.singleton_append] at h'
      exact h'

private theorem covers (root : List α) (n : ℕ) (P : List (Finset α)) (A : Finset α)
    (R : List (Finset α)) (he : path root ++ levels choices (path root) n = P ++ A :: R)
    (u : List α) (hu : u ∈ words P) (hr : root <+: u) : choices u ⊆ A := by
  have hl : (path root).length ≤ P.length := by
    rw [path_length, ← length_of_mem_words hu]
    exact hr.length_le
  have hp : path root <+: P := List.prefix_of_prefix_length_le ⟨_,he⟩ ⟨_,rfl⟩ hl
  obtain ⟨Q,rfl⟩ := hp
  rw [List.append_assoc] at he
  exact at_level choices (path root) n Q A R (List.append_cancel_left he) u hu

private theorem assigned (B : Finset (List α)) (p : List α → List α) (d : List α → ℝ)
    (hp : ∀ b ∈ B, p b ∈ properPrefixes b) (v : List α) :
    (∑ b ∈ B with v <+: b, if p b = v then d b else 0) =
      ∑ b ∈ B with p b = v, d b := by
  rw [← sum_filter]
  congr 1
  ext b
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hb, rfl⟩
  exact ⟨⟨hb, (mem_properPrefixes.mp (hp b hb)).2.2⟩, rfl⟩

/-- A word on at most three letters has no fresh edge. -/
theorem not_fresh {v : List α} (h : v.toFinset.card ≤ 3) : ¬ FreshEdge v := by
  rintro ⟨p,z,x,rfl,hz,hx⟩
  have : insert x z.toFinset ⊆ (p ++ z ++ [x]).toFinset := by
    intro y hy
    simp only [mem_insert,List.mem_toFinset,List.mem_append,List.mem_singleton] at hy ⊢
    tauto
  have hc := card_le_card this
  rw [card_insert_of_notMem (by simpa using hx),hz] at hc
  omega

/-- The second copy of a missed square starts strictly after the first four letters. -/
theorem echo_letters {b : List α} (d : Reset b) : 4 ≤ d.echo.dropLast.toFinset.card := by
  have hs : insert d.o d.s.toFinset ⊆ d.echo.dropLast.toFinset := by
    rw [d.before_echo]
    intro y hy
    have : y ∈ d.X := by
      rw [d.last]
      simp only [mem_insert,List.mem_toFinset,List.mem_append,List.mem_singleton] at hy ⊢
      tauto
    simp [this]
  have hc := card_le_card hs
  rwa [card_insert_of_notMem (by simpa using d.outside),d.shape.card] at hc

variable {ι : Type} [DecidableEq ι]

set_option maxHeartbeats 1600000 in
/-- The gross value at a fresh fourth letter is paid by the good leaves and the centre
reserve at that edge. The crossing fee of the root edge does not occur. -/
theorem gross_le (D : Certificate.Data α ι) (chk : Checks D)
    (t : List α) (ht : t.toFinset.card = 3) (hg : Good t) (d : α) (hd : d ∉ t) (n : ℕ)
    (hc : ∀ u, t ++ [d] <+: u → u.length < (t ++ [d]).length + n → (choices u).card = 3) :
    H D (t ++ [d]) n ≤ (countFrom choices (t ++ [d]) n : ℝ) + first D (t ++ [d]) n := by
  set root := t ++ [d] with hrd
  have hpt : IsPure 13 t := Or.inl ht.le
  have hnd : d ∉ ternarySuffix t := by rwa [suffix_eq_self ht.le]
  have hroot : Good root := by
    have hf := new_passes hpt hg hnd
    intro x u y hu e
    rcases List.eq_nil_or_concat y with rfl | ⟨y,a,rfl⟩
    · have hm : d ∈ u := by
        rcases List.eq_nil_or_concat u with rfl | ⟨u',a,rfl⟩
        · exact (hu rfl).elim
        rw [List.concat_eq_append,List.append_nil,hrd,← List.append_assoc] at e
        have := List.append_inj_right' e rfl
        simp at this
        simp [this]
      rcases List.eq_nil_or_concat u with rfl | ⟨u',a,rfl⟩
      · exact hu rfl
      rw [List.concat_eq_append] at e hm
      rw [List.append_nil,hrd,← List.append_assoc] at e
      apply hd
      rw [List.append_inj_left' e rfl]
      simp only [List.mem_append]
      simp only [List.mem_append] at hm
      tauto
    · rw [List.concat_eq_append,← List.append_assoc,hrd] at e
      exact hg x u y hu (List.append_inj_left' e rfl)
  let L := path root ++ levels choices (path root) n
  have hL : L.length = root.length + n := by simp [L,path_length,levels_length]
  let V (u : List α) := H D u (L.length-u.length)
  let f (u : List α) := bill D u (L.length-u.length)
  let W := D.scales.W
  let M : List α → ℕ → ℝ := netCap D.scales.W value (fun z _ => D.M z)
  have hw (j : ℕ) : 0 ≤ W j := (D.scales.hW _).le
  let E := firstErrors L (passes 13)
  let c : List α → List α := chosen 13 (fun d => d.t)
  let echo : List α → List α := chosen 13 (fun d => d.echo)
  let q : List α → ℕ := chosen 13 (fun d => d.q)
  let h : List α → ℕ := chosen 13 (fun d => d.h)
  let pay : List α → ℝ := chosen 13 (fun d => d.firstBill L.length 13 D.beta W rate13 M)
  let budget := echoBudget (α := α) L.length 13 W rate13
  let second := echoPayment D.beta budget (echoStart 13) echo q h
  have hbn (v : List α) : 0 ≤ budget v := echoBudget_nonneg hw rate13_nonneg v
  have hβ : 0 < D.beta := by linarith [D.beta_gt]
  have facts (b : List α) (hb : b ∈ E) :
      ∃ r : Reset b, 13 < r.q ∧ c b = r.t ∧ echo b = r.echo ∧
        q b = r.q ∧ h b = r.h ∧ pay b = r.firstBill L.length 13 D.beta W rate13 M := by
    have ex := Reset.of_firstErrors hb
    refine ⟨ex.choose,ex.choose_spec,?_,?_,?_,?_,?_⟩ <;>
      simp only [c,echo,q,h,pay,chosen,dite_eq_left ex]
  have hcp (b) (hb : b ∈ E) : c b ∈ properPrefixes b := by
    obtain ⟨r,_,e,_⟩ := facts b hb
    rw [e]; exact r.proper.1
  have hep (b) (hb : b ∈ E) : echo b ∈ properPrefixes b := by
    obtain ⟨r,_,_,e,_⟩ := facts b hb
    rw [e]; exact r.proper.2
  have pn (b) (hb : b ∈ E) : 0 ≤ pay b := by
    obtain ⟨r,_,_,_,_,_,e⟩ := facts b hb
    rw [e]; exact mul_nonneg (hw _) (share_nonneg hβ _ _ _ _ _ _ _)
  have sn (b) : 0 ≤ second b := by
    exact mul_nonneg (mul_nonneg (hbn _) (by positivity))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ D.beta_gt.le)))
  -- The centre charges at one vertex.
  have centre (v : List α) (hv : Good v) :
      (∑ b ∈ E with c b = v, pay b) ≤ first D v (L.length-v.length) := by
    let B := E.filter fun b => c b = v
    have info (b : List α) (hb : b ∈ B) :
        ∃ r : Reset b, r.t = v ∧ 13 < r.q ∧
          pay b = r.firstBill L.length 13 D.beta W rate13 M := by
      obtain ⟨hb,eq⟩ := mem_filter.mp hb
      obtain ⟨r,hp,hr,_,_,_,hpay⟩ := facts b hb
      exact ⟨r,hr.symm.trans eq,hp,hpay⟩
    change (∑ b ∈ B, pay b) ≤ _
    by_cases hne : B.Nonempty
    · obtain ⟨b,hb⟩ := hne
      obtain ⟨r,hr,hp,_⟩ := info b hb
      have active := r.first_active hp (firstErrorLength (mem_filter.mp hb).1)
      have hs : ResetShape (ternarySuffix v) := by rw [← hr,r.suffix_t.eq]; exact r.shape
      rw [hr] at active
      refine le_trans ?_ (show W (L.length-v.length) * (D.prices _ hs).value v ≤ _ from ?_)
      · exact (D.prices _ hs).budget v rfl hv hw B pay
          (fun b hb => (info b hb).choose)
          (fun b hb => (info b hb).choose_spec.1)
          (fun b hb => (info b hb).choose_spec.2.1)
          (fun b hb => firstErrorLength (mem_filter.mp hb).1)
          (fun b hb => (info b hb).choose_spec.2.2)
      · rw [first,dite_eq_left ⟨active.1,active.2,hs⟩]
        exact le_max_left _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
      unfold first
      split
      · exact le_max_right _ _
      · exact le_rfl
  have crossing (v : List α) : (∑ b ∈ E with echo b = v, second b) ≤ budget v := by
    let U := E.filter fun b => echo b = v
    have ve (b : List α) (hb : b ∈ U) :
        Echo v b (q b) (h b) ∧ echoStart 13 v ≤ q b := by
      obtain ⟨hf,eq⟩ := mem_filter.mp hb
      obtain ⟨r,hp,_,he,hq,hh,_⟩ := facts b hf
      rw [← eq,he,hq,hh]
      exact ⟨r.echo_valid,r.echo_start hp⟩
    refine le_trans (le_of_eq ?_) (echo_sum D.beta_gt (hbn v) v
      U q h (echoStart 13 v) (fun b hb => (ve b hb).1) (fun b hb => (ve b hb).2))
    refine sum_congr rfl fun b hb => ?_
    simp only [second,echoPayment]
    rw [(mem_filter.mp hb).2]
  have hbill (v : List α) (hv : v.length ≤ L.length) :
      f v = first D v (L.length-v.length) + budget v := by
    have e : v.length + (L.length-v.length) = L.length := by omega
    simp only [f,bill,e,budget,W]
  have cap := net_cap L V f value (fun s _ => D.M s) D.scales.hW value_nonneg
      (fun s _ => D.Mnonneg s) rate13_nonneg rate13_long
      (by
        intro b hb
        obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
        exact chk.cap u hg a hk _)
      (by
        intro b hb hj
        obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
        exact chk.short u hg a hk _ hj)
      (fun v _ => echo_le D v _)
  have main := treeBoundAt choices L root (levels choices (path root) n) rfl hroot
    (fun P A R e u hu hr => covers choices root n P A R e u hu hr)
    V f (passes 13) E
    (fun b v => (if c b = v then pay b else 0) + (if echo b = v then second b else 0))
    ?_ ?_ ?_ ?_ ?_
  · rw [levels_length] at main
    have hV : V root = H D root n := by simp only [V,hL,Nat.add_sub_cancel_left]
    rw [hV] at main
    refine main.trans (add_le_add le_rfl ?_)
    refine le_trans ?_ ((centre root hroot).trans_eq (by rw [hL,Nat.add_sub_cancel_left]))
    -- Only the centre at the root itself can lie on the root path.
    unfold Adaptive.treeCredit
    rw [sum_filter,sum_filter]
    apply sum_le_sum
    intro b hb
    split
    · rename_i hrb
      obtain ⟨r,hp,ec,ee,_⟩ := facts b hb
      have inT {v : List α} (hv : v <+: root) (hne : v ≠ root) : v.toFinset.card ≤ 3 := by
        have : v <+: t := by
          rcases List.prefix_concat_iff.mp (by simpa [hrd] using hv) with h | h
          · exact (hne (by simpa [hrd] using h)).elim
          · exact h
        exact (card_le_card (subset_finset this.subset)).trans ht.le
      have z2 (v) (hv : v ∈ nonemptyPrefixes root) : echo b ≠ v := by
        rintro rfl
        have hv := (mem_nonemptyPrefixes.mp hv).2
        have hh : (echo b).dropLast <+: root := (List.dropLast_prefix _).trans hv
        have hlen : (echo b).dropLast ≠ root := by
          intro e
          have h1 := congrArg List.length e
          have h2 := hv.length_le
          have h3 : 0 < root.length := by simp [hrd]
          rw [List.length_dropLast] at h1
          omega
        have := inT hh hlen
        rw [ee] at this
        exact absurd (echo_letters r) (by omega)
      have z1 (v) (hv : v ∈ nonemptyPrefixes root) (hne : v ≠ root) : c b ≠ v := by
        rintro rfl
        exact not_fresh (inT (mem_nonemptyPrefixes.mp hv).2 hne) (ec ▸ r.fresh_t)
      have hm : root ∈ nonemptyPrefixes root :=
        mem_nonemptyPrefixes.mpr ⟨by simp [hrd],List.prefix_refl _⟩
      rw [sum_eq_single_of_mem root hm ?_]
      · beta_reduce
        rw [ite_eq_right (z2 root hm),add_zero]
      · intro v hv hne
        beta_reduce
        rw [ite_eq_right (z1 v hv hne),ite_eq_right (z2 v hv),add_zero]
    · split
      · exact pn b hb
      · exact le_rfl
  · intro P B R e u hu hr hgu
    have hul := length_of_mem_words hu
    have hlen : L.length = P.length + (R.length + 1) := by
      rw [show L = _ from e]; simp
    have hb := hc u hr (by rw [← hL,hlen,hul]; omega)
    have hl : L.length-u.length = R.length+1 := by omega
    have ha (a : α) : L.length-(u ++ [a]).length = R.length := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    simp only [V,f,hl,ha]
    exact step D chk u hgu (choices u) hb _
  · intro u hu _ hgu
    rw [show V u = H D u 0 by simp [V,length_of_mem_words hu],H]
    split
    · exact (leaf_value hgu).le
    · exact (Scaling.potential_zero D.scales D.table chk.verified _).le
  · intro b hb
    refine ⟨hb,?_⟩
    have hm := cap b hb
    have h1 := hcp b hb
    have h2 := hep b hb
    obtain ⟨r,hp,hr,he,hq,hh,hpay⟩ := facts b hb
    rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left h1,ite_eq_left h2]
    simp only [second,echoPayment]
    rw [he,hq,hh,hpay]
    rw [r.suffix_error.eq] at hm
    exact hm.trans (r.share_covers hp (firstErrorLength hb) D.beta_gt hw D.growth rate13_nonneg _)
  · intro b hb v _
    exact add_nonneg (by split <;> first | exact pn b hb | exact le_rfl)
      (by split <;> first | exact sn b | exact le_rfl)
  · intro P A R e u hu _ hgu a ha hk hv
    have hvl : (u ++ [a]).length ≤ L.length := by
      rw [show L = _ from e]
      simp [length_of_mem_words hu]
    rw [sum_add_distrib,assigned _ c pay hcp,assigned _ echo second hep,hbill _ hvl]
    exact add_le_add (centre _ hv) (crossing _)

/-- The adaptive rooted comparison with the root crossing fee as a gain. -/
theorem comparison_gain (D : Certificate.Data α ι) (chk : Checks D)
    (t : List α) (ht : t.toFinset.card = 3) (d : α) (hd : d ∉ t) (z : α) (hz : z ∈ t) (n : ℕ)
    (hc : ∀ u, t ++ [d] <+: u → u.length < (t ++ [d]).length + n → (choices u).card = 3)
    (hpos : 0 < value (t ++ [z]) n) :
    value (t ++ [z]) n +
        echoBudget ((t ++ [d]).length + n) 13 D.scales.W rate13 (t ++ [d]) ≤
      countFrom choices (t ++ [d]) n := by
  have hg : Good t := by
    by_contra hn
    rw [value_bad (fun hy => hn hy.left)] at hpos
    exact lt_irrefl _ hpos
  have hp : IsPure 13 t := Or.inl ht.le
  have hs : ternarySuffix t = t := suffix_eq_self ht.le
  have hf : FreshEdge (t ++ [d]) := fresh_iff.mpr ⟨by rwa [hs],by rwa [hs]⟩
  have hsuf : retained 13 t <:+ t := List.drop_suffix _ _
  have h1 := (value_suffix_le (snoc_suffix hsuf z) n).trans
    (chk.seed t hp hg d hf z (by rwa [hs]) n)
  have h2 := gross_le choices D chk t ht hg d hd n hc
  rcases le_max_iff.mp h1 with h | h
  · unfold bill at h
    linarith
  · linarith

theorem comparison (D : Certificate.Data α ι) (chk : Checks D)
    (t : List α) (ht : t.toFinset.card = 3) (d : α) (hd : d ∉ t) (z : α) (hz : z ∈ t) (n : ℕ)
    (hc : ∀ u, t ++ [d] <+: u → u.length < (t ++ [d]).length + n → (choices u).card = 3) :
    value (t ++ [z]) n ≤ countFrom choices (t ++ [d]) n := by
  rcases (value_nonneg (t ++ [z]) n).eq_or_lt with h | h
  · rw [← h]
    exact Nat.cast_nonneg _
  · exact (le_add_of_nonneg_right (echoBudget_nonneg (fun j => (D.scales.hW j).le)
      rate13_nonneg _)).trans (comparison_gain choices D chk t ht d hd z hz n hc h)

/-- After fourteen or more letters the gain is explicit. -/
theorem budget_eq (D : Certificate.Data α ι) {t : List α} (ht : t.toFinset.card = 3)
    {d : α} (hd : d ∉ t) (hl : 14 ≤ t.length) {n : ℕ} (hn : 3 ≤ n) :
    echoBudget ((t ++ [d]).length + n) 13 D.scales.W rate13 (t ++ [d]) =
      rate13 n * D.scales.W n := by
  have hs : ternarySuffix t = t := suffix_eq_self ht.le
  have hf : FreshEdge (t ++ [d]) := fresh_iff.mpr ⟨by rwa [hs],by rwa [hs]⟩
  unfold echoBudget
  rw [Nat.add_sub_cancel_left,List.dropLast_concat,hs,
    ite_eq_left ⟨hf,by omega,by omega,by omega⟩]

end
end SquareFreeLists.RootedAdaptive

#print axioms SquareFreeLists.RootedAdaptive.comparison_gain
#print axioms SquareFreeLists.RootedAdaptive.comparison
#print axioms SquareFreeLists.RootedAdaptive.budget_eq
