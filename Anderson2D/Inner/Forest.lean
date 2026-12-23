module

public import Anderson2D.Forest.Cutoff
public import Anderson2D.Forest.Levels
public import Anderson2D.Forest.TreeCost
public import Anderson2D.Inner.Graphs
public import Anderson2D.Return.JointSteps

/-!
# The surviving components

The iteration over the forest, §33.4 and §34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Return
open Anderson2D.Forest

noncomputable section

namespace Anderson2D.Inner

/-! ### Parts of a component -/

/-- The number of parts of `S` is the number of its components as vertex sets. -/
private theorem partCount_eq {n₁ n₂ : ℕ} (G : SimpleGraph (TileIndex n₁ n₂))
    (S : Finset (TileIndex n₁ n₂)) : partCount G S = (comps G S).card := by
  classical
  let f : (G.induce (S : Set (TileIndex n₁ n₂))).ConnectedComponent → comps G S :=
    fun c => c.lift (fun x : (S : Set (TileIndex n₁ n₂)) =>
        ⟨compOf G S x, graphs_mem_comps.2 ⟨x, x.property, rfl⟩⟩)
      fun x y p _ => Subtype.ext
        (graphs_compOf_eq (graphs_mem_compOf.2 ⟨x.property, y.property, p.reachable⟩)).symm
  have hf : Function.Bijective f := by
    refine ⟨fun a b => ?_, fun ⟨P, hP⟩ => ?_⟩
    · refine SimpleGraph.ConnectedComponent.ind₂ (fun x y h => ?_) a b
      have h' : compOf G S x = compOf G S y := congrArg Subtype.val h
      have hy : (y : TileIndex n₁ n₂) ∈ compOf G S x := h' ▸ graphs_self_mem G y.property
      obtain ⟨_, _, hr⟩ := graphs_mem_compOf.1 hy
      exact SimpleGraph.ConnectedComponent.eq.2 hr
    · obtain ⟨x, hx, rfl⟩ := graphs_mem_comps.1 hP
      exact ⟨SimpleGraph.connectedComponentMk _ ⟨x, hx⟩, rfl⟩
  unfold partCount
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Two components with a common point are equal. -/
private theorem comps_disjoint {α : Type*} (G : SimpleGraph α) (S : Finset α) :
    (comps G S : Set (Finset α)).PairwiseDisjoint id := by
  classical
  intro P hP Q hQ hne
  refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
  rw [← graphs_eq_compOf (Finset.mem_coe.1 hP) hx, ← graphs_eq_compOf (Finset.mem_coe.1 hQ) hx']

/-- A component is connected. -/
private theorem comps_connected {α : Type*} {G : SimpleGraph α} {X S : Finset α}
    (hS : S ∈ comps G X) : (G.induce (S : Set α)).Connected := by
  obtain ⟨x, hx, rfl⟩ := graphs_mem_comps.1 hS
  have hsub := graphs_compOf_le (G := G) (G' := G) le_rfl (Finset.Subset.refl (compOf G X x))
  have hr : ∀ y : (compOf G X x : Set α), (G.induce (compOf G X x : Set α)).Reachable
      ⟨x, graphs_self_mem G hx⟩ y := fun y => by
    obtain ⟨_, _, h⟩ := graphs_mem_compOf.1 (hsub y.property)
    exact h
  rw [SimpleGraph.connected_iff]
  exact ⟨fun y z => (hr y).symm.trans (hr z), ⟨⟨x, graphs_self_mem G hx⟩⟩⟩

section Det

variable {α : Type*} [Fintype α]

/-- The static selections decrease. -/
private theorem static_anti (G : ℕ → SimpleGraph α) (B : α → ℝ) (θ : ℕ → ℝ) :
    Antitone (staticSel G B θ) := by
  classical
  refine antitone_nat_of_succ_le fun h x hx => ?_
  rw [staticSel] at hx
  exact (Finset.mem_filter.1 hx).1

/-- Marked vertices stay outstanding through the ordinary levels. -/
private theorem marked_sub_out (D : GraphData α) (fail : ℕ → Finset α → Prop) (j : ℕ)
    (hj : j ≤ D.J) : D.marked ⊆ D.out fail j := by
  classical
  induction j with
  | zero =>
    intro x hx
    have h := static_anti D.Gs D.B (fun j => D.δ * D.U j) (Nat.zero_le D.J) hx
    rw [staticSel] at h
    exact (D.graphs_mem_out_zero fail).2 (Finset.mem_filter.1 h).2
  | succ j ih =>
    intro x hx
    have h := ih (by omega) hx
    exact (D.graphs_mem_out_succ fail j).2
      ⟨h, Or.inl fun hl => hl.1 hj x (graphs_self_mem _ h) hx⟩

/-- At an ordinary level the part of a marked vertex weighs more than `δ U`. -/
private theorem part_heavy (D : GraphData α) (hB : ∀ x, 0 ≤ D.B x)
    (hGs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) (hact : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (fail : ℕ → Finset α → Prop) {k m : ℕ} (hkm : k < m) (hkJ : k + 1 ≤ D.J) {S : Finset α}
    (hS : S ∈ comps (D.act (m + 1)) (D.out fail m)) {x : α} (hxS : x ∈ S) (hxm : x ∈ D.marked) :
    D.δ * D.U (k + 1) < D.wt (compOf (D.act (k + 1)) S x) := by
  classical
  have h := static_anti D.Gs D.B (fun j => D.δ * D.U j) hkJ hxm
  rw [staticSel, Finset.mem_filter, graphs_compWeight_eq] at h
  refine h.2.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hB y)
  rw [D.graphs_part_eq hact fail hkm hS hxS]
  intro y hy
  obtain ⟨hx', hyk, hr⟩ := graphs_mem_compOf.1 hy
  have hsub := marked_sub_out D fail k (by omega)
  have hwalk : ∀ b : (staticSel D.Gs D.B (fun j => D.δ * D.U j) k : Set α),
      Relation.ReflTransGen ((D.Gs (k + 1)).induce
        (staticSel D.Gs D.B (fun j => D.δ * D.U j) k : Set α)).Adj ⟨x, hx'⟩ b →
      (b : α) ∈ D.marked ∧ (b : α) ∈ compOf (D.act (k + 1)) (D.out fail k) x := by
    intro b hb
    induction hb with
    | refl => exact ⟨hxm, graphs_self_mem _ (hsub hxm)⟩
    | @tail b c _ hadj ih =>
      obtain ⟨hbm, hbc⟩ := ih
      have hcm : (c : α) ∈ D.marked := (staticSel_mem_iff D.Gs hGs D.B _ k b.property c.property
        (SimpleGraph.Adj.reachable hadj) D.J hkJ).1 hbm
      have hadj' : (D.act (k + 1)).Adj b c := Or.inr ⟨hadj, hbm, hcm⟩
      refine ⟨hcm, ?_⟩
      rw [← graphs_compOf_eq hbc, ← graphs_compOf_adj (hsub hbm) (hsub hcm) hadj']
      exact graphs_self_mem _ (hsub hcm)
  exact (hwalk ⟨y, hyk⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)).2

/-- The count of parts at an ordinary level, (29.7). -/
private theorem parts_ordinary (D : GraphData α) (hB : ∀ x, 0 ≤ D.B x)
    (hGs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) (hact : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (hδ : 0 < D.δ ∧ D.δ < 1) (fail : ℕ → Finset α → Prop) {k m : ℕ} (hkm : k < m)
    (hkJ : k + 1 ≤ D.J) (hU : 0 < D.U (k + 1)) {S : Finset α}
    (hS : S ∈ comps (D.act (m + 1)) (D.out fail m)) :
    ((comps (D.act (k + 1)) S).card : ℝ) ≤
      D.wt S / (D.δ * D.U (k + 1)) + D.light (k + 1) S := by
  classical
  have h := parts_card_le S D.B hB (comps (D.act (k + 1)) S)
    ((comps (D.act (k + 1)) S).filter fun P => D.Light (k + 1) P)
    (fun P hP => graphs_subset hP) (comps_disjoint _ _) (mul_pos hδ.1 hU) fun P hP hn => by
      have hl : ¬ D.Light (k + 1) P := fun h => hn (Finset.mem_filter.2 ⟨hP, h⟩)
      by_cases hm : ∃ x ∈ P, x ∈ D.marked
      · obtain ⟨x, hxP, hxm⟩ := hm
        have := part_heavy D hB hGs hact fail hkm hkJ hS (graphs_subset hP hxP) hxm
        rwa [graphs_eq_compOf hP hxP] at this
      · push Not at hm
        have h1 : D.U (k + 1) < D.wt P := by
          by_contra hle
          exact hl ⟨fun _ => hm, not_lt.1 hle⟩
        exact lt_of_le_of_lt (by nlinarith [hδ.2]) h1
  rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at h
  unfold GraphData.light GraphData.wt
  convert h

/-- The count of parts at a level with no failure of a tested part. -/
private theorem parts_diagonal (D : GraphData α) (hB : ∀ x, 0 ≤ D.B x)
    (hact : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1)) (fail : ℕ → Finset α → Prop) {r j : ℕ}
    (hr : 1 ≤ r) (hrt : r ≤ D.Jt + 1) (hj : 1 ≤ j) (hjr : j < r) (hJ : D.J < j) (hU : 0 < D.U j)
    (hno : ∀ P, D.Elig fail j P → ¬ fail j P) {S : Finset α}
    (hS : S ∈ comps (D.act r) (D.out fail (r - 1))) :
    ((comps (D.act j) S).card : ℝ) ≤ D.wt S / D.U j := by
  classical
  have h := parts_card_le S D.B hB (comps (D.act j) S) ∅
    (fun P hP => graphs_subset hP) (comps_disjoint _ _) hU fun P hP _ => by
      by_contra hle
      obtain ⟨h1, h2⟩ := (((inner_graphs D hact fail).2.1 r hr hrt S hS j hj hjr).2 P hP)
        ⟨fun h => absurd h (by omega), not_lt.1 hle⟩
      exact hno P h1 h2
  simpa [GraphData.wt] using h

end Det

/-- The tree cost of an incoming component is at most a quarter of `a₁B + c₁F + λ|S|`, the
display after (29.8), with the third sum for the levels `J < j ≤ Jt`. -/
private theorem quarter {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (D : GraphData (TileIndex N₁ N₂))
    (hJt : D.J ≤ D.Jt) (T Tk : ℕ → ℝ) (a₁ c₁ lam : ℝ) (fail : ℕ → Finset (TileIndex N₁ N₂) → Prop)
    (hB : ∀ x, 0 ≤ D.B x) (hact : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (hGs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1))
    (hfirst : ∀ A A', (D.act 1).Adj A A' → indexDist A A' ≤ 5)
    (hedge : ∀ j, 1 ≤ j → j ≤ D.Jt → ∀ A A', (D.act (j + 1)).Adj A A' →
      edgeCost A A' ≤ 67 * T (j + 1))
    (hδ : 0 < D.δ ∧ D.δ < 1) (hU : ∀ j, 1 ≤ j → j ≤ D.Jt → 0 < D.U j ∧ 0 ≤ T (j + 1))
    (hlam : 24 * Real.log 6 ≤ lam)
    (hrow : 268 * ((∑ j ∈ Finset.Icc 1 D.J, T (j + 1) / (D.δ * D.U j)) +
        ∑ j ∈ Finset.Ioc D.J D.Jt, T (j + 1) / D.U j) ≤ a₁ ∧
      ∀ j, 1 ≤ j → j ≤ D.J → 268 * T (j + 1) ≤ c₁ * Tk j)
    (r : ℕ) (hr : 1 ≤ r) (hrt : r ≤ D.Jt + 1)
    (hno : ∀ i, D.J < i → i < r → ∀ P, D.Elig fail i P → ¬ fail i P)
    (S : Finset (TileIndex N₁ N₂)) (hS : S ∈ comps (D.act r) (D.out fail (r - 1))) :
    4 * treeCost S ≤ a₁ * D.wt S + c₁ * D.cost Tk r S + lam * S.card := by
  classical
  have hw : 0 ≤ D.wt S := Finset.sum_nonneg fun x _ => hB x
  have htree := treeCost_le_levels S (fun h => D.act (min h (D.Jt + 1)))
    (fun h hh => D.graphs_act_mono hact (by omega) (by omega))
    (fun h => if 2 ≤ h ∧ h ≤ D.Jt + 1 then 67 * T h else 0)
    (fun h => by
      split_ifs with hh
      · have := (hU (h - 1) (by omega) (by omega)).2
        rw [Nat.sub_add_cancel (by omega)] at this
        linarith
      · exact le_rfl)
    (fun A A' h => hfirst A A' (by simpa using h))
    (fun h hh A A' h1 h2 => by
      by_cases hle : h ≤ D.Jt
      · rw [min_eq_left (by omega)] at h1
        rw [ite_eq_left (by omega)]
        exact hedge h hh hle A A' h1
      · rw [min_eq_right (by omega)] at h1 h2
        exact absurd h1 h2)
    r hr (by rw [min_eq_left hrt]; exact comps_connected hS)
  let co : ℕ → ℝ := fun h => if h ≤ D.J then T (h + 1) / (D.δ * D.U h) else T (h + 1) / D.U h
  let ch : ℕ → ℝ := fun h => if h ≤ D.J then (D.light h S : ℝ) * Tk h else 0
  have hterm : ∀ h ∈ Finset.Ico 1 r,
      4 * ((partCount (D.act (min h (D.Jt + 1))) S : ℝ) *
        (if 2 ≤ h + 1 ∧ h + 1 ≤ D.Jt + 1 then 67 * T (h + 1) else 0)) ≤
      D.wt S * (268 * co h) + c₁ * ch h := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hh
    obtain ⟨hUh, hTh⟩ := hU h h1 (by omega)
    rw [min_eq_left (by omega), ite_eq_left (by omega), partCount_eq]
    by_cases hJ : h ≤ D.J
    · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have hc := parts_ordinary D hB hGs hact hδ fail (by omega : k < m) hJ hUh hS
      have e1 := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 268 * T (k + 1 + 1))
      have e2 := mul_le_mul_of_nonneg_left (hrow.2 (k + 1) h1 hJ)
        (Nat.cast_nonneg (α := ℝ) (D.light (k + 1) S))
      have e3 : D.wt S / (D.δ * D.U (k + 1)) * (268 * T (k + 1 + 1)) =
          D.wt S * (268 * (T (k + 1 + 1) / (D.δ * D.U (k + 1)))) := by ring
      simp only [co, ch, hJ, ite_true]
      linarith
    · have hc := parts_diagonal D hB hact fail hr hrt h1 h2 (by omega) hUh
        (hno h (by omega) h2) hS
      have e1 := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 268 * T (h + 1))
      have e3 : D.wt S / D.U h * (268 * T (h + 1)) = D.wt S * (268 * (T (h + 1) / D.U h)) := by
        ring
      simp only [co, ch, hJ, ite_false]
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hcost : ∑ h ∈ Finset.Ico 1 r, ch h = D.cost Tk r S := by
    rw [GraphData.cost, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hco : ∑ h ∈ Finset.Ico 1 r, co h ≤ (∑ j ∈ Finset.Icc 1 D.J, T (j + 1) / (D.δ * D.U j)) +
      ∑ j ∈ Finset.Ioc D.J D.Jt, T (j + 1) / D.U j := by
    have e1 : ∑ j ∈ Finset.Icc 1 D.J, T (j + 1) / (D.δ * D.U j) = ∑ j ∈ Finset.Icc 1 D.J, co j :=
      Finset.sum_congr rfl fun j hj => by simp [co, (Finset.mem_Icc.1 hj).2]
    have e2 : ∑ j ∈ Finset.Ioc D.J D.Jt, T (j + 1) / D.U j = ∑ j ∈ Finset.Ioc D.J D.Jt, co j :=
      Finset.sum_congr rfl fun j hj => by simp [co, (Finset.mem_Ioc.1 hj).1]
    rw [e1, e2, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h hh _ => ?_
      · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ico] at hh ⊢
        omega
      · have hh' : 1 ≤ h ∧ h ≤ D.Jt := by
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hh
          omega
        obtain ⟨a, b⟩ := hU h hh'.1 hh'.2
        simp only [co]
        split_ifs
        · exact div_nonneg b (mul_pos hδ.1 a).le
        · exact div_nonneg b a.le
    · refine Finset.disjoint_left.2 fun h h1 h2 => ?_
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
  rw [hcost] at hsum
  have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hco (by norm_num)).trans
    hrow.1) hw
  have h2 := mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg (α := ℝ) S.card)
  linarith

/-! ### Events that depend on finitely many data -/

section Meas

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- An event that depends on a finite-valued quantity with measurable fibres is measurable. -/
private theorem meas_factor {γ : Type*} [Finite γ] {k : Ω → γ}
    (hk : ∀ c, MeasurableSet[m] {ω | k ω = c}) (p : Ω → Prop)
    (h : ∀ ω ω', k ω = k ω' → p ω → p ω') : MeasurableSet[m] {ω | p ω} := by
  classical
  have : {ω | p ω} = ⋃ c, {ω | k ω = c ∧ p ω} := by
    ext ω; simp
  rw [this]
  refine MeasurableSet.iUnion fun c => ?_
  by_cases hc : ∃ ω₀, k ω₀ = c ∧ p ω₀
  · obtain ⟨ω₀, h1, h2⟩ := hc
    have : {ω | k ω = c ∧ p ω} = {ω | k ω = c} := by
      ext ω
      exact ⟨fun h => h.1, fun h' => ⟨h', h ω₀ ω (h1.trans h'.symm) h2⟩⟩
    rw [this]; exact hk c
  · have : {ω | k ω = c ∧ p ω} = ∅ := by
      ext ω
      exact ⟨fun h => hc ⟨ω, h⟩, fun h => h.elim⟩
    rw [this]; exact MeasurableSet.empty

/-- A pair of quantities with measurable fibres has measurable fibres. -/
private theorem meas_pair {β γ : Type*} {f : Ω → β} {g : Ω → γ}
    (hf : ∀ c, MeasurableSet[m] {ω | f ω = c}) (hg : ∀ c, MeasurableSet[m] {ω | g ω = c})
    (c : β × γ) : MeasurableSet[m] {ω | (f ω, g ω) = c} := by
  have : {ω | (f ω, g ω) = c} = {ω | f ω = c.1} ∩ {ω | g ω = c.2} := by
    ext ω; exact Prod.ext_iff
  rw [this]; exact (hf _).inter (hg _)

/-- A random finite set with measurable membership events has measurable fibres. -/
private theorem meas_finset {β : Type*} [Finite β] {f : Ω → Finset β}
    (hf : ∀ x, MeasurableSet[m] {ω | x ∈ f ω}) (X : Finset β) :
    MeasurableSet[m] {ω | f ω = X} := by
  classical
  have : {ω | f ω = X} = ⋂ x, {ω | x ∈ f ω ↔ x ∈ X} := by
    ext ω; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ X
  · simpa [hx] using hf x
  · have e : {ω | x ∈ f ω ↔ x ∈ X} = {ω | x ∈ f ω}ᶜ := by
      ext ω; simp [hx]
    rw [e]; exact (hf x).compl

variable {α : Type*} [Fintype α]

/-- The static selection is a function of the costs with measurable fibres. -/
private theorem meas_static (G : ℕ → SimpleGraph α) (θ : ℕ → ℝ) (B : Ω → α → ℝ)
    (hB : ∀ x, Measurable[m] fun ω => B ω x) (h : ℕ) (X : Finset α) :
    MeasurableSet[m] {ω | staticSel G (B ω) θ h = X} := by
  classical
  induction h generalizing X with
  | zero =>
    refine meas_finset (fun x => ?_) X
    have : {ω | x ∈ staticSel G (B ω) θ 0} = (fun ω => B ω x) ⁻¹' Set.Ioi 0 := by
      ext ω; simp [staticSel]
    rw [this]; exact hB x measurableSet_Ioi
  | succ h ih =>
    refine meas_finset (fun x => ?_) X
    have : {ω | x ∈ staticSel G (B ω) θ (h + 1)} = ⋃ Y : Finset α,
        {ω | staticSel G (B ω) θ h = Y} ∩
          {ω | x ∈ Y ∧ θ (h + 1) < ∑ y ∈ compOf (G (h + 1)) Y x, B ω y} := by
      ext ω
      have e : x ∈ staticSel G (B ω) θ (h + 1) ↔ x ∈ staticSel G (B ω) θ h ∧
          θ (h + 1) < ∑ y ∈ compOf (G (h + 1)) (staticSel G (B ω) θ h) x, B ω y := by
        rw [staticSel, Finset.mem_filter, graphs_compWeight_eq]
      simp only [e, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
    rw [this]
    refine MeasurableSet.iUnion fun Y => (ih Y).inter ?_
    by_cases hx : x ∈ Y
    · simp only [hx, true_and]
      exact (Finset.measurable_sum (compOf (G (h + 1)) Y x) fun y _ => hB y) measurableSet_Ioi
    · simp only [hx, false_and]
      exact MeasurableSet.empty

end Meas

/-! ### The warm data -/

section Warm

variable {Ω α : Type*} [Fintype α]

open Classical in
/-- The warm data read by the tests of level `j`: the marked set and the sets of weight at most
`U_j`. -/
def forest_key (D : GraphData α) (j : ℕ) : Finset α × Finset (Finset α) :=
  (D.marked, Finset.univ.filter fun P => D.wt P ≤ D.U j)

/-- Two families of costs with the same static data and the same key have the same actual graphs and
the same light sets. -/
private theorem key_eq {D D' : GraphData α} (hs : D.Gs = D'.Gs ∧ D.Ga = D'.Ga) (hJ : D.J = D'.J)
    {j : ℕ} (h : forest_key D j = forest_key D' j) :
    (∀ i, D.act i = D'.act i) ∧ ∀ P, D.Light j P ↔ D'.Light j P := by
  classical
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : D.marked = D'.marked := h1
  have h3 : ∀ P, D.wt P ≤ D.U j ↔ D'.wt P ≤ D'.U j := fun P => by
    have := Finset.ext_iff.1 h2 P
    simpa [forest_key] using this
  refine ⟨fun i => ?_, fun P => ?_⟩
  · ext x y
    simp only [GraphData.act, h1', hs.1, hs.2]
  · simp only [GraphData.Light, h1', hJ, h3]

/-- The key is known with the costs. -/
private theorem meas_key {m : MeasurableSpace Ω} (gd : Ω → GraphData α) (J : ℕ) (U : ℕ → ℝ) (δ : ℝ)
    (hJ : ∀ ω, (gd ω).J = J) (hU : ∀ ω, (gd ω).U = U) (hδ : ∀ ω, (gd ω).δ = δ)
    (hgeo : ∀ ω ω', (gd ω).Gs = (gd ω').Gs)
    (hB : ∀ A, Measurable[m] fun ω => (gd ω).B A) (j : ℕ) (c : Finset α × Finset (Finset α)) :
    MeasurableSet[m] {ω | forest_key (gd ω) j = c} := by
  classical
  refine meas_pair (fun X => ?_) (fun X => meas_finset (fun P => ?_) X) c
  · rcases isEmpty_or_nonempty Ω with h | ⟨⟨ω₀⟩⟩
    · rw [Set.eq_empty_of_isEmpty {ω | (gd ω).marked = X}]; exact MeasurableSet.empty
    · have := meas_static (gd ω₀).Gs (fun j => δ * U j) (fun ω => (gd ω).B) hB J X
      convert this using 4 with ω
      rw [GraphData.marked, hJ, hU, hδ, hgeo ω ω₀]
  · have : {ω | P ∈ Finset.univ.filter fun P => (gd ω).wt P ≤ (gd ω).U j} =
        (fun ω => ∑ x ∈ P, (gd ω).B x) ⁻¹' Set.Iic (U j) := by
      ext ω; simp [GraphData.wt, hU]
    rw [this]
    exact (Finset.measurable_sum P fun y _ => hB y) measurableSet_Iic

/-- For an adapted failure pattern the outstanding set after level `j` is known at level `j`. -/
private theorem meas_out {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (gd : Ω → GraphData α)
    (J : ℕ) (hJ : ∀ ω, (gd ω).J = J)
    (hgeo : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga)
    (hB : ∀ A, Measurable[ℱ 0] fun ω => (gd ω).B A)
    (hkey : ∀ j c, MeasurableSet[ℱ 0] {ω | forest_key (gd ω) j = c})
    (fail : Ω → ℕ → Finset α → Prop) (hf : ∀ j P, MeasurableSet[ℱ j] {ω | fail ω j P}) (j : ℕ)
    (X : Finset α) : MeasurableSet[ℱ j] {ω | (gd ω).out (fail ω) j = X} := by
  classical
  induction j generalizing X with
  | zero =>
    refine meas_finset (fun x => ?_) X
    simp only [GraphData.graphs_mem_out_zero]
    exact hB x measurableSet_Ioi
  | succ j ih =>
    have h1 := fun c => ℱ.mono (Nat.zero_le (j + 1)) _ (hkey (j + 1) c)
    have h2 := fun X => ℱ.mono (Nat.le_succ j) _ (ih X)
    have h3 := meas_finset (m := ℱ (j + 1))
      (f := fun ω => Finset.univ.filter fun P => fail ω (j + 1) P)
      (fun P => by simpa using hf (j + 1) P)
    refine meas_factor (meas_pair h1 (meas_pair h2 h3)) _ fun ω ω' h h' => ?_
    obtain ⟨a, bc⟩ := Prod.ext_iff.1 h
    obtain ⟨b, c⟩ := Prod.ext_iff.1 bc
    obtain ⟨a1, a2⟩ := key_eq (hgeo ω ω') ((hJ ω).trans (hJ ω').symm) a
    have b' : (gd ω).out (fail ω) j = (gd ω').out (fail ω') j := b
    have c' : ∀ P, fail ω (j + 1) P ↔ fail ω' (j + 1) P := fun P => by
      have := Finset.ext_iff.1 c P
      simpa using this
    rw [← h']
    ext x
    rw [GraphData.graphs_mem_out_succ, GraphData.graphs_mem_out_succ, b', a1, a2, c']

end Warm

/-- The forest iteration for §§33 and 34: the levels `J < j ≤ Jt` are the diagonal
rounds before the last one, at which no failure is charged because a failure stops the run. The
charged cost runs over `j ≤ J`; the tree row has the third sum. -/
theorem inner_forest {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (ℱ : Filtration ℕ mΩ)
    (gd : Ω → GraphData (TileIndex N₁ N₂)) (J Jt : ℕ) (hJt : J ≤ Jt) (T Tk U : ℕ → ℝ)
    (δ a₁ c₁ lam V : ℝ) (fail : Ω → ℕ → Finset (TileIndex N₁ N₂) → Prop) (Good : ℕ → Set Ω)
    (hdat : ∀ ω, ((gd ω).J = J ∧ (gd ω).Jt = Jt) ∧ (gd ω).U = U ∧ (gd ω).δ = δ ∧
      (∀ A, 0 ≤ (gd ω).B A) ∧
      (∀ j, 1 ≤ j → (gd ω).act j ≤ (gd ω).act (j + 1)) ∧
      (∀ j, 1 ≤ j → (gd ω).Gs j ≤ (gd ω).Gs (j + 1)) ∧ (gd ω).Gs 1 = (gd ω).Ga 1 ∧
      (∀ A A', ((gd ω).act 1).Adj A A' → indexDist A A' ≤ 5) ∧
      ∀ j, 1 ≤ j → j ≤ Jt → ∀ A A', ((gd ω).act (j + 1)).Adj A A' → edgeCost A A' ≤ 67 * T (j + 1))
    (hgeo : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga)
    (hBm : ∀ A, Measurable[ℱ 0] fun ω => (gd ω).B A)
    (hG : Antitone Good) (hGm : ∀ j, MeasurableSet[ℱ j] (Good j))
    (hfm : ∀ j P, MeasurableSet[ℱ j] (Good j ∩ {ω | fail ω j P}))
    (hdiag : ∀ j, J < j → j ≤ Jt → ∀ ω ∈ Good j, ∀ P, (gd ω).Elig (fail ω) j P → ¬ fail ω j P)
    (hδ : 0 < δ ∧ δ < 1) (hU : ∀ j, 1 ≤ j → j ≤ Jt → 0 < U j ∧ 0 ≤ T (j + 1))
    (hTk : ∀ j, 1 ≤ j → j ≤ J → 0 < Tk j)
    (ha : 0 < a₁) (hc : 0 < c₁) (hV : (N₁ : ℝ) * N₂ ≤ V)
    (hlam : 24 * Real.log 6 ≤ lam ∧ 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1)
    (hrow : 268 * ((∑ j ∈ Finset.Icc 1 J, T (j + 1) / (δ * U j)) +
        ∑ j ∈ Finset.Ioc J Jt, T (j + 1) / U j) ≤ a₁ ∧
      ∀ j, 1 ≤ j → j ≤ J → 268 * T (j + 1) ≤ c₁ * Tk j)
    (hmom : ∀ S : Finset (TileIndex N₁ N₂), S.Nonempty →
      ∫⁻ ω in {ω | ∀ A ∈ S, 0 < (gd ω).B A}, ENNReal.ofReal (Real.exp (a₁ * (gd ω).wt S)) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(lam * S.card))))
    (hjoint : ∀ j, 1 ≤ j → j ≤ J → ∀ Q : Finset (Finset (TileIndex N₁ N₂)),
      JointFailureBound μ (ℱ (j - 1))
        {ω | ω ∈ Good j ∧ ∀ P ∈ Q, (gd ω).Elig (fail ω) j P ∧ fail ω j P}
        (Real.exp (-(c₁ * Q.card * Tk j)))) :
    μ {ω | ∃ r, 1 ≤ r ∧ r ≤ Jt + 1 ∧ ω ∈ Good (r - 1) ∧
        ∃ S ∈ comps ((gd ω).act r) ((gd ω).out (fail ω) (r - 1)),
          332 * (1 + Real.log V) < a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk r S + lam * S.card} ≤
      ENNReal.ofReal ((Jt + 1) * V ^ (-165 : ℝ)) ∧
    ∀ ω, ∀ r, 1 ≤ r → r ≤ Jt + 1 →
      (∀ i, J < i → i < r → ∀ P, (gd ω).Elig (fail ω) i P → ¬ fail ω i P) →
      ∀ S ∈ comps ((gd ω).act r) ((gd ω).out (fail ω) (r - 1)),
        4 * treeCost S ≤ a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk r S + lam * S.card := by
  classical
  have hdJ : ∀ ω, (gd ω).J = J := fun ω => (hdat ω).1.1
  have hdJt : ∀ ω, (gd ω).Jt = Jt := fun ω => (hdat ω).1.2
  have hdU : ∀ ω, (gd ω).U = U := fun ω => (hdat ω).2.1
  have hdδ : ∀ ω, (gd ω).δ = δ := fun ω => (hdat ω).2.2.1
  have hB0 : ∀ ω A, 0 ≤ (gd ω).B A := fun ω => (hdat ω).2.2.2.1
  have hact : ∀ ω j, 1 ≤ j → (gd ω).act j ≤ (gd ω).act (j + 1) := fun ω => (hdat ω).2.2.2.2.1
  -- the deterministic bound
  have hdet : ∀ ω, ∀ r, 1 ≤ r → r ≤ Jt + 1 →
      (∀ i, J < i → i < r → ∀ P, (gd ω).Elig (fail ω) i P → ¬ fail ω i P) →
      ∀ S ∈ comps ((gd ω).act r) ((gd ω).out (fail ω) (r - 1)),
        4 * treeCost S ≤ a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk r S + lam * S.card := by
    intro ω r hr hrt hno S hS
    obtain ⟨⟨e1, e2⟩, e3, e4, h5, h6, h7, -, h9, h10⟩ := hdat ω
    refine quarter (gd ω) (by rw [e1, e2]; exact hJt) T Tk a₁ c₁ lam (fail ω) h5 h6 h7 h9
      (by rw [e2]; exact h10) (by rw [e4]; exact hδ) (by rw [e2, e3]; exact hU) hlam.1
      (by rw [e1, e2, e3, e4]; exact hrow) r hr (by rw [e2]; exact hrt) (by rw [e1]; exact hno) S hS
  refine ⟨?_, hdet⟩
  have hkey := meas_key (m := ℱ 0) gd J U δ hdJ hdU hdδ (fun ω ω' => (hgeo ω ω').1) hBm
  have hkeq := fun ω ω' j (h : forest_key (gd ω) j = forest_key (gd ω') j) =>
    key_eq (hgeo ω ω') ((hdJ ω).trans (hdJ ω').symm) h
  -- the failures on `Good`
  let fail' : Ω → ℕ → Finset (TileIndex N₁ N₂) → Prop := fun ω j P => ω ∈ Good j ∧ fail ω j P
  have hout' := meas_out ℱ gd J hdJ hgeo hBm hkey fail' hfm
  have houteq : ∀ j, ∀ ω ∈ Good j, ∀ i ≤ j, (gd ω).out (fail' ω) i = (gd ω).out (fail ω) i :=
    fun j ω hω i hi => (inner_graphs (gd ω) (hact ω) (fail ω)).1 (fail' ω) i fun i' hi' P =>
      ⟨fun h => ⟨hG (hi'.trans hi) hω, h⟩, fun h => h.2⟩
  -- the cut for one component
  have hcut : ∀ r < Jt + 1, ∀ S : Finset (TileIndex N₁ N₂), S.Nonempty →
      μ ({ω | ω ∈ Good r ∧ S ∈ comps ((gd ω).act (r + 1)) ((gd ω).out (fail ω) r)} ∩
        {ω | 332 * (1 + Real.log V) <
          a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk (r + 1) S + lam * S.card}) ≤
      ENNReal.ofReal (Real.exp
        (-treeCost S - 332 * (1 + Real.log V) / 2 - lam * S.card / 4)) := by
    intro r hr S hSne
    -- light parts of `S`
    let q : ℕ → Ω → Finset (Finset (TileIndex N₁ N₂)) := fun j ω =>
      (comps ((gd ω).act j) S).filter fun P => (gd ω).Light j P
    have hq : ∀ j ω, ((gd ω).light j S : ℝ) = (q j ω).card := fun j ω => by
      simp only [GraphData.light, q]
    have hqm : ∀ j Q, MeasurableSet[ℱ 0] {ω | q j ω = Q} := fun j Q =>
      meas_factor (hkey j) _ fun ω ω' h h' => by
        obtain ⟨a1, a2⟩ := hkeq ω ω' j h
        rw [← h']
        simp only [q, a1, a2]
    have hlm : ∀ j, Measurable[ℱ 0] fun ω => ((gd ω).light j S : ℝ) := fun j => by
      simp only [hq]
      exact fun s _ => meas_factor (hqm j) (fun ω => ((q j ω).card : ℝ) ∈ s)
        fun ω ω' h h' => h ▸ h'
    have hcm : Measurable[ℱ 0] fun ω => (gd ω).cost Tk (r + 1) S := by
      simp only [GraphData.cost, hdJ]
      exact Finset.measurable_sum _ fun j _ => (hlm j).mul_const _
    have hwm : Measurable[ℱ 0] fun ω => (gd ω).wt S := Finset.measurable_sum S fun x _ => hBm x
    -- the failure events
    let R : ℕ := min (r + 1) (J + 1) - 1
    let Fl : ℕ → Set Ω := fun h => if h + 1 ≤ J then
      {ω | ω ∈ Good (h + 1) ∧ ∀ P ∈ q (h + 1) ω, (gd ω).Elig (fail ω) (h + 1) P ∧
        fail ω (h + 1) P} else Set.univ
    let Qh : ℕ → Ω → ℝ := fun h ω => if h + 1 ≤ J then ((gd ω).light (h + 1) S : ℝ) * Tk (h + 1)
      else 0
    have hFlm : ∀ h, MeasurableSet[ℱ (h + 1)] (Fl h) := by
      intro h
      by_cases hh : h + 1 ≤ J
      · have e : Fl h = Good (h + 1) ∩ {ω | ∀ P ∈ q (h + 1) ω,
            (gd ω).Elig (fail' ω) (h + 1) P ∧ fail' ω (h + 1) P} := by
          ext ω
          simp only [Fl, hh, ite_true, Set.mem_ofPred_eq, Set.mem_inter_iff]
          refine and_congr_right fun hω => forall₂_congr fun P _ => and_congr ?_
            ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩
          simp only [GraphData.Elig, Nat.add_sub_cancel, houteq (h + 1) ω hω h (Nat.le_succ h)]
        rw [e]
        refine (hGm _).inter ?_
        have h1 := fun c => ℱ.mono (Nat.zero_le (h + 1)) _ (hkey (h + 1) c)
        have h2 := fun X => ℱ.mono (Nat.le_succ h) _ (hout' h X)
        have h3 := meas_finset (m := ℱ (h + 1))
          (f := fun ω => Finset.univ.filter fun P => fail' ω (h + 1) P)
          (fun P => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hfm (h + 1) P)
        refine meas_factor (meas_pair h1 (meas_pair h2 h3)) _ fun ω ω' hk h' P hP => ?_
        obtain ⟨a, bc⟩ := Prod.ext_iff.1 hk
        obtain ⟨b, c⟩ := Prod.ext_iff.1 bc
        obtain ⟨a1, a2⟩ := hkeq ω ω' _ a
        have b' : (gd ω).out (fail' ω) h = (gd ω').out (fail' ω') h := b
        have c' := Finset.ext_iff.1 c P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at c'
        have hP' : P ∈ q (h + 1) ω := by simpa only [q, a1, a2] using hP
        have := h' P hP'
        simp only [GraphData.Elig, Nat.add_sub_cancel] at this ⊢
        rw [← a1, ← b', ← a2, ← c']
        exact this
      · simp only [Fl, hh, ite_false]; exact MeasurableSet.univ
    have hQm : ∀ h, Measurable[ℱ 0] (Qh h) := by
      intro h
      by_cases hh : h + 1 ≤ J
      · simp only [Qh, hh, ite_true]; exact (hlm _).mul_const _
      · simp only [Qh, hh, ite_false]; exact measurable_const
    have hstep : ∀ h, ∀ E, MeasurableSet[ℱ h] E → E ⊆ (Set.univ : Set Ω) →
        μ (E ∩ Fl h) ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * Qh h ω))) ∂μ := by
      intro h E hE _
      by_cases hh : h + 1 ≤ J
      · have := stepBound_of_joint μ (ℱ h) (ℱ.le h) (q (h + 1))
          (fun Q => ℱ.mono (Nat.zero_le h) _ (hqm (h + 1) Q)) (Fl h)
          (fun Q => (Q.card : ℝ) * Tk (h + 1)) c₁ (fun Q E' hE' => ?_) E hE
        · simpa only [Qh, hh, ite_true, hq] using this
        · have hj := hjoint (h + 1) (by omega) hh Q E' hE'
          rw [mul_assoc] at hj
          refine (measure_mono ?_).trans hj
          rintro ω ⟨h1, h2, h3⟩
          simp only [Fl, hh, ite_true] at h2
          have h3' : q (h + 1) ω = Q := h3
          exact ⟨h1, h2.1, fun P hP => h2.2 P (h3' ▸ hP)⟩
      · simp only [Fl, Qh, hh, ite_false, Set.inter_univ, mul_zero, neg_zero, Real.exp_zero,
          ENNReal.ofReal_one, setLIntegral_one]
        exact le_rfl
    have hsumQ : ∀ ω, ∑ h ∈ Finset.range R, Qh h ω = (gd ω).cost Tk (r + 1) S := by
      intro ω
      rw [GraphData.cost, hdJ, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh' := Finset.mem_range.1 hh
      have : h + 1 ≤ J := by omega
      simp only [Qh, this, ite_true, add_comm 1 h]
    have htower := fun E hE => failure_tower μ ℱ (fun _ => Set.univ) Fl Qh c₁
      (fun _ => MeasurableSet.univ) (fun _ => Set.subset_univ _) hFlm hQm hstep R E hE
    simp only [hsumQ] at htower
    -- the warm event
    have hsubE : MeasurableSet[ℱ 0] {ω | ∀ A ∈ S, 0 < (gd ω).B A} := by
      have : {ω | ∀ A ∈ S, 0 < (gd ω).B A} = ⋂ A ∈ S, (fun ω => (gd ω).B A) ⁻¹' Set.Ioi 0 := by
        ext ω; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun A _ => hBm A measurableSet_Ioi
    have hF0 : ∀ ω, 0 ≤ (gd ω).cost Tk (r + 1) S := fun ω => by
      rw [GraphData.cost, hdJ]
      refine Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hTk j ?_ ?_).le <;>
      · have := Finset.mem_Ico.1 hj
        omega
    refine tree_cutoff μ (ℱ 0) (ℱ.le 0) (fun ω => (gd ω).wt S)
      (fun ω => (gd ω).cost Tk (r + 1) S)
      ({ω | ∀ A ∈ S, 0 < (gd ω).B A} ∩ {ω | 4 * treeCost S ≤
        a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk (r + 1) S + lam * S.card}) _ ha.le hc.le hwm hcm
      (hsubE.inter ((((hwm.const_mul a₁).add (hcm.const_mul c₁)).add_const _) measurableSet_Ici))
      (fun ω => Finset.sum_nonneg fun x _ => hB0 ω x) hF0
      ((lintegral_mono_set Set.inter_subset_left).trans (hmom S hSne)) (fun E hE => ?_) ?_
      fun ω hω => hω.2
    · refine (measure_mono ?_).trans (htower E hE)
      rintro ω ⟨⟨hω, hS⟩, hE⟩
      refine ⟨hE, Set.mem_iInter₂.2 fun h hh => ?_⟩
      have hh' := Finset.mem_range.1 hh
      have hhJ : h + 1 ≤ J := by omega
      simp only [Fl, hhJ, ite_true]
      refine ⟨hG (by omega) hω, fun P hP => ?_⟩
      obtain ⟨hP1, hP2⟩ := Finset.mem_filter.1 hP
      exact ((inner_graphs (gd ω) (hact ω) (fail ω)).2.1 (r + 1) (by omega)
        (by rw [hdJt]; omega) S hS (h + 1) (by omega) (by omega)).2 P hP1 hP2
    · rintro ω ⟨hω, hS⟩
      refine ⟨fun A hA => ?_, hdet ω (r + 1) (by omega) (by omega) (fun i hi hir => ?_) S hS⟩
      · exact ((gd ω).graphs_mem_out_zero (fail ω)).1
          ((gd ω).graphs_out_anti (fail ω) (Nat.zero_le r) (graphs_subset hS hA))
      · exact hdiag i hi (by omega) ω (hG (by omega) hω)
  -- the union
  have hun := forest_union_rpow μ (Jt + 1)
    (fun r S => {ω | ω ∈ Good r ∧ S ∈ comps ((gd ω).act (r + 1)) ((gd ω).out (fail ω) r)})
    (fun r S ω => a₁ * (gd ω).wt S + c₁ * (gd ω).cost Tk (r + 1) S + lam * S.card)
    (lam := lam) (V := V) (D₀ := 80) hV (by norm_num) hlam.2 (fun r hr S hS => by
      have := hcut r hr S hS
      rw [show 332 * (1 + Real.log V) / 2 = 2 * (80 + 3) * (1 + Real.log V) by ring] at this
      rwa [show (4 * (80 + 3) : ℝ) = 332 by norm_num])
  rw [show (4 * (80 + 3) : ℝ) = 332 by norm_num, show (-(2 * 80 + 5) : ℝ) = -165 by norm_num,
    Nat.cast_add_one] at hun
  refine (measure_mono ?_).trans hun
  rintro ω ⟨r, hr, hrt, hω, S, hS, hlt⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hω hS
  exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega),
    Set.mem_iUnion₂.2 ⟨S, graphs_nonempty hS, ⟨hω, hS⟩, hlt⟩⟩

end Anderson2D.Inner
