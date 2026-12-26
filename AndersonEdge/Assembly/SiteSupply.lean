module

public import AndersonEdge.Density.TestEvent
public import AndersonEdge.Witness.Site
public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Density.PathRow
public import AndersonEdge.Density.Static
public import AndersonEdge.Assembly.PathRows

/-!
# The demand of §41 on the sections of §39

The two points of a section of §39 [sec:determinant] in the form that §41 [sec:witness] reads.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- The square of a chart constant has the side of `sqNum`. -/
theorem cell_side (cc : ChartConst) {u h d t : ℝ}
    (hc : h < Real.exp (-sizeCut u) → Nonempty (cc.At u h d t)) :
    (cc.cell u h d t).side = 32 * sqNum cc.Bc u h t + 1 ∧
      (cc.cell u h d t).rad = sqRad cc.Bc u h t := by
  unfold ChartConst.cell sqNum sqRad
  by_cases hf : h < Real.exp (-sizeCut u)
  · rw [dite_eq_left ⟨hf, hc hf⟩, ite_eq_left hf, ite_eq_left hf]
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right fun h => hf h.1, ite_eq_right hf, ite_eq_right hf]
    exact ⟨rfl, rfl⟩

/-- The boundary data of `PairOk` on the square of a chart are those of `SquarePair`. -/
theorem square_of_pair (cc : ChartConst) (ha : 1 < cc.a₀) {l : ℕ} {u h d t η : ℝ}
    (hf : h < Real.exp (-sizeCut u)) (hc : Nonempty (cc.At u h d t)) (c : Site l)
    {X X₀ : Site l → ℝ} {z : ℝ}
    (hX : X ∘ sqPt c (cc.cell u h d t).side =
      (cc.cell u h d t).Φ z (X₀ ∘ sqPt c (cc.cell u h d t).side))
    (hp : PairOk (lateM u h t) d (Real.exp (-(cc.a₀ * precU u))) η (cc.cell u h d t) z
      (X₀ ∘ sqPt c (cc.cell u h d t).side)) :
    SquarePair (lateM u h t) d (sqNum cc.Bc u h t) (X ∘ sqPt c (32 * sqNum cc.Bc u h t + 1))
      (X₀ ∘ sqPt c (32 * sqNum cc.Bc u h t + 1))
      ((cc.cell u h d t).x z (X₀ ∘ sqPt c (cc.cell u h d t).side)) (Real.exp (-precU u)) η := by
  have hcell : cc.cell u h d t = hc.some.cell := by
    unfold ChartConst.cell; exact dite_eq_left ⟨hf, hc⟩
  have hN : sqNum cc.Bc u h t = locN cc.Bc u h t := by unfold sqNum; exact ite_eq_left hf
  have hU : 0 < precU u := Real.exp_pos _
  have hδ : Real.exp (-(cc.a₀ * precU u)) ≤ Real.exp (-precU u) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [hcell] at hX hp ⊢
  rw [hN]
  obtain ⟨h1, h2, h3, m, h4, h5⟩ := hp
  rw [← hX] at h1 h3 h5
  exact ⟨h1, h2, fun v => (h3 v).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _)),
    m, h4, h5.trans hδ⟩

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- Two points of a section of §39 [sec:determinant] are a `SecPair` for the kept labels. -/
theorem pair_of_two (cc : ChartConst) (hcc : cc.Ok) {κ : ℝ} : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S x,
    ∀ E : Set (GridSpace (Site l) n Ωs), E ⊆ Q.Usable cc H κ 𝒞 S ∩ Q.lateTests cc H r →
      SecBorder Q cc.Bc H r S x E (Q.sections cc K H r S x) := by
  classical
  have hcc' := hcc
  obtain ⟨ha, -, u₁, -, HO⟩ := hcc'
  obtain ⟨u₂, h₂, H₂⟩ := two_points cc hcc κ
  obtain ⟨u₃, -, H₃⟩ := keep_spec cc hcc κ
  obtain ⟨u₄, -, H₄⟩ := good_of_usable cc hcc κ
  obtain ⟨u₅, -, H₅⟩ := late_after
  obtain ⟨u₆, -, H₆⟩ := secData_known cc hcc κ
  refine ⟨max (max u₁ u₂) (max (max u₃ u₄) (max u₅ u₆)),
    h₂.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr' S x E hE ω₀ hω₀
  simp only [max_le_iff] at hu
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, u5, u6⟩ := hu
  have hu0 : 0 < H.u := by linarith
  obtain ⟨m1, m2, m3, -⟩ := AsmPath.mesh_of_ok hQ
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg hu0.le _
  have hτ : 1 ≤ Q.τ r := by linarith [H₅ _ u5 _ hQ.times.2.2.1 r hr]
  have hne : H.h < Real.exp (-sizeCut H.u) → Nonempty (cc.At H.u H.h H.d (Q.τ r)) :=
    fun hf => HO H.u H.h H.d (Q.τ r) u1 m1 hf.le m2 m3 hτ
  obtain ⟨hside, hrad⟩ := cell_side cc hne
  obtain ⟨-, -, hout⟩ := H₆ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u6 hQ r hr hr' S x
  obtain ⟨hap, -⟩ := H₄ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u4 hQ r hr hr' S x (hE hω₀)
  obtain ⟨hn1, -, -⟩ := H₃ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u3 hQ r hr hr' S x ω₀ (hE hω₀).1
  have hlab : ∀ i, (Q.secData cc K H r S x).lab ω₀ i ∈ (Q.secData cc K H r S x).keep ω₀ :=
    fun i => Finset.orderEmbOfFin_mem _ rfl i
  have hrange : ∀ j : Fin (Q.Y.num S), j ∈ Set.range ((Q.secData cc K H r S x).lab ω₀) ↔
      j ∈ (Q.secData cc K H r S x).keep ω₀ := fun j => by
    have h := Finset.range_orderEmbOfFin ((Q.secData cc K H r S x).keep ω₀) rfl
    exact (Set.ext_iff.1 h j).trans Finset.mem_coe
  have hdisj : ∀ (L : Fin ((Q.sections cc K H r S x).num ω₀) ↪ Fin (Q.Y.num S)),
      (∀ i, L i ∈ (Q.secData cc K H r S x).keep ω₀) → ∀ (s : ℕ),
      (cc.cell H.u H.h H.d (Q.τ r)).side = s → ∀ i j v v',
        sqPt (Q.Y.site S ω₀ (L i)) s v = sqPt (Q.Y.site S ω₀ (L j)) s v' → i = j ∧ v = v' := by
    rintro L hL s rfl i j v v' h
    obtain ⟨e1, e2⟩ := hap _ (hL i) _ (hL j) v v' h
    exact ⟨L.injective e1, e2⟩
  refine ⟨(Q.secData cc K H r S x).lab ω₀, fun i => (Q.secData cc K H r S x).V ω₀
    ((Q.secData cc K H r S x).lab ω₀ i), fun j => ?_, hn1,
    hdisj _ hlab _ hside, ?_, ?_⟩
  · refine (hrange j).trans ?_
    rw [← hrad]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  · intro j
    have h : ∀ (σ v : ℝ), 0 ≤ σ → |max (-σ) (min σ v)| ≤ σ := fun σ v hσ =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact h (varDev H.u) _ (Real.exp_pos _).le
  · rintro ω ⟨-, hω⟩
    have ht := H₂ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D u2 hQ r hr hr' S x ω₀ (hE hω₀) ω hω
    have hx : (fun j => (Q.secData cc K H r S x).V ω₀ ((Q.secData cc K H r S x).lab ω₀ j) +
        ((Q.sections cc K H r S x).shift ω₀ ω).1 j + ((Q.sections cc K H r S x).shift ω₀ ω).2 j) =
        fun j => (Q.secData cc K H r S x).eff ω₀ ω ((Q.secData cc K H r S x).lab ω₀ j) :=
      funext fun j => (ht.split j).symm
    suffices hs : SecPair Q cc.Bc H r S ω₀ ω ((Q.secData cc K H r S x).lab ω₀) fun j =>
        (Q.secData cc K H r S x).eff ω₀ ω ((Q.secData cc K H r S x).lab ω₀ j) by
      rw [← hx] at hs
      exact hs
    obtain ⟨St, hSt⟩ := hQ.centers
    have hmono : Q.nd 0 ≤ Q.nd 1 := (hQ.nodes.2.1 0 (Nat.zero_le _)).le
    have hpast : ∀ {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β]
        (F : GridSpace (Site l) n Ωs → β), Measurable[gridPast (Q.nd 1)] F → F ω = F ω₀ :=
      fun F hF => (ht.past {w | F w = F ω₀} (hF (measurableSet_singleton _))).2 rfl
    have hsite : Q.Y.site S ω = Q.Y.site S ω₀ :=
      funext fun j => hpast (fun w => Q.Y.site S w j) (hSt.meas S j).1
    refine ⟨hsite, funext fun j => hpast (fun w => Q.Y.wt S w j)
      ((hSt.meas S j).2.mono (gridPast_mono hmono) le_rfl), fun a _ => ?_, fun j => ?_, ?_, ?_, ?_⟩
    · have h1 : Q.Rs ω a = Q.Rs ω₀ a := Matrix.ext fun y z => hpast (fun w => Q.Rs w a y z)
        ((measurable_pi_apply z).comp ((measurable_pi_apply y).comp
          ((hQ.resid.meas.1 a).mono (gridPast_mono hmono) le_rfl)))
      have h2 : Q.Pe ω a = Q.Pe ω₀ a := funext fun y => hpast (fun w => Q.Pe w a y)
        ((measurable_pi_apply y).comp (hQ.resid.meas.2.2 a))
      unfold AsmPath.R
      simp only [one_ne_zero, ite_false, h1, h2]
    · exact (ht.size _ (hlab j)).2
    · intro z hz
      refine ht.off z fun j hj v hv => ?_
      obtain ⟨i, rfl⟩ := (hrange j).2 hj
      have h3 : ∀ s : ℕ, (cc.cell H.u H.h H.d (Q.τ r)).side = s →
          ∀ v, sqPt (Q.Y.site S ω₀ ((Q.secData cc K H r S x).lab ω₀ i))
            (cc.cell H.u H.h H.d (Q.τ r)).side v = z →
          ∃ v', sqPt (Q.Y.site S ω₀ ((Q.secData cc K H r S x).lab ω₀ i)) s v' = z := by
        rintro s rfl v hv; exact ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := h3 _ hside v hv
      exact hz i v' hv'
    · intro hf j
      obtain ⟨z, -, h1, h2, h3⟩ := ht.fine hf _ (hlab j)
      rw [h2]
      rw [hout] at h1 h3 ⊢
      exact square_of_pair cc ha hf (hne hf) _ h1 h3
    · exact fun hl j => ht.literal hl _ (hlab j)

/-- A choice among events by a choice with countably many measurable values. -/
private theorem supply_bind {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A filtered finite set takes a given value on an event if every condition is an event. -/
private theorem supply_filter {α β : Type*} [MeasurableSpace α] [Finite β] (X : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] (hp : ∀ y, MeasurableSet {a | p a y})
    (T : Finset β) : MeasurableSet {a | X.filter (p a) = T} := by
  have e : {a | X.filter (p a) = T} = ⋂ y, {a | (y ∈ X ∧ p a y) ↔ y ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun y => ?_
  rw [measurableSet_setOfPred]
  exact (measurable_const.and (measurableSet_setOfPred.1 (hp y))).iff measurable_const

/-- The static sets of §31.2 take a given value on an event of the charges. -/
private theorem supply_static {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (T : Finset β) : MeasurableSet {a | staticSet Λ ds (B a) j = T} := by
  classical
  unfold staticSet
  induction j generalizing T with
  | zero =>
    simp only [staticSel]
    exact supply_filter _ _ (fun x => measurableSet_lt measurable_const (hB x)) T
  | succ j ih =>
    simp only [staticSel]
    refine supply_bind ih (p := fun X a => X.filter (fun x => Λ.drop * Λ.cut (j + 1) <
      compWeight (distGraph ds (Real.exp (11 * Λ.time (j + 1)))) X (B a) x) = T) fun X => ?_
    refine supply_filter _ _ (fun x => measurableSet_lt measurable_const ?_) T
    unfold compWeight
    exact Finset.measurable_sum _ fun y _ => hB y

/-- A bound of the charge outside a static set of §31.2 is an event of the charges. -/
private theorem supply_lost {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (S : Finset β) (c : ℝ) : MeasurableSet {a | lostCharge Λ ds (B a) j S ≤ c} := by
  classical
  have h := supply_bind (supply_static hB Λ ds j)
    (p := fun X a => ∑ x ∈ S.filter (fun x => x ∉ X), B a x ≤ c)
    fun X => measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const
  unfold lostCharge
  convert h

/-- The bound (31.11) [eq:R11] of the unmarked charge of a set of tiles is known at every node of a
stage. -/
theorem fewLost_past {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {K : StageConst}
    {H : HostPar} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (S : Finset (TileIndex kt kt)) (m : ℕ) :
    MeasurableSet[gridPast (Q.nd m)] (Q.fewLost H S) := by
  have hmono : Monotone Q.nd := by
    refine monotone_nat_of_le_succ fun j => ?_
    rcases le_or_gt j lastLevel with h | h
    · exact (hQ.nodes.2.1 j h).le
    · rw [hQ.nodes.2.2.2 j h, hQ.nodes.2.2.2 (j + 1) (by omega)]
  have hB : ∀ x, Measurable[gridPast (Q.nd m)] fun ω => Q.B ω x := fun x =>
    (hQ.charge.1 x).mono (gridPast_mono (hmono (Nat.zero_le m))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  unfold AsmPath.fewLost
  exact supply_lost hB (schedLevels H.u Q.τ) Q.ds numOrd S _

/-- **(31.11) [eq:R11] on the event of a late test**: a tested part at a late level has the unmarked
charge `uD^{−1.2}`, by the native events and the bounds of the forest. -/
theorem fewLost_of_late {a b κ : ℝ} {𝒞 : SiteFam} (ha : 0 < a) (hb : 0 < b) {A₀ : ℝ}
    (hA : 0 < forestRate A₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε N0 AF D : ℝ), u₀ ≤ H.u → 1 ≤ H.T →
    H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs))
      (St : Set (GridSpace (Site l) n Ωs)) (r : ℕ), numOrd < r → r ≤ lastLevel →
      ∀ S : Finset (TileIndex kt kt), lateEvent A₀ a K H b Q 𝒩 St r S ⊆ Q.fewLost H S := by
  obtain ⟨u₀, h₀⟩ := schedule_unmarked (Cw := κ) ha hb hA
  refine ⟨max u₀ 1, le_max_right _ _, ?_⟩
  rintro H K l kt n _ _ Ωs _ Q ε N0 AF D hu hT hTu hQ 𝒩 St r hr hr' S ω
    ⟨⟨⟨⟨⟨h1, -⟩, -⟩, h2⟩, h3⟩, h4, -⟩
  exact (h₀ H.u ((le_max_left _ _).trans hu) kt kt H.T Q.τ Q.ds (H.u ^ κ) (Q.B ω) _ r S
    (AsmPath.lateComponent hQ hT hTu hr hr' h1 h2 h3 h4)).2

/-- The event of the late test in §39 [sec:determinant] for the site and the type `q`, with the
bound (31.11) [eq:R11] of the unmarked charge, is contained in the event that §41 [sec:witness]
reads. -/
theorem lateBase_of_test (Q : AsmPath l kt n Ωs) (cc : ChartConst) (K : StageConst) (H : HostPar)
    (g : ℝ) (Sc Sa : Set (GridSpace (Site l) n Ωs)) (r : ℕ) (S : Finset (TileIndex kt kt))
    (q : Bool × Site l) : testEvent Q cc K H g Sc (Sa ∩ Q.fewLost H S) r S q ⊆
      (lateBase Q K H r S q ∩ Sa) \ growthFail Q K H g r := by
  rintro ω ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨h6, h7, h10⟩, -⟩, -⟩, h8, h9⟩
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6, h7, h10, h9⟩, h8⟩, h5⟩

/-- **The demand on §39 [sec:determinant] on one path**, for the lattice power of its
charts, with a choice of the sites whose static event fails with probability at most one unit at the
power `A₀ + 1`. -/
theorem demand_of_density (C : ℝ → ℝ) (cc : ChartConst) (hcc : cc.Ok)
    {a b κ θ J cs : ℝ} (A₀ : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : 0 < forestRate A₀) (hκ : 0 < κ)
    (hθ : 0 < θ) (hJ : 1 ≤ J) (hcs : 0 < cs)
    (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) (𝒞 : SiteFam) (𝒲 : ListRule) (h𝒲 : 𝒲.Ok)
    (hsub : (chartRule cc).Sub 𝒲) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε' N0 AF D η : ℝ), u₀ ≤ H.u →
    HostParams cs J (1 / 2) H.u H.T H.M H.d l → K.θ = θ → K.rule = 𝒲 →
    Q.Ok K H A₀ κ 𝒞 a ε' N0 AF D → ∀ Sc, Q.Centers K H A₀ κ 𝒞 Sc →
    gridMeasure Q.P Scᶜ ≤ failUnit (A₀ + 1) H → SecDemand cc.Bc C A₀ a K H b η Q := by
  obtain ⟨u₁, h₁, H₁⟩ := testEvent_density cc hcc hκ hθ hJ hcs hJcs 𝒲 h𝒲 hsub
  obtain ⟨u₂, -, H₂⟩ := testEvent_cover (a := a) (b := b) (κ := κ) (𝒞 := 𝒞) A₀ cc
  obtain ⟨u₃, -, H₃⟩ := lateTests_fail cc hcc (κ := κ) (A₀ + 1 + 5) hJ hcs hJcs
  obtain ⟨u₄, -, H₄⟩ := list_count_row (κ := κ) hJ hcs hJcs
  obtain ⟨u₅, -, H₅⟩ := pair_of_two cc hcc (κ := κ)
  obtain ⟨u₆, -, H₆⟩ := fewLost_of_late (κ := κ) (𝒞 := 𝒞) ha hb hA
  refine ⟨max (max u₁ u₂) (max (max u₃ u₄) (max (max u₅ u₆) (3 / cs))),
    h₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro K H l kt n _ _ Ωs _ Q ε' N0 AF D η hu hH hKθ hKr hQ Sc hSc hScf g hg Sa hSa
  simp only [max_le_iff] at hu
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u7⟩, u6⟩ := hu
  have hT : 3 ≤ H.T := by rw [hH.time]; rwa [div_le_iff₀ hcs, mul_comm] at u6
  have hTu : H.T ≤ H.u := by rw [hH.time]; nlinarith
  refine ⟨Sc ∩ {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Q.lateTests cc H r}, ?_,
    fun 𝒩 h𝒩 r hr hr' S => ?_⟩
  · have h5 := H₃ K H l kt n Ωs Q 𝒞 A₀ a ε' N0 AF D u3 hH hQ
    have h6 : 2 * Real.exp (-((A₀ + 1 + 5) * H.T)) ≤ Real.exp (-((A₀ + 5) * H.T)) / 2 := by
      have h7 : (4 : ℝ) ≤ Real.exp H.T := by linarith [Real.add_one_le_exp H.T]
      have h8 : 4 * Real.exp (-((A₀ + 1 + 5) * H.T)) ≤ Real.exp (-((A₀ + 5) * H.T)) :=
        calc 4 * Real.exp (-((A₀ + 1 + 5) * H.T))
            ≤ Real.exp H.T * Real.exp (-((A₀ + 1 + 5) * H.T)) := by gcongr
          _ = Real.exp (-((A₀ + 5) * H.T)) := by rw [← Real.exp_add]; ring_nf
      linarith
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hScf h5).trans ?_)
    unfold failUnit
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · obtain ⟨c1, c2⟩ := H₂ H K l kt n Ωs Q ε' N0 AF D g u2 (by linarith) hTu hQ 𝒩
      ((Sc ∩ {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Q.lateTests cc H r}) ∩
        {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Sa r} ∩ Q.fewLost H S) Sc
      (Sa r ∩ Q.fewLost H S) r hr hr'
      (fun ω hω => ⟨⟨hω.1.1.1, hω.1.1.2 r hr hr'⟩, hω.1.2 r hr hr', hω.2⟩) S
    have e := Fintype.equivFin (Bool × Site l)
    refine ⟨_, fun i => e.symm i, fun i =>
        testEvent Q cc K H g Sc (Sa r ∩ Q.fewLost H S) r S (e.symm i),
      fun i => Q.sections cc K H r S (e.symm i).2, ?_, fun ω hω => ?_, fun i =>
        ⟨lateBase_of_test Q cc K H g Sc (Sa r) r S _, ?_, ?_⟩⟩
    · rw [AsmPath.fail_count]
      push_cast
      exact (H₄ _ _ _ _ _ u4 hH).2
    · have h9 := H₆ H K l kt n Ωs Q ε' N0 AF D u7 (by linarith) hTu hQ 𝒩 _ r hr hr' S hω.1
      obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ := hω
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1
        (c1 ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3, h9⟩, p4⟩, p5⟩, p6⟩, p7⟩)
      exact Set.mem_iUnion.2 ⟨e q, by rw [e.symm_apply_apply]; exact hq⟩
    · rw [hKθ]
      exact H₁ K H l kt n Ωs Q 𝒞 A₀ a ε' N0 AF D g Sc (Sa r ∩ Q.fewLost H S) u1 hH hKθ hKr hQ
        hSc r hr hr' ((hSa r hr hr').inter (fewLost_past hQ S (r + 1))) S _
    · refine H₅ K H l kt n Ωs Q 𝒞 A₀ a ε' N0 AF D u5 hQ r hr hr' S _ _ ?_
      rintro ω ⟨⟨⟨-, ⟨h1, h2, h3⟩, h4⟩, h5⟩, -⟩
      refine ⟨⟨hSc.good ω h4 S h1 h2 h3, fun hf j hj => ?_⟩, h5⟩
      refine hSc.tests hf ω h4 S h1 h2 h3 j ?_
      rw [hKr]
      exact hsub.2 _ _ _ _ hj


/-- **The gate of the demand on §39 [sec:determinant]** at the lattice power of the charts of one
constant record: the sites of the path fail with probability `e^{−(A₀+6)T}`, one unit at the power
`A₀ + 1`, and the rule of the tests contains the rule of the charts. -/
theorem demand_gate (C : ℝ → ℝ) (cc : ChartConst) (hcc : cc.Ok) : GateStmt (SecDemand cc.Bc C) := by
  intro A₀ J hA hJ
  refine ⟨0, id, fun D up _ _ a κ 𝒞 w ha hκ _ _ _ _ _ _ => ⟨0, fun CG _ =>
    ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ _ => ?_⟩⟩⟩
  refine afterLegs_of_path hJ (chartRule cc) (chartRule_ok cc hcc) ?_
  intro θ hθ 𝒲 h𝒲 hsub b hb cs hcs hc
  obtain ⟨u₀, -, h⟩ := demand_of_density C cc hcc A₀ ha hb (by unfold forestRate; linarith) hκ hθ
    hJ hcs hc 𝒞 𝒲 h𝒲 hsub
  refine ⟨u₀, fun _ K H η l kt n _ _ Ωs _ Q ε N0 AF hu hH hKθ hKr hQ => ?_⟩
  obtain ⟨Sc, hSc⟩ := hQ.centers
  refine h K H l kt n Ωs Q ε N0 AF D η hu hH hKθ hKr hQ Sc hSc (hSc.fail.trans (le_of_eq ?_))
  unfold failUnit
  ring_nf

end AndersonEdge
