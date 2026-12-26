module

public import AndersonEdge.Common.Caps
public import AndersonEdge.Common.CompRank
public import AndersonEdge.Common.State
public import AndersonEdge.Native.Sources
public import AndersonEdge.Sources.Start

/-!
# One interval between two returns

§25.4 [sub:common-path-4]: Propositions 17 [pr:continuation] and 18 [pr:sources] on an interval of
the physical path that starts with the residual of the surviving tiles, for all eligible components
at once.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Inner

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The grid of the physical path, §25.1 [sub:common-path-1]: the ranges of the parameters, the mesh
of the grid, and the physical times zero and `T` at the nodes `n₀` and `n`. -/
structure NodeGrid (ε : ℝ) (l : ℕ) [NeZero l] {n : ℕ} (u h E T Ng x N0 AF Dt : ℝ)
    (g : GridNodes n) (n₀ : ℕ) : Prop where
  /-- The ranges of the parameters. -/
  scale : NatScale ε l u h E T
  /-- The mesh. -/
  sizes : GridSizes l (1 / u) g Ng x N0 AF Dt
  /-- The physical time zero. -/
  start : n₀ ≤ n ∧ physTime g h n₀ = 0
  /-- The physical time `T`. -/
  last : physTime g h n = T

/-- The start of an interval at the node `k₀` on the event `A` of the past, §25.4
[sub:common-path-4]: the operator `H₀` is known, it is a perturbation of the hopping, and on `A` the
state has the entrance record with the scale `C_G(1 + r)` and the kernel bound (24.3) [eq:G61]. -/
structure LegStart (κ ε CG : ℝ) (c : LegLow) (k : ℕ) (Ck e : ℝ) (m₀ : ℂ) (G : CellGrid l)
    (u h E T : ℝ) (g : GridNodes n) (n₀ k₀ : ℕ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop where
  /-- The node, at a physical time `r` with `60 log u ≤ r ≤ εT`. -/
  node : n₀ ≤ k₀ ∧ k₀ ≤ n ∧ 60 * Real.log u ≤ physTime g h k₀ ∧ physTime g h k₀ ≤ ε * T
  /-- The event and the operator are known at the node. -/
  meas : MeasurableSet[gridPast k₀] A ∧ Measurable[gridPast k₀] H0
  /-- The crude bound of the operator, at every history. -/
  base : ∀ ω, BaseMat (H0 ω) c.aH ((l : ℝ) ^ 2)
  /-- The perturbation of the hopping. -/
  pert : ∀ ω ∈ A, RowPert κ u h T 0 (H0 ω - Anderson2D.hopping l) 0
  /-- The positive root. -/
  root : ∀ ω ∈ A, nodePt g u n₀ k₀ ω ∈ rootDomain' (H0 ω) E (1 / u)
  /-- The entrance record. -/
  state : ∀ ω ∈ A, StateRec c k Ck (CG * (1 + physTime g h k₀)) e m₀ G
    (nodeSt g u E n₀ (H0 ω) k₀ ω)
  /-- (24.3) [eq:G61]. -/
  kernel : ∀ ω ∈ A, KernelStart (nodeSt g u E n₀ (H0 ω) k₀ ω) CG (physTime g h k₀)
    (-(2 * Real.log h))
  /-- The center and the empirical error. -/
  center : (c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp) ∧ 0 ≤ e ∧ e ≤ ε

/-- The conclusions on an interval at the node `j`: a positive root, (A) [eq:gap] and
(B) [eq:regular] with the errors of (24.2) [eq:G60], the bounds of the native potential, and the
change of `log y` from the start. -/
def LegTest (p : GoodPar) (m₀ : ℂ) (κ CD e b : ℝ) (u h E T : ℝ) (g : GridNodes n) (n₀ k₀ : ℕ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  nodePt g u n₀ j ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
    StateGood p m₀ (e + CD * Real.sqrt (T / u))
      (b + CD * legDev u T (physTime g h j - physTime g h k₀)) (nodeSt g u E n₀ (H0 ω) j ω) ∧
    LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g (1 / u) n₀ j ω) ∧
    ∀ x, |Real.log ((nodeSt g u E n₀ (H0 ω) j ω).y x) -
      Real.log ((nodeSt g u E n₀ (H0 ω) k₀ ω).y x)| ≤
        CD * legDev u T (physTime g h j - physTime g h k₀)

section Aux

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The physical times increase along the nodes. -/
private lemma legRun_time_mono (g : GridNodes n) (h : ℝ) {i j : ℕ} (hij : i ≤ j) :
    physTime g h i ≤ physTime g h j := by
  have h1 : gridTime g i ≤ gridTime g j :=
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  unfold physTime
  linarith

/-- The mesh conditions of the grid depend on the truncation power `D` only through
`max (D + 2) (A_F + 4)`. -/
private lemma legRun_sizes {γ Ng x N0 AF D D' : ℝ} {g : GridNodes n} (h1 : D ≤ AF + 2)
    (h2 : D' ≤ AF + 2) (h : GridSizes l γ g Ng x N0 AF D) : GridSizes l γ g Ng x N0 AF D' := by
  have e : max (D + 2) (AF + 4) = AF + 4 := max_eq_right (by linarith)
  have e' : max (D' + 2) (AF + 4) = AF + 4 := max_eq_right (by linarith)
  unfold GridSizes at h ⊢
  rw [e] at h
  rwa [e']

omit [NeZero l] in
/-- The native potential of a node is a function of its past. -/
private lemma legRun_native_meas (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    Measurable[gridPast k] (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g γ (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g γ hk))

/-- The state of an alive run that starts at the native potential is the state of the operator at
the native potential of the node. -/
private lemma legRun_state (L : Leg l n Ωs) {u E : ℝ} {n₀ j : ℕ} (hγ : L.γ = 1 / u) (hE : L.E = E)
    (hj : L.k₀ + j ≤ n) {ω : GridSpace (Site l) n Ωs}
    (h0 : L.z₀ ω = nativeX L.g L.γ n₀ L.k₀ ω) (hω : (L.st ω j).1 = true) :
    L.pt ω j = nodePt L.g u n₀ (L.k₀ + j) ω ∧
      L.dat ω j = nodeSt L.g u E n₀ (L.H0 ω) (L.k₀ + j) ω := by
  have e := nativeX_state L hj h0 hω
  constructor
  · unfold Leg.pt nodePt Run.t
    rw [e, hγ]
  · unfold Run.dat nodeSt nodePt Run.t
    rw [e, hE, hγ]

/-- Two failures `e^{−(a+1)T}` are at most `e^{−aT}` for `T ≥ 1`. -/
private lemma legRun_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B I₁ I₂ : Set Ω}
    {a T : ℝ} (hsub : B ⊆ I₁ ∪ I₂) (hT : 1 ≤ T)
    (h1 : μ I₁ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T))))
    (h2 : μ I₂ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T)))) :
    μ B ≤ ENNReal.ofReal (Real.exp (-(a * T))) := by
  have h0 := (Real.exp_pos (-((a + 1) * T))).le
  refine (measure_mono hsub).trans (((measure_union_le _ _).trans (add_le_add h1 h2)).trans ?_)
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  calc _ = 2 * Real.exp (-((a + 1) * T)) := by ring
    _ ≤ Real.exp T * Real.exp (-((a + 1) * T)) := mul_le_mul_of_nonneg_right h4 h0
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The largest value up to the order `j`: a monotone sequence of constants. -/
private lemma legRun_sups {C D : ℕ → ℝ} {j₀ : ℕ} (hC : ∀ j, 1 ≤ C j) (h : ∀ j ≤ j₀, C j = D j) :
    (∀ j, 1 ≤ partialSups C j) ∧ Monotone (partialSups C) ∧
      (∀ j ≤ j₀, partialSups C j = partialSups D j) ∧ ∀ j, 0 ≤ C j ∧ C j ≤ partialSups C j := by
  refine ⟨fun j => (hC j).trans (le_partialSups C j), (partialSups C).monotone, fun j hj => ?_,
    fun j => ⟨by linarith [hC j], le_partialSups C j⟩⟩
  refine le_antisymm (partialSups_le _ _ _ fun i hi => ?_) (partialSups_le _ _ _ fun i hi => ?_)
  · rw [h i (hi.trans hj)]
    exact le_partialSups_of_le D hi
  · rw [← h i (hi.trans hj)]
    exact le_partialSups_of_le C hi

/-- The failure of `𝓗` in the clock of the grid is at most `e^{−(a+1)T}`. -/
private lemma legRun_event (κ a : ℝ) (hκ : 3 ≤ κ) (ha : 0 < a) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T : ℝ) (g : GridNodes n)
      (n₀ : ℕ), NatScale ε l u h E T → 0 ≤ T → n₀ ≤ n → physTime g h n₀ = 0 →
      gridMeasure P (natEvent g (1 / u) h κ u n₀ : Set (GridSpace (Site l) n Ωs))ᶜ ≤
        ENNReal.ofReal (Real.exp (-((a + 1) * T))) := by
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨u₀, HE⟩ := natEvent_prob κ (a + 1) hκ ha1
  obtain ⟨ε₀, hε₀, HS⟩ := natScale_sizes
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 u₀ := ⟨_, rfl⟩
  have hM0 : 0 < M := one_pos.trans_le (hM ▸ le_max_left _ _)
  obtain ⟨ε, h0, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 ∧ ε ≤ 1 / M := by
    refine ⟨min ε₀ (min 1 (1 / M)), by positivity, ?_, ?_, ?_⟩ <;> simp
  refine ⟨ε, h0, fun l _ n Ωs _ P _ u h E T g n₀ hs hT hn hz => ?_⟩
  have hu : 0 ≤ u := by linarith [hs.base.size]
  have h2 := one_div_le_one_div_of_le h0 e3
  rw [one_div_one_div] at h2
  have hlog := (HS l u h E T 0 (hs.mono h0 e1 hT) le_rfl hT).2.2.2.2.2.2
  refine (HE l u h E (((hM ▸ le_max_right 1 u₀).trans h2).trans hs.large) hs.base hlog n g n₀ Ωs P
    hn (by unfold physTime at hz; linarith)).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha1.le))))
  exact hs.clock.trans (mul_le_of_le_one_left hu e2)

end Aux

/-- One interval of the physical path without marks, §25.4 [sub:common-path-4]: Proposition 17
[pr:continuation] at all nodes from `k₀` to `k₁` and (24.6) [eq:G62] for `card` coefficient matrices
known at the start, except for a joint failure `e^{−aT}`. The low constants `O`, `C_low` are chosen
before the orders `m`, `k_min`, and before the high constant `C_k`. -/
theorem leg_run (κ : ℝ) (hκ : 3 ≤ κ) (c : LegLow) (hc : c.Ok) (hlab : 652 ≤ c.Clab) (q : ℝ)
    (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ (CG : ℝ) (j₀ : ℕ), 0 ≤ CG → 2 * j₀ + 2 ∈ c.low →
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m kmin : ℕ, j₀ ≤ m →
    ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ 2 * m + 200 < k ∧ ∃ Cκ : ℝ, 0 < Cκ ∧ ∀ Ck : ℝ,
    ∃ (Ch Cb : ℝ) (C : ℕ → ℝ), 0 < Cb ∧ (∀ j, 1 ≤ C j) ∧ Monotone C ∧
    (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ a CU : ℝ, 0 < a → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T Ng x e : ℝ) (m₀ : ℂ)
        (G : CellGrid l) (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
        (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
        (A : Set (GridSpace (Site l) n Ωs)) (card N : ℕ)
        (W : GridSpace (Site l) n Ωs → Fin card → Matrix (Site l) (Fin N) ℝ),
      NodeGrid ε l u h E T Ng x N0 AF (a + 1) g n₀ → k₀ ≤ k₁ → k₁ ≤ n →
      LegStart κ ε CG c k Ck e m₀ G u h E T g n₀ k₀ H0 A →
      (card : ℝ) ≤ Real.exp (CU * T) → (N : ℝ) + 1 ≤ ε * u →
      (∀ v, Measurable[gridPast k₀] fun ω => W ω v) →
      let r := physTime g h k₀
      gridMeasure P (A ∩ {ω | ∃ j, k₀ ≤ j ∧ j ≤ k₁ ∧ ¬ (
          LegTest ⟨O, q, c.ρ₀, c.low, k, Ch⟩ m₀ κ CD e
            (O.C * (1 + CG * (1 + r) + Cb * Real.log u))
            u h E T g n₀ k₀ H0 j ω ∧
          ∀ v x z, SourceFirst (nodeSt g u E n₀ (H0 ω) j ω)
              (Real.exp (Cκ * (1 + r)) * Real.exp (-(physTime g h j - r) / 100)) m C (W ω v) x ∧
            SourceFirst (nodeSt g u E n₀ (H0 ω) j ω)
              (Real.exp (Cκ * (1 + r)) * Real.exp (-(physTime g h j - r) / 100)) m C (siteCol z)
                x)}) ≤
        ENNReal.ofReal (Real.exp (-(a * T))) := by
  classical
  obtain ⟨O, hO, H⟩ := native_interval κ 160 hκ le_rfl c hc q hq
  refine ⟨O, hO, fun CG j₀ hCG hj₀ => ?_⟩
  obtain ⟨Cl, hCl, H⟩ := H CG j₀ (2 * j₀ + 2) hCG le_rfl hj₀
  refine ⟨partialSups Cl, (legRun_sups (j₀ := 0) hCl fun _ _ => rfl).1, fun m kmin hm => ?_⟩
  obtain ⟨k, hk, hk6, hk2, -, Cκ, hCκ, H⟩ := H m kmin hm
  refine ⟨k, hk, hk6, hk2, Cκ, hCκ, fun Ck => ?_⟩
  obtain ⟨S, Ch, Cb, C, -, -, -, hCb, hC, hCC, H⟩ := H Ck
  obtain ⟨s1, s2, s3, s4⟩ := legRun_sups hC hCC
  refine ⟨Ch, Cb, partialSups C, hCb, s1, s2, s3, fun a CU ha => ?_⟩
  obtain ⟨CD, ε₁, hCD, hε₁, A₁, H⟩ := H (a + 1) CU (by linarith)
  obtain ⟨ε₂, hε₂, HA⟩ := onNative_adm κ 160 CG Cb ε₁ (by norm_num) hε₁ c (by linarith)
  obtain ⟨ε₃, hε₃, HL⟩ := natLabels_exist 160 (by norm_num)
  obtain ⟨ε₄, hε₄, HC⟩ := natCuts_exist
  obtain ⟨ε₅, hε₅, HE⟩ := legRun_event κ a hκ ha
  obtain ⟨ε, h0, e1, e2, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧
      ε ≤ ε₅ ∧ ε ≤ 1 / 3 := by
    refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (1 / 3)), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨CD, ε, hCD, h0, max A₁ a, fun AF hAF => ?_⟩
  obtain ⟨hA1, hAa⟩ : A₁ ≤ AF ∧ a ≤ AF := max_le_iff.1 hAF
  obtain ⟨N₁, H⟩ := H AF hA1
  refine ⟨N₁, ?_⟩
  intro l _ n Ωs _ P _ u h E T Ng x e m₀ G g n₀ k₀ k₁ H0 A card N W hg h01 h1n hS hcard hN hW r
  have hu1 : 1 ≤ u := hg.scale.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left h0).1
    ((Real.log_nonneg hu1).trans hg.scale.log_small)
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨hn0, hk0n, hr1, hr2⟩ := hS.node
  have hr0 : 0 ≤ r := by linarith
  have hrT : r ≤ T := hr2.trans (mul_le_of_le_one_left hT0 (by linarith))
  have huu : 1 / (1 / u) = u := one_div_one_div u
  -- the labels, the partitions and the cut points
  obtain ⟨o, ho, hoc, -⟩ := HL l u h E T (hg.scale.mono h0 e3 hT0)
  obtain ⟨cut, hcut, hcells⟩ := HC l u h E T r (hg.scale.mono h0 e4 hT0) hr0 hrT
  have hGs : ∀ j, ∃ G' : CellGrid l, j ≤ k₁ - k₀ → G'.Comparable (1 / 2) 2
      (ellAt u (gridTime g (k₀ + j))) ∧ ∀ I, Probe.cellSet G' I ∈ cutRects (l := l) cut := by
    intro j
    by_cases hj : j ≤ k₁ - k₀
    · obtain ⟨G', hG'⟩ := hcells (physTime g h (k₀ + j))
        (legRun_time_mono g h (Nat.le_add_right _ _))
        (hg.last ▸ legRun_time_mono g h (by omega))
      have e : physTime g h (k₀ + j) - 2 * Real.log h = gridTime g (k₀ + j) := by
        unfold physTime; ring
      rw [e] at hG'
      exact ⟨G', fun _ => hG'⟩
    · exact ⟨G, fun h' => absurd h' hj⟩
  choose Gs hGs using hGs
  -- the interval
  obtain ⟨L, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19⟩ :
      ∃ L : Leg l n Ωs, L.E = E ∧ L.γ = 1 / u ∧ L.gp = S.gp ∧ L.g = g ∧ L.x = x ∧ L.k₀ = k₀ ∧
        L.z₀ = nativeX g (1 / u) n₀ k₀ ∧ L.H0 = H0 ∧ L.nT = k₁ - k₀ ∧ L.Ng = Ng ∧ L.p = T ∧
        L.bi = CG * (1 + r) ∧ L.bs = Cb * Real.log u ∧ L.ei = e ∧ L.m₀ = m₀ ∧ L.part = G ∧
        (L.Gs = Gs ∧ L.cut = cut) ∧ L.lab = o ∧
        (L.Hev = natEvent g (1 / u) h κ u n₀ ∧ L.A = A) :=
    ⟨{  E := E
        γ := 1 / u
        gp := S.gp
        g := g
        x := x
        k₀ := k₀
        z₀ := nativeX g (1 / u) n₀ k₀
        H0 := H0
        nT := k₁ - k₀
        Ng := Ng
        p := T
        bi := CG * (1 + r)
        bs := Cb * Real.log u
        ei := e
        m₀ := m₀
        part := G
        Gs := Gs
        cut := cut
        lab := o
        Hev := natEvent g (1 / u) h κ u n₀
        A := A }, by simp only [and_self]⟩
  obtain ⟨l17, l17'⟩ := l17
  obtain ⟨l19, l20⟩ := l19
  have hsize : L.uSize = u := by unfold Leg.uSize; rw [l2, huu]
  have htime : ∀ j, L.t j = physTime g h (k₀ + j) - 2 * Real.log h := fun j => by
    unfold Run.t physTime
    rw [l4, l6]; ring
  have hstate : ∀ ω j, k₀ + j ≤ n → (L.st ω j).1 = true →
      L.pt ω j = nodePt g u n₀ (k₀ + j) ω ∧
        L.dat ω j = nodeSt g u E n₀ (H0 ω) (k₀ + j) ω := fun ω j hj hω => by
    have := legRun_state L (n₀ := n₀) l2 l1 (by rwa [l6]) (by rw [l7, l4, l2, l6]) hω
    rwa [l4, l6, l8] at this
  have hzero : ∀ ω, (L.st ω 0).1 = true := fun ω => by unfold Run.st; rw [frozenSeq]
  have hdat0 : ∀ ω, L.dat ω 0 = nodeSt g u E n₀ (H0 ω) k₀ ω := fun ω =>
    (hstate ω 0 hk0n (hzero ω)).2
  have hon : L.OnNative κ 160 ε h T r 0 n₀ (fun ω => H0 ω - Anderson2D.hopping l) (fun _ => 0) :=
    { size := by rw [l2]; positivity
      scale := by rw [hsize, l1]; exact hg.scale
      clock := l11
      prefix_time := by
        rw [l6, l4]
        refine ⟨hn0, ?_⟩
        have := hg.start.2
        unfold physTime at this
        linarith
      start_time := by
        rw [htime, hsize]
        exact ⟨rfl, hr1, hr2⟩
      last := by
        rw [l6, l9, l4]
        refine ⟨by omega, ?_⟩
        have := hg.last
        unfold physTime at this
        linarith
      native := fun ω _ => by rw [l7, l4, l2, l6]
      base := fun ω _ => by
        rw [l8]
        have e : (diagonal fun x : Site l => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = 0 := by
          simp
        rw [e, add_zero, add_sub_cancel]
      pert := fun ω hω => by
        rw [l20] at hω
        rw [hsize]
        exact hS.pert ω hω
      small := ⟨le_rfl, by rw [hsize]; exact Real.rpow_nonneg hu0.le _⟩
      event := by rw [l19, l4, l2, hsize]
      labels := by rw [l18]; exact ho }
  have hadm : L.Adm c ε₁ N₁ AF (a + 1 + 1) := by
    refine HA l n Ωs L h T r 0 N₁ AF (a + 1 + 1) n₀ _ _ (interval_onNative_mono h0 e2 hon) ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [l2, l4, l10, l5]
      exact legRun_sizes (by linarith) (by linarith) hg.sizes
    · unfold Run.BaseOK
      rw [l6, l8]
      exact ⟨hS.meas.2, fun ω => (hS.base ω).1⟩
    · rw [l8]; exact hS.base
    · rw [l12]; positivity
    · rw [l12]
    · rw [l13]; positivity
    · rw [l13, hsize]
    · rw [l14]; exact hS.center.2.1
    · rw [l14]; exact hS.center.2.2.trans e1
    · rw [l18]; exact hoc
    · rw [l17']; exact hcut
    · intro j hj
      rw [l9] at hj
      rw [l17, l17', hsize]
      unfold Run.t
      rw [l4, l6]
      exact hGs j hj
    · rw [l6, l7]; exact legRun_native_meas g _ hn0
    · rw [l6, l20]; exact hS.meas.1
  have hlow : L.Low c :=
    { root := fun ω hω => by
        rw [l20] at hω
        have e0 : (L.z₀ ω, L.t 0) = nodePt g u n₀ k₀ ω := by
          unfold Run.t nodePt
          rw [l7, l4, l6, Nat.add_zero]
        rw [e0, l8, l1, l2]
        exact hS.root ω hω
      gap := fun ω hω => by rw [l20] at hω; rw [hdat0]; exact (hS.state ω hω).gap
      cap := fun ω hω => by rw [l20] at hω; rw [hdat0, l12]; exact (hS.state ω hω).cap
      center := by rw [l15]; exact hS.center.1
      emp := fun ω hω => by rw [l20] at hω; rw [hdat0, l15, l14]; exact (hS.state ω hω).emp
      part_cmp := fun ω hω => by rw [l20] at hω; rw [hdat0, l16]; exact (hS.state ω hω).part
      form := fun ω hω => by rw [l20] at hω; rw [hdat0, l16]; exact (hS.state ω hω).form
      moments := fun ω hω => by rw [l20] at hω; rw [hdat0]; exact (hS.state ω hω).moments }
  have hhigh : L.High k Ck := fun ω hω => by
    rw [l20] at hω; rw [hdat0, l16]; exact (hS.state ω hω).high
  have hT1 : 1 ≤ T := l11 ▸ hadm.one_le_p
  have f1 := H l n Ωs P L h T r n₀ _ card (fun _ => N) W (interval_onNative_mono h0 e1 hon) l3 hadm
    hlow hhigh (by rw [hsize, l13]) hcard
    (fun _ => by rw [hsize]; exact hN.trans (mul_le_mul_of_nonneg_right e1 hu0.le))
    (by rw [l6]; exact hW)
  have f2 := HE l n Ωs P u h E T g n₀ (hg.scale.mono h0 e5 hT0) hT0 hg.start.1 hg.start.2
  refine legRun_union ?_ hT1 f1 f2
  rintro ω ⟨hA, j, hj0, hj1, hbad⟩
  by_cases hH : ω ∈ (natEvent g (1 / u) h κ u n₀ : Set (GridSpace (Site l) n Ωs))
  swap
  · exact Or.inr hH
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj0
  refine Or.inl ⟨by rwa [l20], by rw [hdat0]; exact hS.kernel ω hA, i, by rw [l9]; omega,
    fun hgood => hbad ?_⟩
  obtain ⟨⟨hG, -⟩, hsrc⟩ := hgood
  have hin : k₀ + i ≤ n := hj1.trans h1n
  obtain ⟨hpt, hdat⟩ := hstate ω i hin hG.alive
  have hel : L.el i = physTime g h (k₀ + i) - physTime g h k₀ := by
    unfold Leg.el
    rw [htime, htime, Nat.add_zero]; ring
  have hdev : L.dev i = legDev u T (physTime g h (k₀ + i) - physTime g h k₀) := by
    unfold Leg.dev legDev
    rw [hel, l11, hsize]
  have hkap : srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t i) =
      Real.exp (Cκ * (1 + r)) * Real.exp (-(physTime g h (k₀ + i) - r) / 100) := by
    unfold srcKap
    rw [show L.t i - L.t 0 = physTime g h (k₀ + i) - r from hel]
  have hSG := stateGood_leg hG
  have hlogy := hG.logy
  have hroot := hG.root
  rw [hdat, l15, l14, l11, hsize, l12, l13, hdev] at hSG
  rw [hdat, hdat0, hdev] at hlogy
  rw [hpt, l8, l1, l2] at hroot
  rw [hdat, hkap] at hsrc
  exact ⟨⟨hroot, hSG, hH _ (hn0.trans hj0) hin, hlogy⟩, fun v x z =>
    ⟨sourceFirst_mono (hsrc.1 v x) le_rfl le_rfl s4,
      sourceFirst_mono (hsrc.2 x z) le_rfl le_rfl s4⟩⟩

section Columns

/-- The bounds (24.6) [eq:G62] see a coefficient matrix only through its range: they pass from `W`
to `WM`. -/
private lemma legRun_source_mul {d : RespData l} {ϖ : ℝ} {m : ℕ} {S : ℕ → ℝ} {N N' : ℕ}
    {W : Matrix (Site l) (Fin N) ℝ} {x : Site l} (h : SourceFirst d ϖ m S W x)
    (M : Matrix (Fin N) (Fin N') ℝ) : SourceFirst d ϖ m S (W * M) x := by
  have e₀ : toC (W * M) = toC W * toC M := Matrix.map_mul (f := Complex.ofRealHom)
  have e : ∀ z, toC (W * M) *ᵥ z = toC W *ᵥ (toC M *ᵥ z) := fun z => by
    rw [mulVec_mulVec, e₀]
  have e' : ∀ z a, srcVec (W * M) x z a = srcVec W x (toC M *ᵥ z) a := fun z a => by
    unfold srcVec
    rw [e]
  unfold SourceFirst at h ⊢
  intro F i z a
  obtain ⟨h1, h2⟩ := h i (toC M *ᵥ z) a
  refine ⟨fun j hj A hA => ?_, fun j hj hjm z' a' => ?_⟩
  · have := h1 j hj A hA
    simpa only [F, e, e'] using this
  · have := h2 j hj hjm (toC M *ᵥ z') a'
    simpa only [F, e, e'] using this

/-- A matrix of rank at most `N` has `N` columns, with repetitions, that span its range. -/
private lemma legRun_columns {N : ℕ} {Δ : Matrix (Site l) (Site l) ℂ} (h : Δ.rank ≤ N) :
    ∃ (f : Fin N → Site l) (M : Matrix (Fin N) (Site l) ℂ), Δ = Δ.submatrix id f * M := by
  have H := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range Δ.col)
  rw [Matrix.finrank_span_range_col] at H
  obtain ⟨b, hb, hspan, -⟩ := H
  choose c hc using hb
  obtain ⟨f, hf⟩ : ∃ f : Fin N → Site l, ∀ i : Fin Δ.rank, f (Fin.castLE h i) = c i := by
    refine ⟨fun i => if hi : (i : ℕ) < Δ.rank then c ⟨i, hi⟩ else 0, fun i => ?_⟩
    simp
  have key : ∀ z, ∃ v : Fin N → ℂ, Δ.submatrix id f *ᵥ v = Δ.col z := by
    intro z
    have h1 : Δ.col z ∈ Submodule.span ℂ (Set.range (Δ.submatrix id f).col) := by
      have h2 : Δ.col z ∈ Submodule.span ℂ (Set.range b) := by
        rw [hspan]; exact Submodule.subset_span ⟨z, rfl⟩
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨i, rfl⟩
      refine ⟨Fin.castLE h i, ?_⟩
      rw [← hc i, ← hf i]
      ext y
      simp [Matrix.col_apply]
    rw [← Matrix.range_mulVecLin] at h1
    obtain ⟨v, hv⟩ := h1
    exact ⟨v, hv⟩
  choose v hv using key
  refine ⟨f, Matrix.of fun i z => v z i, ?_⟩
  ext y z
  have := congrFun (hv z) y
  rw [Matrix.col_apply] at this
  rw [← this]
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- The condition that the columns `f` span the range of a real matrix is Borel: it is a countable
union of projections of closed sets along compact sets. -/
private lemma legRun_columns_meas {N : ℕ} (f : Fin N → Site l) :
    MeasurableSet {D : Matrix (Site l) (Site l) ℝ |
      ∃ M : Matrix (Fin N) (Site l) ℝ, D = D.submatrix id f * M} := by
  have e : {D : Matrix (Site l) (Site l) ℝ |
      ∃ M : Matrix (Fin N) (Site l) ℝ, D = D.submatrix id f * M} =
      ⋃ r : ℕ, Prod.fst '' {q : Matrix (Site l) (Site l) ℝ ×
        Metric.closedBall (0 : Fin N → Site l → ℝ) r |
          q.1 = q.1.submatrix id f * Matrix.of q.2.val} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨r, hr⟩ := exists_nat_ge ‖(Matrix.of.symm M : Fin N → Site l → ℝ)‖
      exact ⟨r, ⟨Matrix.of.symm M, by rwa [mem_closedBall_zero_iff]⟩, hM⟩
    · rintro ⟨r, M, hM⟩
      exact ⟨_, hM⟩
  rw [e]
  refine MeasurableSet.iUnion fun r => ?_
  have : CompactSpace (Metric.closedBall (0 : Fin N → Site l → ℝ) r) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_fst ?_)).measurableSet
  have h1 : Continuous fun q : Matrix (Site l) (Site l) ℝ ×
      Metric.closedBall (0 : Fin N → Site l → ℝ) r => (q.2.val : Fin N → Site l → ℝ) :=
    continuous_snd.subtypeVal
  exact (continuous_fst.matrix_submatrix id f).matrix_mul h1

/-- The pivot columns, §25.4 [sub:common-path-4]: a Borel map that sends a real matrix of rank at
most `N` to `N` columns that span its range. -/
private lemma legRun_pivot (N : ℕ) : ∃ Φ : Matrix (Site l) (Site l) ℝ → Matrix (Site l) (Fin N) ℝ,
    Measurable Φ ∧ ∀ Δ : Matrix (Site l) (Site l) ℂ, (∀ x z, (Δ x z).im = 0) → Δ.rank ≤ N →
      ∃ M : Matrix (Fin N) (Site l) ℝ, Δ.map Complex.re = Φ (Δ.map Complex.re) * M := by
  classical
  have key : ∀ s : Finset (Fin N → Site l), ∃ Φ : Matrix (Site l) (Site l) ℝ →
      Matrix (Site l) (Fin N) ℝ, Measurable Φ ∧ ∀ D : Matrix (Site l) (Site l) ℝ,
        (∃ f ∈ s, ∃ M : Matrix (Fin N) (Site l) ℝ, D = D.submatrix id f * M) →
          ∃ M : Matrix (Fin N) (Site l) ℝ, D = Φ D * M := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, measurable_const, by simp⟩
    | insert f s _ ih =>
      obtain ⟨Φ, hΦ, H⟩ := ih
      refine ⟨fun D => if ∃ M : Matrix (Fin N) (Site l) ℝ, D = D.submatrix id f * M then
        D.submatrix id f else Φ D, Measurable.ite (legRun_columns_meas f) ?_ hΦ, fun D hD => ?_⟩
      · exact (continuous_id.matrix_submatrix id f).measurable
      · by_cases h : ∃ M : Matrix (Fin N) (Site l) ℝ, D = D.submatrix id f * M
        · simp only [ite_eq_left h]
          exact h
        · simp only [ite_eq_right h]
          obtain ⟨f', hf', hD⟩ := hD
          rcases Finset.mem_insert.1 hf' with rfl | hf'
          · exact absurd hD h
          · exact H D ⟨f', hf', hD⟩
  obtain ⟨Φ, hΦ, H⟩ := key Finset.univ
  refine ⟨Φ, hΦ, fun Δ hΔ hr => H _ ?_⟩
  obtain ⟨f, M, hM⟩ := legRun_columns hr
  refine ⟨f, Finset.mem_univ _, M.map Complex.re, ?_⟩
  ext x z
  have h1 := congrArg Complex.re (congrFun (congrFun hM x) z)
  rw [Matrix.mul_apply, Complex.re_sum] at h1
  rw [Matrix.map_apply, h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Matrix.submatrix_apply, id, hΔ, zero_mul, sub_zero]
  simp

/-- A function of the history that is measurable for each value of a random finite set stays
measurable when the set is a function of the history. -/
private lemma legRun_meas_set {Ω α β : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {X : Ω → Finset α} (hX : ∀ S, MeasurableSet {ω | X ω = S})
    {F : Finset α → Ω → β} (hF : ∀ S, Measurable (F S)) : Measurable fun ω => F (X ω) ω := by
  intro B hB
  have e : (fun ω => F (X ω) ω) ⁻¹' B = ⋃ S, {ω | X ω = S} ∩ F S ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨X ω, rfl, h⟩, by rintro ⟨S, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun S => (hX S).inter (hF S hB)

end Columns

/-- The interval from `r` to `t` with the residual of the surviving tiles, §25.4
[sub:common-path-4]: all conclusions of §24 at the nodes, and at the end the sources (24.6)
[eq:G62] with the regularizer `e^{−t/150}` for every matrix with columns in the range of the
residual of an eligible component and for two sites, except for a joint failure `e^{−aT}`. The order
`m` of the sources and the order `k` satisfy `2m + 200 < k`. -/
theorem leg_tiles (κ Ca : ℝ) (hκ : 3 ≤ κ) (c : LegLow) (hc : c.Ok) (hlab : 652 ≤ c.Clab) (q : ℝ)
    (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ (CG : ℝ) (j₀ : ℕ), 0 ≤ CG → 2 * j₀ + 2 ∈ c.low →
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m kmin : ℕ, j₀ ≤ m →
    ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ 2 * m + 200 < k ∧ ∀ Ck : ℝ,
    ∃ (Ch Cb : ℝ) (C : ℕ → ℝ), 0 < Cb ∧ (∀ j, 1 ≤ C j) ∧ Monotone C ∧
    (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ a : ℝ, 0 < a → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (n : ℕ) (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
        (u h E Ng x e : ℝ) (m₀ : ℂ) (G : CellGrid l) (g : GridNodes n) (n₀ kw k₀ k₁ : ℕ)
        (Fa : TileIndex kt kt → Finset (Site l))
        (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
        (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ)
        (X : GridSpace (Site l) n Ωs → Finset (TileIndex kt kt))
        (Aw A : Set (GridSpace (Site l) n Ωs)),
      NodeGrid ε l u h E (upT u) Ng x N0 AF (a + 1) g n₀ → kw ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      TileSum (gridPast kw) (gridMeasure P) κ Ca u h (upT u) Aw Fa R BA → A ⊆ Aw →
      (∀ S, MeasurableSet[gridPast k₀] {ω | X ω = S}) →
      LegStart (2 * κ + 1) ε CG c k Ck e m₀ G u h E (upT u) g n₀ k₀
        (fun ω => tileOp (R ω) (X ω)) A →
      physTime g h k₀ ≤ ε * physTime g h k₁ →
      let r := physTime g h k₀
      let t := physTime g h k₁
      let H0 := fun ω => tileOp (R ω) (X ω)
      gridMeasure P (A ∩ {ω | ¬ ((∀ j, k₀ ≤ j → j ≤ k₁ →
          LegTest ⟨O, q, c.ρ₀, c.low, k, Ch⟩ m₀ κ CD e
            (O.C * (1 + CG * (1 + r) + Cb * Real.log u))
            u h E (upT u) g n₀ k₀ H0 j ω) ∧
          (∀ S, EligComp u h t Fa (actCh Aw R BA ω) (X ω) S → ∀ (N : ℕ)
            (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
            SourceFirst (nodeSt g u E n₀ (H0 ω) k₁ ω) (Real.exp (-(t / 150))) m C
              ((tilePt (R ω) S).map Complex.re * M) y) ∧
          ∀ y z, SourceFirst (nodeSt g u E n₀ (H0 ω) k₁ ω) (Real.exp (-(t / 150))) m C
            (siteCol z) y)}) ≤
        ENNReal.ofReal (Real.exp (-(a * upT u))) := by
  classical
  obtain ⟨O, hO, H⟩ := leg_run (2 * κ + 1) (by linarith) c hc hlab q hq
  refine ⟨O, hO, fun CG j₀ hCG hj₀ => ?_⟩
  obtain ⟨Clow, hClow, H⟩ := H CG j₀ hCG hj₀
  refine ⟨Clow, hClow, fun m kmin hm => ?_⟩
  obtain ⟨k, hk, hk6, hk2, Cκ, hCκ, H⟩ := H m kmin hm
  refine ⟨k, hk, hk6, hk2, fun Ck => ?_⟩
  obtain ⟨Ch, Cb, C, hCb, hC, hCm, hCC, H⟩ := H Ck
  refine ⟨Ch, Cb, C, hCb, hC, hCm, hCC, fun a ha => ?_⟩
  obtain ⟨CD, ε₁, hCD, hε₁, A₁, H⟩ := H (a + 1) 12 (by linarith)
  obtain ⟨_, u₁, -, HR⟩ := comp_rank κ (max Ca 0) (by linarith) (le_max_right _ _)
  obtain ⟨u₂, -, HD⟩ := legDim_small ε₁ hε₁
  obtain ⟨ε₂, hε₂, HE⟩ := legRun_event κ a hκ ha
  obtain ⟨M, hM⟩ : ∃ M, M = max 3 (max u₁ u₂) := ⟨_, rfl⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (hM ▸ le_max_left _ _)
  obtain ⟨ε, h0, e1, e2, e3, e4, e5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ 1 / M ∧ ε ≤ 1 ∧
      ε ≤ 1 / (300 * (2 * Cκ + 1)) := by
    refine ⟨min (min ε₁ ε₂) (min (1 / M) (min 1 (1 / (300 * (2 * Cκ + 1))))), by positivity,
      ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨CD, ε, hCD, h0, max A₁ a, fun AF hAF => ?_⟩
  obtain ⟨hA1, hAa⟩ : A₁ ≤ AF ∧ a ≤ AF := max_le_iff.1 hAF
  obtain ⟨N₁, H⟩ := H AF hA1
  refine ⟨N₁, ?_⟩
  intro l kt _ _ n Ωs _ P _ u h E Ng x e m₀ G g n₀ kw k₀ k₁ Fa R BA X Aw A hg hw h01 h1n hR hAA hX
    hS hrt r t H0
  have hMu : M ≤ u := ((le_one_div hM0 h0).2 e3).trans hg.scale.large
  rw [hM] at hMu
  obtain ⟨hu3, hu1', hu2'⟩ : 3 ≤ u ∧ u₁ ≤ u ∧ u₂ ≤ u := by
    simpa only [max_le_iff] using hMu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hlogu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨hn0, hk0n, hr1, hr2⟩ := hS.node
  -- the two times
  have hr1' : 1 ≤ r := by linarith
  have hrt' : r ≤ t := legRun_time_mono g h h01
  have ht1 : 1 ≤ t := hr1'.trans hrt'
  have ht0 : 0 ≤ t := by linarith
  have htT : t ≤ upT u := (legRun_time_mono g h h1n).trans_eq hg.last
  have hTu : upT u ≤ u := hg.scale.clock.trans (mul_le_of_le_one_left hu0.le e4)
  have hreg : Real.exp (Cκ * (1 + r)) * Real.exp (-(t - r) / 100) ≤ Real.exp (-(t / 150)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : (2 * Cκ + 1) * r ≤ t / 300 := by
      calc (2 * Cκ + 1) * r ≤ (2 * Cκ + 1) * (1 / (300 * (2 * Cκ + 1)) * t) :=
            mul_le_mul_of_nonneg_left (hrt.trans (mul_le_mul_of_nonneg_right e5 ht0))
              (by linarith)
        _ = t / 300 := by field_simp
    have h2 : Cκ * (1 + r) ≤ Cκ * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hCκ.le
    linarith
  -- the coefficient matrices
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈t * u ^ (-(0.0001 : ℝ))⌉₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) + 1 ≤ ε₁ * u := by
    have := HD u t hu2' ht0 htT
    rw [hN]; linarith
  obtain ⟨Φ, hΦ, HΦ⟩ := legRun_pivot (l := l) N
  let ix : Fin (Fintype.card (TileIndex kt kt)) ≃ TileIndex kt kt := (Fintype.equivFin _).symm
  let W : GridSpace (Site l) n Ωs → Fin (Fintype.card (TileIndex kt kt)) →
      Matrix (Site l) (Fin N) ℝ := fun ω v =>
    Φ ((tilePt (R ω) (compOf (joinG h Fa t) (X ω) (ix v))).map Complex.re)
  have hW : ∀ v, Measurable[gridPast k₀] fun ω => W ω v := by
    intro v
    have hRm := fun b => (hR.meas.2 b).1.mono (gridPast_mono hw) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    refine hΦ.comp (legRun_meas_set (F := fun S ω =>
      (tilePt (R ω) (compOf (joinG h Fa t) S (ix v))).map Complex.re) hX fun S => ?_)
    refine Measurable.of_eval_matrix _ fun y z => ?_
    simp only [Matrix.map_apply, tilePt, Matrix.sum_apply]
    refine Complex.measurable_re.comp (Finset.measurable_sum _ fun b _ => ?_)
    exact (hRm b).eval_matrix
  have hcard : ((Fintype.card (TileIndex kt kt) : ℕ) : ℝ) ≤ Real.exp (12 * upT u) := by
    refine le_trans (le_of_eq ?_) hR.count
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hg1 : NodeGrid ε₁ l u h E (upT u) Ng x N₁ AF (a + 1 + 1) g n₀ :=
    ⟨hg.scale.mono h0 e1 hT0, legRun_sizes (by linarith) (by linarith) hg.sizes, hg.start, hg.last⟩
  have hS1 : LegStart (2 * κ + 1) ε₁ CG c k Ck e m₀ G u h E (upT u) g n₀ k₀ H0 A :=
    { hS with
      node := ⟨hn0, hk0n, hr1, hr2.trans (mul_le_mul_of_nonneg_right e1 hT0)⟩
      center := ⟨hS.center.1, hS.center.2.1, hS.center.2.2.trans e1⟩ }
  have f1 := H l n Ωs P u h E (upT u) Ng x e m₀ G g n₀ k₀ k₁ H0 A _ N W hg1 h01 h1n hS1 hcard hN1 hW
  have f2 := HE l n Ωs P u h E (upT u) g n₀ (hg.scale.mono h0 e2 hT0) hT0 hg.start.1 hg.start.2
  refine legRun_union ?_ (by linarith) f1 f2
  rintro ω ⟨hA, hbad⟩
  by_cases hH : ω ∈ (natEvent g (1 / u) h κ u n₀ : Set (GridSpace (Site l) n Ωs))
  swap
  · exact Or.inr hH
  refine Or.inl ⟨hA, ?_⟩
  by_contra hno
  refine hbad ?_
  have hall : ∀ j, k₀ ≤ j → j ≤ k₁ → _ := fun j h1 h2 =>
    Classical.not_not.1 fun h3 => hno ⟨j, h1, h2, h3⟩
  have hC0 : ∀ j, 0 ≤ C j ∧ C j ≤ C j := fun j => ⟨by linarith [hC j], le_rfl⟩
  have hsrc := (hall k₁ h01 le_rfl).2
  refine ⟨fun j h1 h2 => ?_, fun S hS N' M' y => ?_, fun y z => ?_⟩
  · obtain ⟨b1, b2, -, b4⟩ := (hall j h1 h2).1
    exact ⟨b1, b2, hH j (hn0.trans h1) (h2.trans h1n), b4⟩
  · obtain ⟨b, hb⟩ := graphs_nonempty hS.1
    have hcomp := graphs_eq_compOf hS.1 hb
    have hR' : TileSum (gridPast kw) (gridMeasure P) κ (max Ca 0) u h (upT u) Aw Fa R BA :=
      { hR with
        charge := ⟨hR.charge.1, fun ω hω b => (hR.charge.2 ω hω b).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0)⟩ }
    have hrk := (HR l kt _ _ _ u h Aw Fa R BA hu1' hg.scale.base.mesh.1 hg.scale.base.mesh.2 hR' ω
      (hAA hA) S t ht1 (htT.trans hTu) hS.2).1
    have hrk' : (tilePt (R ω) S).rank ≤ N := by
      rw [hN]
      exact_mod_cast hrk.trans (Nat.le_ceil _)
    obtain ⟨M₁, hM₁⟩ := HΦ _ (tilePt_size hR hu1 (by linarith) ω S).1.2 hrk'
    have hs := (hsrc (ix.symm b) y y).1
    simp only [W, Equiv.apply_symm_apply, hcomp] at hs
    rw [hM₁, Matrix.mul_assoc]
    exact sourceFirst_mono (legRun_source_mul hs _) le_rfl hreg hC0
  · exact sourceFirst_mono (hsrc (ix.symm 0) y z).2 le_rfl hreg hC0

end AndersonEdge
