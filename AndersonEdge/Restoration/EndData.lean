module

public import AndersonEdge.Assembly.Legs
public import AndersonEdge.Restoration.Columns
public import AndersonEdge.Restoration.PathForms
public import AndersonEdge.Restoration.ProjFrame
public import AndersonEdge.Restoration.Rates
public import AndersonEdge.Restoration.Rule
public import AndersonEdge.Returns.FrozenDecay
public import Anderson2D.Trans.OrdLegs

/-!
# The hypotheses of a return at the end of a leg

§42.3 [sub:restoration-3]: what the leg gives at its last node for all levels, and the hypotheses of
the return from it and from the coefficients of every restored part.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The powers of the path: `u^p` bounds the changes of the operator and the coefficients, and `u^e`
the first norms and the diameters of the columns, for the power `u^κ` of the residuals. -/
structure PathPow (κ p : ℝ) (e : ℕ) : Prop where
  /-- The changes of the operator, (42.2) [eq:L36]. -/
  forms : PathForms κ p
  /-- The columns, (42.1) [eq:L35], with room for a sum over the parts and for the rank. -/
  parts : ∃ C : ℝ, κ ≤ C ∧ PartList κ C ∧ C + 1 ≤ p ∧ 2 * C + 9 ≤ e

/-- The constants up to the legs in the ranges that the return reads: the prefix of the gates, the
order rule `4k + 500`, the failure power `A₀ + 9`, the guards and the kernel. -/
structure PathData (A₀ J a κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (D : ℝ) (up : ℕ → ℕ)
    (R : LegRule) (CG CV p : ℝ) (e : ℕ) (y : ℕ → LegCore) (r : ℕ → RetConst) : Prop where
  /-- The powers of the failures and of the volume. -/
  size : 10 ≤ A₀ ∧ 1 ≤ J ∧ 0 < a ∧ 0 < κ
  /-- The sites and the constants at `s_w`. -/
  sites : 𝒞.Ok κ ∧ w.Ok κ
  /-- The failure power and the order rule. -/
  legs : A₀ + 9 ≤ D ∧ ∀ k, 4 * k + 500 ≤ up k
  /-- The low data at `s_w`. -/
  first : (y 0).c.First
  /-- The constants of the legs. -/
  cores : CoresOk up R J D y
  /-- The powers of the path. -/
  pow : PathPow κ p e
  /-- The guards of Lemma 25 [lem:rank]. -/
  guard : GuardConst CV
  /-- The initial estimate (34.4) [eq:L17] at every node. -/
  kernel : KernelConst p CG
  /-- The constants of the return at every level. -/
  fit : ∀ m, 1 ≤ m → m ≤ lastLevel →
    RetFit CV CG p e m (y (m + 1)).k (y m).O (y m).k (y m).S.δ (y m).Ch (r m)

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)

/-- What the leg from the stage `m` gives at its last node for the return there: the masses of the
cells, the event of the native potential, and the sources (24.6) [eq:G62] on two sites with the
regularizer of the level. -/
structure EndGood (κ : ℝ) (r : RetConst) (b₀ : ℝ) (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The masses of the cells. -/
  mass : ∀ I, r.clo ≤ (Q.G (m + 1)).cellMass (Q.endSt K H m ω).mass I ∧
    (Q.G (m + 1)).cellMass (Q.endSt K H m ω).mass I ≤ r.chi
  /-- The event of the native potential. -/
  native : ω ∈ natEvent Q.g (1 / H.u) H.h (max 3 κ) H.u Q.n₀
  /-- The sources on two sites. -/
  sites : ∀ x z, SourceCoeff (Q.endSt K H m ω)
    (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) (r.k + 10) r.S (siteCol z) x

/-- The coefficients of the part `S` at the end of the leg from the stage `m`, with the charge
`κ_c`: (42.1) [eq:L35], (42.3) [eq:L37] and the trace norm before (42.6) [eq:L41]. -/
def CoeffAt (r : RetConst) (b₀ κc : ℝ) (m : ℕ) (S : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∃ (N : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ),
    PatchCoeff (Q.endSt K H m ω) (tilePt (Q.R 1 ω) S) (H.u ^ r.Cpol)
      (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) (r.k + 10) r.S κc W Dm

end AsmPath

/-! ### States and constants -/

/-- The field on the domain of the root is a positive root for the operator with the potential. -/
private theorem end_isRoot {l : ℕ} [NeZero l] {H₀ : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H₀ E γ) :
    IsPositiveRoot (respHam' H₀ p.1) E (remVar γ p.2) (stateData' H₀ E γ p).ν := by
  change IsPositiveRoot _ _ _ (rootField' H₀ E γ p)
  have hc : ∃ ν q, IsGappedRoot (respHam' H₀ p.1) E (remVar γ p.2) q ν := h
  unfold rootField'
  rw [dite_eq_left h]
  obtain ⟨q, hq⟩ := hc.choose_spec
  exact hq.1

/-- The size of the state at the end of a leg is `u`. -/
private theorem endSt_size {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : (Q.endSt K H m ω).m = H.u := by
  rw [AsmPath.endSt, nodeSt, stateData', one_div_one_div]

/-- The width of the state at the end of a leg. -/
private theorem endSt_width {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    (Q.endSt K H m ω).β = remVar (1 / H.u) (gridTime Q.g (Q.nd (m + 1))) := by
  rw [AsmPath.endSt, nodeSt, stateData', nodePt]

/-- A bound below for finitely many levels. -/
private theorem end_finite_bound {P : ℕ → ℝ → Prop} (N : ℕ)
    (hP : ∀ m x y, 0 < x → x ≤ y → P m y → P m x) (h : ∀ m, ∃ θ, 0 < θ ∧ P m θ) :
    ∃ θ, 0 < θ ∧ ∀ m ≤ N, P m θ := by
  induction N with
  | zero => obtain ⟨θ, h1, h2⟩ := h 0; exact ⟨θ, h1, fun m hm => by rwa [Nat.le_zero.1 hm]⟩
  | succ N ih =>
    obtain ⟨θ, h1, h2⟩ := ih
    obtain ⟨θ', h3, h4⟩ := h (N + 1)
    refine ⟨min θ θ', lt_min h1 h3, fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (N + 1) with h5 | h5
    · exact hP _ _ _ (lt_min h1 h3) (min_le_left _ _) (h2 m (by omega))
    · rw [le_antisymm hm h5]; exact hP _ _ _ (lt_min h1 h3) (min_le_right _ _) h4

/-- The rule of the lists with no list and no test is admissible. -/
private theorem end_no_rule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 1, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty _),
    fun s hs => absurd hs (Set.notMem_empty _), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s ∈ (∅ : Set (ListIx l)) | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    dsimp only
    rw [e]
    exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- The sizes of a leg are monotone in the smallness and in the bound of the grid. -/
private theorem end_adm_mono {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (h : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF Dt := by
  have hp : 0 ≤ L.p := zero_le_one.trans hL.one_le_p
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have h1 : ε * L.p ≤ ε' * L.p := mul_le_mul_of_nonneg_right h hp
  exact { hL with
    grid := ⟨hL.grid.1, hL.grid.2.1, hL.grid.2.2.1, hN.trans hL.grid.2.2.2.1, hL.grid.2.2.2.2⟩
    p_small := hL.p_small.trans (mul_le_mul_of_nonneg_right h hu)
    log_small := hL.log_small.trans h1
    bi_small := ⟨hL.bi_small.1, hL.bi_small.2.trans h1⟩
    bs_small := ⟨hL.bs_small.1, hL.bs_small.2.trans h1⟩
    ei_small := ⟨hL.ei_small.1, hL.ei_small.2.trans h⟩ }

/-- **The sources on fixed columns at the end of a leg**, (24.6) [eq:G62] from (34.2) [eq:restr]:
for a family of column matrices that are known at the start of the leg, with the first norms at most
`u^e`. The number of the matrices is at most `e^{a₀u}`. -/
private theorem end_sources {KV KJ CG : ℝ} {ν e m k : ℕ} {Cκ δ : ℝ} {C : ℕ → ℝ}
    (h : RetainedTail KV KJ CG ν e m k Cκ δ C) (S : LegStop) (low : Finset ℕ) (hS : S.Ok low)
    (hk : S.k = k) (hδ : S.δ = δ) (Ce : ℝ) :
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow), c.low = low → ∀ Dt : ℝ, 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X : ℝ),
        L.Adm c ε N0 AF Dt → L.gp = S.gp → L.p = pVol l → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → (card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
        (∀ v, (dim v : ℝ) + 1 ≤ a₀ * L.uSize) → (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          (∀ j ≤ L.nT, RankGuard c S KV KJ Ce ν L ω j) ∧
          ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ x : Site l,
            ¬ SourceCoeff (L.dat ω L.nT) (srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t L.nT)) m C
              (W v ω) x}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨a₀, cs, ε, h1, h2, h3, h⟩ := h S low hS hk hδ
  refine ⟨a₀, cs, ε, h1, h2, h3, fun c hc Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L card dim W r X hL hgp hp hX ht hr hcard hdim hW
  obtain ⟨τ, hτ, hτ'⟩ := good_stop (KV := KV) (KJ := KJ) (Ce := Ce) (ν := ν) L hL
    (by rw [hc]; exact hS) hgp
  refine (measure_mono ?_).trans (h l n Ωs P L τ card dim W r X hL hp hτ hX ht hr hcard hdim hW)
  rintro ω ⟨hA, hker, hg, v, hv, x, hx⟩
  obtain ⟨k1, k2⟩ := hτ' ω hg
  exact ⟨hA, hker, v, hv, x, L.nT, k1.ge, k2 _ le_rfl, hx⟩

/-! ### The legs of the path -/

/-- The empirical errors at the starts and `c_* = T/u` are below any bounds that read the constants
of the legs before the errors. -/
private theorem end_small_rows {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} {ε₀ c : ℝ} (hε : 0 < ε₀) (hc : 0 < c) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x _ H _ _ _ _ _ _ _ _ _ _ =>
      (∀ m ≤ lastLevel + 1, (x m).e ≤ ε₀) ∧ H.T ≤ c * H.u) := by
  refine ⟨1, one_pos, fun θ _ _ => ⟨0, fun Cb _ => ⟨ε₀, hε, fun x hx => ⟨_, end_no_rule,
    fun 𝒲 _ _ cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b _ _ => ⟨1, one_pos,
      fun ε _ _ => ⟨c, hc, fun cs h1 h2 => ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ⟨1, 1, one_pos,
        fun H l kt n _ _ Ωs _ Q hu hH _ => ⟨fun m hm => ?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have h3 := hx.2.2 m hm
    have h4 := (hx.1.2.1 m hm).pos.2.2.2
    linarith
  · rw [hH.time]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)

/-- What is known on the leg `L` of the path from the stage `m`, §34.1 [sub:response-1]: the sizes
for a smallness `ε`, the clock, the law of the estimates and the states of the path at its nodes.
-/
structure EndData_Leg {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (y : LegPar) (ε N AF D : ℝ) (L : Leg l n Ωs) : Prop where
  /-- The leg. -/
  leg : Q.IsLeg K H m L
  /-- The sizes. -/
  adm : L.Adm y.c ε N AF D
  /-- The parameters of the guard. -/
  gp : L.gp = y.S.gp
  /-- The clock. -/
  rest : L.FromRest (Q.t H m) (-(2 * Real.log H.h))
  /-- The size. -/
  size : L.uSize = H.u ∧ L.p ≤ L.uSize
  /-- The last node, the partition and the time there. -/
  finish : L.k₀ + L.nT = Q.nd (m + 1) ∧ L.Gs L.nT = Q.G (m + 1) ∧
    L.t L.nT = Q.t H (m + 1) + -(2 * Real.log H.h)
  /-- The deviation at the end of the leg is small. -/
  dev : y.CD * √(L.p / L.uSize) ≤ 1 / 200
  /-- The state at an alive node is the state of the path. -/
  state : ∀ ω, ∀ j ≤ L.nT, (L.st ω j).1 = true →
    L.dat ω j = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + j) ω
  /-- The state at the start. -/
  first : ∀ ω, L.dat ω 0 = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m) ω
  /-- The estimates of the leg fail at a node with probability at most `e^{−DT}`. -/
  law : gridMeasure Q.P (Q.Reach K H m ∩ {ω | ∃ j ≤ L.nT,
    ¬ RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j}) ≤
      ENNReal.ofReal (Real.exp (-(D * H.T)))

/-- **The legs of the path with a smallness of an estimate that reads the constants of the legs
before the errors**, from `legs_on_path` and `leg_bound_on_path`. -/
private theorem end_path_legs {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (AF1 : ℝ)
    (N1 : ℝ → ℝ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H _ _ l _ n _ _ Ωs _ Q =>
      1 ≤ H.u ∧ 1 ≤ H.T ∧ H.T ≤ c * H.u ∧ pVol l ≤ (11 + 2 * J) * H.T ∧ ∃ AF, AF1 ≤ AF ∧
        ∀ m ≤ lastLevel, (Q.Reach K H m).Nonempty →
          ∃ L : Leg l n Ωs, EndData_Leg Q K H m (x m) ε (N1 AF) AF D L) := by
  have hJ := h.size.2.1
  have hD : 0 < D := by linarith [h.legs.1, h.size.1]
  refine ((end_small_rows hε hc).and (legs_on_path A₀ J κ 𝒞 w a D up R CG hJ hD h.size.2.2.1
    h.size.2.2.2 h.sites.2 y h.cores (fun _ => ε) (fun _ => hε) (fun _ _ _ => AF1)
      fun _ _ _ AF => N1 AF)).imp fun x hx b _ => ⟨1, ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε' N0 AF' hu hT hTu - hH hQ
    ⟨⟨he, hc'⟩, hp, AF, hAF, hL⟩
  refine ⟨hu, hT, hc', hp.2, AF, hAF, fun m hm h0 => ?_⟩
  obtain ⟨g1, g2⟩ := hL m (by omega)
  obtain ⟨L, hl, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := g2 h0
  obtain ⟨k9, k10⟩ := k9 hm
  have hu0 : 0 < H.u := by linarith
  have hsize : L.uSize = H.u := by rw [Leg.uSize, hl.data.1, one_div_one_div]
  have hend : L.k₀ + L.nT = Q.nd (m + 1) := by rw [hl.nodes.2.2, AsmPath.stop, ite_eq_left hm]
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  have hz : ∀ ω, L.z₀ ω = nativeX L.g L.γ Q.n₀ L.k₀ ω := fun ω => by
    rw [hl.state, hl.nodes.1, hl.nodes.2.1, hl.data.1, nodePt]
  refine ⟨L, hl, k4 (he m (by omega)), k2, k5, ⟨hsize, k8⟩, ⟨hend, k10, ?_⟩, k7, ?_, ?_, ?_⟩
  · rw [Run.t, hend, hl.nodes.1, AsmPath.t, physTime]; ring
  · intro ω j hj ha
    have h1 := nativeX_state L (n₀ := Q.n₀) (j := j) (by have := k3.nodes; omega) (hz ω) ha
    rw [Run.dat, h1, hl.data.2.1, hl.data.2.2, hl.data.1, Run.t, hl.nodes.1, hl.nodes.2.1,
      nodeSt, nodePt]
  · intro ω
    have h1 : (L.st ω 0).2 = L.z₀ ω := by rw [Run.st, frozenSeq]
    rw [Run.dat, h1, hz, hl.data.2.1, hl.data.2.2, hl.data.1, Run.t, hl.nodes.1, hl.nodes.2.1,
      Nat.add_zero, nodeSt, nodePt]
  · refine (leg_bound_on_path Q (hx.1.2.1 m (by omega)) hu0 (by linarith) hp g1 hl k1 k2 k3 k5
      k6).trans ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) * 1 := mul_le_mul' le_rfl prob_le_one
      _ = _ := mul_one _

/-- The guards of the leg from its conclusions. -/
private theorem EndData_Leg.guards {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ}
    {y : LegPar} {ε N AF D CV CJ : ℝ} {L : Leg l n Ωs} (h : EndData_Leg Q K H m y ε N AF D L)
    (hCV : GuardConst CV) (hy : y.Ok CJ D) (hlow : y.c.low = lowOrders (returnsLeft m))
    {ω : GridSpace (Site l) n Ωs}
    (hg : ∀ j ≤ L.nT, RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j) : ∀ j ≤ L.nT,
      RankGuard y.c y.S (guardV CV y.O) (guardJ m y.O) (y.O.C + 1) (60 + 2 * returnsLeft m) L ω j :=
  fun j hj => hCV.2 l n Ωs y.c y.O y.S y.Ch y.CD y.eM ε N AF D L ω j m h.adm hj hy.out hy.gap hlow
    hy.pos.1.le h.dev (hg j hj)

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem end_levels_min (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 < f m) :
    ∃ x, 0 < x ∧ ∀ m ≤ N, x ≤ f m := by
  obtain ⟨x, h1, h2⟩ := end_finite_bound (P := fun m x => x ≤ f m) N
    (fun _ _ _ _ h1 h2 => h1.trans h2) fun m => ⟨f m, hf m, le_rfl⟩
  exact ⟨x, h1, h2⟩

/-- Finitely many numbers have an upper bound. -/
private theorem end_levels_max (N : ℕ) (f : ℕ → ℝ) : ∃ x, ∀ m ≤ N, f m ≤ x := by
  obtain ⟨x, hx⟩ := ((Finset.range (N + 1)).image f).exists_le
  exact ⟨x, fun m hm => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))⟩

/-- An exponent `cu` with `(A + 1)T ≤ cu`, `T ≥ 1`, is half of the unit `e^{−AT}`. -/
private theorem end_half_unit {A T v : ℝ} (hT : 1 ≤ T) (hv : (A + 1) * T ≤ v) :
    Real.exp (-v) ≤ Real.exp (-(A * T)) / 2 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-v) ≤ Real.exp (-(A * T) + -1) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-(A * T)) * Real.exp (-1) := Real.exp_add _ _
    _ ≤ _ := by nlinarith [Real.exp_pos (-(A * T))]

/-- The rate of the regularizer is positive and at most `1/200`. -/
private theorem end_reg {b₀ : ℝ} (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    0 < retB b₀ u m ∧ retB b₀ u m ≤ 1 / 200 := by
  obtain ⟨θ, h1, -, h2⟩ := level_exp 120 b₀ hb
  exact (h2 θ h1 le_rfl u hu m).reg

/-- `log l ≤ 14u` on the path. -/
private theorem end_log {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D)
    (hs : RestartScale l H.u H.h (4 - H.d)) (hT : H.T ≤ H.u) : Real.log l ≤ 14 * H.u := by
  obtain ⟨Ng, z, hg⟩ := hQ.grid
  have l0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have l1 := Real.log_le_log (mul_pos hs.mesh.1 l0) hg.scale.side.2
  rw [Real.log_exp, Real.log_mul hs.mesh.1.ne' l0.ne'] at l1
  have l2 := hs.log_le
  rw [one_div, Real.log_inv] at l2
  linarith

/-- The time of the start of a level in the form of `start_kap_row`. -/
private theorem end_start_time {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m ≤ lastLevel) :
    Q.t H m ≤ if m = 1 then insertTime H.u + 1 else Q.τ (m - 1) := by
  split_ifs with h
  · rw [h]; exact hQ.times.2.1.2
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact (hQ.times.2.2.2 j (by omega) (by omega)).le

/-- **The sources of a family of columns at the end of a leg of the path**: for columns that are
known at the start, with first norms at most `u^e`, all of them have the sources of the level except
with probability `e^{−(A₀+8)T}`. From the legs of the path, `end_sources` and `start_kap_row`; the
estimates of the leg cost `e^{−DT}` with `D ≥ A₀ + 9`. -/
private theorem end_path_sources {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ a₀ : ℝ, 0 < a₀ ∧
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ l _ n _ _ Ωs _ Q =>
      ∀ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ 1 / 200 → ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ (card : ℕ)
        (dim : Fin card → ℕ) (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ),
        (card : ℝ) ≤ Real.exp (a₀ * H.u) → (∀ v, (dim v : ℝ) + 1 ≤ a₀ * H.u) →
        (∀ v, Measurable[gridPast (Q.nd m)] (W v)) →
        gridMeasure Q.P (Q.Reach K H m ∩ {ω | ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ H.u ^ e ∧
          ∃ x : Site l, ¬ SourceCoeff (Q.endSt K H m ω)
            (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) ((r m).k + 10) (r m).S (W v ω) x}) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  have hA := h.size.1
  have hJ := h.size.2.1
  have hD : 0 < D := by linarith [h.legs.1]
  obtain ⟨x₀, hx₀⟩ := h.cores 1 one_pos
  have hstop : ∀ m ≤ lastLevel, (y m).S.Ok (y m).c.low := fun m hm => by
    rw [← hx₀.2.1 m]; exact (hx₀.1.2.1 m (by omega)).stop.2.2.1
  -- the sources of every level
  have hsrc : ∀ m, ∃ (a₀ cs ε AF0 Cκ : ℝ) (N : ℝ → ℝ), 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧
      (1 ≤ m → m ≤ lastLevel → ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j ∧ C j ≤ (r m).S j) ∧
        ∀ AF : ℝ, AF0 ≤ AF →
        ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
          (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
          (card : ℕ) (dim : Fin card → ℕ)
          (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r' X : ℝ),
          L.Adm (y m).c ε (N AF) AF D → L.gp = (y m).S.gp → L.p = pVol l → 0 ≤ X →
          L.t 0 = r' + X → 60 * Real.log L.uSize ≤ r' → (card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
          (∀ v, (dim v : ℝ) + 1 ≤ a₀ * L.uSize) → (∀ v, Measurable[gridPast L.k₀] (W v)) →
        gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r' X ∧
            (∀ j ≤ L.nT, RankGuard (y m).c (y m).S (guardV CV (y m).O) (guardJ m (y m).O)
              ((y m).O.C + 1) (60 + 2 * returnsLeft m) L ω j) ∧
            ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ x : Site l,
              ¬ SourceCoeff (L.dat ω L.nT) (srcKap (Real.exp (Cκ * (1 + r'))) (L.t 0) (L.t L.nT))
                ((r m).k + 10) C (W v ω) x}) ≤
          ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
    swap
    · exact ⟨1, 1, 1, 0, 0, fun _ => 0, one_pos, one_pos, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
    have hf := h.fit m hm.1 hm.2
    obtain ⟨-, Cκ₁, Cκ₂, C₁, C₂, -, hret, hC⟩ := hf.src
    have hν : 62 + 2 * returnsLeft (m + 1) = 60 + 2 * returnsLeft m := by
      rw [returnsLeft_step hm.1 hm.2]; ring
    rw [hν] at hret
    obtain ⟨a₀, cs, ε, g1, g2, g3, g⟩ := end_sources hret (y m).S _ (hstop m hm.2)
      (by rw [← hx₀.2.1 m]; exact (hx₀.1.2.1 m (by omega)).stop.2.1) rfl ((y m).O.C + 1)
    obtain ⟨AF0, g⟩ := g (y m).c rfl D hD
    choose! N hN using g
    -- the constants of the sources are nonnegative, since a source bound holds for them
    refine ⟨a₀, cs, ε, AF0, Cκ₂, N, g1, g2, g3, fun _ _ => ⟨fun j => max 0 (C₂ j), fun j => ?_,
      fun AF hAF l _ n Ωs _ P _ L card dim W r' X i1 i2 i3 i4 i5 i6 i7 i8 i9 => ?_⟩⟩
    · have h1 : 1 ≤ (r m).S j := hf.src.1.2 j
      refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
      rcases le_or_gt 0 (C₂ j) with h2 | h2
      · linarith [(hC j).2.2]
      · linarith
    · refine (measure_mono ?_).trans (hN AF hAF l n Ωs P L card dim W r' X i1 i2 i3 i4 i5 i6 i7 i8
        i9)
      rintro ω ⟨hω, k1, k2, v, k3, x', k4⟩
      refine ⟨hω, k1, k2, v, k3, x', fun k5 => k4 ?_⟩
      rw [hf.order]
      intro i z s
      obtain ⟨q1, q2⟩ := k5 i z s
      refine ⟨fun j hj A hA => (q1 j hj A hA).trans ?_,
        fun j h1 h2 z' s' => (q2 j h1 h2 z' s').trans ?_⟩ <;> gcongr <;> exact le_max_right _ _
  choose a₀ cs ε AF0 Cκ N ha₀ hcs hε hsrc using hsrc
  obtain ⟨a₁, ha₁, ha₁'⟩ := end_levels_min lastLevel a₀ ha₀
  obtain ⟨c₁, hc₁, hc₁'⟩ := end_levels_min lastLevel cs hcs
  obtain ⟨ε₁, hε₁, hε₁'⟩ := end_levels_min lastLevel ε hε
  obtain ⟨AF1, hAF1⟩ := end_levels_max lastLevel AF0
  choose N1 hN1 using fun AF => end_levels_max lastLevel fun m => N m AF
  refine ⟨a₁, ha₁, (end_path_legs h hε₁ (c := c₁ / (A₀ + 9)) (by positivity) AF1 N1).imp
    fun x hx b _ => ?_⟩
  choose u₄ hu₄ h₄ using fun m => start_kap_row (Cκ m) e
  obtain ⟨u₅, h₅⟩ := end_levels_max lastLevel u₄
  refine ⟨u₅, ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs' l kt n _ _ Ωs _ Q ε' N0 AF' hu hT hTu hcs' hH hQ
    ⟨hu1, -, hTc, hpv, AF, hAF, hL⟩ b₀ hb m h1 h2 card dim W hcard hdim hW
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hKG : K.CG = CG := by rw [hK]; rfl
  rw [← hK] at hL hQ ⊢
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  obtain ⟨L, hl⟩ := hL m h2 h0
  have hu0 : 0 < H.u := by linarith
  have hxy := hx.2.1 m
  obtain ⟨C, hC, hsm⟩ := hsrc m h1 h2
  have hTc1 : (A₀ + 9) * H.T ≤ cs m * H.u := by
    have g2 := mul_le_mul_of_nonneg_right (hc₁' m h2) hu0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hTc
    linarith
  have hadm : L.Adm (y m).c (ε m) (N m AF) AF D := by
    rw [← hxy]; exact end_adm_mono hl.adm (hε₁' m h2) (hN1 AF m h2)
  have hau : a₁ * H.u ≤ a₀ m * L.uSize := by
    rw [hl.size.1]; exact mul_le_mul_of_nonneg_right (ha₁' m h2) hu0.le
  have hS := hsm AF ((hAF1 m h2).trans hAF) l n Ωs Q.P L card dim W (Q.t H m) _ hadm
    (by rw [← hxy]; exact hl.gp) hl.rest.volume hl.rest.clock.1 hl.rest.clock.2 hl.rest.late
    (hcard.trans (Real.exp_le_exp.2 hau)) (fun v => (hdim v).trans hau)
    (by rw [hl.leg.nodes.2.1]; exact hW)
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  refine (measure_mono (t := _ ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hl.law hS).trans ?_))
  · rintro ω ⟨hω, v, hv, x', hbad⟩
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨n1, n3⟩ := hno
    have hg : ∀ j ≤ L.nT, RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L
        ω j :=
      fun j hj => not_not.1 fun hc => n1 ⟨hω, j, hj, hc⟩
    have hgd := hl.guards h.guard (hx.1.2.1 m (by omega)) (hx.1.lists m (by omega)) hg
    have hend : L.dat ω L.nT = Q.endSt K H m ω := by
      rw [hl.state ω _ le_rfl (hg _ le_rfl).good.alive, ← hl.leg.nodes.2.1, hl.finish.1,
        AsmPath.endSt]
    have hk := (hω m le_rfl).start.kernel
    rw [← hl.first ω, hKG] at hk
    have h6 : SourceCoeff (L.dat ω L.nT)
        (srcKap (Real.exp (Cκ m * (1 + Q.t H m))) (L.t 0) (L.t L.nT)) ((r m).k + 10) C (W v ω)
        x' := by
      by_contra hc
      exact n3 ⟨by rw [hl.leg.event]; exact hω, hk, by rw [← hxy]; exact hgd, v,
        by rw [hl.size.1]; exact hv, x', hc⟩
    rw [hend] at h6
    refine hbad (source_mono ?_ hC h6)
    have h7 := h₄ m H.u Q.τ m ((h₅ m h2).trans hu) hQ.times.2.2.1 h1 h2 (Q.t H m)
      (-(2 * Real.log H.h)) (retB b₀ H.u m)
      (le_trans (by have := Real.log_nonneg hu1; positivity) (hl.size.1 ▸ hl.rest.late))
      (end_start_time hQ h1 h2) (end_reg hb hu1 m).2
    rw [hl.rest.clock.2, hl.finish.2.2, hQ.times.2.2.2 m h1 h2]
    have h8 : 0 ≤ srcKap (Real.exp (Cκ m * (1 + Q.t H m))) (Q.t H m + -(2 * Real.log H.h))
        (Q.τ m + -(2 * Real.log H.h)) := by unfold srcKap; positivity
    have h9 := le_mul_of_one_le_left h8 (one_le_pow₀ (n := e) hu1)
    linarith [Real.exp_pos (-(retB b₀ H.u m * Q.τ m))]
  · have q1 : Real.exp (-(D * H.T)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      end_half_unit hT (by nlinarith [h.legs.1])
    have q3 : Real.exp (-(cs m * L.uSize)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      end_half_unit hT (by rw [hl.size.1]; linarith)
    calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) +
          ENNReal.ofReal (Real.exp (-(cs m * L.uSize))) * 1 :=
          add_le_add le_rfl (mul_le_mul' le_rfl prob_le_one)
      _ = ENNReal.ofReal (Real.exp (-(D * H.T)) + Real.exp (-(cs m * L.uSize))) := by
          rw [mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The end of a leg at all levels**, §§34.1 [sub:response-1], 42.3 [sub:restoration-3]: except
with probability `2e^{−(A₀+8)T}` the data of `EndGood` hold. The first unit is the estimate of the
leg, the second one the native potential and the sources on two sites from the start of the leg. -/
theorem end_good {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ} {R : LegRule}
    {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) (b₀ : ℝ) (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      ∀ m, 1 ≤ m → m ≤ lastLevel →
        gridMeasure Q.P (Q.Reach K H m ∩ {ω | ¬ Q.EndGood K H κ (r m) b₀ m ω}) ≤
          2 * ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  have hA := h.size.1
  have hJ := h.size.2.1
  have hD : 0 < D := by linarith [h.legs.1]
  obtain ⟨a₀, ha₀, hsrc⟩ := end_path_sources h
  refine ((end_path_legs h one_pos (c := a₀ / (11 + 2 * J)) (by positivity) 0 fun _ => 0).and
    hsrc).imp fun x hx b _ => ?_
  obtain ⟨u₂, hu₂, h₂⟩ := path_ranges J κ hJ
  obtain ⟨u₃, h₃⟩ := path_native (max 3 κ) (A₀ + 9) (le_max_left _ _) (by linarith)
  refine ⟨max u₂ (max u₃ (2 / a₀)), ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs' l kt n _ _ Ωs _ Q ε' N0 AF' hu hT hTu hcs' hH hQ
    ⟨⟨hu1, -, hTc, hpv, AF, hAF, hL⟩, hsrc⟩ m h1 h2
  simp only [max_le_iff] at hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hL hQ hsrc ⊢
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  obtain ⟨L, hl⟩ := hL m h2 h0
  have hu0 : 0 < H.u := by linarith
  have hxy := hx.2.1 m
  have hfit := h.fit m h1 h2
  obtain ⟨hrs, -, -, hrange⟩ := h₂ H K l kt n Ωs Q cs' 1 A₀ a ε' N0 AF' D 𝒞 hu.1 hT hTu hcs' le_rfl
    hH hQ
  have hlog := end_log hQ hrs hTu
  have hTc2 : pVol l ≤ a₀ * H.u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hTc
    linarith
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have hT13 : 2 ≤ a₀ * H.u := by
    have := (div_le_iff₀ ha₀).1 hu.2.2; linarith
  obtain ⟨σ⟩ : Nonempty (Fin (Fintype.card (Site l)) ≃ Site l) := ⟨(Fintype.equivFin _).symm⟩
  have hS := hsrc b₀ hb m h1 h2 (Fintype.card (Site l)) (fun _ => 1) (fun v _ => siteCol (σ v))
    (by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two, ← Real.log_le_iff_le_exp hl2]
      unfold pVol at hTc2; linarith)
    (fun _ => by rw [Nat.cast_one]; linarith) fun _ => measurable_const
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  have hN' := h₃ H K l kt n Ωs Q A₀ κ a ε' N0 AF' D 𝒞 hu.2.1 hrs hlog hQ
  refine (measure_mono (t := (_ ∪ _) ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hl.law hN')) hS).trans ?_))
  · rintro ω ⟨hω, hbad⟩
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨n1, n2⟩, n3⟩ := hno
    have hg : ∀ j ≤ L.nT, RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L
        ω j :=
      fun j hj => not_not.1 fun hc => n1 ⟨hω, j, hj, hc⟩
    have hend : L.dat ω L.nT = Q.endSt K H m ω := by
      rw [hl.state ω _ le_rfl (hg _ le_rfl).good.alive, ← hl.leg.nodes.2.1, hl.finish.1,
        AsmPath.endSt]
    refine hbad ⟨fun I => ?_, not_not.1 n2, fun x' z => ?_⟩
    · have hell : ellOf (Q.endSt K H m ω) = ellAt H.u (gridTime Q.g (Q.nd (m + 1))) := by
        have hm' := endSt_size Q K H m ω
        rw [ellOf_eq_ellAt _ (gridTime Q.g (Q.nd (m + 1))) (by rw [hm']; exact hu0)
          (by rw [endSt_width, hm', remVar, one_div_mul_eq_div]), hm']
      have hcmp : (Q.G (m + 1)).Comparable (1 / 4) 4 (ellOf (L.dat ω L.nT)) := by
        rw [hend, hell]
        exact Trans.ordLegs_comparable_mono _ (by unfold ellAt; positivity) (by norm_num)
          (by norm_num) (hQ.cells.2 (m + 1) (by omega) (by omega)).1.1
      have h3 := (hg _ le_rfl).good.cells _ hcmp I
      rw [hend] at h3
      rw [hfit.mass.1, hfit.mass.2, ← hxy]
      exact h3
    · by_contra hc
      refine n3 ⟨hω, σ.symm z, ?_, x', by rw [Equiv.apply_symm_apply]; exact hc⟩
      have e1 : ∀ i : Fin 1, ∑ y', |siteCol (σ (σ.symm z)) y' i| = 1 := fun i => by
        rw [Finset.sum_eq_single (σ (σ.symm z)) (fun b _ hb => by
          simp only [siteCol, ite_eq_right hb, abs_zero]) (by simp)]
        simp [siteCol]
      simp only [e1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      exact one_le_pow₀ hu1
  · have q1 : Real.exp (-(D * H.T)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      end_half_unit hT (by nlinarith [h.legs.1])
    have q2 : Real.exp (-((A₀ + 9) * H.u)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      end_half_unit hT (by nlinarith)
    calc _ = ENNReal.ofReal (Real.exp (-(D * H.T)) + Real.exp (-((A₀ + 9) * H.u)) +
          Real.exp (-((A₀ + 8) * H.T))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((A₀ + 8) * H.T))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]

/-! ### The hypotheses of the return at one level -/

/-- The weighted cells at a lower order. -/
private theorem end_cells_order {l : ℕ} [NeZero l] {d : RespData l} (hd : ∀ x, 0 ≤ d.mass x)
    {k k' : ℕ} (hk : k' ≤ k) {C : ℝ} {G : CellGrid l}
    (hρ : ∀ I y, 0 ≤ Probe.rhoSet d (Probe.cellSet G I) y)
    (h : CellWeighted d k C G) : CellWeighted d k' C G := by
  intro S hS I x
  refine le_trans ?_ (h S hS I x)
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => mul_nonneg
    (Real.rpow_nonneg (hd y) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
    (Real.rpow_nonneg (hd y) _)
  have h1 : 1 ≤ 1 + Probe.rhoSet d (Probe.cellSet G I) y := by linarith [hρ I y]
  have h2 : ∀ (r : ℝ) (z : ℂ), ‖(r : ℂ) * z‖ = |r| * ‖z‖ := fun r z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hk) (norm_nonneg _)

/-- The state before the change at the level is the state of the tests. -/
private theorem endSt_tests {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (ω : GridSpace (Site l) n Ωs) :
    Q.stAt H 1 (Q.nd (m + 1)) (Q.out K H ω (m - 1)) ω = Q.endSt K H m ω := by
  rw [AsmPath.stAt, AsmPath.endSt, AsmPath.op, AsmPath.left, ite_eq_left h2, min_eq_right h1]

/-- The zero matrix is a change of the empty component, with the bounds of any other change. -/
private theorem patch_zero {l : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ}
    (hK : 0 ≤ K) (h : FormChange Δ K X) : PatchChange (0 : Matrix (Site l) (Site l) ℂ) ∅ K X := by
  obtain ⟨Z, -, -, hZ, -⟩ := h
  refine ⟨fun _ _ _ => rfl, fun _ => 0, 0, by simp, fun f => ?_, ?_, ?_⟩
  · simp only [zero_mul, Finset.sum_const_zero, abs_zero]
    exact (abs_nonneg _).trans (hZ f)
  · refine ⟨⟨Matrix.isHermitian_zero, by simp⟩, fun x => ?_, fun _ _ _ => rfl⟩
    simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  · simpa using hK

/-- No columns: the sources on one site are a part of the sources on two sites. -/
private theorem coeff_empty {l : ℕ} [NeZero l] {d : RespData l} {K ϖ κ : ℝ} {k : ℕ} {S : ℕ → ℝ}
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (h : ∀ x z, SourceCoeff d ϖ k S (siteCol z) x) :
    PatchCoeff d (0 : Matrix (Site l) (Site l) ℂ) K ϖ k S κ (0 : Matrix (Site l) (Fin 0) ℝ) 0 := by
  have hv : ∀ (x : Site l) (z : Fin 0 → ℂ) (a : ℂ),
      srcVec (0 : Matrix (Site l) (Fin 0) ℝ) x z a = srcVec (siteCol x) x 0 a := by
    intro x z a
    have h0 : toC (0 : Matrix (Site l) (Fin 0) ℝ) *ᵥ z = 0 := by
      ext y
      simp [Matrix.mulVec, dotProduct]
    rw [srcVec, srcVec, Matrix.mulVec_zero, h0]
  have hf : ∀ (x : Site l) (z : Fin 0 → ℂ) (a : ℂ),
      srcForm d ϖ (0 : Matrix (Site l) (Fin 0) ℝ) x z a = srcForm d ϖ (siteCol x) x 0 a := by
    intro x z a
    unfold srcForm
    rw [hv]
    simp
  refine ⟨⟨by simp [Matrix.IsSymm], by ext; simp [toC], fun v => by simp,
    by simpa using hK⟩, fun x i z a => ?_, fun M _ => ?_⟩
  · obtain ⟨h1, h2⟩ := h x x i 0 a
    refine ⟨fun j hj A hA => ?_, fun j hj hj' z' a' => ?_⟩
    · rw [hv, hf]; exact h1 j hj A hA
    · rw [hv, hf, hv, hf]; exact h2 j hj hj' 0 a'
  · rwa [Matrix.trace_eq_zero_of_isEmpty, norm_zero]

/-- The scattering charge of one part is finite: a tested matrix has bounded entries, so that the
sum of the bounds times the entries of the scattering matrix serves. -/
private theorem charge_exists {l N : ℕ} [NeZero l] (d : RespData l) (ϖ : ℝ)
    (Δ : Matrix (Site l) (Site l) ℂ) (W : Matrix (Site l) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : ∃ κ : ℝ, ChargeCoeff d ϖ Δ W D κ := by
  refine ⟨∑ i, ∑ j, Real.sqrt (coeffSq d ϖ W (Pi.single j 1)) *
    Real.sqrt (coeffSq d ϖ W (Pi.single i 1)) * ‖scatJ d Δ W D j i‖, fun M hM => ?_⟩
  have hentry : ∀ i j, ‖M i j‖ ≤ Real.sqrt (coeffSq d ϖ W (Pi.single j 1)) *
      Real.sqrt (coeffSq d ϖ W (Pi.single i 1)) := fun i j => by
    have h := hM (Pi.single j 1) (Pi.single i 1)
    rwa [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct,
      Matrix.col_apply] at h
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _)

/-- The data at the end of a leg and the left limit give the fields of `ReturnHyp` that do not read
the change of a cell, §42.3 [sub:restoration-3]: for all changes of the size `u^p` with one matrix
near every cell, with coefficients and passed tests, the hypotheses of the return hold; and the
restored sum and every restored part have the size `u^p`. -/
private theorem level_hyp {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (x : ℕ → LegPar), LegsFit up R J D y 1 x → ∀ (θ Cb cV CL : ℝ) (𝒲 : ListRule) (C4 : ℕ → ℝ)
      (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cs ε N0 AF : ℝ), u₀ ≤ H.u →
      1 ≤ H.T → H.T ≤ H.u → 0 < cs → HostParams cs J 1 H.u H.T H.M H.d l →
      ∀ K : StageConst, K = stageOf w x CG θ Cb 𝒲 cV CL C4 →
      Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ (b₀ : ℝ)
        (ω : GridSpace (Site l) n Ωs),
        K.bl H.u Q.τ m (Q.t H (m + 1)) + 1 ≤ retT K.θ H.u m / 100 * Q.t H (m + 1) →
        Q.LeftState K H m ω → Q.EndGood K H κ (r m) b₀ m ω →
        FormChange (tilePt (Q.R 1 ω) (Q.gone K H m ω)) (H.u ^ (r m).Cpol)
          (-(2 * Real.log H.h)) ∧
        (∀ S ∈ Q.goneParts K H m ω, (S.card : ℝ) ≤ H.u → ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) →
          PatchChange (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S) (H.u ^ (r m).Cpol)
            (-(2 * Real.log H.h))) ∧
        ∀ (Δall : Matrix (Site l) (Site l) ℂ)
          (Δc : Fin (Q.G (m + 1)).k₁ × Fin (Q.G (m + 1)).k₂ → Matrix (Site l) (Site l) ℂ)
          (Sc : Fin (Q.G (m + 1)).k₁ × Fin (Q.G (m + 1)).k₂ → Finset (Site l)) (κc : ℝ),
          FormChange Δall (H.u ^ (r m).Cpol) (-(2 * Real.log H.h)) →
          (∀ I, PatchChange (Δc I) (Sc I) (H.u ^ (r m).Cpol) (-(2 * Real.log H.h))) →
          (∀ I x z, (∃ v ∈ Probe.cellSet (Q.G (m + 1)) I, (torusDist x v : ℝ) ≤
            Real.exp (4 * Q.t H (m + 1)) * Real.exp (-(2 * Real.log H.h) / 2)) →
              Δall x z = Δc I x z) →
          (∀ I, ∃ (N : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ),
            PatchCoeff (Q.endSt K H m ω) (Δc I) (H.u ^ (r m).Cpol)
              (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) ((r m).k + 10) (r m).S κc W Dm) →
          (∀ I, Success (Q.endSt K H m ω) (Δc I) (Sc I) (retT K.θ H.u m) (Q.t H (m + 1))
            (-(2 * Real.log H.h))) →
          ReturnHyp (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω) (Q.G (m + 1)) Δall Δc Sc
            (1 / 4) 4 (r m).clo (r m).chi (r m).k (r m).S (r m).q (r m).Hn (r m).An
            (retB b₀ H.u m) (retT K.θ H.u m) (retT K.θ H.u m / 100) (Q.t H (m + 1))
            (-(2 * Real.log H.h)) (H.u ^ (r m).Cpol) κc := by
  obtain ⟨-, u₁, hu₁, h₁⟩ := h.pow.forms
  obtain ⟨u₂, hu₂, h₂⟩ := path_ranges J κ h.size.2.1
  refine ⟨max u₁ u₂, hu₁.trans (le_max_left _ _), ?_⟩
  intro x hx θ Cb cV CL 𝒲 C4 H l kt n _ _ Ωs _ Q cs ε N0 AF hu hT hTu hcs hH K hK hQ m h1 h2 b₀ ω
    hbl hleft hend
  obtain ⟨hu, hu'⟩ := max_le_iff.1 hu
  have hu1 : 1 ≤ H.u := hu₁.trans hu
  have hu0 : 0 < H.u := by linarith
  obtain ⟨hrs, hd0, hd, hrange⟩ := h₂ H K l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 hu' hT hTu hcs le_rfl
    hH hQ
  obtain ⟨-, ht1, hX0, hX, hvol, hw⟩ := hrange m h1 h2
  obtain ⟨hnat, hall, hpatch⟩ := h₁ H K l kt n Ωs Q A₀ a ε N0 AF D 𝒞 hu hQ hrs m h1 h2 ω
  have hnd : Q.n₀ ≤ Q.nd (m + 1) ∧ Q.nd (m + 1) ≤ n := by
    have k1 : ∀ j ≤ lastLevel + 1, Q.n₀ ≤ Q.nd j := fun j => by
      induction j with
      | zero => exact fun _ => hQ.nodes.1.le
      | succ j ih => exact fun hj => (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
    have k2 : ∀ i j, j + i = lastLevel + 1 → Q.nd j ≤ n := fun i => by
      induction i with
      | zero => intro j hj; rw [show j = lastLevel + 1 by omega]; exact hQ.nodes.2.2.1.le
      | succ i ih =>
        intro j hj
        exact (hQ.nodes.2.1 j (by omega)).le.trans (ih (j + 1) (by omega))
    exact ⟨k1 _ (by omega), k2 (lastLevel - m) _ (by omega)⟩
  have hfit := h.fit m h1 h2
  obtain ⟨-, -, o3, -, -⟩ := order_room h.legs.2 hx m h1 h2
  have hxy := hx.2.1 m
  have hdm := endSt_size Q K H m ω
  have hc : K.cl m = nextLow (x m).c (x m).O (1 / 32) := by rw [hK, stageOf]
  have hst : stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) =
        Q.endSt K H m ω := by
    rw [AsmPath.endSt, nodeSt, nodePt]
  have hroot : IsPositiveRoot (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β
      (Q.endSt K H m ω).ν := by
    have k1 := end_isRoot hleft.root
    rw [hst] at k1
    rw [endSt_width, AsmPath.endOp]
    exact k1
  rw [hfit.pol]
  refine ⟨hall, hpatch, fun Δall Δc Sc κc c1 c2 c3 c4 c5 => ?_⟩
  refine
    { native := hnat hend.native _ hnd.1 hnd.2
      energy := ⟨?_, by linarith⟩
      root := hroot
      resolvent := ?_
      size_pos := by rw [hdm]; exact hu0
      width := by rw [hdm, endSt_width]; exact hw
      shift := ⟨hX0, hX⟩
      volume := hvol
      grid := ?_
      order_fst := (hQ.cells.2 (m + 1) (by omega) (by omega)).1.2.1
      order_snd := (hQ.cells.2 (m + 1) (by omega) (by omega)).1.2.2
      mass := hend.mass
      pre := ?_
      change_all := c1
      change := c2
      agree := c3
      coeff := c4
      sites := hend.sites
      success := c5 }
  · have k1 : Real.exp (-(-(2 * Real.log H.h))) = H.h ^ 2 := by
      rw [neg_neg, mul_comm, Real.exp_mul, Real.exp_log hrs.mesh.1]; norm_num
    rw [k1]; linarith
  · rw [AsmPath.endOp, AsmPath.endSt, nodeSt, stateData', stateG', nodePt]
  · have k1 := hleft.part_cmp
    rwa [hst, hc, nextLow] at k1
  · -- the bounds before the return
    have hyx : ∀ x', 0 < (Q.endSt K H m ω).y x' := hroot.2.2
    have hmass : ∀ x', 0 ≤ (Q.endSt K H m ω).mass x' := fun x' =>
      Trans.ordLegs_mass_nonneg _ _ (one_div_pos.2 hu0) _ x'
    have hk : K.k m = (y m).k := by rw [← hxy, hK, stageOf]
    have hCh : K.Chl m = (y m).Ch := by rw [← hxy, hK, stageOf]
    have hJ0 : (Q.endSt K H m ω).J 0 ≤ (y m).O.K 0 := by
      have k0 := hleft.moments 0 (by
        rw [hc, nextLow, hx.1.lists m (by omega)]; exact (lowOrders_ok _).1)
      rwa [hst, hc, nextLow, hxy] at k0
    obtain ⟨hJk, hcw⟩ := hleft.high
    rw [hst, hk, hCh] at hJk hcw
    have hgap := hleft.gap
    rw [hst, hc, nextLow] at hgap
    have hord : 4 * (r m).k ≤ (y m).k := by rw [hfit.order]; omega
    refine ⟨by rw [hfit.gap]; exact hgap, fun a₁ a₂ z => ?_, ?_, ?_⟩
    · have k1 : ∀ c z, ‖(Q.endSt K H m ω).G c z‖ + 1 / (Q.endSt K H m ω).y c ≤
          Real.exp (retT K.θ H.u m / 100 * Q.t H (m + 1)) / 2 := fun c z => by
        have k2 : Real.log (2 + (‖(Q.endSt K H m ω).G c z‖ + 1 / (Q.endSt K H m ω).y c)) ≤
            K.bl H.u Q.τ m (Q.t H (m + 1)) := by
          have k0 := hleft.cap c z
          rwa [hst] at k0
        have k3 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y c := one_div_pos.2 (hyx c)
        have k4 : (0 : ℝ) ≤ ‖(Q.endSt K H m ω).G c z‖ := norm_nonneg _
        have k5 := (Real.log_le_iff_le_exp (by linarith)).1 k2
        have k6 : Real.exp (K.bl H.u Q.τ m (Q.t H (m + 1))) * Real.exp 1 ≤
            Real.exp (retT K.θ H.u m / 100 * Q.t H (m + 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 hbl
        have k7 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have k8 := mul_le_mul_of_nonneg_left k7
          (Real.exp_pos (K.bl H.u Q.τ m (Q.t H (m + 1)))).le
        linarith
      have k2 : (Q.endSt K H m ω).ν a₁ = (Q.endSt K H m ω).G a₁ a₁ := hroot.2.1 a₁
      rw [k2]
      have k3 := k1 a₁ a₁
      have k4 := k1 a₂ z
      have k5 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y a₁ := one_div_pos.2 (hyx a₁)
      have k6 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y a₂ := one_div_pos.2 (hyx a₂)
      linarith
    · have k1 := moment_between hmass (show 2 * (4 * (r m).k) ≤ 2 * (y m).k by omega)
      rw [hfit.before.1]
      linarith [le_abs_self ((y m).O.K 0), le_abs_self (y m).Ch]
    · rw [hfit.before.2]
      refine end_cells_order hmass hord (fun I y' => afterJump_rhoSet_nonneg _ _ _) ?_
      exact continuationTheoremSteps_cellWeighted_mono hcw
        (by linarith [le_abs_self (y m).Ch]) hmass

/-- A restored part that has not failed has passed its tests at the end of the leg. -/
private theorem end_success {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (ht : Q.t H (m + 1) = Q.τ m) {S : Finset (TileIndex kt kt)}
    {ω : GridSpace (Site l) n Ωs} (h : ω ∉ Q.Fail K H m S) :
    Success (Q.endSt K H m ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S) (retT K.θ H.u m)
      (Q.t H (m + 1)) (-(2 * Real.log H.h)) := by
  have h3 : Q.passes K H m (Q.out K H ω (m - 1)) S ω := not_not.1 h
  rwa [AsmPath.passes, endSt_tests Q K H h1 h2, ← ht] at h3

/-- **The hypotheses of the return from the coefficients of all restored parts**, §42.3
[sub:restoration-3], at one path and one level: from the left limit, the data at the end of the leg,
the success of the tests, and the coefficients with one charge. -/
theorem ret_assemble {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (x : ℕ → LegPar), LegsFit up R J D y 1 x → ∀ (θ Cb cV CL : ℝ) (𝒲 : ListRule) (C4 : ℕ → ℝ)
      (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (cs ε N0 AF : ℝ), u₀ ≤ H.u →
      1 ≤ H.T → H.T ≤ H.u → 0 < cs → HostParams cs J 1 H.u H.T H.M H.d l →
      let K := stageOf w x CG θ Cb 𝒲 cV CL C4
      Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ (b₀ s₀ M κc : ℝ)
        (ω : GridSpace (Site l) n Ωs), let t := Q.t H (m + 1)
        TestExp (r m).k (retB b₀ H.u m) (retT θ H.u m) (retT θ H.u m / 100) → M ≤ H.u →
        M * Real.log (Real.exp 1 * H.u) ≤ retT θ H.u m / 100 * t →
        K.bl H.u Q.τ m t + 1 ≤ retT θ H.u m / 100 * t → 1 ≤ κc → κc / H.u ≤ s₀ →
        Q.LeftState K H m ω → Q.EndGood K H κ (r m) b₀ m ω →
        (∀ S ∈ Q.goneParts K H m ω, (S.card : ℝ) ≤ H.u ∧ ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) ∧
          ω ∉ Q.Fail K H m S ∧ Q.CoeffAt K H (r m) b₀ κc m S ω) →
        Q.RetAt K H (r m) b₀ s₀ M m ω := by
  obtain ⟨u₁, hu₁, h₁⟩ := level_hyp h
  obtain ⟨u₂, h₂⟩ := AsmPath.gone_cell κ
  refine ⟨max u₁ u₂, hu₁.trans (le_max_left _ _), ?_⟩
  intro x hx θ Cb cV CL 𝒲 C4 H l kt n _ _ Ωs _ Q cs ε N0 AF hu hT hTu hcs hH K hQ m h1 h2 b₀ s₀ M κc
    ω t hexp hM hlog hbl hκc hκs hleft hend hparts
  obtain ⟨hu, hu'⟩ := max_le_iff.1 hu
  obtain ⟨hall, hpatch, hret⟩ := h₁ x hx θ Cb cV CL 𝒲 C4 H l kt n Ωs Q cs ε N0 AF hu hT hTu hcs hH
    K rfl hQ m h1 h2 b₀ ω hbl hleft hend
  have hpK : 0 ≤ H.u ^ (r m).Cpol :=
    (Real.rpow_pos_of_pos (one_pos.trans_le (hu₁.trans hu)) _).le
  have hempty : tilePt (Q.R 1 ω) (∅ : Finset (TileIndex kt kt)) = 0 := by
    rw [tilePt, Finset.sum_empty]
  -- the parts of the cells
  choose S hS hSag using h₂ H K l kt n Ωs Q A₀ a ε N0 AF D 𝒞 hu' hQ m h1 h2 ω
  refine ⟨hexp, hM, hlog, fun I => tilePt (Q.R 1 ω) (S I), fun I => tileReg Q.Fa (S I), κc,
    Or.inl hκc, hκs, hret _ _ _ _ hall (fun I => ?_) hSag (fun I => ?_) fun I => ?_⟩
  · rcases hS I with k1 | k1
    · have k2 : tileReg Q.Fa (∅ : Finset (TileIndex kt kt)) = ∅ := by simp [tileReg]
      rw [k1, hempty, k2]
      exact patch_zero hpK hall
    · obtain ⟨k2, k3, -⟩ := hparts _ k1
      exact hpatch _ k1 k2 k3
  · rcases hS I with k1 | k1
    · rw [k1, hempty]
      exact ⟨0, 0, 0, coeff_empty hpK (by linarith) hend.sites⟩
    · exact (hparts _ k1).2.2.2
  · rcases hS I with k1 | k1
    · rw [k1]
      intro x' hx'
      obtain ⟨s, hs, -⟩ := hx'
      simp [tileReg] at hs
    · exact end_success h1 h2 (hQ.times.2.2.2 m h1 h2) (hparts _ k1).2.2.1

/-- **The global tests of all restored parts**, (42.4) [eq:L38]: if every restored part has columns
with the sources of the level and has passed its test, then `|G^b|` and `1/y^b` are at most
`2e^{5θa_st}` and `2e^{2θa_st}` at all sites, for one part at a time. The number of columns enters
through `e^{bt/8}` only. -/
theorem part_tests {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) (b₀ : ℝ) (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ ω, Q.LeftState K H m ω → Q.EndGood K H κ (r m) b₀ m ω →
        (∀ S ∈ Q.goneParts K H m ω, (S.card : ℝ) ≤ H.u ∧ ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) ∧
          ω ∉ Q.Fail K H m S ∧
          ∃ (N : ℕ) (W : Matrix (Site _) (Fin N) ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ),
            (N : ℝ) ≤ Real.exp (retB b₀ H.u m * Q.t H (m + 1) / 8) ∧
            Factors (tilePt (Q.R 1 ω) S) W Dm (H.u ^ p) ∧ ∀ x, SourceCoeff (Q.endSt K H m ω)
              (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) ((r m).k + 10) (r m).S W x) →
        ∀ S ∈ Q.goneParts K H m ω, FrozenTests (Q.endSt K H m ω) (tilePt (Q.R 1 ω) S)
          (retT K.θ H.u m) (Q.t H (m + 1))) := by
  obtain ⟨u₁, hu₁, h₁⟩ := level_hyp h
  have hfit : ∀ m, ∃ C₀ : ℝ, 1 ≤ m → m ≤ lastLevel → ∀ An b τ α : ℝ, TestExp (r m).k b τ α →
      ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
        (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
        (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
        1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
        ReturnHyp H E d cg Δall Δc Sc (1 / 4) 4 (r m).clo (r m).chi (r m).k (r m).S (r m).q
          (r m).Hn An b τ α t X (d.m ^ (r m).Cpol) κ → FrozenTests d Δall τ t := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
    · obtain ⟨C₀, -, h⟩ := frozen_tests (h.fit m hm.1 hm.2).ok.1
      exact ⟨C₀, fun _ _ An b τ α hT l _ H Δall E d cg Δc Sc t X κ g1 g2 g3 =>
        (h An b τ α hT l H Δall E d cg Δc Sc t X κ g1 g2 g3).1⟩
    · exact ⟨0, fun g1 g2 => absurd ⟨g1, g2⟩ hm⟩
  choose C₀ hC₀ using hfit
  obtain ⟨M, hM⟩ := end_levels_max lastLevel C₀
  obtain ⟨θ₀, hθ₀, hexp⟩ := end_finite_bound (P := fun m θ₀ => θ₀ ≤ 1 ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ u : ℝ, 1 ≤ u → ∀ i, TestExp (r m).k (retB b₀ u i) (retT θ u i) (retT θ u i / 100))
    lastLevel (fun m x' y' _ h1 h2 => ⟨h1.trans h2.1, fun θ g1 g2 => h2.2 θ g1 (g2.trans h1)⟩)
    fun m => level_exp (r m).k b₀ hb
  refine AfterLegs.of_rows ⟨θ₀, hθ₀, fun θ hθ hθ' => ⟨0, fun Cb hCb x hx b _ => ?_⟩⟩
  obtain ⟨Cl, hCl⟩ := end_levels_max lastLevel fun m => (x m).O.C
  obtain ⟨Cd, hCd⟩ := end_levels_max lastLevel fun m => (x m).CD
  obtain ⟨u₂, hu₂, h₂⟩ := start_row θ Cb (max 0 Cl) (max 0 Cd) M hθ hCb (le_max_left _ _)
    (le_max_left _ _)
  obtain ⟨u₃, -, h₃⟩ := path_ranges J κ h.size.2.1
  refine ⟨max u₁ (max u₂ u₃), ?_⟩
  intro 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT hTu hcs hH hQ m h1 h2 ω hleft hend hparts
    S hS
  obtain ⟨hu, hu'⟩ := max_le_iff.1 hu
  obtain ⟨hu', hu''⟩ := max_le_iff.1 hu'
  have hu1 : 1 ≤ H.u := hu₁.trans hu
  have hx1 := hx.1.2.1 m (by omega)
  obtain ⟨k1, k2⟩ := h₂ H.u Q.τ (stageOf w x CG θ Cb 𝒲 cV CL C4) m hu' hQ.times.2.2.1 rfl rfl h1 h2
    hx1.out.entry.le ((hCl m h2).trans (le_max_right _ _)) hx1.pos.1.le
    ((hCd m h2).trans (le_max_right _ _))
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hθK : K.θ = θ := by rw [hK, stageOf]
  rw [← hK] at hQ hleft hend hparts hS k1 ⊢
  have htτ : Q.t H (m + 1) = Q.τ m := hQ.times.2.2.2 m h1 h2
  have hexpm := (hexp m h2).2 θ hθ hθ' H.u hu1 m
  have hexpm' := hexpm
  rw [← hθK] at hexpm'
  have hdm := endSt_size Q K H m ω
  have ht1 : 1 ≤ Q.t H (m + 1) := ((h₃ H K l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 hu'' hT hTu hcs le_rfl
    hH hQ).2.2.2 m h1 h2).2.1
  have ht0 : 0 ≤ retT θ H.u m / 200 * Q.τ m :=
    mul_nonneg (div_nonneg hexpm.test.1.le (by norm_num)) (by linarith)
  obtain ⟨-, hpatch, hret⟩ := h₁ x hx θ Cb cV CL 𝒲 C4 H l kt n Ωs Q cs ε N0 AF hu hT hTu hcs hH
    K hK hQ m h1 h2 b₀ ω (by rw [hθK, htτ]; linarith) hleft hend
  obtain ⟨g1, g2, g3, N, W, Dm, -, g4, g5⟩ := hparts S hS
  obtain ⟨κc, g6⟩ := charge_exists (Q.endSt K H m ω)
    (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) (tilePt (Q.R 1 ω) S) W Dm
  have g7 := hpatch S hS g1 g2
  have hform : FormChange (tilePt (Q.R 1 ω) S) (H.u ^ (r m).Cpol) (-(2 * Real.log H.h)) := by
    obtain ⟨-, Z, B, q1, q2, q3, -⟩ := g7
    exact ⟨Z, B, q1, q2, q3⟩
  rw [← (h.fit m h1 h2).pol] at g4
  have g8 := hret (tilePt (Q.R 1 ω) S) (fun _ => tilePt (Q.R 1 ω) S) (fun _ => tileReg Q.Fa S) κc
    hform (fun _ => g7) (fun _ _ _ _ => rfl) (fun _ => ⟨N, W, Dm, g4, g5, g6⟩)
    fun _ => end_success h1 h2 htτ g3
  refine hC₀ m h1 h2 _ _ _ _ hexpm' l _ _ _ _ _ _ _ _ _ _ (by rwa [hdm]) ?_
    (by rw [hdm]; exact g8)
  rw [hdm, hθK, htτ]
  have k4 : 0 ≤ Real.log (Real.exp 1 * H.u) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hu1)
  have k5 := mul_le_mul_of_nonneg_right (hM m h2) k4
  linarith

/-- The powers of the path exist after `κ`. -/
theorem path_pow (κ : ℝ) (hκ : 0 < κ) : ∃ (p : ℝ) (e : ℕ), PathPow κ p e := by
  obtain ⟨p, hp⟩ := path_forms κ hκ
  obtain ⟨C, -, hC⟩ := part_list κ hκ
  exact ⟨max p (max C κ + 1), ⌈2 * max C κ + 9⌉₊, hp.mono (le_max_left _ _),
    max C κ, le_max_right _ _, hC _ (le_max_left _ _), le_max_right _ _, Nat.le_ceil _⟩

end AndersonEdge
