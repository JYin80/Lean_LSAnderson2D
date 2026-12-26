module

public import AndersonEdge.Restoration.ChargeRows
public import AndersonEdge.Restoration.EndData
public import AndersonEdge.Restoration.InnerLeg
public import AndersonEdge.Restoration.Rates

/-!
# The coefficients at an ordinary level

§§25.6, 42 [sec:restoration]: at an ordinary level the restored parts have small rank, so that their
sources start at the start of the leg and no projection is needed.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- **The sources on fixed columns at the end of a leg**, (24.6) [eq:G62] from (34.2) [eq:restr]:
for a family of column matrices that are known at the start of the leg, with the first norms at most
`u^e`. The number of the matrices is at most `e^{a₀u}`. -/
theorem fixed_sources {KV KJ CG : ℝ} {ν e m k : ℕ} {Cκ δ : ℝ} {C : ℕ → ℝ}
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

/-- The charge of one part with `N` columns is at most `2N + 1`, (25.10) [eq:G104], at a state
before a return, for coefficients with the sources of the level and tests that have passed, if
`N ≤ e^{bt/8}`. -/
theorem crude_charge {Cpol : ℝ} (hC : 0 < Cpol) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (k : ℕ) (b τ α : ℝ), 120 ≤ k → TestExp k b τ α → ∀ (l : ℕ) [NeZero l] (N : ℕ)
      (H Δ : Matrix (Site l) (Site l) ℂ) (E t : ℝ) (d : RespData l)
      (W : Matrix (Site l) (Fin N) ℝ) (D : Matrix (Fin N) (Fin N) ℝ), 1 ≤ d.m →
      C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t → RealSym H → 0 < d.β →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ ≤ Real.exp (α * t)) → FrozenTests d Δ τ t →
      Factors Δ W D (d.m ^ Cpol) → (N : ℝ) ≤ Real.exp (b * t / 8) →
      ChargeCoeff d (Real.exp (-(b * t))) Δ W D (2 * N + 1) := by
  obtain ⟨C₀, h1, h⟩ := late_charge hC
  refine ⟨C₀, h1, fun k b τ α hk hT l _ N H Δ E t d W D g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 => ?_⟩
  -- the projection is `1`, and no column is discarded
  refine h k b τ α hk hT l N N H Δ E t d W D 1 g1 g2 g3 g4 g5 g6 g7 g8 g9 Matrix.isSymm_one
    (Matrix.mul_one 1) (by rw [Matrix.rank_one, Fintype.card_fin]) (fun z => ?_) g10
  have e : toC (W * (1 - (1 : Matrix (Fin N) (Fin N) ℝ))) *ᵥ z = 0 := by
    rw [sub_self, Matrix.mul_zero]
    have : toC (0 : Matrix (Site l) (Fin N) ℝ) = 0 := by ext; simp [toC, Matrix.map]
    rw [this, Matrix.zero_mulVec]
  unfold coeffSq
  rw [e]
  simp only [star_zero, zero_dotProduct, Complex.zero_im, zero_mul, add_zero]
  positivity

/-! ### The legs of the path -/

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem ordinary_levels_min (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 < f m) :
    ∃ x, 0 < x ∧ ∀ m ≤ N, x ≤ f m := by
  obtain ⟨m, -, h⟩ := (Finset.range (N + 1)).exists_min_image f ⟨0, by simp⟩
  exact ⟨f m, hf m, fun k hk => h k (Finset.mem_range.2 (by omega))⟩

/-- Finitely many numbers have an upper bound. -/
private theorem ordinary_levels_max (N : ℕ) (f : ℕ → ℝ) : ∃ x, ∀ m ≤ N, f m ≤ x := by
  obtain ⟨x, hx⟩ := ((Finset.range (N + 1)).image f).exists_le
  exact ⟨x, fun m hm => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))⟩

/-- The rule of the lists with no list and no test is admissible. -/
private theorem ordinary_no_rule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 1, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty _),
    fun s hs => absurd hs (Set.notMem_empty _), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s ∈ (∅ : Set (ListIx l)) | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    dsimp only
    rw [e]
    exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- The sizes of a leg are monotone in the smallness and in the bound of the grid. -/
private theorem ordinary_adm_mono {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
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

/-- The empirical errors at the starts and `c_* = T/u` are below any bounds that read the constants
of the legs before the errors, §43.1 [sub:joint-1]. -/
private theorem ordinary_small_rows {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {y : ℕ → LegCore} {ε₀ c : ℝ} (hε : 0 < ε₀) (hc : 0 < c) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x _ H _ _ _ _ _ _ _ _ _ _ =>
      (∀ m ≤ lastLevel + 1, (x m).e ≤ ε₀) ∧ H.T ≤ c * H.u) := by
  refine ⟨1, one_pos, fun θ _ _ => ⟨0, fun Cb _ => ⟨ε₀, hε, fun x hx => ⟨_, ordinary_no_rule,
    fun 𝒲 _ _ cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b _ _ => ⟨1, one_pos,
      fun ε _ _ => ⟨c, hc, fun cs h1 h2 => ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ⟨1, 1, one_pos,
        fun H l kt n _ _ Ωs _ Q hu hH _ => ⟨fun m hm => ?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have h3 := hx.2.2 m hm
    have h4 := (hx.1.2.1 m hm).pos.2.2.2
    linarith
  · rw [hH.time]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)

/-- **The legs of the path with a smallness of an estimate that reads the constants of the legs
before the errors**, §34.1 [sub:response-1]: at every level with a nonempty set of outcomes there is
a leg of the path with its sizes, clock and states, whose estimates fail with probability at most
`e^{−DT}`. -/
private theorem ordinary_path_legs {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (AF1 : ℝ)
    (N1 : ℝ → ℝ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H _ _ l _ n _ _ Ωs _ Q =>
      1 ≤ H.u ∧ 1 ≤ H.T ∧ H.T ≤ c * H.u ∧ pVol l ≤ (11 + 2 * J) * H.T ∧ ∃ AF, AF1 ≤ AF ∧
        ∀ m ≤ lastLevel, (Q.Reach K H m).Nonempty →
          ∃ L : Leg l n Ωs, EndData_Leg Q K H m (x m) ε (N1 AF) AF D L) := by
  have hJ := h.size.2.1
  have hD : 0 < D := by linarith [h.legs.1, h.size.1]
  refine ((ordinary_small_rows hε hc).and (legs_on_path A₀ J κ 𝒞 w a D up R CG hJ hD h.size.2.2.1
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

/-- The guards of the leg from its conclusions, for Lemma 25 [lem:rank]. -/
private theorem ordinary_guards {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ}
    {y : LegPar} {ε N AF D CV CJ : ℝ} {L : Leg l n Ωs} (h : EndData_Leg Q K H m y ε N AF D L)
    (hCV : GuardConst CV) (hy : y.Ok CJ D) (hlow : y.c.low = lowOrders (returnsLeft m))
    {ω : GridSpace (Site l) n Ωs}
    (hg : ∀ j ≤ L.nT, RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j) : ∀ j ≤ L.nT,
      RankGuard y.c y.S (guardV CV y.O) (guardJ m y.O) (y.O.C + 1) (60 + 2 * returnsLeft m) L ω j :=
  fun j hj => hCV.2 l n Ωs y.c y.O y.S y.Ch y.CD y.eM ε N AF D L ω j m h.adm hj hy.out hy.gap hlow
    hy.pos.1.le h.dev (hg j hj)

/-! ### The sources of a family on a leg of the path -/

/-- An exponent `cu` with `(A + 1)T ≤ cu`, `T ≥ 1`, is half of the unit `e^{−AT}`. -/
private theorem ordinary_half_unit {A T v : ℝ} (hT : 1 ≤ T) (hv : (A + 1) * T ≤ v) :
    Real.exp (-v) ≤ Real.exp (-(A * T)) / 2 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-v) ≤ Real.exp (-(A * T) + -1) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-(A * T)) * Real.exp (-1) := Real.exp_add _ _
    _ ≤ _ := by nlinarith [Real.exp_pos (-(A * T))]

/-- The rate of the regularizer is positive and at most `1/200`. -/
private theorem ordinary_reg {b₀ : ℝ} (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    0 < retB b₀ u m ∧ retB b₀ u m ≤ 1 / 200 := by
  obtain ⟨θ, h1, -, h2⟩ := level_exp 120 b₀ hb
  exact (h2 θ h1 le_rfl u hu m).reg

/-- The time of the start of a level in the form of `start_kap_row`. -/
private theorem ordinary_start_time {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m ≤ lastLevel) :
    Q.t H m ≤ if m = 1 then insertTime H.u + 1 else Q.τ (m - 1) := by
  split_ifs with h
  · rw [h]; exact hQ.times.2.1.2
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact (hQ.times.2.2.2 j (by omega) (by omega)).le

/-- **The sources of a family of columns at the end of a leg of the path**, (24.6) [eq:G62]: for
columns that are known at the start, with first norms at most `u^e`, all of them have the sources of
the level except with probability `e^{−(A₀+8)T}`. The estimates of the leg cost `e^{−DT}` with
`D ≥ A₀ + 9`. -/
private theorem ordinary_path_sources {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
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
    obtain ⟨a₀, cs, ε, g1, g2, g3, g⟩ := fixed_sources hret (y m).S _ (hstop m hm.2)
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
  obtain ⟨a₁, ha₁, ha₁'⟩ := ordinary_levels_min lastLevel a₀ ha₀
  obtain ⟨c₁, hc₁, hc₁'⟩ := ordinary_levels_min lastLevel cs hcs
  obtain ⟨ε₁, hε₁, hε₁'⟩ := ordinary_levels_min lastLevel ε hε
  obtain ⟨AF1, hAF1⟩ := ordinary_levels_max lastLevel AF0
  choose N1 hN1 using fun AF => ordinary_levels_max lastLevel fun m => N m AF
  refine ⟨a₁, ha₁, (ordinary_path_legs h hε₁ (c := c₁ / (A₀ + 9)) (by positivity) AF1 N1).imp
    fun x hx b _ => ?_⟩
  choose u₄ hu₄ h₄ using fun m => start_kap_row (Cκ m) e
  obtain ⟨u₅, h₅⟩ := ordinary_levels_max lastLevel u₄
  refine ⟨u₅, ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs' l kt n _ _ Ωs _ Q ε' N0 AF' hu hT hTu hcs' hH hQ
    ⟨hu1, -, hTc, hpv, AF, hAF, hL⟩ b₀ hb m h1 h2 card dim W hcard hdim hW
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hKG : K.CG = CG := by rw [hK, stageOf]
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
    rw [← hxy]; exact ordinary_adm_mono hl.adm (hε₁' m h2) (hN1 AF m h2)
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
    have hgd := ordinary_guards hl h.guard (hx.1.2.1 m (by omega)) (hx.1.lists m (by omega)) hg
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
      (ordinary_start_time hQ h1 h2) (ordinary_reg hb hu1 m).2
    rw [hl.rest.clock.2, hl.finish.2.2, hQ.times.2.2.2 m h1 h2]
    have h8 : 0 ≤ srcKap (Real.exp (Cκ m * (1 + Q.t H m))) (Q.t H m + -(2 * Real.log H.h))
        (Q.τ m + -(2 * Real.log H.h)) := by unfold srcKap; positivity
    have h9 := le_mul_of_one_le_left h8 (one_le_pow₀ (n := e) hu1)
    linarith [Real.exp_pos (-(retB b₀ H.u m * Q.τ m))]
  · have q1 : Real.exp (-(D * H.T)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      ordinary_half_unit hT (by nlinarith [h.legs.1])
    have q3 : Real.exp (-(cs m * L.uSize)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      ordinary_half_unit hT (by rw [hl.size.1]; linarith)
    calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) +
          ENNReal.ofReal (Real.exp (-(cs m * L.uSize))) * 1 :=
          add_le_add le_rfl (mul_le_mul' le_rfl prob_le_one)
      _ = ENNReal.ofReal (Real.exp (-(D * H.T)) + Real.exp (-(cs m * L.uSize))) := by
          rw [mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The state before a return, the exponents and the columns -/

/-- The field on the domain of the root is a positive root for the operator with the potential. -/
private theorem ordinary_isRoot {l : ℕ} [NeZero l] {H₀ : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H₀ E γ) :
    IsPositiveRoot (respHam' H₀ p.1) E (remVar γ p.2) (stateData' H₀ E γ p).ν := by
  have hc : ∃ ν q, IsGappedRoot (respHam' H₀ p.1) E (remVar γ p.2) q ν := h
  simp only [stateData']
  unfold rootField'
  rw [dite_eq_left h]
  obtain ⟨q, hq⟩ := hc.choose_spec
  exact hq.1

/-- The state at the end of a leg of the path, §34.1 [sub:response-1]: its size is `u`, its field is
the positive root of the operator of the leg, its resolvent is the inverse of the pencil there, and
the logarithm of its entries is bounded as in the left limit. -/
private theorem ordinary_endSt {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ}
    {ω : GridSpace (Site l) n Ωs} (hu : 0 < H.u) (h : Q.LeftState K H m ω) :
    (Q.endSt K H m ω).m = H.u ∧ 0 < (Q.endSt K H m ω).β ∧
      IsPositiveRoot (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β (Q.endSt K H m ω).ν ∧
      (Q.endSt K H m ω).G = (fieldPencil (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β
        (Q.endSt K H m ω).ν)⁻¹ ∧
      ∀ x z, Real.log (2 + (‖(Q.endSt K H m ω).G x z‖ + 1 / (Q.endSt K H m ω).y x)) ≤
        K.bl H.u Q.τ m (Q.t H (m + 1)) := by
  have hst : stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) =
        Q.endSt K H m ω := by
    rw [AsmPath.endSt, nodeSt, nodePt]
  have hm : (Q.endSt K H m ω).m = H.u := by
    rw [AsmPath.endSt, nodeSt, stateData', one_div_one_div]
  have hw : (Q.endSt K H m ω).β = remVar (1 / H.u) (gridTime Q.g (Q.nd (m + 1))) := by
    rw [AsmPath.endSt, nodeSt, stateData', nodePt]
  have hroot : IsPositiveRoot (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β
      (Q.endSt K H m ω).ν := by
    have k1 := ordinary_isRoot h.root
    rw [hst] at k1
    rw [hw, AsmPath.endOp]
    exact k1
  refine ⟨hm, ?_, hroot, ?_, fun x z => ?_⟩
  · rw [hw, remVar]
    positivity
  · rw [AsmPath.endOp, AsmPath.endSt, nodeSt, stateData', stateG', nodePt]
  · have k := h.cap x z
    rwa [hst] at k

/-- The exponents of the tests and the logarithms before a return at all levels, (34.1) [eq:L15]:
`θ` is chosen for all levels at once. -/
private theorem ordinary_level_rows {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) (b₀ : ℝ) (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200)
    (M : ℝ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      1 ≤ H.u ∧ ∀ m, 1 ≤ m → m ≤ lastLevel → 0 ≤ Q.t H (m + 1) ∧
        TestExp (r m).k (retB b₀ H.u m) (retT K.θ H.u m) (retT K.θ H.u m / 100) ∧
        M * Real.log (Real.exp 1 * H.u) ≤ retT K.θ H.u m / 100 * Q.t H (m + 1) ∧
        K.bl H.u Q.τ m (Q.t H (m + 1)) ≤ retT K.θ H.u m / 100 * Q.t H (m + 1)) := by
  refine AfterLegs.of_rows ?_
  choose θ₁ hθ₁ _hθ₁' hexp₁ using fun m => level_exp (r m).k b₀ hb
  obtain ⟨θ₀, hθ₀, hmin⟩ := ordinary_levels_min lastLevel θ₁ hθ₁
  refine ⟨θ₀, hθ₀, fun θ hθ hθ' => ⟨0, fun Cb hCb x hx b _ => ?_⟩⟩
  obtain ⟨Cl, hCl⟩ := ordinary_levels_max lastLevel fun m => (x m).O.C
  obtain ⟨Cd, hCd⟩ := ordinary_levels_max lastLevel fun m => (x m).CD
  obtain ⟨u₁, hu₁, h₁⟩ := start_row θ Cb (max 0 Cl) (max 0 Cd) M hθ hCb
    (le_max_left _ _) (le_max_left _ _)
  obtain ⟨u₆, _, h₆⟩ := path_ranges J κ h.size.2.1
  refine ⟨max u₁ u₆, ?_⟩
  intro 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT1 hTu hcs hH hQ
  simp only [max_le_iff] at hu
  refine ⟨hu₁.trans hu.1, fun m h1 h2 => ?_⟩
  have ht := ((h₆ H _ l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 hu.2 hT1 hTu hcs le_rfl hH hQ).2.2.2 m
    h1 h2).2.1
  obtain ⟨k1, k2⟩ := h₁ H.u Q.τ (stageOf w x CG θ Cb 𝒲 cV CL C4) m hu.1 hQ.times.2.2.1
    (by rw [stageOf]) (by rw [stageOf]) h1 h2 ((hx.1.2.1 m (by omega)).out.entry.le)
    ((hCl m h2).trans (le_max_right _ _)) ((hx.1.2.1 m (by omega)).pos.1.le)
    ((hCd m h2).trans (le_max_right _ _))
  rw [← hQ.times.2.2.2 m h1 h2] at k1 k2
  have hexpm : TestExp (r m).k (retB b₀ H.u m) (retT θ H.u m) (retT θ H.u m / 100) :=
    hexp₁ m θ hθ (hθ'.trans (hmin m h2)) H.u (hu₁.trans hu.1) m
  have hhalf : retT θ H.u m / 200 * Q.t H (m + 1) ≤ retT θ H.u m / 100 * Q.t H (m + 1) := by
    have := hexpm.test.1
    nlinarith [mul_nonneg this.le (by linarith : 0 ≤ Q.t H (m + 1))]
  have hθK : (stageOf w x CG θ Cb 𝒲 cV CL C4).θ = θ := by rw [stageOf]
  rw [hθK]
  exact ⟨by linarith, hexpm, k2.trans hhalf, by linarith⟩

/-- A factorization (42.1) [eq:L35] with a larger constant. -/
private theorem ordinary_factors_mono {l N : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ}
    {W : Matrix (Site l) (Fin N) ℝ} {s : Matrix (Fin N) (Fin N) ℝ} {K K' : ℝ} (hK : 0 ≤ K)
    (hKK : K ≤ K') (h : Factors Δ W s K) : Factors Δ W s K' :=
  ⟨h.symm, h.eq, fun v => (h.coeff_le v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hK hKK 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), h.cols_le.trans hKK⟩

/-- A family of functions chosen by a measurable index with finitely many values. -/
private theorem ordinary_meas_select {Ω ι β : Type} [Finite ι] {mβ : MeasurableSpace β}
    (mp : MeasurableSpace Ω) {f : ι → Ω → β} {c : Ω → ι} (hf : ∀ i, Measurable[mp] (f i))
    (hc : ∀ i, MeasurableSet[mp] {ω | c ω = i}) : Measurable[mp] fun ω => f (c ω) ω := by
  intro s hs
  have e : (fun ω => f (c ω) ω) ⁻¹' s = ⋃ i, {ω | c ω = i} ∩ f i ⁻¹' s := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iUnion fun i => (hc i).inter (hf i hs)

/-! ### The coefficients at the ordinary levels -/

/-- **The coefficients at the ordinary levels on the path**: outside an event of probability
`e^{−(A₀+8)T}` every restored part has coefficients with the sources of the level and the charge
`2 ordDim u + 1`, (31.5) [eq:R5]. -/
theorem ord_coeff {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ} {R : LegRule}
    {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) (b₀ : ℝ) (hb : 0 < b₀ ∧ b₀ ≤ 1 / 200) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      ∀ m, 1 ≤ m → m ≤ numOrd → gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
        Q.EndGood K H κ (r m) b₀ m ω ∧ ¬ ∀ S ∈ Q.goneParts K H m ω,
          Q.CoeffAt K H (r m) b₀ (2 * ordDim H.u + 1) m S ω}) ≤
        ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  have hp : 0 < p := h.pow.forms.1
  obtain ⟨C, hκC, ⟨u₁, _, h₁⟩, hCp, hCe⟩ := h.pow.parts
  have hC0 : 0 < C := h.size.2.2.2.trans_le hκC
  obtain ⟨a₀, ha₀, hsrc⟩ := ordinary_path_sources h
  obtain ⟨C₀, _, hch⟩ := crude_charge hp
  refine ((((ordinary_small_rows one_pos (c := a₀ / 12) (by positivity)).and hsrc).and
    (part_tests h b₀ hb)).and (ordinary_level_rows h b₀ hb (max C₀ 1))).imp fun x _ b _ => ?_
  obtain ⟨u₂, _, h₂⟩ := ord_parts κ (min a₀ 1) (lt_min ha₀ one_pos)
  refine ⟨max u₁ u₂, ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs' l kt n _ _ Ωs _ Q ε' N0 AF' hu - - - - hQ
    ⟨⟨⟨⟨-, hTc⟩, hsrc⟩, htests⟩, hu1, hrows⟩ m h1 h2
  simp only [max_le_iff] at hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hQ hsrc htests hrows ⊢
  have h2' : m ≤ lastLevel := by
    unfold lastLevel; omega
  have hu0 : 0 < H.u := by linarith
  obtain ⟨hdim, hparts⟩ := h₂ H K l kt n Ωs Q A₀ a ε' N0 AF' D 𝒞 hu.2 hQ
  have hnd : ∀ j, 1 ≤ j → j ≤ lastLevel → Q.nd 1 ≤ Q.nd j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih => exact fun hj' => (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  -- the columns of every set of tiles
  choose W s hWm hW using fun S : Finset (TileIndex kt kt) => h₁ H l kt n Ωs Q hu.1 hQ.resid
    (hQ.nodes.2.1 0 (by omega)).le hQ.charge.2.1 S (ordDim H.u)
  obtain ⟨σ⟩ : Nonempty (Fin (Fintype.card (TileIndex kt kt)) ≃ TileIndex kt kt) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨part, hpart⟩ : ∃ part : GridSpace (Site l) n Ωs → TileIndex kt kt →
      Finset (TileIndex kt kt), ∀ ω x, part ω x =
        partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) m) (Q.out K H ω (m - 1)) x :=
    ⟨_, fun _ _ => rfl⟩
  -- the columns of the current parts, one member for every tile, have the sources
  have hS := hsrc b₀ hb m h1 h2' (Fintype.card (TileIndex kt kt)) (fun _ => ordDim H.u)
    (fun v ω => W (part ω (σ v)) ω)
    (by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
      refine hQ.tiles.2.2.2.1.trans (Real.exp_le_exp.2 ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)] at hTc
      linarith)
    (fun _ => by
      have := mul_le_mul_of_nonneg_right (min_le_left a₀ 1) hu0.le
      linarith)
    (fun v => ordinary_meas_select (gridPast (Q.nd m)) (c := fun ω => part ω (σ v))
      (fun S => (hWm S).1.mono (gridPast_mono (hnd m h1 h2')) le_rfl) fun S => by
        simp only [hpart]; exact AsmPath.part_past hQ hu0 h1 h2' m (σ v) S)
  refine (measure_mono ?_).trans hS
  rintro ω ⟨hω, hleft, hend, hbad⟩
  refine ⟨hω, ?_⟩
  by_contra hno
  obtain ⟨ht0, hexp, hlog, hbl⟩ := hrows m h1 h2'
  -- the factorization of every restored part
  have hfac : ∀ S ∈ Q.goneParts K H m ω, Factors (tilePt (Q.R 1 ω) S) (W S ω) (diagonal (s S ω))
      (H.u ^ C) := fun S hS => by
    obtain ⟨g1, g2, g3, g4⟩ := hparts m h1 h2 ω S hS
    exact (hW S ω).2 g3 g4 ⟨𝒞, Or.inl ⟨g1, g2⟩⟩
  have hsrcS : ∀ S ∈ Q.goneParts K H m ω, ∀ x', SourceCoeff (Q.endSt K H m ω)
      (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1)))) ((r m).k + 10) (r m).S (W S ω) x' := by
    intro S hS x'
    by_contra hc
    have hS1 := (Finset.mem_filter.1 hS).1
    simp only [partsIn, Finset.mem_image] at hS1
    obtain ⟨z, -, hz⟩ := hS1
    have hz' : part ω (σ (σ.symm z)) = S := by rw [Equiv.apply_symm_apply, hpart]; exact hz
    refine hno ⟨σ.symm z, ?_, x', ?_⟩
    · rw [hz']
      refine (hfac S hS).cols_le.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    · rw [hz']; exact hc
  have hpow : H.u ^ C ≤ H.u ^ p := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hfac' := fun S hS => ordinary_factors_mono (by positivity) hpow (hfac S hS)
  -- the number of the columns
  have hNt : (ordDim H.u : ℝ) ≤ Real.exp (retB b₀ H.u m * Q.t H (m + 1) / 8) := by
    have g1 : (ordDim H.u : ℝ) ≤ H.u := by
      have := mul_le_mul_of_nonneg_right (min_le_right a₀ 1) hu0.le
      have hN : (0 : ℝ) ≤ ordDim H.u := Nat.cast_nonneg _
      linarith
    refine g1.trans ((Real.log_le_iff_le_exp hu0).1 ?_)
    have g2 : Real.log H.u ≤ Real.log (Real.exp 1 * H.u) :=
      Real.log_le_log hu0 (le_mul_of_one_le_left hu0.le (Real.one_le_exp zero_le_one))
    have g3 : 0 ≤ Real.log (Real.exp 1 * H.u) := (Real.log_nonneg hu1).trans g2
    have g4 := le_mul_of_one_le_left g3 (le_max_right C₀ 1)
    have g5 : retT K.θ H.u m ≤ retB b₀ H.u m / 200 := hexp.test.2.trans (min_le_left _ _)
    have g6 := mul_le_mul_of_nonneg_right g5 ht0
    have g7 := mul_nonneg hexp.reg.1.le ht0
    nlinarith
  -- the global tests
  have hft := htests m h1 h2' ω hleft.state hend fun S hS => by
    obtain ⟨_, _, g3, g4⟩ := hparts m h1 h2 ω S hS
    exact ⟨g3, g4, (((Q.gone_parts K H hQ h1 h2' ω).2.2 S hS).2.1 h2).2, _, W S ω, _, hNt,
      hfac' S hS, hsrcS S hS⟩
  refine hbad fun S hS => ⟨_, W S ω, diagonal (s S ω), ?_⟩
  have hfit := h.fit m h1 h2'
  obtain ⟨hdm, hβ, hroot, hres, hcap⟩ := ordinary_endSt hu0 hleft.state
  rw [hfit.pol]
  refine ⟨hfac' S hS, hsrcS S hS, ?_⟩
  refine hch (r m).k _ _ _ hfit.ok.1.order hexp l (ordDim H.u) (Q.endOp K H m ω)
    (tilePt (Q.R 1 ω) S) (4 - H.d) (Q.t H (m + 1)) (Q.endSt K H m ω) (W S ω) _
    (by rw [hdm]; exact hu1) ?_ (Q.op_real K H hQ m ω).2 hβ hroot hres
    (fun x' z => ?_) (hft S hS) (by rw [hdm]; exact hfac' S hS) hNt
  · rw [hdm]
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) ?_) hlog
    exact Real.log_nonneg (by nlinarith [Real.one_le_exp zero_le_one])
  · have h4 := (hcap x' z).trans hbl
    have h5 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y x' := one_div_pos.2 (hroot.2.2 x')
    have h6 := (Real.log_le_iff_le_exp (by
      have := norm_nonneg ((Q.endSt K H m ω).G x' z)
      linarith)).1 h4
    linarith

end AndersonEdge
