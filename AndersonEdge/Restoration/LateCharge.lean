module

public import AndersonEdge.Restoration.ChargeRows
public import AndersonEdge.Restoration.EndData
public import AndersonEdge.Restoration.LateForm

/-!
# The coefficients of a late component on the path

§42.2 [sub:restoration-2]: the coefficients of every part that is restored at a late round, with the
charge `2m₀d₁ + 1`, on the event that every tested part has passed.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The charge of a component at the late round `s`, §42.2 [sub:restoration-2]: `2m₀d₁ + 1` with the
maximal number `m₀` of previous parts for the forest constant `C`. -/
def lateCharge (C u : ℝ) (s : ℕ) : ℝ := 2 * (partMax C u s * keepDim u s) + 1

/-! ### States, constants and legs of the path -/

/-- The field on the domain of the root is a positive root for the operator with the potential. -/
private theorem lateCharge_isRoot {l : ℕ} [NeZero l] {H₀ : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H₀ E γ) :
    IsPositiveRoot (respHam' H₀ p.1) E (remVar γ p.2) (stateData' H₀ E γ p).ν := by
  rw [stateData']
  have hc : ∃ ν q, IsGappedRoot (respHam' H₀ p.1) E (remVar γ p.2) q ν := h
  unfold rootField'
  rw [dite_eq_left h]
  obtain ⟨q, hq⟩ := hc.choose_spec
  exact hq.1

/-- The resolvent of a state in its own field. -/
private theorem lateCharge_resolvent {l : ℕ} [NeZero l] (H₀ : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H₀ E γ p).G =
      (fieldPencil (respHam' H₀ p.1) E (remVar γ p.2) (stateData' H₀ E γ p).ν)⁻¹ := by
  rw [stateData', stateG']

/-- The size of the state at the end of a leg is `u`. -/
private theorem lateCharge_endSt_size {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : (Q.endSt K H m ω).m = H.u := by
  rw [AsmPath.endSt, nodeSt, stateData', one_div_one_div]

/-- The width of the state at the end of a leg. -/
private theorem lateCharge_endSt_width {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    (Q.endSt K H m ω).β = remVar (1 / H.u) (gridTime Q.g (Q.nd (m + 1))) := by
  rw [AsmPath.endSt, nodeSt, stateData', nodePt]

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem lateCharge_levels_min (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 < f m) :
    ∃ x, 0 < x ∧ ∀ m ≤ N, x ≤ f m := by
  obtain ⟨j, -, hj⟩ := (Finset.range (N + 1)).exists_min_image f ⟨0, by simp⟩
  exact ⟨f j, hf j, fun m hm => hj m (Finset.mem_range.2 (by omega))⟩

/-- Finitely many numbers have an upper bound. -/
private theorem lateCharge_levels_max (N : ℕ) (f : ℕ → ℝ) : ∃ x, ∀ m ≤ N, f m ≤ x := by
  obtain ⟨x, hx⟩ := ((Finset.range (N + 1)).image f).exists_le
  exact ⟨x, fun m hm => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))⟩

/-- An exponent `cu` with `(A + 1)T ≤ cu`, `T ≥ 1`, is half of the unit `e^{−AT}`. -/
private theorem lateCharge_half_unit {A T v : ℝ} (hT : 1 ≤ T) (hv : (A + 1) * T ≤ v) :
    Real.exp (-v) ≤ Real.exp (-(A * T)) / 2 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-v) ≤ Real.exp (-(A * T) + -1) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-(A * T)) * Real.exp (-1) := Real.exp_add _ _
    _ ≤ _ := by nlinarith [Real.exp_pos (-(A * T))]

/-- The rule of the lists with no list and no test is admissible. -/
private theorem lateCharge_no_rule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 1, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty _),
    fun s hs => absurd hs (Set.notMem_empty _), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s ∈ (∅ : Set (ListIx l)) | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    dsimp only
    rw [e]
    exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- The sizes of a leg are monotone in the smallness and in the bound of the grid. -/
private theorem lateCharge_adm_mono {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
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
of the legs before the errors. -/
private theorem lateCharge_small_rows {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} {ε₀ c : ℝ} (hε : 0 < ε₀) (hc : 0 < c) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x _ H _ _ _ _ _ _ _ _ _ _ =>
      (∀ m ≤ lastLevel + 1, (x m).e ≤ ε₀) ∧ H.T ≤ c * H.u) := by
  refine ⟨1, one_pos, fun θ _ _ => ⟨0, fun Cb _ => ⟨ε₀, hε, fun x hx => ⟨_, lateCharge_no_rule,
    fun 𝒲 _ _ cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b _ _ => ⟨1, one_pos,
      fun ε _ _ => ⟨c, hc, fun cs h1 h2 => ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ⟨1, 1, one_pos,
        fun H l kt n _ _ Ωs _ Q hu hH _ => ⟨fun m hm => ?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have h3 := hx.2.2 m hm
    have h4 := (hx.1.2.1 m hm).pos.2.2.2
    linarith
  · rw [hH.time]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)

/-- The legs of the path, with sizes for a smallness that reads the constants of the legs before
the errors, §34.1 [sub:response-1], from `legs_on_path` and `leg_bound_on_path`. -/
private theorem lateCharge_path_legs {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (AF1 : ℝ)
    (N1 : ℝ → ℝ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H _ _ l _ n _ _ Ωs _ Q =>
      1 ≤ H.u ∧ 1 ≤ H.T ∧ H.T ≤ c * H.u ∧ pVol l ≤ (11 + 2 * J) * H.T ∧ ∃ AF, AF1 ≤ AF ∧
        ∀ m ≤ lastLevel, (Q.Reach K H m).Nonempty →
          ∃ L : Leg l n Ωs, EndData_Leg Q K H m (x m) ε (N1 AF) AF D L) := by
  have hJ := h.size.2.1
  have hD : 0 < D := by linarith [h.legs.1, h.size.1]
  refine ((lateCharge_small_rows hε hc).and (legs_on_path A₀ J κ 𝒞 w a D up R CG hJ hD h.size.2.2.1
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
private theorem lateCharge_guards {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ}
    {y : LegPar} {ε N AF D CV CJ : ℝ} {L : Leg l n Ωs} (h : EndData_Leg Q K H m y ε N AF D L)
    (hCV : GuardConst CV) (hy : y.Ok CJ D) (hlow : y.c.low = lowOrders (returnsLeft m))
    {ω : GridSpace (Site l) n Ωs}
    (hg : ∀ j ≤ L.nT, RespGood y.c y.O y.S (1 / 8) y.Ch y.CD y.eM L ω j) : ∀ j ≤ L.nT,
      RankGuard y.c y.S (guardV CV y.O) (guardJ m y.O) (y.O.C + 1) (60 + 2 * returnsLeft m) L ω j :=
  fun j hj => hCV.2 l n Ωs y.c y.O y.S y.Ch y.CD y.eM ε N AF D L ω j m h.adm hj hy.out hy.gap hlow
    hy.pos.1.le h.dev (hg j hj)

/-! ### The rows of the late levels -/

/-- The late level `m = H + s`: the times of its start and of its end are the scales `t_{s−1}`
and `t_s`, rounded up by at most one unit. -/
private theorem lateCharge_window {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ}
    (h1 : numOrd < m) (h2 : m ≤ lastLevel) :
    Q.t H m = Q.τ (m - 1) ∧
    (lateScale H.u (m - numOrd - 1) ≤ Q.t H m ∧ Q.t H m ≤ lateScale H.u (m - numOrd - 1) + 1) ∧
      lateScale H.u (m - numOrd) ≤ Q.t H (m + 1) ∧
      Q.t H (m + 1) ≤ lateScale H.u (m - numOrd) + 1 := by
  have hs : ∀ j, numOrd ≤ j → levelScale H.u j = lateScale H.u (j - numOrd) := by
    intro j hj
    unfold levelScale
    split_ifs with h
    · have : j = numOrd := le_antisymm h hj
      subst this
      simp [lateScale]
    · rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have g1 := hQ.times.2.2.2 j (by unfold numOrd at h1; omega) (by omega)
  have g2 := hQ.times.2.2.2 (j + 1) (by omega) h2
  have g3 := hQ.times.2.2.1 j
  have g4 := hQ.times.2.2.1 (j + 1)
  rw [hs _ (by omega)] at g3 g4
  rw [g1, g2, Nat.add_sub_cancel, show j + 1 - numOrd - 1 = j - numOrd by omega]
  exact ⟨rfl, g3, g4⟩

/-- The factor two for a time rounded up. -/
private theorem lateCharge_round_row {c t τ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 < t)
    (h : τ ≤ t + 1) :
    1 + c * τ ≤ 2 * (1 + c * t) := by
  nlinarith [mul_le_mul_of_nonneg_left h hc.le, mul_pos hc ht]

/-- The ratios of (34.5) [eq:L18] at every late level on the path, from `late_ratios`. -/
private theorem lateCharge_ratio_rows {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} {δ a₀ ε₁ : ℝ} (hδ : 0 < δ ∧ δ ≤ 1) (ha : 0 < a₀) (hε : 0 < ε₁) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ _ _ _ _ _ _ _ Q =>
      ∀ m, numOrd < m → m ≤ lastLevel → ∀ v : ℝ, δ * Q.t H (m + 1) ≤ v →
        v ≤ δ * lateScale H.u (m - numOrd) + 1 →
        RankRatios ε₁ a₀ (lateSlope H.u (m - numOrd)) (Q.t H m) v H.u (K.b H.u Q.τ m)) := by
  refine AfterLegs.of_rows ⟨1, one_pos, fun θ hθ hθ' => ⟨0, fun Cb hCb x _ b _ => ?_⟩⟩
  obtain ⟨u₀, h₀⟩ := late_ratios (Cb := 2 * Cb) ⟨hθ, hθ'⟩ hδ (by linarith) ha hε
  refine ⟨max u₀ 1, ?_⟩
  intro 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT1 hTu hcs hH hQ m h1 h2 v hv hv'
  simp only [max_le_iff] at hu
  have hu0 : 0 < H.u := by linarith [hu.2]
  obtain ⟨g0, g1, g2, -⟩ := lateCharge_window hQ h1 h2
  have hpos : ∀ s, 0 < lateScale H.u s := fun s => by
    unfold lateScale ordScale scaleD; positivity
  have hsl : ∀ s, 0 < lateSlope H.u s := fun s => by unfold lateSlope scaleD; positivity
  refine h₀ H.u hu.1 (m - numOrd) (by omega) (by unfold lastLevel at h2; omega) _ v _ g1.1 g1.2
    ((mul_le_mul_of_nonneg_left g2 hδ.1.le).trans hv) hv' ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by unfold numOrd at h1; omega)
  change Cb * (1 + θ * levelSlope H.u (j + 1) * Q.τ (j + 1)) ≤ _
  rw [g0, show j + 2 - 1 = j + 1 by omega] at g1
  obtain ⟨s, hs⟩ : ∃ s, s = j + 2 - numOrd - 1 := ⟨_, rfl⟩
  rw [← hs] at g1 ⊢
  rw [mul_comm 2 Cb, mul_assoc Cb]
  refine mul_le_mul_of_nonneg_left ?_ hCb
  unfold lateDepth levelSlope
  split_ifs with h3 h4 h4
  · rw [h4] at g1
    refine (lateCharge_round_row (by linarith) (by linarith) (hpos 0) g1.2).trans ?_
    have := mul_le_of_le_one_left (hpos 0).le hθ'
    rw [mul_one]
    linarith
  · omega
  · omega
  · have h5 : j + 1 - numOrd = s := by omega
    rw [h5]
    have h6 : lateSlope H.u s ≤ 1 := by
      unfold lateSlope scaleD
      exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hu.2 (by norm_num))
        (neg_nonpos.2 (by positivity))
    exact lateCharge_round_row (mul_pos hθ (hsl s))
      ((mul_le_of_le_one_left (hsl s).le hθ').trans h6) (hpos s) g1.2

/-- Every time `v` of a leg has a node of the leg in `[v, v + 1/2]`. -/
private theorem lateCharge_node_window {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs} {c : LegLow} {ε N0 AF D : ℝ}
    (hL : L.Adm c ε N0 AF D) (hAF : 0 ≤ AF) (hu : 2 ≤ L.uSize) {v : ℝ} (h0 : L.t 0 ≤ v)
    (h1 : v ≤ L.t L.nT) : ∃ js ≤ L.nT, v ≤ L.t js ∧ L.t js ≤ v + 1 / 2 := by
  classical
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := hL.grid
  have hNg : 2 ≤ L.Ng := hu.trans (g3.trans g5)
  have hmesh : L.g.mesh ≤ 1 / 2 := by
    refine g6.trans ?_
    calc L.Ng ^ (-(2 * AF + 36)) ≤ L.Ng ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = L.Ng⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos hNg
  have hex : ∃ j, v ≤ L.t j := ⟨_, h1⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h1, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h
    have h2 : L.t j < v := not_le.1 (Nat.find_min hex (by omega))
    have hk : L.k₀ + j < n := by
      have := hL.nodes; have := Nat.find_min' hex h1; omega
    have h3 : gridTime L.g (L.k₀ + j + 1) - gridTime L.g (L.k₀ + j) ≤ L.g.mesh := by
      have h4 := le_ciSup (f := fun k : Fin n => L.g.time k.succ - L.g.time k.castSucc)
        (Set.finite_range _).bddAbove ⟨L.k₀ + j, hk⟩
      have e1 : gridTime L.g (L.k₀ + j + 1) = L.g.time (Fin.succ ⟨L.k₀ + j, hk⟩) :=
        congrArg L.g.time (Fin.ext (min_eq_left (by omega)))
      have e2 : gridTime L.g (L.k₀ + j) = L.g.time (Fin.castSucc ⟨L.k₀ + j, hk⟩) :=
        congrArg L.g.time (Fin.ext (min_eq_left (by omega)))
      rw [e1, e2]
      exact h4
    rw [hj]
    rw [Run.t] at h2 ⊢
    rw [← Nat.add_assoc]
    linarith

/-- The zero matrix satisfies the bounds of any change of the operator. -/
private theorem lateCharge_formChange_zero {l : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ}
    {K X : ℝ} (h : FormChange Δ K X) : FormChange (0 : Matrix (Site l) (Site l) ℂ) K X := by
  obtain ⟨Z, -, -, hZ, -⟩ := h
  refine ⟨fun _ => 0, 0, by simp, fun f => ?_, ⟨⟨Matrix.isHermitian_zero, by simp⟩,
    fun x => ?_, fun _ _ _ => rfl⟩⟩
  · simp only [zero_mul, Finset.sum_const_zero, abs_zero]
    exact (abs_nonneg _).trans (hZ f)
  · simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity

/-- The sources of a late component with larger constants. -/
private theorem lateCharge_cols_mono {l N : ℕ} [NeZero l] {d : RespData l} {ϖ ϖ' : ℝ} {k : ℕ}
    {S S' : ℕ → ℝ} {q q' : ℕ} {W : Matrix (Site l) (Fin N) ℝ} (hϖ : ϖ = ϖ')
    (hS : ∀ j, 0 ≤ S j ∧ S j ≤ S' j) (hq : q = q') (h : LateCols d ϖ k S q W) :
    LateCols d ϖ' k S' q' W := by
  subst hϖ hq
  exact ⟨fun x => source_mono le_rfl hS (h.1 x), h.2⟩

/-- Finitely many statements after the legs hold at once. -/
private theorem lateCharge_afterLegs_finite {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {y : ℕ → LegCore}
    {S : ℕ → ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ}
      [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)],
      AsmPath l kt n Ωs → Prop}
    (h : ∀ m, AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b η _ _ _ _ _ _ _ Q =>
      S m x K H b η Q)) (N : ℕ) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b η _ _ _ _ _ _ _ Q =>
      ∀ m ≤ N, S m x K H b η Q) := by
  induction N with
  | zero =>
    refine (h 0).imp fun x _ b _ => ⟨0, ?_⟩
    intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ _ _ h1 m hm
    rw [Nat.le_zero.1 hm]; exact h1
  | succ N ih =>
    refine (ih.and (h (N + 1))).imp fun x _ b _ => ⟨0, ?_⟩
    intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ _ _ h1 m hm
    rcases Nat.lt_or_ge m (N + 1) with h5 | h5
    · exact h1.1 m (by omega)
    · rw [le_antisymm hm h5]; exact h1.2

/-- The estimate of `late_cols` for the leg from the stage `m`, with all constants chosen. -/
def LateCharge_Level (CV CG D : ℝ) (e₁ : ℕ) (k' : ℕ) (y : LegCore) (r : RetConst) (m : ℕ)
    (b₀ δ a₀ ε₁ cs ε v₀ AF0 : ℝ) (N0 : ℝ → ℝ) : Prop :=
  ∃ C : ℕ → ℝ, (∀ j, 0 ≤ 5 * C j ∧ 5 * C j ≤ r.S j) ∧ ∀ AF : ℝ, AF0 ≤ AF →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
      (r X a s t : ℝ) (m₀ N : ℕ)
      (W : Fin m₀ → GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
      LateRun y.c y.S ε (N0 AF) AF D ε₁ a₀ δ r X a s t L js → v₀ ≤ a * t → 1 ≤ m₀ →
      (∀ α, Measurable[gridPast L.k₀] (W α)) → (m₀ : ℝ) ≤ L.uSize ^ e₁ →
      (m₀ * ⌊a * L.uSize⌋₊ + 1 : ℝ) ≤ a₀ * L.uSize →
    gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧ KernelStart (L.dat ω js) CG s X ∧
        (∀ α, RankStart CG e₁ r X L (W α ω) ω) ∧
        (∀ j ≤ L.nT, RankGuard y.c y.S (guardV CV y.O) (guardJ m y.O) (y.O.C + 1)
          (60 + 2 * returnsLeft m) L ω j) ∧
        ¬ LateCols (L.dat ω L.nT) (Real.exp (-(b₀ * (a * t)))) (k' + 10) (fun j => 5 * C j)
          (m₀ * (⌊a * L.uSize⌋₊ - 1)) (flatCols fun α => W α ω)}) ≤
      ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A

/-- `late_cols` at every level with the constants of the path, from `RetainedTail.mono` and
`order_room`: one bound of `b₀` for all levels. -/
private theorem lateCharge_levels {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) (e₁ : ℕ) (he : 2 * e₁ + 1 ≤ e) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ → ∀ m,
      ∃ (δ a₀ ε₁ cs ε v₀ AF0 : ℝ) (N0 : ℝ → ℝ), (0 < δ ∧ δ ≤ 1 / 8) ∧ 0 < a₀ ∧ 0 < ε₁ ∧ 0 < cs ∧
        0 < ε ∧ (1 ≤ m → m ≤ lastLevel → LateCharge_Level CV CG D e₁ (y (m + 1)).k (y m) (r m) m b₀
          δ a₀ ε₁ cs ε v₀ AF0 N0) := by
  have hD : 0 < D := by linarith [h.legs.1, h.size.1]
  obtain ⟨x₀, hx₀⟩ := h.cores 1 one_pos
  have key : ∀ m, ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ →
      ∃ (δ a₀ ε₁ cs ε v₀ AF0 : ℝ) (N0 : ℝ → ℝ), (0 < δ ∧ δ ≤ 1 / 8) ∧ 0 < a₀ ∧ 0 < ε₁ ∧ 0 < cs ∧
        0 < ε ∧ (1 ≤ m → m ≤ lastLevel → LateCharge_Level CV CG D e₁ (y (m + 1)).k (y m) (r m) m b₀
          δ a₀ ε₁ cs ε v₀ AF0 N0) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ lastLevel
    swap
    · exact ⟨1, one_pos, fun _ _ _ => ⟨1 / 8, 1, 1, 1, 1, 0, 0, fun _ => 0,
        ⟨by norm_num, le_rfl⟩, one_pos, one_pos, one_pos, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩⟩
    have hf := h.fit m hm.1 hm.2
    obtain ⟨-, Cκ₁, Cκ₂, C₁, C₂, -, hret, hC⟩ := hf.src
    have hν : 62 + 2 * returnsLeft (m + 1) = 60 + 2 * returnsLeft m := by
      rw [returnsLeft_step hm.1 hm.2]; ring
    rw [hν] at hret
    obtain ⟨g1, g2, g3, g4, g5⟩ := order_room h.legs.2 hx₀ m hm.1 hm.2
    have hO := (hx₀.1.2.1 m (by omega)).out
    rw [show (x₀ m).O = (y m).O by rw [← hx₀.2.1 m]] at hO
    obtain ⟨b₁, hb₁, hl⟩ := late_cols (le_max_left _ _) (by omega) (fun j => (hC j).1)
      (hret.mono he) g3 (y m).S _ g5 g4 rfl ((y m).O.C + 1) (by linarith [h.kernel.1])
      (by linarith [hO.entry])
    refine ⟨b₁, hb₁, fun b₀ hb₀ hb₀' => ?_⟩
    obtain ⟨δ, a₀, ε₁, cs, ε, v₀, q1, q2, q3, q4, q5, hl⟩ := hl b₀ hb₀ hb₀'
    obtain ⟨AF0, hl⟩ := hl (y m).c rfl D hD
    choose! N0 hN using hl
    exact ⟨δ, a₀, ε₁, cs, ε, v₀, AF0, N0, q1, q2, q3, q4, q5, fun _ _ => ⟨C₂,
      fun j => ⟨by linarith [(hC j).1], (hC j).2.2⟩, hN⟩⟩
  choose b₁ hb₁ hl using key
  obtain ⟨b, hb, hb'⟩ := lateCharge_levels_min lastLevel b₁ hb₁
  refine ⟨b, hb, fun b₀ h1 h2 m => ?_⟩
  by_cases hm : m ≤ lastLevel
  · exact hl m b₀ h1 (h2.trans (hb' m hm))
  · exact ⟨1 / 8, 1, 1, 1, 1, 0, 0, fun _ => 0,
      ⟨by norm_num, le_rfl⟩, one_pos, one_pos, one_pos, one_pos, fun _ h2 => absurd h2 hm⟩

/-- (34.4) [eq:L17] at an inner node of a leg of the path, from `path_forms` and `kernel_const`: at
the elapsed time `v` of the path the entries are at most `e^{18(1+v)}`. -/
private theorem lateCharge_kernel_inner {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst}
    {up : ℕ → ℕ} {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar)
    (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀' a' ε' N0' AF' D' : ℝ) (𝒞' : SiteFam)
    (yl : LegPar) (m : ℕ) (ε N AF D : ℝ) (L : Leg l n Ωs) (js : ℕ) (v ε₁ : ℝ)
    (ω : GridSpace (Site l) n Ωs), u₀ ≤ H.u → yl.CD ^ 2 ≤ H.u → 0 ≤ yl.CD → 0 ≤ yl.O.C →
    yl.O.C * ε₁ ≤ 1 → Q.Ok K H A₀' κ 𝒞' a' ε' N0' AF' D' → RestartScale l H.u H.h (4 - H.d) →
    1 ≤ m → m ≤ lastLevel → EndData_Leg Q K H m yl ε N AF D L → js ≤ L.nT →
    L.t js = v + -(2 * Real.log H.h) → 0 ≤ Q.t H m → Q.t H m ≤ v → 60 * Real.log H.u ≤ v →
    1 + L.bi ≤ ε₁ * v → RespGood yl.c yl.O yl.S (1 / 8) yl.Ch yl.CD yl.eM L ω js →
    ω ∈ natEvent Q.g (1 / H.u) H.h (max 3 κ) H.u Q.n₀ →
    KernelStart (L.dat ω js) CG v (-(2 * Real.log H.h)) := by
  obtain ⟨hp0, u₁, hu₁, hpf⟩ := h.pow.forms
  refine ⟨max u₁ 2, hu₁.trans (le_max_left _ _), ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀' a' ε' N0' AF' D' 𝒞' yl m ε N AF D L js v ε₁ ω hu hCD hCD0 hC hCε
    hQ hrs h1 h2 hl hjs ht ht0 hrv hv60 hb hg hnat
  simp only [max_le_iff] at hu
  have hu0 : 0 < H.u := by linarith [hu.2]
  have hnd : ∀ j ≤ lastLevel, Q.n₀ ≤ Q.nd j := fun j => by
    induction j with
    | zero => exact fun _ => hQ.nodes.1.le
    | succ j ih => exact fun hj' => (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  have hn := hl.adm.nodes
  rw [hl.leg.nodes.2.1] at hn
  have hform := (hpf H K l kt n Ωs Q A₀' a' ε' N0' AF' D' 𝒞' hu.1 hQ hrs m h1 h2 ω).1 hnat
    (Q.nd m + js) ((hnd m h2).trans (Nat.le_add_right _ _)) (by omega)
  have hst := hl.state ω js hjs hg.good.alive
  have htm : (nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).2 = v - 2 * Real.log H.h := by
    have h3 : L.t js = gridTime Q.g (Q.nd m + js) := by
      rw [Run.t, hl.leg.nodes.1, hl.leg.nodes.2.1]
    rw [nodePt]
    rw [← h3, ht]; ring
  have hpt : nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω =
      ((nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).1, v - 2 * Real.log H.h) := Prod.ext rfl htm
  have hns : nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + js) ω =
      stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
        ((nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).1, v - 2 * Real.log H.h) := by
    rw [nodeSt, ← hpt]
  have hdom : ((nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).1, v - 2 * Real.log H.h) ∈
      rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) := by
    have h3 := hg.good.root
    have hz : L.z₀ ω = nativeX L.g L.γ Q.n₀ L.k₀ ω := by
      rw [hl.leg.state, hl.leg.nodes.1, hl.leg.nodes.2.1, hl.leg.data.1, nodePt]
    have h4 := nativeX_state L (n₀ := Q.n₀) (j := js) (by have := hl.adm.nodes; omega) hz
      hg.good.alive
    have h5 : L.pt ω js = nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω := by
      rw [Leg.pt, h4, Run.t, hl.leg.nodes.1, hl.leg.nodes.2.1, hl.leg.data.1, nodePt]
    rwa [h5, hpt, hl.leg.data.1, hl.leg.data.2.1, hl.leg.data.2.2] at h3
  have hker := h.kernel.2 l H.u H.h (4 - H.d) v (Q.op K H m ω) _ 0
    (nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).1 hu.2 hrs hv60 (by abel) hform
    (lateCharge_formChange_zero hform) hdom
  rw [← hns] at hker
  rw [hst]
  refine hker fun x => ?_
  -- the entries at the node
  have hent := hg.entry x x
  rw [hst] at hent
  have hroot := lateCharge_isRoot hdom
  have hG := lateCharge_resolvent (Q.op K H m ω) (4 - H.d) (1 / H.u)
    ((nodePt Q.g H.u Q.n₀ (Q.nd m + js) ω).1, v - 2 * Real.log H.h)
  rw [← hns] at hroot hG
  have hνG : (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + js) ω).ν x =
      (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + js) ω).G x x := by
    rw [hG]; exact hroot.2.1 x
  have hy : 0 < (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + js) ω).y x :=
    hroot.2.2 x
  rw [hνG]
  have h5 := one_div_pos.2 hy
  have h6 := (Real.log_le_iff_le_exp (by positivity)).1 hent
  refine (by linarith : _ ≤ _).trans (h6.trans (Real.exp_le_exp.2 ?_))
  -- the exponents
  have hel : L.el js ≤ v ∧ 0 ≤ L.el js := by
    have h7 : L.el js = L.t js - L.t 0 := by rw [Leg.el]
    have h8 : L.t 0 ≤ L.t js := L.g.strictMono.monotone
      (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left (Nat.zero_le _) _)))
    rw [h7]
    refine ⟨?_, by linarith⟩
    rw [hl.rest.clock.2, ht]; linarith
  have hv0 : 0 ≤ v := ht0.trans hrv
  have e1 : yl.O.C * (1 + L.bi) ≤ v := by
    calc yl.O.C * (1 + L.bi) ≤ yl.O.C * (ε₁ * v) := mul_le_mul_of_nonneg_left hb hC
      _ = (yl.O.C * ε₁) * v := by ring
      _ ≤ v := mul_le_of_le_one_left hv0 hCε
  have hsq : ∀ x : ℝ, 0 ≤ x → √(1 + x) ≤ 1 + x := fun x hx => by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have e2 : yl.CD * √((1 + L.el js) * L.p / L.uSize) ≤ 1 + v := by
    rw [mul_div_assoc, Real.sqrt_mul (by linarith [hel.2])]
    have h9 := hsq _ hel.2
    have h10 := hl.dev
    have h11 : 0 ≤ yl.CD * √(L.p / L.uSize) := by positivity
    calc _ = √(1 + L.el js) * (yl.CD * √(L.p / L.uSize)) := by ring
      _ ≤ (1 + L.el js) * (1 / 200) := mul_le_mul h9 h10 h11 (by linarith [hel.2])
      _ ≤ _ := by linarith [hel.1, hel.2]
  have e3 : yl.CD * ((1 + L.el js) / √L.uSize) ≤ 1 + v := by
    rw [hl.size.1]
    have h9 : yl.CD ≤ √H.u := Real.le_sqrt_of_sq_le hCD
    have h10 : 0 < √H.u := Real.sqrt_pos.2 hu0
    rw [mul_div_assoc', div_le_iff₀ h10]
    calc _ ≤ √H.u * (1 + v) := mul_le_mul h9 (by linarith [hel.1]) (by linarith [hel.2]) h10.le
      _ = _ := mul_comm _ _
  rw [mul_add]
  linarith

/-- The scaled diameter of a part of a late component, from `part_diam`: the third row of
`RankStart`. -/
private theorem lateCharge_part_row {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 4 ≤ H.u)
    (hh : 0 < H.h) {C : ℝ} (hC : 0 ≤ C) (hκC : κ ≤ C) {e₁ : ℕ} (he : C + 2 ≤ e₁) {k : ℕ}
    (hτ : 0 ≤ Q.τ k) {ω : GridSpace (Site l) n Ωs} {A S : Finset (TileIndex kt kt)}
    (hS : S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) k) A)
    (hcard : (S.card : ℝ) ≤ H.u)
    {b b' : TileIndex kt kt} (hb : b ∈ S) (hb' : b' ∈ S) {x z : Site l} (hx : x ∈ Q.Fa b)
    (hz : z ∈ Q.Fa b') : Real.exp (-(-(2 * Real.log H.h)) / 2) * torusDist x z ≤
      H.u ^ e₁ * Real.exp (12 * Q.τ k) := by
  have h1 := (part_diam hQ.tiles.2.1 (Q.B ω) (n := k) hτ hS).1 b hb b' hb'
  have h2 := (hQ.tiles.2.2.2.2 b b' x hx z hz).2
  have h3 : Real.exp (-(-(2 * Real.log H.h)) / 2) = H.h := by
    rw [show -(-(2 * Real.log H.h)) / 2 = Real.log H.h by ring, Real.exp_log hh]
  rw [h3]
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have p1 : H.u ^ κ ≤ H.u ^ C := Real.rpow_le_rpow_of_exponent_le hu1 hκC
  have p2 : 1 ≤ H.u ^ C := Real.one_le_rpow hu1 hC
  have p3 : H.u ^ C * H.u ^ 2 ≤ H.u ^ e₁ := by
    rw [← Real.rpow_natCast H.u 2, ← Real.rpow_natCast H.u e₁, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by exact_mod_cast he)
  have q1 : Real.exp (11 * Q.τ k) ≤ Real.exp (12 * Q.τ k) := Real.exp_le_exp.2 (by linarith)
  have q2 : 1 ≤ Real.exp (12 * Q.τ k) := Real.one_le_exp (by linarith)
  have p4 : 0 ≤ H.u ^ κ := (Real.rpow_pos_of_pos hu0 _).le
  obtain ⟨X, hX⟩ : ∃ X, X = H.u ^ C := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.exp (12 * Q.τ k) := ⟨_, rfl⟩
  rw [← hX] at p1 p2 p3
  rw [← hY] at q1 q2 ⊢
  have r1 : Q.ds b b' ≤ H.u * (Y + X) := h1.trans (mul_le_mul hcard (add_le_add q1 p1)
    (by positivity) hu0.le)
  have r2 : Y ≤ X * Y := le_mul_of_one_le_left (by linarith) p2
  have r3 : X ≤ X * Y := le_mul_of_one_le_right (by linarith) q2
  have r4 : 0 ≤ X * Y := by nlinarith
  calc H.h * torusDist x z ≤ H.u * (Y + X) + 2 * X := by linarith
    _ ≤ H.u * (2 * (X * Y)) + 2 * (X * Y) := by
        have := mul_le_mul_of_nonneg_left (add_le_add r2 r3) hu0.le
        linarith
    _ = (2 * H.u + 2) * (X * Y) := by ring
    _ ≤ H.u ^ 2 * (X * Y) := mul_le_mul_of_nonneg_right (by nlinarith) r4
    _ = X * H.u ^ 2 * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p3 (by linarith)

/-- A constant against the logarithms of the number of columns. -/
private theorem lateCharge_count_row {M C s t : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    M ≤ (M + C + 2) * (1 + s + t) := by
  nlinarith [mul_nonneg hM hs, mul_nonneg hM ht, mul_nonneg hC hs, mul_nonneg hC ht]

/-- The logarithm of the number `m₀N₁` of columns against `1 + H₀ + log u`. -/
private theorem lateCharge_size_row {M C s t : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    t + (1 + C * (s + t)) ≤ (M + C + 2) * (1 + s + t) := by
  nlinarith [mul_nonneg hM hs, mul_nonneg hM ht, mul_nonneg hC hs, mul_nonneg hC ht]

/-- The rounded number of columns of one part. -/
private theorem lateCharge_ceil_exp {x : ℝ} (hx : 0 ≤ x) :
    (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (1 + x) := by
  rw [Real.exp_add]
  have k2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have k3 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have k4 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith

/-- A factorization with a larger constant. -/
private theorem lateCharge_factors_mono {l N : ℕ} [NeZero l] {Δ : Matrix (Site l) (Site l) ℂ}
    {W : Matrix (Site l) (Fin N) ℝ} {s : Matrix (Fin N) (Fin N) ℝ} {K K' : ℝ} (hK : 0 ≤ K)
    (hKK : K ≤ K') (h : Factors Δ W s K) : Factors Δ W s K' :=
  ⟨h.symm, h.eq, fun v => (h.coeff_le v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hK hKK 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), h.cols_le.trans hKK⟩

/-! ### The late levels on the path -/

/-- **(42.3) [eq:L37] on the path**: at every late level, inside the event of the selected sites and
of the forest, every restored part has columns with the factorization (42.1) [eq:L35], at most
`e^{b₀a_st_s/8}` in number, and with the sources at the end of the leg, except with probability
`e^{−(A₀+8)T}`. No test is used here. -/
theorem late_cols_path {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ b₁ : ℝ, 0 < b₁ ∧ b₁ ≤ 1 / 200 ∧
    ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ → AfterLegs A₀ J κ 𝒞 w a D up R CG y
      (@fun _ K H b _ _ _ _ _ _ _ _ Q => ∀ St, Q.Centers K H A₀ κ 𝒞 St → ∀ 𝒩, Q.NatEvents H A₀ 𝒩 →
        ∀ m, numOrd < m → m ≤ lastLevel → gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
          Q.EndGood K H κ (r m) b₀ m ω ∧ ¬ ∀ S ∈ Q.goneParts K H m ω,
            ∃ (N : ℕ) (W : Matrix (Site _) (Fin N) ℝ) (Dm : Matrix (Fin N) (Fin N) ℝ),
              (N : ℝ) ≤ Real.exp (retB b₀ H.u m * Q.t H (m + 1) / 8) ∧
              Factors (tilePt (Q.R 1 ω) S) W Dm (H.u ^ p) ∧
              LateCols (Q.endSt K H m ω) (Real.exp (-(retB b₀ H.u m * Q.t H (m + 1))))
                ((r m).k + 10) (r m).S (partMax (forestRate A₀ / min a b) H.u (m - numOrd) *
                  (keepDim H.u (m - numOrd) - 1)) W} ∩ St ∩ (⋂ r, 𝒩 r) ∩
            Q.Forest K H 𝒩 a b (forestRate A₀)) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  obtain ⟨hA, hJ, ha, hκ⟩ := h.size
  obtain ⟨C, hκC, hlist, hCp, hCe⟩ := h.pow.parts
  have hC0 : 0 < C := hκ.trans_le hκC
  obtain ⟨e₁, he₁, he₁'⟩ : ∃ e₁ : ℕ, C + 2 ≤ e₁ ∧ 2 * e₁ + 1 ≤ e := by
    refine ⟨⌈C⌉₊ + 2, by push_cast; linarith [Nat.le_ceil C], ?_⟩
    have h1 := Nat.ceil_lt_add_one hC0.le
    have h2 : (2 * ((⌈C⌉₊ + 2 : ℕ) : ℝ) + 1 : ℝ) ≤ e := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨b₂, hb₂, hlev⟩ := lateCharge_levels h e₁ he₁'
  refine ⟨min b₂ (1 / 200), lt_min hb₂ (by norm_num), min_le_right _ _, fun b₀ hb₀ hb₀' => ?_⟩
  choose δ a₀ ε₁ cs ε v₀ AF0 N0 hδ ha₀ hε₁ hcs hε hlev using
    hlev b₀ hb₀ (hb₀'.trans (min_le_left _ _))
  have hb200 : b₀ ≤ 1 / 200 := hb₀'.trans (min_le_right _ _)
  obtain ⟨a₁, ha₁, ha₁'⟩ := lateCharge_levels_min lastLevel a₀ ha₀
  obtain ⟨c₁, hc₁, hc₁'⟩ := lateCharge_levels_min lastLevel cs hcs
  obtain ⟨ε', hε', hε''⟩ := lateCharge_levels_min lastLevel ε hε
  obtain ⟨AF1, hAF1⟩ := lateCharge_levels_max lastLevel AF0
  obtain ⟨v₁, hv₁⟩ := lateCharge_levels_max lastLevel v₀
  choose N1 hN1 using fun AF => lateCharge_levels_max lastLevel fun m => N0 m AF
  obtain ⟨x₀, hx₀⟩ := h.cores 1 one_pos
  have hO : ∀ m ≤ lastLevel, (y m).O.Holds := fun m hm => by
    rw [← hx₀.2.1 m]; exact (hx₀.1.2.1 m (by omega)).out
  have hstop : ∀ m ≤ lastLevel, (y m).S.Ok (y m).c.low := fun m hm => by
    rw [← hx₀.2.1 m]; exact (hx₀.1.2.1 m (by omega)).stop.2.2.1
  have hratio := lateCharge_afterLegs_finite (A₀ := A₀) (J := J) (κ := κ) (a := a) (D := D)
    (CG := CG) (𝒞 := 𝒞) (w := w) (up := up) (R := R) (y := y)
    (fun j => lateCharge_ratio_rows (δ := δ j) (a₀ := min (a₀ j) 1)
      (ε₁ := min (ε₁ j) (min 1 (1 / (|(y j).O.C| + 1))))
    ⟨(hδ j).1, (hδ j).2.trans (by norm_num)⟩ (lt_min (ha₀ j) one_pos)
    (lt_min (hε₁ j) (lt_min one_pos (by positivity)))) lastLevel
  refine ((lateCharge_path_legs h hε' (c := c₁ / (A₀ + 21)) (by positivity) (max AF1 0) N1).and
    hratio).imp fun x hx b hb => ?_
  obtain ⟨u₂, hu₂, h₂⟩ := late_parts (κ := κ) (𝒞 := 𝒞) A₀ ha hb hA
  have hF : 0 < forestRate A₀ / min a b :=
    div_pos (by unfold forestRate; linarith) (lt_min ha hb)
  obtain ⟨u₃, hu₃, h₃⟩ := late_charge_row (forestRate A₀ / min a b) (min a₁ 1) hF
    (lt_min ha₁ one_pos)
  obtain ⟨u₄, hu₄, h₄⟩ := columns_row (max v₁ 0 + C + 2) (b₀ / 8) (by positivity)
  obtain ⟨u₅, hu₅, h₅⟩ := parts_select hκ hlist
  obtain ⟨u₆, hu₆, h₆⟩ := path_ranges J κ hJ
  obtain ⟨u₇, hu₇, h₇⟩ := lateCharge_kernel_inner h
  obtain ⟨u₈, h₈⟩ := lateCharge_levels_max lastLevel fun m => (x m).CD ^ 2
  refine ⟨max (max (max u₂ u₃) (max u₄ u₅)) (max (max u₆ u₇) (max u₈ 4)), ?_⟩
  rintro θ Cb 𝒲 cV CL C4 H η cs' l kt n _ _ Ωs _ Q εg N0g AF' hu hT hTu hcs' hH hQ
    ⟨⟨hu1, -, hTc, hpv, AF, hAF, hL⟩, hrows⟩ St hSt 𝒩 h𝒩 m h1 h2
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨g2, g3⟩, g4, g5⟩, ⟨g6, g7⟩, g8, g9⟩ := hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hKG : K.CG = CG := by rw [hK, stageOf]
  rw [← hK] at hL hQ hSt hrows ⊢
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by unfold numOrd at h1; omega
  have hs1 : 1 ≤ m - numOrd := by omega
  have hs2 : m - numOrd ≤ numLate := by unfold lastLevel at h2; omega
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp only [Set.empty_inter, measure_empty]; exact zero_le
  obtain ⟨L, hl⟩ := hL m h2 h0
  have hu0 : 0 < H.u := by linarith
  have hxy := hx.2.1 m
  have hfit := h.fit m hm1 h2
  obtain ⟨hrs, -, -, hrange⟩ := h₆ H K l kt n Ωs Q cs' 1 A₀ a εg N0g AF' D 𝒞 g6 hT hTu hcs' le_rfl
    hH hQ
  obtain ⟨-, ht1, hX0, -⟩ := hrange m hm1 h2
  -- the parameters of the level
  obtain ⟨T, hTdef⟩ : ∃ T, T = Q.t H (m + 1) := ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = lateSlope H.u (m - numOrd) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = partMax (forestRate A₀ / min a b) H.u (m - numOrd) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈Real.exp (C * (sizeCut H.u + Real.log H.u))⌉₊ := ⟨_, rfl⟩
  obtain ⟨q1, q2, q3⟩ := h₃ H.u g3 (m - numOrd) hs1 hs2
  have q4 := h₄ H.u Q.τ m g4 hQ.times.2.2.1 h1 h2
  rw [← hQ.times.2.2.2 m hm1 h2, ← hTdef, ← hsl] at q4
  rw [← hm₀] at q1 q2
  have hsl0 : 0 < sl := by rw [hsl]; unfold lateSlope scaleD; positivity
  have hretB : retB b₀ H.u m = b₀ * sl := by
    unfold retB; rw [ite_eq_right (by omega), hsl]
  have hkeep : keepDim H.u (m - numOrd) = ⌊sl * L.uSize⌋₊ := by rw [hl.size.1, hsl, keepDim]
  have hq2 : (1 : ℝ) ≤ m₀ := by exact_mod_cast q2
  have hq3 : (1 : ℝ) ≤ keepDim H.u (m - numOrd) := by exact_mod_cast q3
  have hm₀u : (m₀ : ℝ) + 1 ≤ H.u := by
    have k1 := mul_le_mul_of_nonneg_right (min_le_right a₁ 1) hu0.le
    have k2 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ m₀) hq3
    linarith
  have hlog : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have hcut : 0 ≤ sizeCut H.u := by unfold sizeCut; positivity
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith
  have hslT : 0 ≤ sl * T := mul_nonneg hsl0.le hT0
  -- the columns of the parts
  obtain ⟨Sα, W, sα, hWm, hW⟩ := h₅ H K l kt n Ωs Q A₀ a εg N0g AF' D 𝒞 g5 hQ m hm2 h2 m₀ N
  -- the node of the projection
  obtain ⟨-, -, w2, w3⟩ := lateCharge_window hQ h1 h2
  rw [← hTdef] at w2 w3
  have hδ8 := (hδ m).2
  have hδ0 := (hδ m).1
  have hrow : ∀ v, δ m * T ≤ v → v ≤ δ m * T + 1 / 2 → RankRatios
      (min (ε₁ m) (min 1 (1 / (|(y m).O.C| + 1)))) (min (a₀ m) 1) sl (Q.t H m) v H.u
        (K.b H.u Q.τ m) := fun v k1 k2 => by
    rw [hsl]
    refine hrows m h2 m h1 h2 v (by rw [← hTdef]; exact k1) (k2.trans ?_)
    have := mul_le_mul_of_nonneg_left w3 hδ0.le
    linarith
  have hv0 := hrow (δ m * T) le_rfl (by linarith)
  have ht0 : 0 ≤ Q.t H m := le_trans (by positivity) hv0.late
  have hδT : 0 ≤ δ m * T := mul_nonneg hδ0.le hT0
  have hstart : Q.t H m ≤ δ m * T := hv0.start.trans
    (mul_le_of_le_one_left hδT ((min_le_right _ _).trans (min_le_left _ _)))
  have hend1 : L.t L.nT = T + -(2 * Real.log H.h) := by rw [hl.finish.2.2, ← hTdef]
  obtain ⟨js, hjs, j1, j2⟩ := lateCharge_node_window hl.adm ((le_max_right _ _).trans hAF)
    (by rw [hl.size.1]; linarith) (v := δ m * T + -(2 * Real.log H.h))
    (by rw [hl.rest.clock.2]; linarith)
    (by rw [hend1]; have := mul_le_mul_of_nonneg_right hδ8 hT0; linarith)
  obtain ⟨v, hv⟩ : ∃ v, v = L.t js - -(2 * Real.log H.h) := ⟨_, rfl⟩
  have hv' : L.t js = v + -(2 * Real.log H.h) := by rw [hv]; ring
  have hv1 : δ m * T ≤ v := by linarith
  have hv2 : v ≤ δ m * T + 1 / 2 := by linarith
  have hrat := hrow v hv1 hv2
  have hbi : L.bi = K.b H.u Q.τ m := hl.leg.scales.1
  have hsl1 : sl ≤ 1 := hrat.slope.2.trans (min_le_right _ _)
  have hv00 : 0 ≤ v := hδT.trans hv1
  have hrun : LateRun (y m).c (y m).S (ε m) (N0 m AF) AF D (ε₁ m) (a₀ m) (δ m) (Q.t H m)
      (-(2 * Real.log H.h)) sl v T L js :=
    { adm := by rw [← hxy]; exact lateCharge_adm_mono hl.adm (hε'' m h2) (hN1 AF m h2)
      low := hstop m h2
      gp_eq := by rw [← hxy]; exact hl.gp
      volume := hl.rest.volume
      start := hl.rest.clock
      node := ⟨hjs, hv'⟩
      finish := hend1
      ratios := by
        rw [hl.size.1, hbi]
        exact ⟨⟨hsl0, hrat.slope.2.trans (min_le_left _ _)⟩,
          hrat.small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (mul_nonneg hsl0.le hv00)),
          hrat.start.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv00), hrat.late,
          (one_div_le_one_div_of_le (lt_min (hε₁ m) (lt_min one_pos (by positivity)))
            (min_le_left _ _)).trans hrat.rate⟩
      time := ⟨hv1, by linarith⟩ }
  obtain ⟨Cs, hCs, hest⟩ := hlev m hm1 h2
  -- the premises on the numbers
  have hvT : v₀ m ≤ sl * T := by
    have k1 : max v₁ 0 ≤ (max v₁ 0 + C + 2) * (1 + sizeCut H.u + Real.log H.u) :=
      lateCharge_count_row (le_max_right _ _) hC0.le hcut hlog
    have k2 : b₀ / 8 * (sl * T) ≤ sl * T := mul_le_of_le_one_left hslT (by linarith)
    exact (hv₁ m h2).trans ((le_max_left _ _).trans (k1.trans (q4.trans k2)))
  have hm₀e : (m₀ : ℝ) ≤ L.uSize ^ e₁ := by
    rw [hl.size.1]
    have : e₁ ≠ 0 := by rintro rfl; norm_num at he₁; linarith
    exact (by linarith : (m₀ : ℝ) ≤ H.u).trans (le_self_pow₀ hu1 this)
  have hdim : (m₀ * ⌊sl * L.uSize⌋₊ + 1 : ℝ) ≤ a₀ m * L.uSize := by
    rw [← hkeep, hl.size.1]
    have k1 := mul_le_mul_of_nonneg_right ((min_le_left a₁ 1).trans (ha₁' m h2)) hu0.le
    have k2 : 0 ≤ (m₀ : ℝ) * keepDim H.u (m - numOrd) := by positivity
    linarith
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
    Anderson2D.Assign.run_grid_prob Q.P
  have hall := fun z => hest AF (((hAF1 m h2).trans (le_max_left _ _)).trans hAF) l n Ωs Q.P L js
    (Q.t H m) (-(2 * Real.log H.h)) sl v T m₀ N (W z) hrun hvT q2
    (by rw [hl.leg.nodes.2.1]; exact fun α => (hWm z α).1) hm₀e hdim
  refine (measure_mono (t := _ ∪ ⋃ z, _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hl.law ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun z _ => hall z))).trans ?_))
  · rintro ω ⟨⟨⟨⟨hω, hleft, hend, hbad⟩, hωSt⟩, hω𝒩⟩, hωF⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
    obtain ⟨n1, n2⟩ := hno
    have hg : ∀ j ≤ L.nT, RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L
        ω j :=
      fun j hj => not_not.1 fun hc => n1 ⟨hω, j, hj, hc⟩
    have hgd := lateCharge_guards hl h.guard (hx.1.2.1 m (by omega)) (hx.1.lists m (by omega)) hg
    have hendst : L.dat ω L.nT = Q.endSt K H m ω := by
      rw [hl.state ω _ le_rfl (hg _ le_rfl).good.alive, ← hl.leg.nodes.2.1, hl.finish.1,
        AsmPath.endSt]
    have hk := (hω m le_rfl).start.kernel
    rw [← hl.first ω, hKG] at hk
    have hOx : (x m).O = (y m).O := by rw [← hxy]
    have hC1 : 0 ≤ (x m).O.C := by rw [hOx]; linarith [(hO m h2).entry]
    have hkj : KernelStart (L.dat ω js) CG v (-(2 * Real.log H.h)) := by
      refine h₇ H K l kt n Ωs Q A₀ a εg N0g AF' D 𝒞 (x m) m ε' (N1 AF) AF D L js v
        (min (ε₁ m) (min 1 (1 / (|(y m).O.C| + 1)))) ω g7 ((h₈ m h2).trans g8)
        (hx.1.2.1 m (by omega)).pos.1.le hC1 ?_ hQ hrs hm1 h2 hl hjs hv' ht0 (hstart.trans hv1)
        (hrat.late.trans (hstart.trans hv1)) ?_ (hg js hjs) hend.native
      · rw [hOx] at hC1 ⊢
        rw [abs_of_nonneg hC1]
        calc _ ≤ (y m).O.C * (1 / ((y m).O.C + 1)) := mul_le_mul_of_nonneg_left
              ((min_le_right _ _).trans (min_le_right _ _)) hC1
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
      · have k1 := hrat.small
        have k2 : 0 ≤ min (ε₁ m) (min 1 (1 / (|(y m).O.C| + 1))) :=
          (lt_min (hε₁ m) (lt_min one_pos (by positivity))).le
        have k3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv00 hsl1) k2
        have k4 := Real.sqrt_nonneg v
        have k5 : 0 ≤ v / √H.u := by positivity
        rw [hbi]; linarith
    -- every restored part
    refine hbad fun S hS => ?_
    have hS1 := (Finset.mem_filter.1 hS).1
    simp only [partsIn, Finset.mem_image] at hS1
    obtain ⟨z, hz, hzS⟩ := hS1
    obtain ⟨p1, p2, p3⟩ := h₂ H K l kt n Ωs Q εg N0g AF' D g2 hT hTu hQ 𝒩 m h1 h2 ω
      ⟨⟨hω, hω𝒩⟩, hωF⟩ S hS
    have htest := (((Q.gone_parts K H hQ hm1 h2 ω).2.2 S hS).2.2 h1).1
    have hpos := AsmPath.charge_pos_of_tested htest
    have hWz := hW ω z hz
    simp only [hzS] at hWz
    obtain ⟨r1, r2, r3⟩ := hWz
    obtain ⟨r4, r5⟩ := r3 (by rw [hm₀]; exact p1)
    have hfac := r5 p2 p3 fun S' hS' => ⟨𝒞, Or.inr ⟨hSt.good ω hωSt S'
      ((Nat.cast_le.2 (Finset.card_le_card hS')).trans p2)
      ((Finset.sum_le_sum_of_subset_of_nonneg hS' fun i _ _ => hQ.charge.2.1 ω i).trans p3)
      fun i hi => hpos i (hS' hi), by rw [hN]; exact Nat.le_ceil _⟩⟩
    have hCe₁ : H.u ^ C ≤ H.u ^ e₁ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hrank : ∀ α, RankStart CG e₁ (Q.t H m) (-(2 * Real.log H.h)) L (W z α ω) ω := fun α => by
      refine ⟨hk, by rw [hl.size.1]; exact (hfac α).cols_le.trans hCe₁, fun y₁ y₂ i i' k1 k2 => ?_⟩
      obtain ⟨b1, hb1, hy1⟩ := r2 α y₁ i k1
      obtain ⟨b2, hb2, hy2⟩ := r2 α y₂ i' k2
      have hSα := (r1 α).resolve_left fun k3 => by rw [k3] at hb1; simp at hb1
      have hsub : Sα z α ω ⊆ S := fun i hi =>
        ((partsIn_partition _ S).1 i).2 ⟨_, hSα, hi⟩
      rw [hl.size.1, (lateCharge_window hQ h1 h2).1]
      exact lateCharge_part_row hQ g9 (Real.exp_pos _) hC0.le hκC he₁
        (by rw [← (lateCharge_window hQ h1 h2).1]; exact ht0) hSα
        ((Nat.cast_le.2 (Finset.card_le_card hsub)).trans p2) hb1 hb2 hy1 hy2
    have hcols : LateCols (L.dat ω L.nT) (Real.exp (-(b₀ * (sl * T)))) ((y (m + 1)).k + 10)
        (fun j => 5 * Cs j) (m₀ * (⌊sl * L.uSize⌋₊ - 1)) (flatCols fun α => W z α ω) := by
      by_contra hc
      exact n2 z ⟨by rw [hl.leg.event]; exact hω, hk, hkj, hrank, by rw [← hxy]; exact hgd, hc⟩
    refine ⟨m₀ * N, flatCols fun α => W z α ω, diagonal fun i => sα z (finProdFinEquiv.symm i).1 ω
      (finProdFinEquiv.symm i).2, ?_, ?_, ?_⟩
    · -- the number of the columns
      rw [hretB, ← hTdef]
      have k1 : (N : ℝ) ≤ Real.exp (1 + C * (sizeCut H.u + Real.log H.u)) := by
        rw [hN]; exact lateCharge_ceil_exp (by positivity)
      have k2 : (m₀ : ℝ) ≤ Real.exp (Real.log H.u) := by rw [Real.exp_log hu0]; linarith
      rw [Nat.cast_mul]
      refine (mul_le_mul k2 k1 (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 (le_trans ?_ (q4.trans (le_of_eq (by ring))))
      exact lateCharge_size_row (le_max_right _ _) hC0.le hcut hlog
    · -- the factorization
      rw [r4]
      refine lateCharge_factors_mono (by positivity) ?_ (factors_parts (by positivity) hfac)
      calc (m₀ + 1 : ℝ) * H.u ^ C ≤ H.u * H.u ^ C :=
            mul_le_mul_of_nonneg_right hm₀u (by positivity)
        _ = H.u ^ (C + 1) := by rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
        _ ≤ H.u ^ p := Real.rpow_le_rpow_of_exponent_le hu1 hCp
    · rw [hendst, ← hfit.order] at hcols
      exact lateCharge_cols_mono (by rw [hretB, ← hTdef, mul_assoc]) hCs (by rw [← hkeep, hm₀])
        hcols
  · -- the budget
    have k1 : ((Finset.univ : Finset (TileIndex kt kt)).card : ℝ) ≤ Real.exp (12 * H.T) := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
      exact hQ.tiles.2.2.2.1
    have k2 : (A₀ + 21) * H.T ≤ cs m * H.u := by
      have k3 := mul_le_mul_of_nonneg_right (hc₁' m h2) hu0.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hTc
      linarith
    have k3 : ((Finset.univ : Finset (TileIndex kt kt)).card : ℝ) *
        Real.exp (-(cs m * L.uSize)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, hl.size.1, show 12 * H.T + -(cs m * H.u) =
        -(cs m * H.u - 12 * H.T) by ring]
      exact lateCharge_half_unit hT (by linarith)
    have k4 : Real.exp (-(D * H.T)) ≤ Real.exp (-((A₀ + 8) * H.T)) / 2 :=
      lateCharge_half_unit hT (mul_le_mul_of_nonneg_right (by linarith [h.legs.1]) (by linarith))
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ENNReal.ofReal (Real.exp (-(D * H.T))) +
          ((Finset.univ : Finset (TileIndex kt kt)).card : ENNReal) *
            (ENNReal.ofReal (Real.exp (-(cs m * L.uSize))) * 1) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl prob_le_one))
      _ = ENNReal.ofReal (Real.exp (-(D * H.T)) +
          ((Finset.univ : Finset (TileIndex kt kt)).card : ℝ) *
            Real.exp (-(cs m * L.uSize))) := by
          rw [mul_one, ENNReal.ofReal_add (Real.exp_pos _).le
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The coefficients at the late rounds on the path**, §42.2 [sub:restoration-2]: on the event
that every tested part has passed, every restored part has coefficients with the charge
`lateCharge`, except with probability `e^{−(A₀+8)T}`. -/
theorem late_coeff {A₀ J a κ D CG CV p : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {e : ℕ} {y : ℕ → LegCore} {r : ℕ → RetConst}
    (h : PathData A₀ J a κ 𝒞 w D up R CG CV p e y r) : ∃ b₁ : ℝ, 0 < b₁ ∧ b₁ ≤ 1 / 200 ∧
    ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ → AfterLegs A₀ J κ 𝒞 w a D up R CG y
      (@fun _ K H b _ _ _ _ _ _ _ _ Q => ∀ St, Q.Centers K H A₀ κ 𝒞 St → ∀ 𝒩, Q.NatEvents H A₀ 𝒩 →
        ∀ m, numOrd < m → m ≤ lastLevel → gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
          Q.LateRec K H m ω ∧ Q.EndGood K H κ (r m) b₀ m ω ∧ ¬ ∀ S ∈ Q.goneParts K H m ω,
            Q.CoeffAt K H (r m) b₀ (lateCharge (forestRate A₀ / min a b) H.u (m - numOrd)) m S ω} ∩
              St ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀)) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T)))) := by
  obtain ⟨b₁, hb₁, hb₁', hcols⟩ := late_cols_path h
  refine ⟨b₁, hb₁, hb₁', fun b₀ hb₀ hb₀' => ?_⟩
  have hb : 0 < b₀ ∧ b₀ ≤ 1 / 200 := ⟨hb₀, hb₀'.trans hb₁'⟩
  have hp : 0 < p := h.pow.forms.1
  obtain ⟨C₀, hC₀, hch⟩ := late_charge hp
  -- the rows
  have hrow : AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b _ l kt n _ _ Ωs _ Q =>
      1 ≤ H.u ∧ ∀ m, numOrd < m → m ≤ lastLevel →
        TestExp (r m).k (retB b₀ H.u m) (retT K.θ H.u m) (retT K.θ H.u m / 100) ∧
        C₀ * Real.log (Real.exp 1 * H.u) ≤ retT K.θ H.u m / 100 * Q.t H (m + 1) ∧
        K.bl H.u Q.τ m (Q.t H (m + 1)) ≤ retT K.θ H.u m / 100 * Q.t H (m + 1)) := by
    refine AfterLegs.of_rows ?_
    choose θ₁ hθ₁ _ hexp using fun m => level_exp (r m).k b₀ hb
    obtain ⟨θ₀, hθ₀, hθ₀'⟩ := lateCharge_levels_min lastLevel θ₁ hθ₁
    refine ⟨θ₀, hθ₀, fun θ hθ hθ' => ⟨0, fun Cb hCb x hx b hb => ?_⟩⟩
    obtain ⟨Cl, hCl⟩ := lateCharge_levels_max lastLevel fun m => (x m).O.C
    obtain ⟨Cd, hCd⟩ := lateCharge_levels_max lastLevel fun m => (x m).CD
    obtain ⟨u₁, hu₁, h₁⟩ := start_row θ Cb (max 0 Cl) (max 0 Cd) C₀ hθ hCb
      (le_max_left _ _) (le_max_left _ _)
    obtain ⟨u₆, hu₆, h₆⟩ := path_ranges J κ h.size.2.1
    refine ⟨max u₁ u₆, ?_⟩
    intro 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT1 hTu hcs hH hQ
    simp only [max_le_iff] at hu
    obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
    have hθK : K.θ = θ := by rw [hK, stageOf]
    rw [← hK] at hQ ⊢
    refine ⟨hu₁.trans hu.1, fun m h1 h2 => ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hx1 := hx.1.2.1 m (by omega)
    have ht := ((h₆ H K l kt n Ωs Q cs 1 A₀ a ε N0 AF D 𝒞 hu.2 hT1 hTu hcs le_rfl hH hQ).2.2.2 m
      hm1 h2).2.1
    obtain ⟨k1, k2⟩ := h₁ H.u Q.τ (stageOf w x CG θ Cb 𝒲 cV CL C4) m hu.1 hQ.times.2.2.1 rfl rfl
      hm1 h2 hx1.out.entry.le ((hCl m h2).trans (le_max_right _ _)) hx1.pos.1.le
      ((hCd m h2).trans (le_max_right _ _))
    rw [← hQ.times.2.2.2 m hm1 h2] at k1 k2
    rw [← hK] at k1
    have hexpm := hexp m θ hθ (hθ'.trans (hθ₀' m h2)) H.u (hu₁.trans hu.1) m
    have hhalf : retT θ H.u m / 200 * Q.t H (m + 1) ≤ retT θ H.u m / 100 * Q.t H (m + 1) := by
      have := hexpm.test.1
      nlinarith [mul_nonneg this.le (by linarith : 0 ≤ Q.t H (m + 1))]
    rw [hθK]
    exact ⟨hexpm, k2.trans hhalf, by linarith⟩
  refine (((hcols b₀ hb₀ hb₀').and (part_tests h b₀ hb)).and hrow).imp fun x _ b _ => ?_
  obtain ⟨u₄, hu₄, h₄⟩ := late_parts (κ := κ) (𝒞 := 𝒞) A₀ h.size.2.2.1 ‹0 < b› h.size.1
  refine ⟨u₄, ?_⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu hT1 hTu _ _ hQ hall
  obtain ⟨⟨hE, hF⟩, hu1, hD⟩ := hall
  intro St hSt 𝒩 h𝒩 m h1 h2
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hE hF hD hSt hQ ⊢
  refine (measure_mono ?_).trans (hE St hSt 𝒩 h𝒩 m h1 h2)
  rintro ω ⟨⟨⟨⟨a1, a2, a3, a4, a5⟩, a6⟩, a7⟩, a8⟩
  refine ⟨⟨⟨⟨a1, a2, a4, fun hc => a5 fun S hS => ?_⟩, a6⟩, a7⟩, a8⟩
  obtain ⟨-, -, hparts⟩ := Q.gone_parts K H hQ (by omega) h2 ω
  have htest := hF m (by omega) h2 ω a2.state a4 (fun S' hS' => by
    obtain ⟨-, b2, b3⟩ := h₄ H K l kt n Ωs Q ε N0 AF D hu hT1 hTu hQ 𝒩 m h1 h2 ω ⟨⟨a1, a7⟩, a8⟩ S'
      hS'
    obtain ⟨N, W, Dm, c1, c2, c3, -⟩ := hc S' hS'
    exact ⟨b2, b3, ((hparts S' hS').2.2 h1).2 a3, N, W, Dm, c1, c2, c3⟩) S hS
  obtain ⟨N, W, Dm, c1, c2, c3, P, c4, c5, c6, c7⟩ := hc S hS
  obtain ⟨d1, d2, d3⟩ := hD m h1 h2
  have hdm := lateCharge_endSt_size Q K H m ω
  have hu0 : 0 < H.u := by linarith
  have hst : stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) =
        Q.endSt K H m ω := by
    rw [AsmPath.endSt, nodeSt, nodePt]
  have hβ : 0 < (Q.endSt K H m ω).β := by
    rw [lateCharge_endSt_width, remVar]; positivity
  have hfit := h.fit m (by omega) h2
  have hroot : IsPositiveRoot (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β
      (Q.endSt K H m ω).ν := by
    have k1 := lateCharge_isRoot a2.state.root
    rw [hst] at k1
    rw [lateCharge_endSt_width, AsmPath.endOp]
    exact k1
  have hG : (Q.endSt K H m ω).G = (fieldPencil (Q.endOp K H m ω) (4 - H.d) (Q.endSt K H m ω).β
      (Q.endSt K H m ω).ν)⁻¹ := by
    have k1 := lateCharge_resolvent (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1)))
    rw [hst] at k1
    rw [lateCharge_endSt_width, AsmPath.endOp]
    exact k1
  refine ⟨N, W, Dm, ?_⟩
  rw [hfit.pol]
  have hch' := hch (r m).k _ _ _ hfit.ok.1.order d1 l N
    (partMax (forestRate A₀ / min a b) H.u (m - numOrd) * (keepDim H.u (m - numOrd) - 1))
    (Q.endOp K H m ω) (tilePt (Q.R 1 ω) S) (4 - H.d) (Q.t H (m + 1)) (Q.endSt K H m ω) W Dm P
    (by rw [hdm]; exact hu1) (by rw [hdm]; exact d2) (Q.op_real K H hQ m ω).2 hβ hroot hG
    (fun x' z => ?_) htest (by rw [hdm]; exact c2) c4 c5 c6 c7 c1
  · refine ⟨c2, c3, fun M hM => (hch' M hM).trans ?_⟩
    have hle : ((partMax (forestRate A₀ / min a b) H.u (m - numOrd) *
        (keepDim H.u (m - numOrd) - 1) : ℕ) : ℝ) ≤
        partMax (forestRate A₀ / min a b) H.u (m - numOrd) * keepDim H.u (m - numOrd) := by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    unfold lateCharge
    linarith
  · have hy : 0 < (Q.endSt K H m ω).y x' := hroot.2.2 x'
    have h4 : Real.log (2 + (‖(Q.endSt K H m ω).G x' z‖ + 1 / (Q.endSt K H m ω).y x')) ≤
        K.bl H.u Q.τ m (Q.t H (m + 1)) := by
      have k0 := a2.state.cap x' z
      rwa [hst] at k0
    have h5 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y x' := one_div_pos.2 hy
    have h6 := (Real.log_le_iff_le_exp (by
      have := norm_nonneg ((Q.endSt K H m ω).G x' z)
      linarith)).1 (h4.trans d3)
    linarith

end AndersonEdge
