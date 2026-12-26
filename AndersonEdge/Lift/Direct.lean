module

public import AndersonEdge.Lift.WarmLift

/-!
# The entrance record on the direct mesh

§23.1 [sub:warm-lift-1], the case `h⁻¹ ≤ 2u^{2B}` of Lemma 21 [lem:warm-lift]: the construction
itself is taken on the physical mesh. The statements hold for every mesh `0 < h ≤ 1`, small in `u`
or not, and contain no `b`, `B` and no comparison.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The hypotheses on the direct mesh of §23.1 [sub:warm-lift-1]: the two grids, energies and
potentials are the same, the mesh is any `0 < h ≤ 1`, the potential has the rough form bound (22.3)
[eq:G29], and the inputs of Lemma 21 [lem:warm-lift] hold. -/
structure LiftData.Direct {l : ℕ} [NeZero l] (P : LiftData l l) (c : LiftPar) : Prop where
  /-- One grid, one energy, one potential. -/
  same : P.a₀ = id ∧ P.h' = P.h ∧ P.d' = P.d ∧ P.X' = P.X
  /-- The grid. -/
  scale : RestartScale l P.u P.h 4
  /-- `0 ≤ d ≤ h²`. -/
  energy : 0 ≤ P.d ∧ P.d ≤ P.h ^ 2
  /-- The form bound of the potential. -/
  form : PotForm (P.u ^ 6 * P.h ^ 2) P.X
  /-- The residual and the root. -/
  host : P.Host c

/-! ### Monotonicity and the direct state -/

/-- The form bound of (22.3) [eq:G29] is monotone in the scale. -/
private lemma direct_form_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} (h : κ ≤ κ') {Z : Site l → ℝ}
    (hZ : PotForm κ Z) : PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add_right (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

/-- The set of potentials with the form bound (22.3) [eq:G29] is closed. -/
private lemma direct_form_closed {l : ℕ} [NeZero l] (κ : ℝ) :
    IsClosed {Z : Site l → ℝ | PotForm κ Z} := by
  simp only [PotForm, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const

/-- The bounds on the signed blocks of §23.1 [sub:warm-lift-1] are monotone in `K`. -/
private lemma direct_layers_mono {l : ℕ} [NeZero l] {h K K' : ℝ} (hK : K ≤ K') {nl : ℕ}
    {cg : Fin nl → CellGrid l} {D : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hD : SignedLayers h K cg D) : SignedLayers h K' cg D :=
  ⟨hD.one_le.trans hK, hD.layers.trans hK, hD.real, hD.block, fun j v => (hD.norm j v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hD.one_le) (sq_nonneg h))
      (mul_le_mul_of_nonneg_right hK (sq_nonneg h)) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    fun j I => (hD.rank j I).trans hK, fun j x y hxy => (hD.range j x y hxy).trans hK,
    fun j x m h1 h2 h3 => (hD.meet j x m h1 h2 h3).trans hK⟩

/-- The adjacency matrix minus a real symmetric residual is real symmetric. -/
private lemma direct_sym {l : ℕ} [NeZero l] {nl : ℕ} {D : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hD : ∀ j, RealSym (D j)) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hdiag : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (q x))
  have hsum : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
  have h1 : ((diagonal fun x => ((q x : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have h2 : ((∑ j, D j) x y).im = 0 := by
    rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2, add_zero,
    sub_zero]

/-- Every fiber of the identity has one site. -/
private lemma direct_card {l : ℕ} [NeZero l] (b : Site l) :
    fibreCard (id : ZMod l → ZMod l) b = 1 := by
  unfold fibreCard fibreSite
  rw [Finset.card_eq_one]
  exact ⟨b, by ext x; simp⟩

/-- The primed state of the direct mesh of §23.1 [sub:warm-lift-1], by name: its root field is
`ν'` and its resolvent is the inverse of the primed pencil, with the width `β_w` of the mesh. -/
private lemma direct_state {l : ℕ} [NeZero l] {c : LiftPar} {P : LiftData l l} (hu : 1 ≤ P.u)
    (hP : P.Direct c) :
    P.dat' = ⟨P.u, warmBeta P.u P.h, P.pen'⁻¹, P.ν⟩ ∧
      (P.X', liftTime P.u P.h') ∈ rootDomain' P.base' (4 - P.d') (1 / P.u) := by
  have hu0 : 0 < P.u := by linarith
  have hh' : 0 < P.h' := by
    rw [hP.same.2.1]
    exact hP.scale.mesh.1
  have hrem : remVar (1 / P.u) (liftTime P.u P.h') = warmBeta P.u P.h' :=
    (point_scale (l := l) hu hh').2.1.symm
  have hq : P.q₀ < 1 := by
    linarith [hP.host.gap_lt.2, Real.rpow_pos_of_pos hu0 (-c.κ)]
  have hg : IsGappedRoot (respHam' P.base' P.X') (4 - P.d')
      (remVar (1 / P.u) (liftTime P.u P.h')) P.q₀ P.ν := by
    rw [hrem]
    exact ⟨hP.host.root, hP.host.gap_lt.1, hq, hP.host.gap⟩
  have hsym : RealSym P.base' := direct_sym hP.host.layers.real P.q
  obtain ⟨hmem, hfield⟩ := rootField_eq' (p := (P.X', liftTime P.u P.h')) hsym hg
    (one_div_pos.2 hu0)
  have hG : stateG' P.base' (4 - P.d') (1 / P.u) (P.X', liftTime P.u P.h') = P.pen'⁻¹ := by
    unfold stateG' LiftData.pen'
    simp only [hfield, hrem]
  refine ⟨?_, hmem⟩
  have hβ : remVar (1 / P.u) (liftTime P.u P.h') = warmBeta P.u P.h := by
    rw [hrem, hP.same.2.1]
  unfold LiftData.dat' stateData'
  rw [hG, hfield, one_div_one_div, hβ]

/-! ### The entrance state and the constants -/

/-- The state at the first node of the interval is the physical state of the point `P ω`. -/
private lemma direct_entrance {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs} {c : LiftPar} {cl : LegLow} {k l' : ℕ}
    [NeZero l'] {Good : LiftData l l' → Prop} {P : GridSpace (Site l) n Ωs → LiftData l l'}
    {part' : CellGrid l'} {h C₀ e₀ : ℝ} (H : L.FromWarm c cl Good k P part' h C₀ e₀)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ L.A) :
    (L.z₀ ω, L.t 0) = ((P ω).X, liftTime (P ω).u (P ω).h) ∧ L.γ = 1 / (P ω).u ∧
      L.dat ω 0 = (P ω).dat := by
  obtain ⟨h1, h2, h3⟩ := H.same ω hω
  obtain ⟨h4, h5⟩ := H.start ω hω
  have hγ : L.γ = 1 / (P ω).u := by rw [h1, Leg.uSize, one_div_one_div]
  have ht : L.t 0 = liftTime (P ω).u (P ω).h := by rw [h1, h2]; exact H.time
  have hstart : L.dat ω 0 = stateData' (L.H0 ω) L.E L.γ (L.z₀ ω, L.t 0) := by
    simp only [Run.dat, Run.st, frozenSeq]
  refine ⟨by rw [h4, ht], hγ, ?_⟩
  rw [hstart, h4, h5, h3, ht, hγ, LiftData.dat]

/-- The high data (15.1) [eq:F35] are weaker at a larger constant. -/
private lemma direct_high_mono {l : ℕ} [NeZero l] {d : RespData l} {k : ℕ} {C C' : ℝ}
    {G : CellGrid l} (h : C ≤ C') (H : EntranceHigh d k C G) : EntranceHigh d k C' G := by
  refine ⟨H.1.trans h, fun S hS I x => (H.2 S hS I x).trans ?_⟩
  refine mul_le_mul_of_nonneg_right h ?_
  unfold wNorm
  refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => ?_) _
  refine mul_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rcases le_or_gt 0 (d.mass a) with hm | hm
  · exact Real.rpow_nonneg hm _
  · rw [Real.rpow_def_of_neg hm]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos]

/-! ### The direct mesh -/

/-- Lemma 21 [lem:warm-lift] on the direct mesh, for every mesh `h ≤ 1` of the edge family: one
event of the endpoint potential, with failure at most `e^{−a₀T}`, on which every residual and root
with the bounds of the lemma satisfies the hypotheses of the direct mesh. -/
theorem direct_event (c : LiftPar) (cT aT : ℝ) (hcT : 0 < cT) (haT : 0 < aT) : ∃ u₀ : ℝ,
    ∀ (l : ℕ) [NeZero l] (u T M d h : ℝ), u₀ ≤ u → Real.sqrt u ≤ T → T ≤ cT * u →
    EdgeGrid u T M d h → h ≤ 1 → Real.exp (4 * T) ≤ h * l → h * l ≤ Real.exp (6 * T) →
      MeasurableSet {X : Site l → ℝ | PotForm (u ^ 6 * h ^ 2) X} ∧
      fieldLaw (fun _ : Site l => warmVar u h) {X | ¬ PotForm (u ^ 6 * h ^ 2) X} ≤
        ENNReal.ofReal (Real.exp (-(aT * T))) ∧
      ∀ P : LiftData l l, P.u = u → P.d = d → P.h = h → P.d' = d → P.h' = h → P.a₀ = id →
        P.X' = P.X → PotForm (u ^ 6 * h ^ 2) P.X → P.Host c → P.Direct c := by
  obtain ⟨u₁, HS⟩ := lift_sizes
  obtain ⟨C, hC, HG⟩ := localGood_tail 1 (6 * cT + 8) one_pos (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = max 1 (aT * cT) := ⟨_, rfl⟩
  refine ⟨max (max u₁ 1) (C * A), fun l _ u T M d h hu hT hTu hg hh1 hs1 hs2 => ?_⟩
  have hu₁ : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu1 : 1 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hCA : C * A ≤ u := (le_max_right _ _).trans hu
  obtain ⟨hh0, hd0, hd1, -⟩ := HS l u T M d h hu₁ hT hg hh1 hs1 hs2
  have hu0 : 0 < u := by linarith
  have hT1 : 1 ≤ T := (Real.one_le_sqrt.2 hu1).trans hT
  have hA1 : 1 ≤ A := hA ▸ le_max_left _ _
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  -- the scale of the grid
  have hscale : RestartScale l u h 4 := by
    have hM0 : 0 < M := by linarith [hg.one_le]
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hq0 : 0 < 1 - Real.exp (-T) := by linarith
    have hγ : 0 < edgeVar M T := by unfold edgeVar; positivity
    have huγ : 0 < u * edgeVar M T := mul_pos hu0 hγ
    have hlogh : 2 * Real.log h = -edgeLog u (edgeVar M T) := by
      rw [hg.mesh, Real.log_exp]
      ring
    have hsq : h ^ 2 = u * edgeVar M T := by
      rw [← Real.exp_log (pow_pos hh0 2), Real.log_pow, Nat.cast_ofNat, hlogh, edgeLog, neg_neg,
        Real.exp_log huγ]
    have hγu : edgeVar M T * u ≤ 1 := by
      rw [mul_comm, ← hsq]
      exact pow_le_one₀ hh0.le hh1
    have hl2 : 2 ≤ h * l := by
      refine le_trans ?_ hs1
      linarith [Real.add_one_le_exp (4 * T)]
    have H := (restartScale_edge (l := l) hu1 hg.one_le hg.nonneg hT1 hg.size hγu hg.mesh hl2).1
    exact ⟨H.size, H.mesh, H.side, H.log_le, by linarith [sq_nonneg h], le_rfl⟩
  have hlog : Real.log l ≤ (6 * cT + 8) * u := by
    have h1 : Real.log (h * l) ≤ 6 * T := (Real.log_le_iff_le_exp (mul_pos hh0 hl0)).2 hs2
    rw [Real.log_mul hh0.ne' hl0.ne'] at h1
    have h2 := hscale.log_le
    rw [one_div, Real.log_inv] at h2
    linarith
  -- the variance of the endpoint potential
  have hv0 : 0 ≤ warmVar u h := by
    unfold warmVar
    refine mul_nonneg (by positivity) ?_
    have := Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu1] : -(60 * Real.log u) ≤ 0)
    linarith
  have hvC : warmVar u h ≤ 1 * h ^ 2 / u := by
    rw [one_mul]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.exp_pos (-(60 * Real.log u))])
  have htail := HG l u h 4 0 (A * u) (fun _ => warmVar u h) hscale hlog le_rfl (Or.inl rfl)
    (fun _ => hv0) (packVar_native hh0 hu0 hv0 hvC) (le_mul_of_one_le_left hu0.le hA1)
  have hK : C * (A * u * u) ≤ u ^ 6 := by
    have h1 : C * A * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hCA (sq_nonneg _)
    have h2 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    calc C * (A * u * u) = C * A * u ^ 2 := by ring
      _ ≤ u * u ^ 2 := h1
      _ = u ^ 3 := by ring
      _ ≤ u ^ 6 := h2
  refine ⟨(direct_form_closed _).measurableSet, ?_, fun P e1 e2 e3 e4 e5 e6 e7 e8 e9 => ?_⟩
  · have hq : aT * T ≤ A * u := by
      calc aT * T ≤ aT * (cT * u) := mul_le_mul_of_nonneg_left hTu haT.le
        _ = aT * cT * u := by ring
        _ ≤ A * u := mul_le_mul_of_nonneg_right (hA ▸ le_max_right _ _) hu0.le
    refine le_trans (measure_mono ?_)
      (htail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hq))))
    intro X hX hG
    exact hX (direct_form_mono (mul_le_mul_of_nonneg_right hK (sq_nonneg h)) hG.full)
  · exact
      { same := ⟨e6, by rw [e5, e3], by rw [e4, e2], e7⟩
        scale := by rw [e1, e3]; exact hscale
        energy := by rw [e2, e3]; exact ⟨hd0, hd1⟩
        form := by rw [e1, e3]; exact e8
        host := e9 }

/-- The output of §23.3 [sub:warm-lift-3] on the direct mesh of §23.1 [sub:warm-lift-1], at every
accuracy `D`: the decay (23.5) [eq:G44] comes from the residual alone, the two states are equal, and
the errors `E` of (23.15) [eq:G54] and the mass differences vanish. -/
theorem direct_out (c : LiftPar) (hc : c.Ok) : ∃ C₀ u₀ : ℝ, 0 < C₀ ∧
    ∀ (l : ℕ) [NeZero l] (P : LiftData l l), u₀ ≤ P.u → P.Direct c →
      (∀ D : ℝ, LiftOut P C₀ D) ∧ P.dat = P.dat' ∧ (∀ x y, P.err x y = 0) ∧
      ∀ x, P.chat x = P.dat.mass x ∧ c.ym / 2 ≤ P.dat.y x ∧ P.dat.y x ≤ 2 * c.Yp := by
  have hκ := hc.power
  have hym := hc.center.1
  obtain ⟨C₀, hC₀, HD⟩ := resid_decay (62 + c.κ) c.Cq (by linarith) hc.diag
  refine ⟨C₀, 2 + 2 / c.ym, hC₀, fun l _ P hu hP => ?_⟩
  have p1 : 0 < 2 / c.ym := by positivity
  have hu2 : 2 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hh0 := hP.scale.mesh.1
  have hh2 : 0 < P.h ^ 2 := by positivity
  obtain ⟨a1, a2, a3, a4⟩ := hP.same
  have hH := hP.host
  obtain ⟨w1, w2, w3, -⟩ := warm_direct P hh0 a1 a2 a3 a4
  obtain ⟨s1, s2⟩ := direct_state hu1 hP
  have hsite : ∀ x : Site l, fibreSite P.a₀ x = x := fun x => by
    rw [a1]
    exact Prod.ext rfl rfl
  have hbase : P.base = P.base' := by rw [LiftData.base, LiftData.base', w2]
  have hν₀ : P.ν₀ = P.ν := funext fun x => by
    rw [LiftData.ν₀, hsite, w1, Complex.ofReal_zero, add_zero]
  have hG₀ : P.G₀ = P.pen'⁻¹ := by
    rw [LiftData.G₀, hν₀, LiftData.pen, LiftData.pen', hbase, a2, a3, a4]
  have hG : P.dat.G = P.pen'⁻¹ := by rw [w3, s1]
  have hν : P.dat.ν = P.ν := by rw [w3, s1]
  have hβ : P.dat.β = warmBeta P.u P.h := by rw [w3, s1]
  -- the imaginary part and the size of the root
  have hy : ∀ x, c.ym / 2 ≤ (P.ν x).im ∧ (P.ν x).im ≤ 2 * c.Yp ∧ ‖P.ν x‖ ≤ 2 * P.u := fun x => by
    have b1 := hH.near.2.2 x
    have b2 := (Complex.abs_im_le_norm _).trans b1
    rw [Complex.sub_im] at b2
    have b3 := abs_le.1 b2
    have b4 := hH.near.2.1
    have b5 := hH.center
    have b6 := hc.center.2
    have b7 : ‖P.ν x‖ ≤ ‖P.ν x - P.m‖ + ‖P.m‖ := by
      simpa using norm_add_le (P.ν x - P.m) P.m
    have b8 := Complex.abs_im_le_norm P.m
    have b9 := le_abs_self P.m.im
    exact ⟨by linarith [b3.1], by linarith [b3.2], by linarith⟩
  -- the decay (23.5) from the residual alone
  have hmon : ∀ {s t : ℝ}, s ≤ t → P.u ^ s ≤ P.u ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le hu1 h
  have hpos : ∀ s : ℝ, 0 < P.u ^ s := fun s => Real.rpow_pos_of_pos hu0 s
  have he60 : Real.exp (-(60 * Real.log P.u)) = P.u ^ (-60 : ℝ) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    ring
  have hβ1 : warmBeta P.u P.h = P.h ^ 2 * P.u ^ (-61 : ℝ) := by
    rw [warmBeta, he60, show (-61 : ℝ) = -1 + -60 by norm_num, Real.rpow_add hu0,
      Real.rpow_neg_one]
    ring
  have hpen : P.pen' = fieldPencil (respHam P.X - residSum P.Bl P.q) (4 - P.d) 1
      (fun x => ((warmBeta P.u P.h : ℝ) : ℂ) * P.ν x) := by
    have e : (diagonal fun x => ((warmBeta P.u P.h : ℝ) : ℂ) * P.ν x :
        Matrix (Site l) (Site l) ℂ) = ((warmBeta P.u P.h : ℝ) : ℂ) • diagonal P.ν := by
      rw [← diagonal_smul]
      exact congrArg diagonal (funext fun x => by rw [Pi.smul_apply, smul_eq_mul])
    unfold LiftData.pen' fieldPencil respHam' LiftData.base' respHam
    rw [a2, a3, a4, e, Complex.ofReal_one, one_smul]
    abel
  have hsc : RestartScale l P.u P.h (4 - P.d) :=
    ⟨hP.scale.size, hP.scale.mesh, hP.scale.side, hP.scale.log_le, by linarith [hP.energy.2],
      by linarith [hP.energy.1]⟩
  have hlay : SignedLayers P.h (P.u ^ (62 + c.κ)) P.cg P.Bl := by
    have := direct_layers_mono (hmon (show c.κ ≤ 62 + c.κ by linarith)) hH.layers
    rwa [a2] at this
  have hdia : LocalDiag P.h c.Cq P.q := by
    have := hH.diag
    rwa [a2] at this
  have hpot : PotForm (P.u ^ (62 + c.κ) * P.h ^ 2) P.X := by
    have k1 : P.u ^ 6 ≤ P.u ^ (62 + c.κ) := by
      rw [← Real.rpow_natCast]
      exact hmon (by push_cast; linarith)
    exact direct_form_mono (mul_le_mul_of_nonneg_right k1 hh2.le) hP.form
  have hre : ∀ x, |(((warmBeta P.u P.h : ℝ) : ℂ) * P.ν x).re| ≤ P.u ^ (62 + c.κ) * P.h ^ 2 := by
    intro x
    rw [Complex.re_ofReal_mul, abs_mul, hβ1, abs_of_pos (mul_pos hh2 (hpos _))]
    have k1 := (Complex.abs_re_le_norm (P.ν x)).trans (hy x).2.2
    have k2 : P.u ^ (-61 : ℝ) * (2 * P.u) ≤ P.u ^ (62 + c.κ) := by
      have c1 : P.u ^ (-61 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      have c2 : P.u ^ (2 : ℝ) ≤ P.u ^ (62 + c.κ) := hmon (by linarith)
      rw [Real.rpow_two] at c2
      nlinarith [hpos (-61)]
    calc _ ≤ P.h ^ 2 * P.u ^ (-61 : ℝ) * (2 * P.u) :=
          mul_le_mul_of_nonneg_left k1 (mul_pos hh2 (hpos _)).le
      _ = P.u ^ (-61 : ℝ) * (2 * P.u) * P.h ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 hh2.le
  have him : ∀ x, P.u ^ (-(62 + c.κ)) * P.h ^ 2 ≤ (((warmBeta P.u P.h : ℝ) : ℂ) * P.ν x).im := by
    intro x
    rw [Complex.im_ofReal_mul, hβ1]
    have k1 : P.u ^ (-1 : ℝ) ≤ (P.ν x).im := by
      refine le_trans ?_ (hy x).1
      rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hu0 two_pos]
      have : 2 / c.ym ≤ P.u := by linarith
      rw [div_le_iff₀ hym] at this
      linarith
    have k2 : P.u ^ (-(62 + c.κ)) ≤ P.u ^ (-61 : ℝ) * P.u ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu0]
      exact hmon (by linarith)
    have k3 := mul_le_mul_of_nonneg_left k1 (hpos (-61)).le
    calc _ ≤ P.u ^ (-61 : ℝ) * (P.ν x).im * P.h ^ 2 :=
          mul_le_mul_of_nonneg_right (k2.trans k3) hh2.le
      _ = _ := by ring
  have hdec := (HD l P.u P.h (4 - P.d) P.X P.q P.nl P.cg P.Bl
    (fun x => ((warmBeta P.u P.h : ℝ) : ℂ) * P.ν x) hu2 hsc hpot hlay hdia hre him).2
  rw [← hpen] at hdec
  -- the output
  refine ⟨fun D => ?_, w3, fun x y => ?_, fun x => ⟨?_, ?_⟩⟩
  · have hD : 0 ≤ P.u ^ (-D) := (hpos _).le
    refine ⟨?_, fun x => ?_, fun x y => ?_, ⟨fun x => ?_, fun x y => ?_, fun x y _ => ?_⟩,
      ?_, ?_, ?_⟩
    · rw [hbase, ← a4, ← a3]
      have := s2
      rwa [a2] at this
    · rw [hν, hν₀, sub_self, norm_zero]
      exact hD
    · rw [hG, hG₀, sub_self, norm_zero]
      exact hD
    · rw [hsite, w1, w3, Complex.ofReal_zero, sub_zero, sub_self, norm_zero]
      exact hD
    · rw [hsite, hsite, w3, sub_self, abs_zero]
      exact hD
    · rw [hsite, hsite, w3, sub_self, norm_zero]
      exact hD
    · rw [hG]
      exact hdec
    · rw [← w3, hG, a2]
      exact hdec
    · have hg := hH.gap
      rw [a2] at hg
      rw [hG, hβ]
      exact fun v => (hg v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hH.gap_lt.1 (by linarith) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [LiftData.err, hsite, hsite, w3, sub_self]
  · have hcard : fibreCard P.a₀ x = 1 := by
      rw [a1]
      exact direct_card x
    rw [LiftData.chat, hsite, ← w3, hcard, Nat.cast_one, div_one]
  · have : P.dat.y x = (P.ν x).im := by rw [RespData.y, hν]
    rw [this]
    exact ⟨(hy x).1, (hy x).2.1⟩

/-- The high data (15.1) [eq:F35] at the entrance on the direct mesh of §23.1 [sub:warm-lift-1], at
every order `k`; the state is the one of the construction, so no moment is used. -/
theorem direct_high (c : LiftPar) (cl : LegLow) (k k₁ : ℕ) (Ck : ℝ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (P : GridSpace (Site l) n Ωs → LiftData l l) (part' : CellGrid l) (h C₀ e₀ : ℝ)
    (H : L.FromWarm c cl (fun Q => Q.Direct c) k₁ P part' h C₀ e₀)
    (hH : ∀ ω ∈ L.A, EntranceHigh (P ω).dat' k Ck part') : L.High k (Ck + 1) := by
  intro ω hω
  have hD := H.ok ω hω
  obtain ⟨-, -, w3, w4⟩ := warm_direct (P ω) hD.scale.mesh.1 hD.same.1 hD.same.2.1 hD.same.2.2.1
    hD.same.2.2.2
  rw [(direct_entrance H hω).2.2, H.part ω hω, w3, w4]
  exact direct_high_mono (by linarith) (hH ω hω)

end AndersonEdge
