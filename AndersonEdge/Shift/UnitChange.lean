module

public import AndersonEdge.Removal.Start

/-!
# The early law in units

The early law of §66.2 is a law of §44 at the shifted energy `u`. Its tile has `100 q` sites and one
site per unit; the comparison with the late law needs `100` units with `q` sites per unit.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- The early law of §66.2 in the parameters of §44: at the mesh `1/q` with `q = ⌈e^u⌉` and the
shifted energy `u`, `100 q` is an admissible pitch, the parameter of (3.1) is `u`, the energy is in
`[4 - d₀, 4]` and the scale `K_e` is below `2.9 u`. -/
theorem early_scales (d₀ : ℝ) (hd : 0 < d₀) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    let q := ⌈Real.exp u⌉₊
    let M := (q : ℝ) ^ 2
    let E := meshEnergy (q : ℝ)⁻¹ u
    1 < M ∧ IsPitch M (100 * q) ∧ edgeU M E = u ∧ 4 - d₀ ≤ E ∧ E ≤ 4 ∧
      u ≤ edgeScale M E ∧ edgeScale M E ≤ 2.9 * u := by
  refine ⟨max 100 (1 / d₀), fun u hu => ?_⟩
  have hu1 : 100 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 1 / d₀ ≤ u := (le_max_right _ _).trans hu
  intro q M E
  have hπ := Real.pi_gt_three
  have hq1 : Real.exp u ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    linarith [Real.one_le_exp (show 0 ≤ u by linarith)]
  have hq0 : (0 : ℝ) < q := (Real.exp_pos u).trans_le hq1
  have hqu : u + 1 ≤ q := (Real.add_one_le_exp u).trans hq1
  have hl1 : u ≤ Real.log q := by rw [Real.le_log_iff_exp_le hq0]; exact hq1
  have hl2 : Real.log q ≤ u + 1 := by
    have h := Real.log_le_log hq0 hq2
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at h
    linarith [Real.log_two_lt_d9]
  have hM : 1 < M := by change 1 < (q : ℝ) ^ 2; nlinarith
  have hM0 : 0 < M := by linarith
  have hlM : Real.log M = 2 * Real.log q := by
    change Real.log ((q : ℝ) ^ 2) = _; rw [Real.log_pow]; norm_num
  set c := Real.log q / (2 * Real.pi) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Real.log q := by linarith
    positivity
  have hcu : c ≤ u := by
    rw [hc, div_le_iff₀ (by positivity)]; nlinarith
  have hE : E = 4 - (u - c) / M := by
    change 4 + ((q : ℝ)⁻¹) ^ 2 * (Real.log (1 / (q : ℝ)⁻¹) / (2 * Real.pi) - u) = _
    rw [one_div, inv_inv, ← hc]
    change _ = 4 - (u - c) / (q : ℝ) ^ 2
    field_simp
    ring
  have hE4 : E ≤ 4 := by
    rw [hE]; have : 0 ≤ (u - c) / M := div_nonneg (by linarith) hM0.le
    linarith
  have hdM : (u - c) / M ≤ min d₀ 1 := by
    have h1 : (u - c) / M ≤ 1 / u := by
      rw [div_le_div_iff₀ hM0 (by linarith)]
      change (u - c) * u ≤ 1 * (q : ℝ) ^ 2
      nlinarith
    have h2 : 1 / u ≤ d₀ := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hd] at hu2
      nlinarith
    have h3 : 1 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact h1.trans (le_min h2 h3)
  have hE3 : 3 ≤ E := by rw [hE]; linarith [min_le_right d₀ 1]
  have hE0 : |E| = E := abs_of_nonneg (by linarith)
  have hME : M * (4 - E) = u - c := by rw [hE]; field_simp; ring
  refine ⟨hM, ⟨?_, ?_⟩, ?_, ?_, hE4, ?_, ?_⟩
  · exact Even.mul_right (by decide) q
  · have : Real.sqrt M = q := Real.sqrt_sq hq0.le
    rw [this]; push_cast; simp
  · unfold edgeU; rw [hE0, hME, hlM, hc]; field_simp; ring
  · rw [hE]; linarith [min_le_left d₀ 1]
  · unfold edgeScale; rw [hE0, hME, hlM]
    have : c ≤ Real.log q := by rw [hc]; exact div_le_self (by linarith) (by linarith)
    linarith
  · unfold edgeScale; rw [hE0, hME, hlM]
    have h1 : (3 / 20 : ℝ) * u ≤ c := by
      rw [hc, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d2]
    linarith

/-! ### Relabelling of a tile along an equality of sides -/

open Anderson2D.Sampling

section Relabel

variable {b q b' q' : ℕ} [NeZero b] [NeZero q] [NeZero b'] [NeZero q']

/-- The value-preserving bijection of the squares of two equal sides. -/
def unitChange_sq (h : b' * q' = b * q) :
    Fin (b' * q') × Fin (b' * q') ≃ Fin (b * q) × Fin (b * q) :=
  (finCongr h).prodCongr (finCongr h)

/-- The field on one square read on the other. -/
def unitChange_field (h : b' * q' = b * q) : TileField (b * q) ≃ᵐ TileField (b' * q') :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (unitChange_sq h)).symm

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_field_apply (h : b' * q' = b * q) (x : TileField (b * q))
    (i : Fin (b' * q') × Fin (b' * q')) : unitChange_field h x i = x (unitChange_sq h i) := rfl

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_field_symm_apply (h : b' * q' = b * q) (x : TileField (b' * q'))
    (i : Fin (b' * q') × Fin (b' * q')) :
        (unitChange_field h).symm x (unitChange_sq h i) = x i := by
  have := uc_field_apply h ((unitChange_field h).symm x) i
  rwa [MeasurableEquiv.apply_symm_apply, eq_comm] at this

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_gauss (h : b' * q' = b * q) :
    MeasurePreserving (unitChange_field h) (tileGauss (b * q)) (tileGauss (b' * q')) :=
  (measurePreserving_piCongrLeft (fun _ => ProbabilityTheory.gaussianReal 0 1)
      (unitChange_sq h)).symm _

/-- The same tile law data on a square of an equal side. -/
def unitChange_tile (h : b' * q' = b * q) (t : Tile b q) : Tile b' q' where
  Lab := t.Lab
  mLab := t.mLab
  prior := t.prior
  dens w := t.dens (w.1, (unitChange_field h).symm w.2)
  chg ℓ y x := unitChange_field h (t.chg ℓ y ((unitChange_field h).symm x))
  shiftDens y x := t.shiftDens y ((unitChange_field h).symm x)
  lateIn x := t.lateIn ((unitChange_field h).symm x)
  lateOut x := t.lateOut ((unitChange_field h).symm x)

/-- Labels and field relabelled. -/
def unitChange_pair (h : b' * q' = b * q) (t : Tile b q) :
    t.Lab × TileField (b * q) ≃ᵐ (unitChange_tile h t).Lab × TileField (b' * q') :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl t.Lab) (unitChange_field h)

/-- A sample relabelled. -/
def unitChange_sample (h : b' * q' = b * q) (t : Tile b q) :
    t.Sample ≃ᵐ (unitChange_tile h t).Sample :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin 3)) (unitChange_pair h t)

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_sample_status (h : b' * q' = b * q) (t : Tile b q) (x : t.Sample) :
    (unitChange_sample h t x).1 = x.1 := rfl

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_sample_field (h : b' * q' = b * q) (t : Tile b q) (x : t.Sample) :
    (unitChange_sample h t x).2.2 = unitChange_field h x.2.2 := rfl

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
/-- The strengths at the centres do not see the relabelling of the fields. -/
private theorem uc_startStr (h : b' * q' = b * q) (t : Tile b q) (s : TileScale) {m : ℕ}
    (w : Site m → t.Sample) (c : Site m) :
    startStr s (fun c => unitChange_sample h t (w c)) c = startStr s w c := by
  unfold startStr
  rw [uc_sample_status]

private theorem uc_wd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (Θ : α ≃ᵐ β)
    {μ : Measure α} {ν : Measure β} (hΘ : MeasurePreserving Θ μ ν) (f : β → ENNReal)
    (g : α → ENNReal) (hfg : ∀ a, f (Θ a) = g a) : (μ.withDensity g).map Θ = ν.withDensity f := by
  have e : g = f ∘ Θ := funext fun a => (hfg a).symm
  subst e
  ext S hS
  rw [Measure.map_apply Θ.measurable hS, withDensity_apply _ (Θ.measurable hS),
    withDensity_apply _ hS]
  exact hΘ.setLIntegral_comp_preimage_emb Θ.measurableEmbedding f S

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_present (h : b' * q' = b * q) (t : Tile b q) [SFinite t.prior] :
    (unitChange_tile h t).present = t.present.map (unitChange_pair h t) := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (tileGauss (b' * q')) := by unfold tileGauss; infer_instance
  have hmp : MeasurePreserving (unitChange_pair h t) (t.prior.prod (tileGauss (b * q)))
      (t.prior.prod (tileGauss (b' * q'))) := (MeasurePreserving.id t.prior).prod (uc_gauss h)
  refine (uc_wd (unitChange_pair h t) hmp (unitChange_tile h t).dens t.dens fun w => ?_).symm
  change t.dens (w.1, (unitChange_field h).symm (unitChange_field h w.2)) = t.dens w
  rw [MeasurableEquiv.symm_apply_apply]

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_side_density (h : b' * q' = b * q) (t : Tile b q) [SFinite t.prior]
    (f : TileField (b * q) → ENNReal) (f' : TileField (b' * q') → ENNReal)
    (hf : ∀ x, f' (unitChange_field h x) = f x) :
    (t.prior.prod ((tileGauss (b * q)).withDensity f)).map (unitChange_pair h t) =
      t.prior.prod ((tileGauss (b' * q')).withDensity f') := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have h1 := uc_wd (unitChange_field h) (uc_gauss h) f' f hf
  have : SFinite (((tileGauss (b * q)).withDensity f).map (unitChange_field h)) := inferInstance
  rw [← h1]
  conv_rhs => rw [← Measure.map_id (μ := t.prior)]
  rw [Measure.map_prod_map _ _ measurable_id (unitChange_field h).measurable]
  rfl

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_absent (h : b' * q' = b * q) (t : Tile b q) (s : TileScale) (ν : Measure ℝ)
    (x : TileField (b * q)) :
        (unitChange_tile h t).absent s ν (unitChange_field h x) = t.absent s ν x := by
  simp only [Tile.absent, Tile.Fc, unitChange_tile, MeasurableEquiv.symm_apply_apply]

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
/-- The law of the relabelled tile is the image of the law. -/
private theorem uc_law (h : b' * q' = b * q) (t : Tile b q) [SFinite t.prior] (s : TileScale)
    (ν : Measure ℝ) : (unitChange_tile h t).law s ν = (t.law s ν).map (unitChange_sample h t) := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have branch : ∀ (a : Fin 3) (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      ((Measure.dirac a).prod m).map (unitChange_sample h t) =
        (Measure.dirac a).prod (m.map (unitChange_pair h t)) := fun a m _ => by
    conv_rhs => rw [← Measure.map_id (μ := Measure.dirac a)]
    rw [Measure.map_prod_map _ _ measurable_id (unitChange_pair h t).measurable]
    rfl
  have h1 : (ENNReal.ofReal s.p • t.present).map (unitChange_pair h t) =
      ENNReal.ofReal s.p • (unitChange_tile h t).present := by
    rw [Measure.map_smul _ (unitChange_pair h t).measurable.aemeasurable, uc_present]
  have h2 : (ENNReal.ofReal s.p' •
        t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)).map (unitChange_pair h t) =
      ENNReal.ofReal s.p' •
        (unitChange_tile h t).prior.prod
            ((tileGauss (b' * q')).withDensity (unitChange_tile h t).lateIn) := by
    rw [Measure.map_smul _ (unitChange_pair h t).measurable.aemeasurable,
      uc_side_density h t t.lateIn (unitChange_tile h t).lateIn fun x => by
        change t.lateIn ((unitChange_field h).symm (unitChange_field h x)) = t.lateIn x
        rw [MeasurableEquiv.symm_apply_apply]]
    rfl
  have h0 : (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν))).map
      (unitChange_pair h t) =
      (unitChange_tile h t).prior.prod
        ((tileGauss (b' * q')).withDensity ((unitChange_tile h t).absent s ν)) :=
    uc_side_density h t _ _ (uc_absent h t s ν)
  have : SFinite t.present := by unfold Tile.present; infer_instance
  unfold Tile.law
  rw [Measure.map_add _ _ (unitChange_sample h t).measurable,
    Measure.map_add _ _ (unitChange_sample h t).measurable, branch, branch, branch, h1, h2, h0]

/-! #### The centre and the squares -/

private theorem uc_ctr (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) :
    unitChange_sq h (tileCtr b' q') = tileCtr b q := by
  have key : (finCongr h (Fin.ofNat (b' * q') (b' / 2 * q'))) =
      Fin.ofNat (b * q) (b / 2 * q) := by
    apply Fin.ext
    rw [finCongr_apply, Fin.val_cast, Fin.val_ofNat, Fin.val_ofNat, h, hc]
  exact Prod.ext key key

private theorem uc_mem (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (r : ℕ)
    (i : Fin (b' * q') × Fin (b' * q')) :
    i ∈ tileSquare b' q' r ↔ unitChange_sq h i ∈ tileSquare b q r := by
  simp only [tileSquare, Set.mem_ofPred_eq, ← uc_ctr h hc]
  simp [unitChange_sq]

private theorem uc_ctr_iff (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q)
    (i : Fin (b' * q') × Fin (b' * q')) : unitChange_sq h i = tileCtr b q ↔ i = tileCtr b' q' := by
  rw [← uc_ctr h hc, (unitChange_sq h).injective.eq_iff]

omit [NeZero b] [NeZero q] [NeZero b'] [NeZero q'] in
private theorem uc_hop (h : b' * q' = b * q) :
    tileHop (b' * q') = (tileHop (b * q)).submatrix (unitChange_sq h) (unitChange_sq h) := by
  ext i j
  simp [tileHop, unitChange_sq]

/-! #### The exterior condition (29.9) [eq:P34] -/

private theorem uc_squares (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (r : ℕ) :
    (∃ e : ↥(tileSquare b' q' r) ≃ ↥(tileSquare b q r), ∀ a, (e a).val = unitChange_sq h a.val) ∧
      ∃ f : ↥(tileSquare b' q' r)ᶜ ≃ ↥(tileSquare b q r)ᶜ, ∀ a, (f a).val = unitChange_sq h a.val :=
  ⟨⟨(unitChange_sq h).subtypeEquiv fun i => uc_mem h hc r i, fun _ => rfl⟩,
    ⟨(unitChange_sq h).subtypeEquiv fun i => not_congr (uc_mem h hc r i), fun _ => rfl⟩⟩

private theorem uc_pencil (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (s : TileScale)
    (x : TileField (b * q)) (y : ℝ)
    (ein : ↥(tileSquare b' q' (16 * s.chartN)) ≃ ↥(tileSquare b q (16 * s.chartN)))
    (hin : ∀ a, (ein a).val = unitChange_sq h a.val) :
    squarePencil b' q' s (unitChange_field h x) y = (squarePencil b q s x y).submatrix ein ein := by
  classical
  ext a c
  have e3 : tileHop (b' * q') a.val c.val =
      tileHop (b * q) (unitChange_sq h a.val) (unitChange_sq h c.val) :=
        by rw [uc_hop h, Matrix.submatrix_apply]
  simp only [squarePencil, Matrix.submatrix_apply, Matrix.of_apply, hin, e3,
    ein.injective.eq_iff, uc_ctr_iff h hc, uc_field_apply]

private theorem uc_sandwich {α β α' β' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (B : Matrix α β ℝ) (P : Matrix α α ℝ) (e : α' ≃ α) (f : β' ≃ β) :
    (B.submatrix e f).transpose * (P.submatrix e e)⁻¹ * B.submatrix e f =
      (B.transpose * P⁻¹ * B).submatrix f f := by
  rw [Matrix.transpose_submatrix, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

private theorem uc_schur (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (s : TileScale)
    (x : TileField (b * q)) (y : ℝ)
    (ein : ↥(tileSquare b' q' (16 * s.chartN)) ≃ ↥(tileSquare b q (16 * s.chartN)))
    (hin : ∀ a, (ein a).val = unitChange_sq h a.val)
    (eout : ↥(tileSquare b' q' (16 * s.chartN))ᶜ ≃ ↥(tileSquare b q (16 * s.chartN))ᶜ)
    (hout : ∀ a, (eout a).val = unitChange_sq h a.val) :
    squareSchur b' q' s (unitChange_field h x) y = (squareSchur b q s x y).submatrix eout eout := by
  classical
  have hB : (tileHop (b' * q')).submatrix
        (Subtype.val : tileSquare b' q' (16 * s.chartN) → _)
        (Subtype.val : ↥(tileSquare b' q' (16 * s.chartN))ᶜ → _) =
      ((tileHop (b * q)).submatrix (Subtype.val : tileSquare b q (16 * s.chartN) → _)
        (Subtype.val : ↥(tileSquare b q (16 * s.chartN))ᶜ → _)).submatrix ein eout := by
    ext i j
    simp only [uc_hop h, Matrix.submatrix_apply, hin, hout]
  unfold squareSchur
  simp only [hB, uc_pencil h hc s x y ein hin]
  convert uc_sandwich _ (squarePencil b q s x y) ein eout

open scoped Matrix.Norms.L2Operator in
/-- A relabelling of rows and columns does not increase the operator norm. -/
private theorem uc_norm {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (A : Matrix α α ℝ) (e : γ ≃ α) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hn : ∀ v : α → ℝ, ‖WithLp.toLp 2 (v ∘ e)‖ = ‖WithLp.toLp 2 v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp e fun i => ‖v i‖ ^ 2)
  have h1 := A.l2_opNorm_mulVec (WithLp.toLp 2 (WithLp.ofLp x ∘ e.symm))
  have h2 : ‖WithLp.toLp 2 (WithLp.ofLp x ∘ e.symm)‖ = ‖x‖ := by
    rw [← hn]
    exact congrArg (fun v : γ → ℝ => ‖WithLp.toLp 2 v‖) (funext fun i => by simp)
  rw [h2] at h1
  refine le_of_eq_of_le ?_ h1
  change ‖WithLp.toLp 2 ((A.submatrix e e).mulVec (WithLp.ofLp x))‖ =
    ‖WithLp.toLp 2 (A.mulVec (WithLp.ofLp x ∘ e.symm))‖
  rw [Matrix.submatrix_mulVec_equiv, hn]

private theorem uc_exterior (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (t : Tile b q)
    (s : TileScale) (ℓ : t.Lab) (x : TileField (b * q)) (hx : t.ExteriorOK s ℓ x) :
    (unitChange_tile h t).ExteriorOK s ℓ (unitChange_field h x) := by
  classical
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hx y hy
  have hchg : (unitChange_tile h t).chg ℓ y (unitChange_field h x) =
      unitChange_field h (t.chg ℓ y x) := by
    change unitChange_field h (t.chg ℓ y ((unitChange_field h).symm (unitChange_field h x))) = _
    rw [MeasurableEquiv.symm_apply_apply]
  obtain ⟨⟨ein, hin⟩, eout, hout⟩ := uc_squares h hc (16 * s.chartN)
  rw [hchg, uc_pencil h hc s _ _ ein hin, uc_pencil h hc s _ _ ein hin,
    uc_schur h hc s _ _ ein hin eout hout, uc_schur h hc s _ _ ein hin eout hout]
  refine ⟨by rwa [Matrix.det_submatrix_equiv_self], by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
  exact (uc_norm (squareSchur b q s (t.chg ℓ y x) 0 - squareSchur b q s x y)
    eout).trans h3

/-! #### The tile law -/

private theorem uc_isTileLaw (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (t : Tile b q)
    (s : TileScale) (ht : t.IsTileLaw s) : (unitChange_tile h t).IsTileLaw s := by
  have := ht.prior
  have : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  set Φ := unitChange_field h with hΦ
  have hsymm : ∀ (x : TileField (b' * q')) (i : Fin (b' * q') × Fin (b' * q')),
      Φ.symm x (unitChange_sq h i) = x i := uc_field_symm_apply h
  have hcore : ∀ (r : ℕ) (x x' : TileField (b' * q')), (∀ i ∈ tileSquare b' q' r, x i = x' i) →
      ∀ j ∈ tileSquare b q r, Φ.symm x j = Φ.symm x' j := fun r x x' hx j hj => by
    obtain ⟨i, rfl⟩ := (unitChange_sq h).surjective j
    rw [hsymm, hsymm]
    exact hx i ((uc_mem h hc r i).2 hj)
  have hpres := uc_present h t
  have mchg : ∀ y : ℝ, Measurable fun w : t.Lab × TileField (b * q) => t.chg w.1 y w.2 :=
    fun y => ht.meas_chg.comp (measurable_id.prodMk measurable_const)
  have mlint : ∀ f : TileField (b * q) → ENNReal,
      ∫⁻ x, f (Φ.symm x) ∂tileGauss (b' * q') = ∫⁻ x, f x ∂tileGauss (b * q) := fun f =>
    ((uc_gauss h).symm _).lintegral_comp_emb Φ.symm.measurableEmbedding f
  refine
    { M_pos := ht.M_pos
      p_pos := ht.p_pos
      late_nonneg := ht.late_nonneg
      dens_nonneg := ht.dens_nonneg
      small := ht.small
      room := by rw [hc, h]; exact ht.room
      chart_core := ht.chart_core
      prior := ht.prior
      meas_dens := ht.meas_dens.comp
        (measurable_fst.prodMk (Φ.symm.measurable.comp measurable_snd))
      sup_dens := fun _ => ht.sup_dens _
      mass := ?_
      core_dens := fun ℓ x x' hx => ht.core_dens ℓ _ _ (hcore _ x x' hx)
      meas_chg := ?_
      meas_shift := ht.meas_shift.comp
        (measurable_fst.prodMk (Φ.symm.measurable.comp measurable_snd))
      sup_shift := fun y hy _ => ht.sup_shift y hy _
      core_shift := fun y hy x x' hx => ht.core_shift y hy _ _ (hcore _ x x' hx)
      shift_law := ?_
      literal := ?_
      moves := ?_
      exterior := ?_
      meas_late := ⟨ht.meas_late.1.comp Φ.symm.measurable, ht.meas_late.2.comp Φ.symm.measurable⟩
      sup_late := fun _ => ht.sup_late _
      mass_late := ⟨(mlint _).trans ht.mass_late.1, (mlint _).trans ht.mass_late.2⟩
      core_late := fun x x' hx => ht.core_late _ _ (hcore _ x x' hx) }
  · rw [hpres, Measure.map_apply (unitChange_pair h t).measurable MeasurableSet.univ,
    Set.preimage_univ,
      ht.mass]
  · exact Φ.measurable.comp (ht.meas_chg.comp
      ((measurable_fst.fst.prodMk (Φ.symm.measurable.comp measurable_fst.snd)).prodMk
        measurable_snd))
  · intro y hy
    have m1 : Measurable fun w : (unitChange_tile h t).Lab × TileField (b' * q') =>
        (unitChange_tile h t).chg w.1 y w.2 :=
      Φ.measurable.comp ((mchg y).comp
        (measurable_fst.prodMk (Φ.symm.measurable.comp measurable_snd)))
    have e1 : (fun w : (unitChange_tile h t).Lab × TileField (b' * q') =>
        (unitChange_tile h t).chg w.1 y w.2) ∘
        (unitChange_pair h t) = Φ ∘ fun w => t.chg w.1 y w.2 := by
      funext w
      change Φ (t.chg w.1 y (Φ.symm (Φ w.2))) = Φ (t.chg w.1 y w.2)
      rw [MeasurableEquiv.symm_apply_apply]
    rw [hpres, Measure.map_map m1 (unitChange_pair h t).measurable, e1,
      ← Measure.map_map Φ.measurable (mchg y), ht.shift_law y hy]
    refine uc_wd Φ (uc_gauss h) _ _ fun x => ?_
    change t.shiftDens y (Φ.symm (Φ x)) = t.shiftDens y x
    rw [MeasurableEquiv.symm_apply_apply]
  · intro hf ℓ y x
    change Φ (t.chg ℓ y (Φ.symm x)) = x + Pi.single (tileCtr b' q') (Real.sqrt s.M * y)
    funext i
    have e : t.chg ℓ y (Φ.symm x) =
        Φ.symm x + Pi.single (tileCtr b q) (Real.sqrt s.M * y) := ht.literal hf ℓ y _
    rw [hΦ, uc_field_apply, ← hΦ, e, Pi.add_apply, Pi.add_apply, hsymm]
    simp only [Pi.single_apply, uc_ctr_iff h hc]
  · intro hf ℓ y x hy
    obtain ⟨h1, h2⟩ := ht.moves hf ℓ y (Φ.symm x) hy
    have happ : ∀ i, (unitChange_tile h t).chg ℓ y x i = t.chg ℓ y (Φ.symm x) (unitChange_sq h i) :=
      fun _ => rfl
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [happ, h1 _ fun hmem => hi ((uc_mem h hc _ i).2 hmem), hsymm]
    · have hsum : ∑ i, ((unitChange_tile h t).chg ℓ y x i - x i) ^ 2 =
          ∑ j, (t.chg ℓ y (Φ.symm x) j - Φ.symm x j) ^ 2 := by
        rw [← Equiv.sum_comp (unitChange_sq h)]
        exact Finset.sum_congr rfl fun i _ => by rw [happ, hsymm]
      rw [hsum]
      exact h2
  · intro hf
    refine le_trans ?_ (ht.exterior hf)
    rw [hpres, MeasurableEquiv.map_apply]
    refine measure_mono fun w hw hok => hw ?_
    exact uc_exterior h hc t s w.1 w.2 hok

/-! #### The local incident average (44.2) [eq:A3] -/

open scoped ComplexOrder in
private theorem uc_isExterior (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (s : TileScale)
    (Z : Matrix (Fin (b' * q') × Fin (b' * q')) (Fin (b' * q') × Fin (b' * q')) ℂ)
    (g : Fin (b' * q') × Fin (b' * q') → ℂ) (hZ : IsExterior s Z g) :
    IsExterior (b := b) (q := q) s (Z.submatrix (unitChange_sq h).symm (unitChange_sq h).symm)
      (g ∘ (unitChange_sq h).symm) := by
  have hmem : ∀ i ∈ tileSquare b q s.rc, (unitChange_sq h).symm i ∈ tileSquare b' q' s.rc :=
    fun i hi => (uc_mem h hc _ _).2 (by rwa [Equiv.apply_symm_apply])
  refine
    { symm := by rw [Matrix.transpose_submatrix, hZ.symm]
      core := fun i hi j => hZ.core _ (hmem i hi) _
      source := fun i hi => hZ.source _ (hmem i hi)
      passive := ?_ }
  have e : (2 * Complex.I)⁻¹ •
    ((Z.submatrix (unitChange_sq h).symm (unitChange_sq h).symm).conjTranspose -
          Z.submatrix (unitChange_sq h).symm (unitChange_sq h).symm) -
        Matrix.vecMulVec (g ∘ (unitChange_sq h).symm) (star (g ∘ (unitChange_sq h).symm)) =
      ((2 * Complex.I)⁻¹ • (Z.conjTranspose - Z) -
        Matrix.vecMulVec g (star g)).submatrix (unitChange_sq h).symm (unitChange_sq h).symm := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [e]
  exact hZ.passive.submatrix (unitChange_sq h).symm

private theorem uc_localG (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (s : TileScale)
    (x : TileField (b * q)) (y a : ℝ)
    (Z : Matrix (Fin (b' * q') × Fin (b' * q')) (Fin (b' * q') × Fin (b' * q')) ℂ) :
    localG s (unitChange_field h x) y a Z =
      (localG s x y a (Z.submatrix (unitChange_sq h).symm (unitChange_sq h).symm)).submatrix
        (unitChange_sq h) (unitChange_sq h) := by
  unfold localG
  rw [← Matrix.inv_submatrix_equiv]
  refine congrArg Inv.inv ?_
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, (unitChange_sq h).injective.eq_iff,
    uc_ctr_iff h hc, uc_field_apply, Equiv.symm_apply_apply, uc_hop h]

private theorem uc_incident (h : b' * q' = b * q) (hc : b' / 2 * q' = b / 2 * q) (t : Tile b q)
    [SFinite t.prior] (s : TileScale) (χ : ℝ → ℝ) (A τ ξ ε θ δ : ℝ) (n : ℕ)
    (H : LocalIncident χ s A τ ξ ε θ δ t n) :
    LocalIncident χ s A τ ξ ε θ δ (unitChange_tile h t) n := by
  intro r hr Z g hZ β a G o amp μ avg
  have H' := H r hr _ _ (uc_isExterior h hc s Z g hZ)
  set G₀ := fun (w : t.Lab × TileField (b * q)) (y : ℝ) =>
    localG s w.2 y a (Z.submatrix (unitChange_sq h).symm (unitChange_sq h).symm) with hG₀
  have hG : ∀ (w : t.Lab × TileField (b * q)) (y : ℝ),
      G (unitChange_pair h t w) y = (G₀ w y).submatrix (unitChange_sq h) (unitChange_sq h) :=
    fun w y => uc_localG h hc s w.2 y a Z
  have ho : unitChange_sq h o = tileCtr b q := uc_ctr h hc
  have hGo : ∀ (w : t.Lab × TileField (b * q)) (y : ℝ),
      G (unitChange_pair h t w) y o o = G₀ w y (tileCtr b q) (tileCtr b q) := fun w y => by
    rw [hG, Matrix.submatrix_apply, ho]
  have hamp : ∀ (w : t.Lab × TileField (b * q)) (y : ℝ), amp (unitChange_pair h t w) y =
      4 * a * ‖∑ j, G₀ w y (tileCtr b q) j * (g ∘ (unitChange_sq h).symm) j‖ ^ 2 := fun w y => by
    have hsum : ∑ j, G (unitChange_pair h t w) y o j * g j =
        ∑ j, G₀ w y (tileCtr b q) j * (g ∘ (unitChange_sq h).symm) j := by
      rw [← Equiv.sum_comp (unitChange_sq h)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hG, Matrix.submatrix_apply, ho, Function.comp_apply, Equiv.symm_apply_apply]
    simp only [amp, hsum]
  have hav : ∀ f : (unitChange_tile h t).Lab × TileField (b' * q') → ℝ → ℝ,
      avg f = ∫ w, ∫ y, f (unitChange_pair h t w) y ∂partialShift χ A (s.p * β) (n - r)
          ∂t.present :=
    fun f => by
      simp only [avg, uc_present h t]
      exact integral_map_equiv _ _
  simp only [hav, hamp, μ, hGo]
  exact H'

/-! #### Sites, centres and contacts -/

private theorem uc_val_contact {N : ℕ} [NeZero N] (u : ZMod N) :
    ((u.val * q : ℕ) : ZMod (N * q)).val = u.val * q :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))

private theorem uc_contact_injective (N : ℕ) [NeZero N] :
    Function.Injective (contactSite N q) := by
  intro x y h
  have key : ∀ u v : ZMod N, ((u.val * q : ℕ) : ZMod (N * q)) = ((v.val * q : ℕ) : ZMod (N * q)) →
      u = v := fun u v h => by
    have := congrArg ZMod.val h
    rw [uc_val_contact, uc_val_contact] at this
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) this)
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

private theorem uc_chord (N : ℕ) [NeZero N] (z z' : Site N) :
    chordSq (N * q) (contactSite N q z) (contactSite N q z') = (q : ℝ) ^ 2 * chordSq N z z' := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have key : ∀ u : ZMod N, 2 * Real.pi * ((u.val * q : ℕ) : ℝ) / ((N * q : ℕ) : ℝ) =
      2 * Real.pi * (u.val : ℝ) / N := fun u => by
    push_cast
    field_simp
  simp only [chordSq, contactSite, uc_val_contact, key]
  push_cast
  ring

omit [NeZero q] in
private theorem uc_centre (m : ℕ) [NeZero m] (c : Site m) :
    ∃ z : Site (b * m), contactSite (b * m) q z = centreSite b q m c := by
  have hlt : ∀ u : ZMod m, u.val * b + b / 2 < b * m := fun u => by
    have h1 : (u.val + 1) * b ≤ m * b := Nat.mul_le_mul_right _ (ZMod.val_lt u)
    have h2 : b / 2 < b := Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two
    rw [Nat.add_mul, one_mul, Nat.mul_comm m] at h1
    omega
  have key : ∀ u : ZMod m,
      ((((u.val * b + b / 2 : ℕ) : ZMod (b * m)).val * q : ℕ) : ZMod (b * m * q)) =
        ((u.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) := fun u => by
    rw [ZMod.val_natCast_of_lt (hlt u)]
    exact congrArg _ (by ring)
  exact ⟨(((c.1.val * b + b / 2 : ℕ) : ZMod (b * m)), ((c.2.val * b + b / 2 : ℕ) : ZMod (b * m))),
    Prod.ext (key _) (key _)⟩

/-- A site with a strength at time zero is a contact position. -/
private theorem uc_off_range (m : ℕ) [NeZero m] (f : Site m → ℝ) (x : Site (b * m * q))
    (hx : x ∉ Set.range (contactSite (b * m) q)) : atCentres b q m f x = 0 := by
  unfold atCentres
  refine ite_eq_right fun h => hx ?_
  have hc : b / 2 * q < b * q := Nat.mul_lt_mul_of_pos_right
    (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two) (Nat.pos_of_neZero q)
  have key : ∀ u : ZMod (b * m * q),
      Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) (b / 2 * q) →
      u = (((((u.val / (b * q) : ℕ) : ZMod m).val * (b * q) + b / 2 * q : ℕ)) :
        ZMod (b * m * q)) := fun u hu => by
    have h1 := congrArg Fin.val hu
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hc] at h1
    have h2 : u.val / (b * q) < m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt h2, ← h1, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have hx' : x = centreSite b q m (tileOf b q m x) :=
    Prod.ext (key _ (congrArg Prod.fst h)) (key _ (congrArg Prod.snd h))
  obtain ⟨z, hz⟩ := uc_centre (b := b) (q := q) m (tileOf b q m x)
  exact ⟨z, hz.trans hx'.symm⟩

/-- The energy on the torus of sites is `q²` times the energy on the torus of units. -/
private theorem uc_trans (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample)
    (hu : IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det) :
    transEnergy (startSites s t m w) = (q : ℝ) ^ 2 * transEnergy (startUnits s t m w) := by
  have hκ := uc_contact_injective (q := q) (b * m)
  have hentry : ∀ z z' : Site (b * m), (startUnits s t m w - 1) z z' =
      (startSites s t m w - 1) (contactSite (b * m) q z) (contactSite (b * m) q z') :=
    fun z z' => by
      have h := (scatMatrix_contactHam (contactSite (b * m) q) hκ s.E (startHam s t m w)
        (atCentres b q m (startStr s w)) (uc_off_range m _) hu z z').2
      unfold startUnits startSites
      rw [Matrix.sub_apply, Matrix.sub_apply]
      exact congrArg₂ (· - ·) h (by simp only [Matrix.one_apply, hκ.eq_iff])
  set κ := contactSite (b * m) q with hκdef
  have h0 : ∀ x y : Site (b * m * q), x ∉ Set.range κ ∨ y ∉ Set.range κ →
      ‖(startSites s t m w - 1) x y‖ ^ 2 * chordSq (b * m * q) x y = 0 := fun x y h => by
    have : (startSites s t m w - 1) x y = 0 := by
      unfold startSites
      rcases h with h | h <;>
        simp [scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, uc_off_range m _ _ h]
    rw [this, norm_zero]
    ring
  unfold transEnergy
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective κ hκ _ _ (fun x hx => Finset.sum_eq_zero fun y _ =>
    h0 x y (Or.inl hx)) fun z => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective κ hκ _ _ (fun y hy => h0 _ y (Or.inr hy)) fun z' => ?_
  rw [hentry z z', hκdef, uc_chord]
  ring

/-! #### Almost sure invertibility off the contacts -/

private theorem uc_pi_ac {β : Type*} [MeasurableSpace β] {μ ν : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ ≪ ν) (α : Type*) [Fintype α] :
    (Measure.pi fun _ : α => μ) ≪ Measure.pi fun _ : α => ν := by
  have hfin : ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
    intro n
    induction n with
    | zero =>
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), Measure.pi_of_empty (fun _ : Fin 0 => ν)]
    | succ n ih =>
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _).map_eq,
        ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _).map_eq]
      exact (h.prod ih).map (MeasurableEquiv.measurable _)
  rw [← (measurePreserving_piCongrLeft (fun _ : α => μ) (Fintype.equivFin α).symm).map_eq,
    ← (measurePreserving_piCongrLeft (fun _ : α => ν) (Fintype.equivFin α).symm).map_eq]
  exact (hfin _).map (MeasurableEquiv.measurable _)

/-- The law of one tile is finite for every measure of central shifts. -/
private theorem uc_law_finite {s : TileScale} {t : Tile b q} (ht : t.IsTileLaw s)
    (ν : Measure ℝ) : IsFiniteMeasure (t.law s ν) := by
  have := ht.prior
  have : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity t.lateIn) :=
    isFiniteMeasure_withDensity (by rw [ht.mass_late.1]; exact ENNReal.one_ne_top)
  have : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal s.p' •
      t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold Tile.law
  infer_instance

/-- The field of one tile has a density, for every measure of central shifts. -/
private theorem uc_field_ac {s : TileScale} {t : Tile b q} (ht : t.IsTileLaw s) (ν : Measure ℝ) :
    (t.law s ν).map (fun x => x.2.2) ≪ tileGauss (b * q) := by
  have := ht.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hm : Measurable fun x : t.Sample => x.2.2 := measurable_snd.comp measurable_snd
  have hset : (fun x : t.Sample => x.2.2) ⁻¹' S = Set.univ ×ˢ (Set.univ ×ˢ S) := by
    ext
    simp
  have key : ∀ (a : Fin 3) (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      m ≪ t.prior.prod (tileGauss (b * q)) →
      ((Measure.dirac a).prod m) (Set.univ ×ˢ (Set.univ ×ˢ S)) = 0 := fun a m _ hac => by
    rw [Measure.prod_prod, hac (by rw [Measure.prod_prod, h0, mul_zero]), mul_zero]
  have h1 : ENNReal.ofReal s.p • t.present ≪ t.prior.prod (tileGauss (b * q)) :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have h2 : ENNReal.ofReal s.p' • t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn) ≪
      t.prior.prod (tileGauss (b * q)) :=
    (Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)).smul_left _
  have h3 : t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν)) ≪
      t.prior.prod (tileGauss (b * q)) :=
    Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)
  have : SFinite t.present := by unfold Tile.present; infer_instance
  rw [Measure.map_apply hm hS, hset]
  unfold Tile.law
  rw [add_apply, add_apply, key 1 _ h1, key 2 _ h2, key 0 _ h3, add_zero,
    add_zero]

/-- The block of `H - E` off the contacts is almost surely invertible, for every measure of central
shifts. -/
private theorem uc_offBlock_ae {s : TileScale} {t : Tile b q} (ht : t.IsTileLaw s)
    (ν : Measure ℝ) (m : ℕ) [NeZero m] :
    ∀ᵐ w ∂startLaw s t ν m,
      IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det := by
  classical
  have := uc_law_finite ht ν
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := inferInstance
  set κ := contactSite (b * m) q with hκ
  set C : Matrix ↥(Set.range κ)ᶜ ↥(Set.range κ)ᶜ ℂ := Matrix.of fun x y =>
    (((torusHam (b * m * q) 0 x.val y.val : ℝ)) : ℂ) with hC
  set e : ↥(Set.range κ)ᶜ → Site m × (Fin (b * q) × Fin (b * q)) :=
    fun x => (tileOf b q m x.val, tilePos b q m x.val) with he
  have heinj : Function.Injective e := by
    intro x y hxy
    have h1 : tileOf b q m x.val = tileOf b q m y.val := congrArg Prod.fst hxy
    have h2 : tilePos b q m x.val = tilePos b q m y.val := congrArg Prod.snd hxy
    have key : ∀ u v : ZMod (b * m * q),
        ((u.val / (b * q) : ℕ) : ZMod m) = ((v.val / (b * q) : ℕ) : ZMod m) →
        Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) v.val → u = v := fun u v hd hr => by
      have hlt : ∀ z : ZMod (b * m * q), z.val / (b * q) < m := fun z =>
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt z) (by ring))
      have hd' := congrArg ZMod.val hd
      rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at hd'
      have hr' := congrArg Fin.val hr
      rw [Fin.val_ofNat, Fin.val_ofNat] at hr'
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod u.val (b * q), ← Nat.div_add_mod v.val (b * q), hd', hr']
    exact Subtype.ext (Prod.ext (key _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (key _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2)))
  -- the coordinates of the field off the contacts
  set Φ : (Site m → t.Sample) → (↥(Set.range κ)ᶜ → ℝ) :=
    fun w x => (w (e x).1).2.2 (e x).2 with hΦ
  set cur : (Site m → TileField (b * q)) → Site m × (Fin (b * q) × Fin (b * q)) → ℝ :=
    fun z i => z i.1 i.2 with hcur
  have mcur : Measurable cur :=
    Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  have hcurry : (Measure.pi fun _ : Site m => tileGauss (b * q)).map cur =
      Measure.pi fun _ : Site m × (Fin (b * q) × Fin (b * q)) =>
        ProbabilityTheory.gaussianReal 0 1 := by
    refine (Measure.pi_eq fun S hS => ?_).symm
    rw [Measure.map_apply mcur (.univ_pi hS)]
    have : cur ⁻¹' Set.univ.pi S =
        Set.univ.pi fun a => Set.univ.pi fun b => S (a, b) := by
      ext z
      simp only [hcur, Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
    rw [this, Measure.pi_pi]
    unfold tileGauss
    simp only [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Site m × (Fin (b * q) × Fin (b * q)) =>
      ProbabilityTheory.gaussianReal 0 1 (S p)).symm
  have : Fintype ↥(Set.range e)ᶜ := Fintype.ofFinite _
  set e' := ((Equiv.ofInjective e heinj).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e)) with he'
  have hrestr : MeasurePreserving (fun (z : _ → ℝ) x => z (e x))
      (Measure.pi fun _ : Site m × (Fin (b * q) × Fin (b * q)) =>
        ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : ↥(Set.range κ)ᶜ => ProbabilityTheory.gaussianReal 0 1) := by
    have h1 := (measurePreserving_piCongrLeft
      (fun _ : Site m × (Fin (b * q) × Fin (b * q)) =>
        ProbabilityTheory.gaussianReal 0 1) e').symm _
    have h2 := measurePreserving_sumPiEquivProdPi
      (fun _ : ↥(Set.range κ)ᶜ ⊕ ↥(Set.range e)ᶜ => ProbabilityTheory.gaussianReal 0 1)
    have h3 := (measurePreserving_fst
      (μ := Measure.pi fun _ : ↥(Set.range κ)ᶜ => ProbabilityTheory.gaussianReal 0 1)
      (ν := Measure.pi fun _ : ↥(Set.range e)ᶜ => ProbabilityTheory.gaussianReal 0 1)).comp
        (h2.comp h1)
    have e2 : (Prod.fst ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e').symm) = fun z x => z (e x) := by
      funext z x
      change z (e' (Sum.inl x)) = z (e x)
      exact congrArg z (by simp [he'])
    rwa [e2] at h3
  -- the law of these coordinates has a density
  have mf : Measurable fun x : t.Sample => x.2.2 := measurable_snd.comp measurable_snd
  set μ := (t.law s ν).map fun x => x.2.2 with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have mfields : Measurable fun (w : Site m → t.Sample) c => (w c).2.2 :=
    Measurable.of_eval fun c => mf.comp (measurable_pi_apply c)
  have hfields : (startLaw s t ν m).map (fun w c => (w c).2.2) = Measure.pi fun _ : Site m => μ :=
    Measure.pi_map_pi fun _ => mf.aemeasurable
  have mΦ : Measurable Φ := hrestr.measurable.comp (mcur.comp mfields)
  have hac : (startLaw s t ν m).map Φ ≪
      Measure.pi fun _ : ↥(Set.range κ)ᶜ => ProbabilityTheory.gaussianReal 0 1 := by
    have e1 : (startLaw s t ν m).map Φ = ((Measure.pi fun _ : Site m => μ).map cur).map
        fun z x => z (e x) := by
      rw [← hfields, Measure.map_map mcur mfields,
        Measure.map_map hrestr.measurable (mcur.comp mfields)]
      rfl
    rw [e1, ← hrestr.map_eq, ← hcurry]
    exact ((uc_pi_ac (uc_field_ac ht ν) (Site m)).map mcur).map hrestr.measurable
  have hsM : (Real.sqrt s.M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 ht.M_pos).ne'
  have hg := Anderson2D.finite_ae_isUnit_det (C - (s.E : ℂ) • 1) hsM
  refine (ae_of_ae_map mΦ.aemeasurable (hac.ae_le hg)).mono fun w hw => ?_
  have hmat : (offBlock κ s.E (startHam s t m w)).map (Complex.ofRealHom : ℝ → ℂ) =
      (C - (s.E : ℂ) • 1) +
        Matrix.diagonal (fun x => (((Real.sqrt s.M)⁻¹ * Φ w x : ℝ) : ℂ)) := by
    ext x y
    have h1 : startHam s t m w x.val y.val = torusHam (b * m * q) 0 x.val y.val +
        if x.val = y.val then gluePot b q m s.M (fun c => (w c).2.2) x.val else 0 := by
      simp only [startHam, torusHam, Matrix.add_apply, Matrix.diagonal_apply, Pi.zero_apply,
        ite_self, add_zero]
    by_cases hxy : x = y
    · subst hxy
      simp [offBlock, hC, h1, gluePot, hΦ, he, div_eq_inv_mul]
      ring
    · have hv : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
      simp [offBlock, hC, h1, hv, hxy, Matrix.one_apply_ne hxy]
  rw [isUnit_iff_ne_zero]
  intro h0
  apply hw.ne_zero
  rw [← hmat]
  have := RingHom.map_det Complex.ofRealHom (offBlock κ s.E (startHam s t m w))
  rw [h0, map_zero] at this
  exact this.symm

end Relabel

/-! ### The torus of sites under an equality of sides -/

private theorem uc_torus {L L' : ℕ} [NeZero L] [NeZero L'] (h : L' = L) :
    ∃ κ : Site L' ≃ Site L, (∀ x, (κ x).1.val = x.1.val ∧ (κ x).2.val = x.2.val) ∧
      (∀ x y, torusDist (κ x) (κ y) = torusDist x y) ∧
      (∀ S : Matrix (Site L) (Site L) ℂ, transEnergy (S.submatrix κ κ) = transEnergy S) ∧
      ∀ (v a : Site L → ℝ) (E : ℝ),
        scatResolvent (torusHam L' (v ∘ κ)) (a ∘ κ) E 0 =
            (scatResolvent (torusHam L v) a E 0).submatrix κ κ ∧
          scatMatrix (torusHam L' (v ∘ κ)) (a ∘ κ) E 0 =
            (scatMatrix (torusHam L v) a E 0).submatrix κ κ := by
  subst h
  refine ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun S => ?_, fun v a E => ?_⟩
  · rw [Equiv.coe_refl, Matrix.submatrix_id_id]
  · simp only [Equiv.coe_refl, Function.comp_id, Matrix.submatrix_id_id, and_self]

/-! ### The change of the unit -/

/-- The change of the unit from one site to `q` sites for a tile of `100 q` sites (§66.2): the same
law as a tile of `100` units, with the same local incident averages, the same energies, and the same
screen at the mesh per unit. -/
theorem exists_unit_change {q : ℕ} [NeZero q] (s : TileScale) (t : Tile (100 * q) 1)
    (h : t.IsTileLaw s) : ∃ t' : Tile 100 q, t'.IsTileLaw s ∧
      (∀ (χ : ℝ → ℝ) (A τ ξ ε θ δ : ℝ) (n : ℕ), LocalIncident χ s A τ ξ ε θ δ t n →
        LocalIncident χ s A τ ξ ε θ δ t' n) ∧
      ∀ (ν : Measure ℝ) (m : ℕ) [NeZero m], startEnergy s t' ν m = startEnergy s t ν m ∧
        ∀ h' Pe η δ : ℝ, LayerScreen s t ν m h' Pe η δ → LayerScreen s t' ν m (h' * q) Pe η δ := by
  have hside : 100 * q = 100 * q * 1 := (mul_one _).symm
  have hctr : 100 / 2 * q = 100 * q / 2 * 1 := by omega
  have hprior := h.prior
  have ht' := uc_isTileLaw hside hctr t s h
  refine ⟨unitChange_tile hside t, ht', fun χ A τ ξ ε θ δ n H =>
    uc_incident hside hctr t s χ A τ ξ ε θ δ n H, fun ν m _ => ?_⟩
  obtain ⟨κ, hval, hdist, henergy, hscat⟩ :=
    uc_torus (L := 100 * q * m * 1) (L' := 100 * m * q) (by ring)
  have := uc_law_finite h ν
  have := uc_law_finite ht' ν
  -- the samples of all tiles
  set Λ : (Site m → t.Sample) ≃ᵐ (Site m → (unitChange_tile hside t).Sample) :=
    MeasurableEquiv.piCongrRight fun _ => unitChange_sample hside t with hΛ
  have hmp : MeasurePreserving Λ (startLaw s t ν m) (startLaw s (unitChange_tile hside t) ν m) :=
    measurePreserving_pi (fun _ : Site m => t.law s ν) (fun _ => (unitChange_tile hside t).law s ν)
      fun _ => ⟨(unitChange_sample hside t).measurable, (uc_law hside t s ν).symm⟩
  have hint : ∀ f : (Site m → (unitChange_tile hside t).Sample) → ℝ,
      ∫ w, f w ∂startLaw s (unitChange_tile hside t) ν m = ∫ w, f (Λ w) ∂startLaw s t ν m :=
    fun f => (hmp.integral_comp' f).symm
  have hpot : ∀ w : Site m → t.Sample,
      gluePot 100 q m s.M (fun c => (Λ w c).2.2) =
        gluePot (100 * q) 1 m s.M (fun c => (w c).2.2) ∘ κ := by
    intro w
    funext x
    have h1 : tileOf (100 * q) 1 m (κ x) = tileOf 100 q m x := by
      simp only [tileOf, (hval x).1, (hval x).2, mul_one]
    have h2 : tilePos (100 * q) 1 m (κ x) = unitChange_sq hside (tilePos 100 q m x) := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [tilePos, unitChange_sq, (hval x).1, (hval x).2]
    have h3 : (Λ w (tileOf 100 q m x)).2.2 =
        unitChange_field hside (w (tileOf 100 q m x)).2.2 := uc_sample_field hside t _
    simp only [gluePot, Function.comp_apply, h1, h2, h3, uc_field_apply]
  have hcen : ∀ x : Site (100 * m * q), tilePos (100 * q) 1 m (κ x) = tileCtr (100 * q) 1 ↔
      tilePos 100 q m x = tileCtr 100 q := by
    intro x
    have h2 : tilePos (100 * q) 1 m (κ x) = unitChange_sq hside (tilePos 100 q m x) := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [tilePos, unitChange_sq, (hval x).1, (hval x).2]
    rw [h2, uc_ctr_iff hside hctr]
  have hstr : ∀ w : Site m → t.Sample,
      atCentres 100 q m (startStr s (Λ w)) = atCentres (100 * q) 1 m (startStr s w) ∘ κ := by
    intro w
    funext x
    have h1 : tileOf (100 * q) 1 m (κ x) = tileOf 100 q m x := by
      simp only [tileOf, (hval x).1, (hval x).2, mul_one]
    have h3 : startStr s (Λ w) (tileOf 100 q m x) = startStr s w (tileOf 100 q m x) :=
      uc_startStr hside t s w _
    simp only [atCentres, Function.comp_apply, h1, h3, hcen x]
  have hham : ∀ w : Site m → t.Sample, startHam s (unitChange_tile hside t) m (Λ w) =
      torusHam (100 * m * q) (gluePot (100 * q) 1 m s.M (fun c => (w c).2.2) ∘ κ) := by
    intro w
    unfold startHam
    rw [hpot]
  have hsites : ∀ w : Site m → t.Sample, startSites s (unitChange_tile hside t) m (Λ w) =
      (startSites s t m w).submatrix κ κ := by
    intro w
    unfold startSites
    rw [hham, hstr]
    exact (hscat _ _ _).2
  have hprobe : ∀ (w : Site m → t.Sample) (x y : Site (100 * m * q)),
      startProbe s (unitChange_tile hside t) m x y (Λ w) =
        (startProbe s t m (κ x) (κ y) w).submatrix κ κ := by
    intro w x y
    have hsingle : ∀ z : Site (100 * m * q),
        (Pi.single (κ z) 1 : Site (100 * q * m * 1) → ℝ) ∘ κ = Pi.single z 1 := fun z => by
      funext v
      simp only [Function.comp_apply, Pi.single_apply, κ.injective.eq_iff]
    have ha : atCentres 100 q m (startStr s (Λ w)) + Pi.single x 1 + Pi.single y 1 =
        (atCentres (100 * q) 1 m (startStr s w) + Pi.single (κ x) 1 + Pi.single (κ y) 1) ∘ κ := by
      rw [hstr, ← hsingle x, ← hsingle y]
      rfl
    unfold startProbe
    rw [hham, ha]
    exact (hscat _ _ _).1
  refine ⟨?_, fun h' Pe η δ H => ?_⟩
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h' : ∀ᵐ w ∂startLaw s t ν m, transEnergy (startUnits s (unitChange_tile hside t) m (Λ w)) =
        transEnergy (startUnits s t m w) / (q : ℝ) ^ 2 := by
      filter_upwards [hmp.quasiMeasurePreserving.ae (uc_offBlock_ae ht' ν m)] with w hw
      have hu : IsUnit (offBlock (contactSite (100 * q * m) 1) s.E (startHam s t m w)).det := by
        have hsur : Function.Surjective (contactSite (100 * q * m) 1) := by
          have e : Site (100 * q * m) ≃ Site (100 * q * m * 1) :=
            (Equiv.prodCongr (ZMod.ringEquivCongr (mul_one _).symm).toEquiv
              (ZMod.ringEquivCongr (mul_one _).symm).toEquiv)
          exact (Finite.injective_iff_surjective_of_equiv e).1
            (uc_contact_injective (q := 1) (100 * q * m))
        have : IsEmpty ↥(Set.range (contactSite (100 * q * m) 1))ᶜ := by
          rw [hsur.range_eq, Set.compl_univ]
          infer_instance
        rw [Matrix.det_isEmpty]
        exact isUnit_one
      have h1 := uc_trans s (unitChange_tile hside t) m (Λ w) hw
      have h2 := uc_trans s t m w hu
      rw [hsites, henergy, h2, Nat.cast_one, one_pow, one_mul] at h1
      rw [h1]
      field_simp
    unfold startEnergy
    rw [hint, integral_congr_ae h', integral_div]
    push_cast
    field_simp
  · have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
    have hud : ∀ x y : Site (100 * m * q),
        unitDist (b := 100 * q) (q := 1) (m := m) (κ x) (κ y) =
          q * unitDist (b := 100) (q := q) (m := m) x y := fun x y => by
      unfold unitDist
      rw [hdist, Nat.cast_one, div_one]
      field_simp
    have hcentre : ∀ c : Site m, κ (centreSite 100 q m c) = centreSite (100 * q) 1 m c := by
      intro c
      have h50 : 100 * q / 2 * 1 = 100 / 2 * q := by omega
      have key : ∀ n : ℕ, ((n : ℕ) : ZMod (100 * m * q)).val =
          ((n : ℕ) : ZMod (100 * q * m * 1)).val := fun n => by
        rw [ZMod.val_natCast, ZMod.val_natCast, show 100 * m * q = 100 * q * m * 1 by ring]
      refine Prod.ext (ZMod.val_injective _ ?_) (ZMod.val_injective _ ?_)
      · rw [(hval _).1]
        simp only [centreSite, h50, mul_one]
        rw [key, mul_one]
      · rw [(hval _).2]
        simp only [centreSite, h50, mul_one]
        rw [key, mul_one]
    have hS1 : ∀ (w : Site m → t.Sample) (x y : Site (100 * m * q)),
        (startSites s (unitChange_tile hside t) m (Λ w) - 1) x y =
          (startSites s t m w - 1) (κ x) (κ y) := fun w x y => by
      rw [hsites, Matrix.sub_apply, Matrix.sub_apply, Matrix.submatrix_apply]
      simp only [Matrix.one_apply, κ.injective.eq_iff]
    have hcond : ∀ (k : ℕ) (x y : Site (100 * m * q)),
        ((k + 1) * (100 : ℕ) : ℝ) ≤ unitDist (b := 100) (q := q) (m := m) x y ↔
          ((k + 1) * (100 * q : ℕ) : ℝ) ≤
            unitDist (b := 100 * q) (q := 1) (m := m) (κ x) (κ y) := fun k x y => by
      rw [hud, show ((k + 1) * (100 * q : ℕ) : ℝ) = q * (((k : ℝ) + 1) * (100 : ℕ)) by
        push_cast; ring]
      exact (mul_le_mul_iff_of_pos_left hqpos).symm
    constructor
    · intro c
      rw [hint]
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_)) (H.moment c)
      refine Fintype.sum_equiv κ _ _ fun y => ?_
      rw [hS1, hcentre]
      congr 2
      rw [← hcentre, hud]
      ring
    · intro c k hk
      rw [hint]
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_)) (H.layer c k hk)
      refine Fintype.sum_equiv κ _ _ fun y => ?_
      rw [← hcentre]
      refine if_congr (hcond k _ _) ?_ rfl
      rw [hsites, Matrix.submatrix_apply]
    · intro x y k hk hd
      rw [hint]
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_))
        (H.probes (κ x) (κ y) k hk ((hcond k x y).1 hd))
      beta_reduce
      rw [hprobe, Matrix.submatrix_apply]

end AndersonEdge
