module

public import AndersonEdge.Removal.EarlyRemoval
public import AndersonEdge.Removal.TileInputs

/-!
# The time-zero state of a tile law

The scattering matrix of a tile law before every closure, on the torus of sites and on the torus of
units, its energy, the screen of §51 and §61 in units of `q` sites, and the properties of a tile
that §§60–66 use together.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

section Start

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The strengths at the centres before every closure: `p` for a mark, `σ'` for a contact of the
second alternative. -/
def startStr (s : TileScale) {t : Tile b q} {m : ℕ} (w : Site m → t.Sample) (c : Site m) : ℝ :=
  if (w c).1 = 1 then s.p else if (w c).1 = 2 then s.σ' else 0

/-- The Hamiltonian on the torus of sites. -/
def startHam (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (w : Site m → t.Sample) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ :=
  torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2)

/-- The scattering matrix on the torus of sites. -/
def startSites (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (w : Site m → t.Sample) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatMatrix (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0

/-- The inverse with two added unit probes at the sites `x` and `y`. -/
def startProbe (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (x y : Site (b * m * q))
    (w : Site m → t.Sample) : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatResolvent (startHam s t m w)
    (atCentres b q m (startStr s w) + Pi.single x 1 + Pi.single y 1) s.E 0

/-- The scattering matrix on the torus of units, of side `N = b m`. -/
def startUnits (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (w : Site m → t.Sample) :
    Matrix (Site (b * m)) (Site (b * m)) ℂ :=
  scatMatrix (contactHam (contactSite (b * m) q) s.E (startHam s t m w))
    (fun z => atCentres b q m (startStr s w) (contactSite (b * m) q z)) s.E 0

/-- The law of independent tiles with central shift law `ν`. -/
def startLaw (s : TileScale) (t : Tile b q) (ν : Measure ℝ) (m : ℕ) [NeZero m] :
    Measure (Site m → t.Sample) := Measure.pi fun _ => t.law s ν

/-- The mean energy `N⁻² E Σ d_i` at time zero in units, `N = b m` (§63.1, §64). -/
def startEnergy (s : TileScale) (t : Tile b q) (ν : Measure ℝ) (m : ℕ) [NeZero m] : ℝ :=
  (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (startUnits s t m w) ∂startLaw s t ν m

/-- The screen of §51 and §61 at time zero with distances in units of `q` sites, mesh `h` per unit,
size `Pe`, loss `η` and additive error `δ`: the fourth moment (51.1) [eq:P76] and the layer profile
of §51.4 and §61.3 for a contact column and for two unit probes. -/
structure LayerScreen (s : TileScale) (t : Tile b q) (ν : Measure ℝ) (m : ℕ) [NeZero m]
    (h Pe η δ : ℝ) : Prop where
  /-- The fourth moment of a scattering column. -/
  moment : ∀ c : Site m, ∫ w, ∑ y, (h * unitDist (centreSite b q m c) y) ^ 4 *
    ‖(startSites s t m w - 1) y (centreSite b q m c)‖ ^ 2 ∂startLaw s t ν m ≤
      Real.exp ((8 + η) * Pe)
  /-- The layer profile of a contact column. -/
  layer : ∀ (c : Site m) (k : ℕ), 4 ≤ k → ∫ w, ∑ y,
    (if ((k + 1) * b : ℝ) ≤ unitDist (centreSite b q m c) y then
      ‖startSites s t m w y (centreSite b q m c)‖ ^ 2 else 0) ∂startLaw s t ν m ≤
      4 * Real.exp (-((k - 3) * Real.exp (-((2 + η) * Pe)))) + δ
  /-- The layer profile of two unit probes. -/
  probes : ∀ (x y : Site (b * m * q)) (k : ℕ), 4 ≤ k → ((k + 1) * b : ℝ) ≤ unitDist x y →
    ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤
      Real.exp (-((k - 3) * Real.exp (-((2 + η) * Pe)))) + δ

/-- The properties of one tile used in §§60–66, at the size `κ`: the tile law, the incident average
(44.2) [eq:A3] with factor `κ^{-600}`, threshold `κ^{604}` and additive error `e^{-Dκ}` for all
residual fractions from `e^{-C_* κ}` on, and the screen for every central shift law of the class on
every torus of side at most `e^{Cκ}` units. -/
structure IsGoodTile (χ : ℝ → ℝ) (s : TileScale) (A κ C Cs D ξ h Pe η : ℝ) (t : Tile b q) :
    Prop where
  /-- The properties of a tile law. -/
  law : t.IsTileLaw s
  /-- The coefficient of the threshold term is positive. -/
  xi_pos : 0 < ξ
  /-- The incident average. -/
  incident : ∀ τ : ℝ, Real.exp (-(Cs * κ)) ≤ τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
    LocalIncident χ s A τ ξ (κ ^ (-600 : ℝ)) (κ ^ (604 : ℝ)) (Real.exp (-(D * κ))) t n
  /-- The screen. -/
  screen : ∀ ν : Measure ℝ, IsCentralShift 3 A s.p s.R ν → ∀ (m : ℕ) [NeZero m],
    ((b * m : ℕ) : ℝ) ≤ Real.exp (C * κ) →
      LayerScreen s t ν m h Pe η (Real.exp (-(D * κ)))

/-! ### Laws and measurability -/

/-- The truncated Cauchy law of one shift is a probability law. -/
private theorem start_shift_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A : ℝ) (β : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A β) := by
  let e : Removal :=
    { χ := χ
      Astar := A
      sig := 1
      E := 0
      N := 1
      Ω := Unit
      law := 0
      ham := fun _ => 0
      str := fun _ => 0
      ncp := 1
      τ := 1 - β }
  have h := e.shift_isProb hχ
  have e1 : copyBeta (1 - (β : ℝ)) 1 = β := by simp [copyBeta]
  simpa [e, Removal.shift, e1] using h

private theorem start_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

private theorem start_meas_inv {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) :
    Measurable fun x => (M x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (start_meas_det M hM).inv.mul (start_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a c

private theorem start_meas_closeMean (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable (closeMean ν β) := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_const ?_
  have h : Measurable fun w : ℂ × ℝ => closeGamma w.1 (closePhase β w.2) := by
    unfold closeGamma closePhase
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem start_meas_localG {Ω : Type*} [MeasurableSpace Ω] {s : TileScale}
    {x : Ω → TileField (b * q)} (hx : Measurable x) {y : Ω → ℝ} (hy : Measurable y)
    (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ) (a : ℝ)
    (i j : Fin (b * q) × Fin (b * q)) : Measurable fun p : Ω => localG s (x p) (y p) a Z i j := by
  unfold localG
  refine start_meas_inv _ (fun i j => ?_) i j
  have h1 : Measurable fun p : Ω => (Matrix.diagonal fun i =>
      x p i / Real.sqrt s.M + if i = tileCtr b q then y p else 0) i j := by
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      have h2 : Measurable fun p : Ω => x p i := (measurable_pi_apply i).comp hx
      have h3 : Measurable fun p : Ω => if i = tileCtr b q then y p else 0 := by
        by_cases hc : i = tileCtr b q
        · simp only [ite_eq_left hc]; exact hy
        · simp only [ite_eq_right hc]; exact measurable_const
      exact (h2.div_const _).add h3
    · simp only [Matrix.diagonal_apply_ne _ h]; exact measurable_const
  exact (((Complex.measurable_ofReal.comp (measurable_const.add h1)).sub measurable_const).sub
    measurable_const).add measurable_const

/-- Monotonicity of integrals of functions that differ by at most one, without integrability. -/
private theorem start_int_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hd : ∀ x, g x - f x ≤ 1) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ ∧ ∫ x, g x ∂μ - ∫ x, f x ∂μ ≤ 1 := by
  have hdi : Integrable (fun x => g x - f x) μ :=
    Integrable.of_bound (hg.sub hf).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (hfg x))]; exact hd x)
  by_cases hgi : Integrable g μ
  · have hfi : Integrable f μ := hgi.mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hfg x)
    refine ⟨integral_mono hfi hgi hfg, ?_⟩
    rw [← integral_sub hgi hfi]
    refine (integral_mono hdi (integrable_const 1) hd).trans ?_
    simp
  · have hfi : ¬ Integrable f μ := fun h => hgi ((h.add hdi).congr
      (ae_of_all _ fun x => by simp))
    rw [integral_undef hgi, integral_undef hfi]
    norm_num

private theorem start_avg_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : α → β → ℝ) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (h0 : ∀ x y, 0 ≤ f x y) (hfg : ∀ x y, f x y ≤ g x y)
    (hd : ∀ x y, g x y - f x y ≤ 1) :
    ∫ x, ∫ y, f x y ∂ν ∂μ ≤ ∫ x, ∫ y, g x y ∂ν ∂μ := by
  have h1 := fun x => start_int_mono ν (f x) (g x) (hf.comp measurable_prodMk_left)
    (hg.comp measurable_prodMk_left) (h0 x) (hfg x) (hd x)
  exact (start_int_mono μ _ _ (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    (fun x => integral_nonneg (h0 x)) (fun x => (h1 x).1) fun x => (h1 x).2).1

/-! ### Null sets of the law of the tiles -/

/-- Without the second alternative no tile has the status `2`, for every `ν`. -/
private theorem start_status_ae {s : TileScale} {t : Tile b q} (ν : Measure ℝ) (m : ℕ) [NeZero m]
    (h : t.IsTileLaw s) (hp : s.p' = 0) : ∀ᵐ w ∂startLaw s t ν m, ∀ c, (w c).1 ≠ 2 := by
  have := h.prior
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (t.law s ν) := by
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero]
    infer_instance
  have h1 : ∀ᵐ x ∂t.law s ν, x.1 ≠ 2 := by
    have h0 : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (b * q))) [SFinite μ], i ≠ 2 →
        ∀ᵐ x ∂(Measure.dirac i).prod μ, x.1 ≠ 2 := fun i μ _ hi =>
      Measure.quasiMeasurePreserving_fst.ae ((ae_dirac_iff
        (measurableSet_singleton (2 : Fin 3)).compl).2 hi)
    unfold Tile.law
    rw [ae_add_measure_iff, ae_add_measure_iff, hp, ENNReal.ofReal_zero, zero_smul,
      Measure.prod_zero]
    exact ⟨⟨h0 1 _ (by decide), by simp⟩, h0 0 _ (by decide)⟩
  rw [ae_all_iff]
  intro c
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Site m => t.law s ν) (i := c)).eventually h1

private theorem start_prob {s : TileScale} {t : Tile b q} {ν : Measure ℝ} (m : ℕ) [NeZero m]
    (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    IsProbabilityMeasure (startLaw s t ν m) := by
  have := t.law_isProbability h hν hR
  unfold startLaw
  infer_instance

/-- A real diagonal with independent Gaussian entries plus a fixed matrix is almost surely
invertible. -/
private theorem start_det_gauss {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α) (C : Matrix ι ι ℂ) {M : ℝ} (hM : 0 < M) (E : ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : α => gaussianReal 0 1),
      (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det ≠ 0 := by
  classical
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  set Z : Set (α → ℝ) :=
    {x | (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det = 0} with hZ
  have hZm : MeasurableSet Z := by
    have : Continuous fun x : α → ℝ =>
        (diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C).det :=
      Continuous.matrix_det ((Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp
          (((continuous_apply (f i)).div_const _).sub continuous_const))).add continuous_const)
    exact this.measurable (measurableSet_singleton 0)
  set w : α → ℝ := fun _ => Real.sqrt M with hw
  have hline : ∀ x : α → ℝ, volume {lam : ℝ | x + lam • w ∈ Z} = 0 := by
    intro x
    set N := diagonal (fun i => ((x (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C with hN
    have h1 : {lam : ℝ | x + lam • w ∈ Z} ⊆ Complex.ofReal ⁻¹' {u | (-N).charpoly.IsRoot u} := by
      intro lam hlam
      have h2 : scalar ι (lam : ℂ) - -N =
          diagonal (fun i => (((x + lam • w) (f i) / Real.sqrt M - E : ℝ) : ℂ)) + C := by
        rw [sub_neg_eq_add, hN, ← add_assoc, scalar_apply, diagonal_add]
        congr 2
        funext i
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        have : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast hsM
        field_simp
        ring
      change (-N).charpoly.eval (lam : ℂ) = 0
      rw [eval_charpoly, h2]
      exact hlam
    refine measure_mono_null h1 (Set.Finite.measure_zero ?_ _)
    exact (Polynomial.finite_setOfPred_isRoot (charpoly_monic _).ne_zero).preimage
      Complex.ofReal_injective.injOn
  have hac : (Measure.pi fun _ : α => gaussianReal 0 1) ≪ (volume : Measure (α → ℝ)) := by
    have hfin : ∀ n : ℕ, (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
        Measure.pi fun _ : Fin n => (volume : Measure ℝ) := by
      intro n
      induction n with
      | zero =>
        rw [Measure.pi_of_empty (fun _ : Fin 0 => gaussianReal 0 1),
          Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ))]
      | succ n ih =>
        rw [← ((measurePreserving_piFinSuccAbove
            (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm _).map_eq,
          ← ((measurePreserving_piFinSuccAbove
            (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm _).map_eq]
        exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map
          (MeasurableEquiv.measurable _)
    rw [volume_pi, ← (measurePreserving_piCongrLeft (fun _ : α => gaussianReal 0 1)
        (Fintype.equivFin α).symm).map_eq,
      ← (measurePreserving_piCongrLeft (fun _ : α => (volume : Measure ℝ))
        (Fintype.equivFin α).symm).map_eq]
    exact (hfin _).map (MeasurableEquiv.measurable _)
  have hvol : volume Z = 0 := by
    have hm : Measurable fun p : (α → ℝ) × ℝ => p.1 + p.2 • w := by fun_prop
    have h1 : ∀ lam : ℝ, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := fun lam => by
      rw [lintegral_add_right_eq_self (fun x => Z.indicator (1 : (α → ℝ) → ℝ≥0∞) x) (lam • w),
        lintegral_indicator_one hZm]
    have h2 : ∫⁻ lam in Set.Icc (0 : ℝ) 1, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := by
      simp only [h1, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [← h2, lintegral_lintegral_swap]
    · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
      exact (measure_eq_zero_iff_ae_notMem.1 (hline x)).mono fun lam hlam =>
        Set.indicator_of_notMem (show x + lam • w ∉ Z from hlam) _
    · exact ((measurable_one.indicator hZm).comp
        (hm.comp measurable_swap)).aemeasurable
  exact measure_eq_zero_iff_ae_notMem.1 (hac hvol)

/-- Independent Gaussian coordinates in two indices. -/
private theorem start_curry {α β : Type*} [Fintype α] [Fintype β] :
    (Measure.pi fun _ : α => Measure.pi fun _ : β => gaussianReal 0 1).map
        (fun z (i : α × β) => z i.1 i.2) = Measure.pi fun _ : α × β => gaussianReal 0 1 := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have hm : Measurable fun (z : α → β → ℝ) (i : α × β) => z i.1 i.2 :=
    Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  rw [Measure.map_apply hm (.univ_pi hS)]
  have : (fun (z : α → β → ℝ) (i : α × β) => z i.1 i.2) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun a => Set.univ.pi fun b => S (a, b) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [this, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- The block of `H - E` off the contacts is almost surely invertible. -/
private theorem start_offBlock_ae {s : TileScale} {t : Tile b q} {ν : Measure ℝ} (m : ℕ)
    [NeZero m] (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ∀ᵐ w ∂startLaw s t ν m,
      IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det := by
  classical
  have hlaw := t.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hf : Measurable fun x : t.Sample => x.2.2 := measurable_snd.comp measurable_snd
  set μ := (t.law s ν).map fun x => x.2.2 with hμ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hac : μ ≪ tileGauss (b * q) :=
    (Measure.absolutelyContinuous_of_le (t.law_field_le h hν hR)).trans
      Measure.smul_absolutelyContinuous
  have hpi : ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ) ≪
      Measure.pi fun _ : Fin n => tileGauss (b * q) := by
    intro n
    induction n with
    | zero =>
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μ),
        Measure.pi_of_empty (fun _ : Fin 0 => tileGauss (b * q))]
    | succ n ih =>
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _).map_eq,
        ← ((measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => tileGauss (b * q)) 0).symm _).map_eq]
      exact (hac.prod ih).map (MeasurableEquiv.measurable _)
  have hpi' : (Measure.pi fun _ : Site m => μ) ≪
      Measure.pi fun _ : Site m => tileGauss (b * q) := by
    rw [← (measurePreserving_piCongrLeft (fun _ : Site m => μ)
        (Fintype.equivFin (Site m)).symm).map_eq,
      ← (measurePreserving_piCongrLeft (fun _ : Site m => tileGauss (b * q))
        (Fintype.equivFin (Site m)).symm).map_eq]
    exact (hpi _).map (MeasurableEquiv.measurable _)
  have hfields : (startLaw s t ν m).map (fun w c => (w c).2.2) = Measure.pi fun _ : Site m => μ :=
    Measure.pi_map_pi fun _ => hf.aemeasurable
  set κ := contactSite (b * m) q with hκ
  set C : Matrix ↥(Set.range κ)ᶜ ↥(Set.range κ)ᶜ ℂ := Matrix.of fun x y =>
    (((torusHam (b * m * q) 0 x.val y.val : ℝ)) : ℂ) with hC
  have hg := start_det_gauss (α := Site m × (Fin (b * q) × Fin (b * q)))
    (fun x : ↥(Set.range κ)ᶜ => (tileOf b q m x.val, tilePos b q m x.val)) C h.M_pos s.E
  have hcur : Measurable fun (z : Site m → TileField (b * q))
      (i : Site m × (Fin (b * q) × Fin (b * q))) => z i.1 i.2 :=
    Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  have hfm : Measurable fun (w : Site m → t.Sample) c => (w c).2.2 :=
    Measurable.of_eval fun c => hf.comp (measurable_pi_apply c)
  have hac2 : (startLaw s t ν m).map (fun w (i : Site m × (Fin (b * q) × Fin (b * q))) =>
        (w i.1).2.2 i.2) ≪
      Measure.pi fun _ : Site m × (Fin (b * q) × Fin (b * q)) => gaussianReal 0 1 := by
    have e1 : (startLaw s t ν m).map (fun w (i : Site m × (Fin (b * q) × Fin (b * q))) =>
          (w i.1).2.2 i.2) =
        (Measure.pi fun _ : Site m => μ).map (fun z i => z i.1 i.2) := by
      rw [← hfields, Measure.map_map hcur hfm]
      rfl
    rw [e1, ← start_curry]
    exact hpi'.map hcur
  have hm2 : Measurable fun (w : Site m → t.Sample)
      (i : Site m × (Fin (b * q) × Fin (b * q))) => (w i.1).2.2 i.2 := hcur.comp hfm
  refine (ae_of_ae_map hm2.aemeasurable (hac2.ae_le hg)).mono fun w hw => ?_
  have hmat : (offBlock κ s.E (startHam s t m w)).map (Complex.ofRealHom : ℝ → ℂ) =
      diagonal (fun x : ↥(Set.range κ)ᶜ => (((w (tileOf b q m x.val)).2.2 (tilePos b q m x.val) /
        Real.sqrt s.M - s.E : ℝ) : ℂ)) + C := by
    ext x y
    have h1 : startHam s t m w x.val y.val = torusHam (b * m * q) 0 x.val y.val +
        if x.val = y.val then gluePot b q m s.M (fun c => (w c).2.2) x.val else 0 := by
      simp only [startHam, torusHam, Matrix.add_apply, Matrix.diagonal_apply, Pi.zero_apply,
        ite_self, add_zero]
    by_cases hxy : x = y
    · subst hxy
      simp [offBlock, hC, h1, gluePot]
      ring
    · have hv : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
      simp [offBlock, hC, h1, hv, hxy, Matrix.one_apply_ne hxy]
  rw [isUnit_iff_ne_zero]
  intro h0
  apply hw
  rw [← hmat]
  have := RingHom.map_det Complex.ofRealHom (offBlock κ s.E (startHam s t m w))
  rw [h0, map_zero] at this
  exact this.symm

/-! ### Scattering matrices -/

private theorem start_torusHam_transpose (L : ℕ) [NeZero L] (v : Site L → ℝ) :
    (torusHam L v)ᵀ = torusHam L v := by
  ext x y
  have h := (Anderson2D.hopping_isHermitian (l := L)).apply x y
  have h' := congrArg Complex.re h
  rw [Complex.star_def, Complex.conj_re] at h'
  simp only [torusHam, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [hxy, Ne.symm hxy, ite_false, add_zero]
    exact h'

/-- A singular argument gives the matrix `1`, so the scattering matrix is always unitary. -/
private theorem start_unitary {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H)
    {a : Site L → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix H a E 0 ∈ unitaryGroup (Site L) ℂ := by
  by_cases hu : IsUnit (scatArg H a E 0).det
  · exact scatMatrix_mem_unitaryGroup hH ha E hu
  · have hG : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hu
    have : scatMatrix H a E 0 = 1 := by simp [scatMatrix, hG]
    rw [this]
    exact one_mem _

private theorem start_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (x y : ι) : ‖(S - 1) x y‖ ≤ 2 := by
  have h1 := entry_norm_bound_of_unitary hS x y
  have h2 := entry_norm_bound_of_unitary (one_mem (unitaryGroup ι ℂ)) x y
  rw [Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem start_scat_off {L : ℕ} [NeZero L] (H : Matrix (Site L) (Site L) ℝ)
    (a : Site L → ℝ) (E : ℝ) {x y : Site L} (h : a x = 0 ∨ a y = 0) :
    (scatMatrix H a E 0 - 1) x y = 0 := by
  rcases h with h | h <;> simp [scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, h]

private theorem start_meas_scat {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (H : Ω → Matrix (Site L) (Site L) ℝ) (a : Ω → Site L → ℝ) (E : ℝ)
    (hH : ∀ i j, Measurable fun w => H w i j) (ha : ∀ x, Measurable fun w => a w x)
    (i j : Site L) : Measurable fun w => scatMatrix (H w) (a w) E 0 i j := by
  have hA : ∀ k l, Measurable fun w => scatArg (H w) (a w) E 0 k l := fun k l => by
    simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]
    refine ((((Complex.measurable_ofReal.comp (hH k l)).sub measurable_const).sub ?_).sub
      measurable_const)
    by_cases h : k = l
    · simp only [h, ite_true]
      exact (Complex.measurable_ofReal.comp (ha l)).const_smul Complex.I
    · simp only [h, ite_false]
      exact measurable_const
  have hs : ∀ x, Measurable fun w => ((Real.sqrt (a w x) : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (ha x).sqrt
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  exact measurable_const.add (measurable_const.mul
    (((hs i).mul (start_meas_inv _ hA i j)).mul (hs j)))

private theorem start_str_nonneg {s : TileScale} {t : Tile b q} (h : t.IsTileLaw s) {m : ℕ}
    (w : Site m → t.Sample) (x : Site (b * m * q)) : 0 ≤ atCentres b q m (startStr s w) x := by
  unfold atCentres startStr
  split_ifs
  exacts [h.p_pos.le, h.late_nonneg.2, le_rfl, le_rfl]

private theorem start_meas_sites (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (i j : Site (b * m * q)) : Measurable fun w => startSites s t m w i j := by
  unfold startSites startHam
  refine start_meas_scat _ _ _ (fun k l => ?_) (fun x => ?_) i j
  · have hg : Measurable fun w : Site m → t.Sample =>
        gluePot b q m s.M (fun c => (w c).2.2) k := by
      unfold gluePot
      exact ((measurable_pi_apply _).comp
        ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply _))).div_const _
    simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases h : k = l
    · simp only [h, ite_true]
      subst h
      exact measurable_const.add hg
    · simp only [h, ite_false]
      exact measurable_const
  · unfold atCentres startStr
    by_cases h : tilePos b q m x = tileCtr b q
    · simp only [h, ite_true]
      have hst : ∀ i : Fin 3, MeasurableSet {w : Site m → t.Sample | (w (tileOf b q m x)).1 = i} :=
        fun i => (measurable_fst.comp (measurable_pi_apply (tileOf b q m x)))
          (measurableSet_singleton i)
      exact Measurable.ite (hst 1) measurable_const
        (Measurable.ite (hst 2) measurable_const measurable_const)
    · simp only [h, ite_false]
      exact measurable_const

/-! ### Centres and contacts -/

/-- The two constants of the torus distance have the same body. -/
private theorem start_torusDist {L : ℕ} (x y : Site L) :
    torusDist x y = Anderson2D.torusDist x y := rfl

private theorem start_val_contact {N : ℕ} [NeZero N] (u : ZMod N) :
    ((u.val * q : ℕ) : ZMod (N * q)).val = u.val * q :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))

private theorem start_contact_injective (N : ℕ) [NeZero N] :
    Function.Injective (contactSite N q) := by
  intro x y h
  have key : ∀ u v : ZMod N, ((u.val * q : ℕ) : ZMod (N * q)) = ((v.val * q : ℕ) : ZMod (N * q)) →
      u = v := fun u v h => by
    have := congrArg ZMod.val h
    rw [start_val_contact, start_val_contact] at this
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) this)
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

/-- Chords between contacts, measured in sites and in units. -/
private theorem start_chord (N : ℕ) [NeZero N] (z z' : Site N) :
    chordSq (N * q) (contactSite N q z) (contactSite N q z') = (q : ℝ) ^ 2 * chordSq N z z' := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have key : ∀ u : ZMod N, 2 * Real.pi * ((u.val * q : ℕ) : ℝ) / ((N * q : ℕ) : ℝ) =
      2 * Real.pi * (u.val : ℝ) / N := fun u => by
    push_cast
    field_simp
  simp only [chordSq, contactSite, start_val_contact, key]
  push_cast
  ring

private theorem start_chord_comm (N : ℕ) [NeZero N] (x y : Site N) :
    chordSq N x y = chordSq N y x := by
  simp only [chordSq]
  ring

omit [NeZero q] in
private theorem start_centre (m : ℕ) [NeZero m] (c : Site m) :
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

private theorem start_of_pos {m : ℕ} [NeZero m] (x : Site (b * m * q))
    (h : tilePos b q m x = tileCtr b q) : x = centreSite b q m (tileOf b q m x) := by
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
  exact Prod.ext (key _ (congrArg Prod.fst h)) (key _ (congrArg Prod.snd h))

/-- A site with a strength at time zero is a centre. -/
private theorem start_centre_of_ne {m : ℕ} [NeZero m] (f : Site m → ℝ) (x : Site (b * m * q))
    (h : atCentres b q m f x ≠ 0) : ∃ c, x = centreSite b q m c := by
  refine ⟨tileOf b q m x, start_of_pos x ?_⟩
  by_contra hn
  exact h (by unfold atCentres; exact ite_eq_right hn)

private theorem start_off_range {m : ℕ} [NeZero m] (f : Site m → ℝ) (x : Site (b * m * q))
    (hx : x ∉ Set.range (contactSite (b * m) q)) : atCentres b q m f x = 0 := by
  by_contra h
  obtain ⟨c, hc⟩ := start_centre_of_ne f x h
  obtain ⟨z, hz⟩ := start_centre (b := b) (q := q) m c
  exact hx ⟨z, hz.trans hc.symm⟩

/-- The entries in units are the entries at the contacts. -/
private theorem start_entry (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample)
    (hu : IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det)
    (z z' : Site (b * m)) : (startUnits s t m w - 1) z z' =
      (startSites s t m w - 1) (contactSite (b * m) q z) (contactSite (b * m) q z') := by
  have hκ := start_contact_injective (q := q) (b * m)
  have h := (scatMatrix_contactHam (contactSite (b * m) q) hκ s.E (startHam s t m w)
    (atCentres b q m (startStr s w)) (start_off_range _) hu z z').2
  unfold startUnits startSites
  rw [Matrix.sub_apply, Matrix.sub_apply]
  exact congrArg₂ (· - ·) h (by simp only [Matrix.one_apply, hκ.eq_iff])

private theorem start_trans (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample)
    (hu : IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det) :
    transEnergy (startSites s t m w) = (q : ℝ) ^ 2 * transEnergy (startUnits s t m w) := by
  have hκ := start_contact_injective (q := q) (b * m)
  set κ := contactSite (b * m) q with hκdef
  have h0 : ∀ x y : Site (b * m * q), x ∉ Set.range κ ∨ y ∉ Set.range κ →
      ‖(startSites s t m w - 1) x y‖ ^ 2 * chordSq (b * m * q) x y = 0 := fun x y h => by
    have : (startSites s t m w - 1) x y = 0 := by
      unfold startSites
      exact start_scat_off _ _ _ (h.imp (start_off_range _ _) (start_off_range _ _))
    rw [this, norm_zero]
    ring
  unfold transEnergy
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective κ hκ _ _ (fun x hx => Finset.sum_eq_zero fun y _ =>
    h0 x y (Or.inl hx)) fun z => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective κ hκ _ _ (fun y hy => h0 _ y (Or.inr hy)) fun z' => ?_
  rw [start_entry s t m w hu z z', hκdef, start_chord]
  ring

/-! ### The clocks -/

private theorem start_clock_pos : ∀ᵐ x ∂expMeasure 1, (0 : ℝ) < x := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h0 : expMeasure 1 (Set.Iic (0 : ℝ)) = 0 := by
    have h := cdf_eq_real (expMeasure 1) 0
    rw [cdf_expMeasure_eq one_pos] at h
    simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
    exact (measureReal_eq_zero_iff).1 h.symm
  rw [ae_iff]
  simpa only [not_lt, Set.Iic_def] using h0

/-! ### Statements -/

/-- The local incident average (44.2) [eq:A3] with a larger factor, a smaller threshold and a larger
additive error. The integrands are bounded by passivity, so the averages are monotone. -/
theorem LocalIncident.mono {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale}
    {A τ ξ ε ε' θ θ' δ δ' : ℝ} {t : Tile b q} {n : ℕ} (ht : t.IsTileLaw s) (hA : 0 < A)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : 0 < ξ) (hε : ε ≤ ε') (hθ : θ' ≤ θ) (hδ : δ ≤ δ')
    (h : LocalIncident χ s A τ ξ ε θ δ t n) : LocalIncident χ s A τ ξ ε' θ' δ' t n := by
  intro r hr Z g hZ β a G o amp μ avg
  have h1 : avg (fun w y => (‖μ w y‖ + (‖Complex.I + ξ * A * G w y o o‖ ^ 2)⁻¹ +
      if A * ‖G w y o o‖ ≤ θ then 1 else 0) * amp w y) ≤ ε * avg amp + δ := h r hr Z g hZ
  have hβ : 0 ≤ β := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have ha : 0 ≤ a := mul_nonneg ht.p_pos.le (add_nonneg hτ.le (mul_nonneg hβ (Nat.cast_nonneg _)))
  have : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hsh := fun c => start_shift_prob hχ A c
  have hρ : IsProbabilityMeasure (partialShift χ A (s.p * β) (n - r)) := by
    unfold partialShift
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hsh' := start_shift_prob hχ (A / s.p) β.toNNReal
  have hGm : ∀ i j, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => G x.1 x.2 i j :=
    fun i j => start_meas_localG (measurable_snd.comp measurable_fst) measurable_snd Z a i j
  have hampm : Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => amp x.1 x.2 :=
    ((Finset.measurable_sum _ fun j _ => (hGm o j).mul measurable_const).norm.pow_const
      2).const_mul (4 * a)
  have hμm : Measurable fun x : (t.Lab × TileField (b * q)) × ℝ => μ x.1 x.2 := by
    by_cases hr0 : 0 < r
    · simp only [μ, ite_eq_left hr0]
      exact (start_meas_closeMean _ _).comp
        (measurable_const.add (measurable_const.mul (hGm o o)))
    · simp only [μ, ite_eq_right hr0]
      exact measurable_const
  have hinvm : Measurable fun x : (t.Lab × TileField (b * q)) × ℝ =>
      (‖Complex.I + ξ * A * G x.1 x.2 o o‖ ^ 2)⁻¹ :=
    ((measurable_const.add (measurable_const.mul (hGm o o))).norm.pow_const 2).inv
  have hindm : ∀ κ : ℝ, Measurable fun x : (t.Lab × TileField (b * q)) × ℝ =>
      if A * ‖G x.1 x.2 o o‖ ≤ κ then (1 : ℝ) else 0 := fun κ =>
    Measurable.ite (measurableSet_le ((hGm o o).norm.const_mul A) measurable_const)
      measurable_const measurable_const
  have hamp0 : ∀ w y, 0 ≤ amp w y := fun w y =>
    mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _)
  have hamp1 : ∀ w y, amp w y ≤ 1 := fun w y => (Incident.localG_passive hZ w.2 y ha).1
  have hind : ∀ (x κ₁ κ₂ : ℝ), κ₁ ≤ κ₂ → (if x ≤ κ₁ then (1 : ℝ) else 0) ≤
      (if x ≤ κ₂ then (1 : ℝ) else 0) ∧
      (if x ≤ κ₂ then (1 : ℝ) else 0) - (if x ≤ κ₁ then (1 : ℝ) else 0) ≤ 1 := by
    intro x κ₁ κ₂ hκ
    by_cases h₁ : x ≤ κ₁
    · simp [h₁, h₁.trans hκ]
    · simp only [h₁, ite_false, sub_zero]
      split_ifs <;> norm_num
  have h2 : avg (fun w y => (‖μ w y‖ + (‖Complex.I + ξ * A * G w y o o‖ ^ 2)⁻¹ +
        if A * ‖G w y o o‖ ≤ θ' then 1 else 0) * amp w y) ≤
      avg (fun w y => (‖μ w y‖ + (‖Complex.I + ξ * A * G w y o o‖ ^ 2)⁻¹ +
        if A * ‖G w y o o‖ ≤ θ then 1 else 0) * amp w y) := by
    refine start_avg_mono t.present (partialShift χ A (s.p * β) (n - r)) _ _
      (((hμm.norm.add hinvm).add (hindm θ')).mul hampm)
      (((hμm.norm.add hinvm).add (hindm θ)).mul hampm) (fun w y => ?_) (fun w y => ?_)
      fun w y => ?_
    · refine mul_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (inv_nonneg.2 (sq_nonneg _))) ?_)
        (hamp0 w y)
      split_ifs <;> norm_num
    · exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (hind _ _ _ hθ).1) (hamp0 w y)
    · rw [← sub_mul, add_sub_add_left_eq_sub]
      exact (mul_le_mul (hind _ _ _ hθ).2 (hamp1 w y) (hamp0 w y) zero_le_one).trans_eq
        (one_mul 1)
  have h3 : 0 ≤ avg amp := integral_nonneg fun w => integral_nonneg fun y => hamp0 w y
  exact h2.trans (h1.trans (add_le_add (mul_le_mul_of_nonneg_right hε h3) hδ))

/-- For a pure law the initial matrix of the removal experiment is the time-zero matrix. -/
theorem startUnits_ae {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}
    {m n : ℕ} [NeZero m] (h : t.IsTileLaw s) (hp : s.p' = 0) :
    ∀ᵐ w ∂startLaw s t ν m, (tileRemoval χ s A τ t ν m n).initial w = startUnits s t m w := by
  refine (start_status_ae ν m h hp).mono fun w hw => ?_
  have hstr : (fun c => if (w c).1 = 1 then s.p else 0) = startStr s w := by
    funext c
    unfold startStr
    rw [ite_eq_right (hw c)]
  have h0 : (tileRemoval χ s A τ t ν m n).initial w =
      scatMatrix (contactHam (contactSite (b * m) q) s.E (startHam s t m w))
        (fun z => atCentres b q m (fun c => if (w c).1 = 1 then s.p else 0)
          (contactSite (b * m) q z)) s.E 0 := by
    simp only [Removal.initial, tileRemoval, startHam]
  rw [h0, hstr]
  unfold startUnits
  rfl

/-- For a pure law the inverse with two added unit probes is that of the removal experiment: the
strengths are `p` at the marks and zero elsewhere. -/
theorem startProbe_ae {s : TileScale} {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m]
    (h : t.IsTileLaw s) (hp : s.p' = 0) (x y : Site (b * m * q)) :
    ∀ᵐ w ∂startLaw s t ν m, startProbe s t m x y w = scatResolvent (startHam s t m w)
      ((atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) + Pi.single x 1 + Pi.single y 1)
      s.E 0 := by
  refine (start_status_ae ν m h hp).mono fun w hw => ?_
  have hstr : (fun c => if (w c).1 = 1 then s.p else 0) = startStr s w := by
    funext c
    unfold startStr
    rw [ite_eq_right (hw c)]
  rw [hstr]
  unfold startProbe
  rfl

/-- The energy of a mixed law at the time zero of the marked contacts is the time-zero energy. -/
theorem startEnergy_mix {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ : ℝ}
    {t : Tile b q} {ν : Measure ℝ} {m n : ℕ} [NeZero m] (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 1 ≤ n) : mixEnergy χ s A τ t ν m n 0 = startEnergy s t ν m := by
  have hlaw := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsh := fun c => start_shift_prob hχ A c
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have hπ : MeasurePreserving (fun (ω : Site m → FullSample t n) c => (ω c).1)
      (fullLaw χ s A τ t ν m n) (startLaw s t ν m) := by
    refine measurePreserving_pi (fun _ : Site m => fullTile χ s A τ t ν n)
      (fun _ => t.law s ν) fun _ => ?_
    unfold fullTile
    exact measurePreserving_fst
  have hpos : ∀ᵐ ω ∂fullLaw χ s A τ t ν m n, ∀ c k, 0 < (ω c).2.1 k := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => expMeasure 1), ∀ k, 0 < x k := by
      rw [ae_all_iff]
      exact fun k => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => expMeasure 1)
        (i := k)).eventually start_clock_pos
    have h2 : ∀ᵐ x ∂fullTile χ s A τ t ν n, ∀ k, 0 < x.2.1 k := by
      unfold fullTile
      refine Measure.quasiMeasurePreserving_snd.ae
        (p := fun y : (Fin n → ℝ) × (Option (Fin n) → ℝ) => ∀ k, 0 < y.1 k) ?_
      exact Measure.quasiMeasurePreserving_fst.ae (p := fun y : Fin n → ℝ => ∀ k, 0 < y k) h1
    rw [ae_all_iff]
    exact fun c => (Measure.tendsto_eval_ae_ae (μ := fun _ : Site m => fullTile χ s A τ t ν n)
      (i := c)).eventually h2
  set F : (Site m → t.Sample) → ℝ := fun w => transEnergy (startSites s t m w) / (q : ℝ) ^ 2
    with hF
  have hFm : Measurable F := by
    refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).div_const _
    exact (((start_meas_sites s t m i j).sub measurable_const).norm.pow_const 2).mul_const _
  have h1 : ∀ᵐ ω ∂fullLaw χ s A τ t ν m n,
      transEnergy (maskState s τ t 0 Finset.univ (fun _ => 0) ω) / (q : ℝ) ^ 2 =
        F (fun c => (ω c).1) := by
    refine hpos.mono fun ω hω => ?_
    have hs : (fun c => fullShift (decide (c ∈ (Finset.univ : Finset (Site m)))) 0 (ω c)) = 0 := by
      funext c
      have : ∑ k, (if (ω c).2.1 k ≤ 0 then (ω c).2.2 (some k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (not_le.2 (hω c k))
      simp [fullShift, this]
    have ha : (fun c => fullStr s τ (decide (c ∈ (Finset.univ : Finset (Site m)))) 0 (ω c)) =
        startStr s (fun c => (ω c).1) := by
      funext c
      have hfil : (Finset.univ.filter fun k => 0 < (ω c).2.1 k) = Finset.univ :=
        Finset.filter_true_of_mem fun k _ => hω c k
      have hβ : s.p * (τ + copyBeta τ n * n) = s.p := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        unfold copyBeta
        field_simp
        ring
      unfold fullStr startStr
      simp only [Finset.mem_univ, decide_true, ite_true, hfil, Finset.card_univ,
        Fintype.card_fin, hβ]
    have h0 : atCentres b q m (0 : Site m → ℝ) = 0 := by
      funext x
      simp [atCentres]
    have hm : maskState s τ t 0 Finset.univ (fun _ => 0) ω =
        startSites s t m (fun c => (ω c).1) := by
      simp only [maskState]
      rw [hs, ha, h0, add_zero, add_zero]
      unfold startSites startHam
      rfl
    rw [hm]
  have h2 : ∫ ω, F (fun c => (ω c).1) ∂fullLaw χ s A τ t ν m n = ∫ w, F w ∂startLaw s t ν m := by
    rw [← hπ.map_eq]
    exact (integral_map hπ.measurable.aemeasurable hFm.aestronglyMeasurable).symm
  have h3 : ∫ w, F w ∂startLaw s t ν m =
      ∫ w, transEnergy (startUnits s t m w) ∂startLaw s t ν m := by
    refine integral_congr_ae ((start_offBlock_ae m h hν hR).mono fun w hw => ?_)
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    simp only [hF]
    rw [start_trans s t m w hw]
    field_simp
  have key := (integral_congr_ae h1).trans (h2.trans h3)
  unfold mixEnergy startEnergy
  rw [key]

/-- The bound by unitarity (§64.4), for every central shift law. -/
theorem startEnergy_le {s : TileScale} {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m]
    (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    startEnergy s t ν m ≤ ((b * m : ℕ) : ℝ) ^ 2 := by
  have := start_prob m h hν hR
  set N : ℝ := ((b * m : ℕ) : ℝ) with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; exact_mod_cast NeZero.ne (b * m)
  have hpt : ∀ w : Site m → t.Sample, transEnergy (startUnits s t m w) ≤ N ^ 4 := fun w => by
    have hU : startUnits s t m w ∈ unitaryGroup (Site (b * m)) ℂ := by
      unfold startUnits startHam
      exact start_unitary (contactHam_transpose _ _ (start_torusHam_transpose _ _))
        (fun z => start_str_nonneg h w _) _
    refine (transEnergy_le hU).trans ?_
    have h8 : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : 8 * N ^ 2 / Real.pi ^ 2 ≤ N ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg N)]
    rw [← hNdef]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg N)).trans_eq (by ring)
  have hint : ∫ w, transEnergy (startUnits s t m w) ∂startLaw s t ν m ≤ N ^ 4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => ?_) (integrable_const (N ^ 4))
      (ae_of_all _ hpt)).trans ?_
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (by unfold chordSq; positivity)
    · simp
  unfold startEnergy
  rw [← hNdef]
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 (sq_nonneg N))).trans_eq ?_
  field_simp

/-- The fourth moment (44.3) [eq:A4] divided by the area, from the fourth moment of a scattering
column in units. -/
theorem LayerScreen.fourth_le {s : TileScale} {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m]
    {Pe η δ : ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (H : LayerScreen s t ν m 1 Pe η δ) :
    (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (startUnits s t m w) ∂startLaw s t ν m ≤
      64 * Real.exp ((8 + η) * Pe) := by
  have := start_prob m h hν hR
  set κ := contactSite (b * m) q with hκdef
  have hκ : Function.Injective κ := start_contact_injective (b * m)
  set M : Site m → (Site m → t.Sample) → ℝ := fun c w =>
    ∑ y, (1 * unitDist (centreSite b q m c) y) ^ 4 *
      ‖(startSites s t m w - 1) y (centreSite b q m c)‖ ^ 2 with hM
  have hS : ∀ w : Site m → t.Sample,
      startSites s t m w ∈ unitaryGroup (Site (b * m * q)) ℂ := fun w => by
    unfold startSites startHam
    exact start_unitary (start_torusHam_transpose _ _) (start_str_nonneg h w) _
  have hMi : ∀ c, Integrable (M c) (startLaw s t ν m) := fun c => by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
      (∑ y, (1 * unitDist (centreSite b q m c) y) ^ 4 * 2 ^ 2) (ae_of_all _ fun w => ?_)
    · refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
      exact ((start_meas_sites s t m _ _).sub measurable_const).norm.pow_const 2
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg
        (Even.pow_nonneg (by decide) _) (sq_nonneg _))]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (start_sub_le (hS w) _ _) 2)
        (Even.pow_nonneg (by decide) _)
  choose jc hjc using fun c : Site m => start_centre (b := b) (q := q) m c
  have hpt : ∀ᵐ w ∂startLaw s t ν m,
      fourthEnergy (startUnits s t m w) ≤ 64 * ∑ c, M c w := by
    refine (start_offBlock_ae m h hν hR).mono fun w hw => ?_
    set G : Site (b * m) → ℝ := fun j => ∑ i, ‖(startSites s t m w - 1) (κ i) (κ j)‖ ^ 2 *
      chordSq (b * m) i j ^ 2 with hG
    have hG0 : ∀ j, 0 ≤ G j := fun j =>
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1 : fourthEnergy (startUnits s t m w) = ∑ j, G j := by
      unfold fourthEnergy scatW
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [start_entry s t m w hw i j]
    have h2 : ∀ j ∉ Finset.univ.image jc, G j = 0 := fun j hj => by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (startSites s t m w - 1) (κ i) (κ j) = 0 := by
        unfold startSites
        refine start_scat_off _ _ _ (Or.inr ?_)
        by_contra hne
        obtain ⟨c, hc⟩ := start_centre_of_ne _ _ hne
        exact hj (Finset.mem_image.2 ⟨c, Finset.mem_univ _, hκ ((hjc c).trans hc.symm)⟩)
      rw [this, norm_zero]
      ring
    have h3 : ∑ j, G j ≤ ∑ c, G (jc c) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image jc)) fun j _ hj => h2 j hj]
      exact Finset.sum_image_le_of_nonneg fun j _ => hG0 j
    have h4 : ∀ c, G (jc c) ≤ 64 * M c w := fun c => by
      set f : Site (b * m * q) → ℝ := fun y => (1 * unitDist (centreSite b q m c) y) ^ 4 *
        ‖(startSites s t m w - 1) y (centreSite b q m c)‖ ^ 2 with hf
      have hf0 : ∀ y, 0 ≤ f y := fun y =>
        mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _)
      have hch : ∀ i, chordSq (b * m) i (jc c) ≤
          8 * (1 * unitDist (centreSite b q m c) (κ i)) ^ 2 := fun i => by
        have hq : (0 : ℝ) < (q : ℝ) ^ 2 := by
          have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
          positivity
        have e1 : chordSq (b * m * q) (centreSite b q m c) (κ i) =
            (q : ℝ) ^ 2 * chordSq (b * m) (jc c) i := by
          rw [← hjc c, hκdef]
          exact start_chord _ _ _
        have e2 := chordSq_le_torusDist (N := b * m * q) (centreSite b q m c) (κ i)
        rw [e1, ← start_torusDist] at e2
        rw [start_chord_comm]
        have e3 : (8 : ℝ) * (1 * unitDist (centreSite b q m c) (κ i)) ^ 2 =
            8 * (torusDist (centreSite b q m c) (κ i) : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
          unfold unitDist
          rw [one_mul, div_pow, mul_div_assoc]
        rw [e3, le_div_iff₀ hq, mul_comm]
        exact e2
      have h5 : G (jc c) ≤ ∑ i, 64 * f (κ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 : 0 ≤ chordSq (b * m) i (jc c) := by unfold chordSq; positivity
        have h6 := pow_le_pow_left₀ h0 (hch i) 2
        rw [show κ (jc c) = centreSite b q m c from hjc c]
        refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans_eq ?_
        simp only [hf]
        ring
      have h7 : ∑ i, f (κ i) ≤ ∑ y, f y := by
        rw [← Finset.sum_image (f := f) hκ.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hf0 y
      rw [← Finset.mul_sum] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left h7 (by norm_num))
    rw [h1, Finset.mul_sum]
    exact h3.trans (Finset.sum_le_sum fun c _ => h4 c)
  have hint : ∫ w, fourthEnergy (startUnits s t m w) ∂startLaw s t ν m ≤
      64 * ((m : ℝ) ^ 2 * Real.exp ((8 + η) * Pe)) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
      ((integrable_finsetSum _ fun c _ => hMi c).const_mul 64) hpt).trans ?_
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [integral_const_mul, integral_finsetSum _ fun c _ => hMi c]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_sum fun c _ => H.moment c).trans_eq ?_
    have hcard : Fintype.card (Site m) = m * m := by
      rw [Fintype.card_prod, ZMod.card]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 (sq_nonneg _))).trans ?_
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_neZero b
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  have he : 0 ≤ 64 * Real.exp ((8 + η) * Pe) := by positivity
  have e : (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * (64 * ((m : ℝ) ^ 2 * Real.exp ((8 + η) * Pe))) =
      64 * Real.exp ((8 + η) * Pe) / (b : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [e]
  exact div_le_self he (one_le_pow₀ hb)

/-- Two unit probes at distance at least `r ≥ 5b` units. -/
theorem LayerScreen.far {s : TileScale} {t : Tile b q} {ν : Measure ℝ} {m : ℕ} [NeZero m]
    {h Pe η δ r : ℝ} (H : LayerScreen s t ν m h Pe η δ) (hr : 5 * (b : ℝ) ≤ r)
    (x y : Site (b * m * q)) (hxy : r ≤ unitDist x y) :
    ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤
      Real.exp (-((r / b - 5) * Real.exp (-((2 + η) * Pe)))) + δ := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have h5 : (5 : ℝ) ≤ r / b := by rwa [le_div_iff₀ hb]
  have hr0 : 0 ≤ r / b := le_trans (by norm_num) h5
  set f : ℕ := ⌊r / b⌋₊ with hf
  have hf5 : 5 ≤ f := Nat.le_floor (by exact_mod_cast h5)
  have hk : ((f - 1 : ℕ) : ℝ) = (f : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : (((f - 1 : ℕ) : ℝ) + 1) * b ≤ unitDist x y := by
    rw [hk, sub_add_cancel]
    refine le_trans ?_ hxy
    rw [← le_div_iff₀ hb]
    exact Nat.floor_le hr0
  refine (H.probes x y (f - 1) (by omega) h1).trans (add_le_add ?_ le_rfl)
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  have h2 : r / b < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hk]
  linarith

end Start

/-- (51.2) [eq:P77] with distances in units of `q` sites, from the layer profile at pitch `100` and
size at most `100 K^{0.9}`. -/
theorem LayerScreen.unit_probes (L CN : ℝ) (hCN : 0 < CN) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (q m : ℕ) [NeZero q] [NeZero m] (s : TileScale) (t : Tile 100 q) (ν : Measure ℝ)
      (h Pe η δ : ℝ), Real.exp (CN * K) ≤ (100 * m : ℕ) →
      ((100 * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) → 0 ≤ Pe → Pe ≤ 100 * K ^ (9 / 10 : ℝ) →
      η ≤ 1 / 2 → δ ≤ ((100 * m : ℕ) : ℝ) ^ (-L) / 2 → LayerScreen s t ν m h Pe η δ →
      ∀ x y : Site (100 * m * q), ((100 * m : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ unitDist x y →
        ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤
          ((100 * m : ℕ) : ℝ) ^ (-L) := by
  set Y : ℝ := 400 * (41 * |L| + 1) + 1000 with hY
  refine ⟨max (max 1 ((10 ^ 4 / CN) ^ (10 : ℕ))) (40 * Y / CN), ?_⟩
  intro K hK q m _ _ s t ν h Pe η δ hN1 hN2 hPe0 hPe hη hδ H x y hxy
  have hK1 : 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK2 : (10 ^ 4 / CN) ^ (10 : ℕ) ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK3 : 40 * Y / CN ≤ K := le_trans (le_max_right _ _) hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  set N : ℝ := ((100 * m : ℕ) : ℝ) with hN
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN1
  set u : ℝ := CN * K / 40 with hu
  have huY : Y ≤ u := by
    rw [div_le_iff₀ hCN] at hK3
    rw [hu, le_div_iff₀ (by norm_num)]
    linarith
  have hL0 : 0 ≤ |L| := abs_nonneg L
  have hu1000 : 1000 ≤ u := le_trans (by rw [hY]; linarith) huY
  -- the size of the screen against `u`
  have h250 : 250 * K ^ (9 / 10 : ℝ) ≤ u := by
    have h1 : 10 ^ 4 / CN ≤ K ^ (1 / 10 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hK2 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      rwa [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num),
        show ((10 : ℕ) : ℝ)⁻¹ = 1 / 10 by norm_num] at h2
    rw [div_le_iff₀ hCN] at h1
    have h3 : K ^ (9 / 10 : ℝ) * K ^ (1 / 10 : ℝ) = K := by
      rw [← Real.rpow_add hK0]
      norm_num
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK0.le (9 / 10))
    have h5 : K ^ (9 / 10 : ℝ) * (K ^ (1 / 10 : ℝ) * CN) = CN * K := by
      rw [← mul_assoc, h3, mul_comm]
    rw [hu, le_div_iff₀ (by norm_num)]
    linarith
  -- the distance
  set r : ℝ := N ^ (1 / 20 : ℝ) with hr
  have hr1 : Real.exp (2 * u) ≤ r := by
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hN1 (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    rw [← Real.exp_mul] at h1
    rw [show 2 * u = CN * K * (1 / 20) by rw [hu]; ring]
    exact h1
  have hr1000 : 1000 ≤ r := le_trans (by
    have := Real.add_one_le_exp (2 * u)
    linarith) hr1
  have hfar := LayerScreen.far (b := 100) H (r := r) (by norm_num; linarith) x y hxy
  refine hfar.trans ?_
  set E : ℝ := (2 + η) * Pe with hE
  have hEu : E ≤ u := by
    have h1 : E ≤ 5 / 2 * Pe := mul_le_mul_of_nonneg_right (by linarith) hPe0
    linarith
  -- the logarithm of the side
  have hlog : L * Real.log N + Real.log 2 ≤ |L| * (40 * u + 1) + 1 := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 : 0 ≤ Real.log N := by
      refine Real.log_nonneg ?_
      rw [hN]
      exact_mod_cast Nat.pos_of_neZero (100 * m)
    have h4 : Real.log N ≤ 40 * u + 1 := by
      have h5 := Real.log_le_log hN0 hN2
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h5
      have h6 : CN * K = 40 * u := by rw [hu]; ring
      linarith
    have h7 : L * Real.log N ≤ |L| * (40 * u + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self L) h3).trans (mul_le_mul_of_nonneg_left h4 hL0)
    linarith
  have hmain : L * Real.log N + Real.log 2 ≤ (r / ((100 : ℕ) : ℝ) - 5) * Real.exp (-E) := by
    have h1 : Real.exp (2 * u) / 200 ≤ r / ((100 : ℕ) : ℝ) - 5 := by
      push_cast
      linarith
    have h2 : Real.exp (-u) ≤ Real.exp (-E) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp u / 200 ≤ (r / ((100 : ℕ) : ℝ) - 5) * Real.exp (-E) := by
      have e1 : Real.exp u / 200 = Real.exp (2 * u) / 200 * Real.exp (-u) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
      rw [e1]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (le_trans (by positivity) h1)
    have h4 : u ^ 2 / 2 ≤ Real.exp u := by
      have := Real.quadratic_le_exp_of_nonneg (le_trans (by norm_num) hu1000 : 0 ≤ u)
      linarith
    have h5 : |L| * (40 * u + 1) + 1 ≤ u ^ 2 / 400 := by
      have h6 : 400 * (41 * |L| + 1) ≤ u := le_trans (by rw [hY]; linarith) huY
      have h7 := mul_le_mul_of_nonneg_right h6 (le_trans (by norm_num) hu1000 : 0 ≤ u)
      have h8 : |L| * 1 ≤ |L| * u := mul_le_mul_of_nonneg_left (le_trans (by norm_num) hu1000) hL0
      nlinarith
    linarith
  have hexp : Real.exp (-((r / ((100 : ℕ) : ℝ) - 5) * Real.exp (-E))) ≤ N ^ (-L) / 2 := by
    have h1 : N ^ (-L) / 2 = Real.exp (-(L * Real.log N + Real.log 2)) := by
      rw [Real.rpow_def_of_pos hN0, neg_add, Real.exp_add,
        Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← div_eq_mul_inv]
      congr 2
      ring
    rw [h1]
    exact Real.exp_le_exp.2 (neg_le_neg hmain)
  linarith

end AndersonEdge
